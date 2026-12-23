import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup
import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup.Sanity
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic

universe w u

open CategoryTheory OnePoint Topology
open CoordinateFree CoordinateFree.ChangeOfGroupSanity

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup

section Smash

variable {S T R : Type*}
variable [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace R]

/-- The extension of `m : S × T → R` to one-point compactifications which sends every pair having
`∞` as a coordinate to `∞`. -/
def smashExt (m : S × T → R)
    (z : OnePoint S × OnePoint T) : OnePoint R :=
  z.1.elim ∞ fun x => z.2.elim ∞ fun y => (m (x, y) : OnePoint R)

/-- If `m` is continuous and pulls every closed compact set back into a product of two closed
compact sets, then `smashExt m` is continuous. -/
theorem continuous_smashExt {m : S × T → R} (cm : Continuous m)
    (small : ∀ L : Set R, IsClosed L → IsCompact L →
      ∃ (M : Set S) (N : Set T), IsClosed M ∧ IsCompact M ∧
        IsClosed N ∧ IsCompact N ∧ m ⁻¹' L ⊆ M ×ˢ N) :
    Continuous (smashExt m) := by
  -- Near a pair with an infinite coordinate, the values tend to `∞`.
  have atWedge (a : OnePoint S) (b : OnePoint T) (hw : a = ∞ ∨ b = ∞) :
      Filter.Tendsto (smashExt m) (𝓝 (a, b)) (𝓝 ∞) := by
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    rintro L ⟨closedL, compactL⟩
    obtain ⟨M, N, cM, kM, cN, kN, sub⟩ := small L closedL compactL
    have boxM : IsClosed ((↑) '' M : Set (OnePoint S)) :=
      ⟨isOpen_compl_image_coe.2 ⟨cM, kM⟩⟩
    have boxN : IsClosed ((↑) '' N : Set (OnePoint T)) :=
      ⟨isOpen_compl_image_coe.2 ⟨cN, kN⟩⟩
    have outside :
        (a, b) ∉ ((↑) '' M : Set (OnePoint S)) ×ˢ ((↑) '' N : Set (OnePoint T)) := by
      rintro ⟨inM, inN⟩
      rcases hw with rfl | rfl
      exacts [infty_notMem_image_coe inM, infty_notMem_image_coe inN]
    filter_upwards [(boxM.prod boxN).isOpen_compl.mem_nhds outside] with ⟨pt, qt⟩ away
    induction pt using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      induction qt using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y =>
        refine Or.inl ⟨m (x, y), fun inL => ?_, rfl⟩
        obtain ⟨hx, hy⟩ := sub inL
        exact away ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨pt, qt⟩
  induction pt using OnePoint.rec with
  | infty => exact atWedge _ _ (Or.inl rfl)
  | coe x =>
    induction qt using OnePoint.rec with
    | infty => exact atWedge _ _ (Or.inr rfl)
    | coe y =>
      -- At a finite pair, pass to the open charts, where the map is `m`.
      rw [ContinuousAt, nhds_prod_eq]
      rw [nhds_coe_eq, nhds_coe_eq]
      rw [Filter.prod_map_map_eq, Filter.tendsto_map'_iff]
      rw [← nhds_prod_eq]
      exact (continuous_coe.comp cm).continuousAt

end Smash

section Sphere

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {E' : Type u} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- The sum of two orthogonal vectors is at least as long as either of them. -/
theorem norm_le_of_inner_eq_zero {x a : E}
    (perp : inner ℝ x a = 0) : ‖x‖ ≤ ‖x + a‖ ∧ ‖a‖ ≤ ‖x + a‖ := by
  have pyth := norm_add_sq_eq_norm_sq_add_norm_sq_real perp
  refine ⟨?_, ?_⟩ <;>
    nlinarith [norm_nonneg (x + a), norm_nonneg x, norm_nonneg a]

/-- Addition of coordinates, as a map `A × (B - A) → B` for `A ⊆ B`. -/
def sumMap (A B : Submodule ℝ E) (i : A ≤ B) :
    ↥A × ↥(B ⊓ Aᗮ) → ↥B :=
  fun p => ⟨p.1 + p.2, add_mem (i p.1.2) p.2.2.1⟩

theorem continuous_sumMap (A B : Submodule ℝ E) (i : A ≤ B) :
    Continuous (sumMap A B i) := by
  have left : Continuous fun p : ↥A × ↥(B ⊓ Aᗮ) => (p.1 : E) :=
    continuous_subtype_val.comp continuous_fst
  have right : Continuous fun p : ↥A × ↥(B ⊓ Aᗮ) => (p.2 : E) :=
    continuous_subtype_val.comp continuous_snd
  exact (left.add right).subtype_mk _

/-- The preimage of a compact set under `sumMap` lies in a product of two closed balls. -/
theorem sumMap_proper (A B : Submodule ℝ E) [FiniteDimensional ℝ B] (i : A ≤ B)
    (L : Set ↥B) (_closedL : IsClosed L) (compactL : IsCompact L) :
    ∃ (M : Set ↥A) (N : Set ↥(B ⊓ Aᗮ)), IsClosed M ∧ IsCompact M ∧
      IsClosed N ∧ IsCompact N ∧ sumMap A B i ⁻¹' L ⊆ M ×ˢ N := by
  have fdA : FiniteDimensional ℝ A := Submodule.finiteDimensional_of_le i
  have fdN : FiniteDimensional ℝ ↥(B ⊓ Aᗮ) :=
    Submodule.finiteDimensional_inf_left B Aᗮ
  obtain ⟨ρ, hρ⟩ := compactL.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, ?_⟩
  intro p hp
  have bound : ‖sumMap A B i p‖ ≤ ρ := mem_closedBall_zero_iff.1 (hρ hp)
  obtain ⟨le₁, le₂⟩ := norm_le_of_inner_eq_zero (x := (p.1 : E)) (a := (p.2 : E))
    (Submodule.inner_right_of_mem_orthogonal p.1.2 p.2.2.2)
  have small₁ : ‖p.1‖ ≤ ρ := le₁.trans bound
  have small₂ : ‖p.2‖ ≤ ρ := le₂.trans bound
  exact ⟨mem_closedBall_zero_iff.2 small₁, mem_closedBall_zero_iff.2 small₂⟩

/-- The map `i_{A,B} : S^A ∧ S^{B-A} → S^B`, `(x, a) ↦ x + a`, which is a structure map of the
sphere prespectrum. -/
def sphereStructureMap (A B : Submodule ℝ E) [FiniteDimensional ℝ B] (i : A ≤ B) :
    C(OnePoint ↥A × OnePoint ↥(B ⊓ Aᗮ), OnePoint ↥B) where
  toFun := smashExt (sumMap A B i)
  continuous_toFun := continuous_smashExt (continuous_sumMap A B i) (sumMap_proper A B i)

variable (𝒰 : GUniverse Γ E)

/-- The action of `γ` on an indexing space `A` of `𝒰`, as a homeomorphism. -/
def actHomeo (A : 𝒰.indexingSet) (γ : Γ) : ↥A.1 ≃ₜ ↥A.1 where
  toFun v := ⟨𝒰.act γ v, A.2.2 γ v v.2⟩
  invFun v := ⟨𝒰.act γ⁻¹ v, A.2.2 γ⁻¹ v v.2⟩
  left_inv v := by
    refine Subtype.ext ?_
    calc
      𝒰.act γ⁻¹ (𝒰.act γ (v : E)) = (𝒰.act γ⁻¹ * 𝒰.act γ) (v : E) := rfl
      _ = 𝒰.act (γ⁻¹ * γ) (v : E) := by rw [map_mul]
      _ = (v : E) := by
        rw [inv_mul_cancel, map_one]
        rfl
  right_inv v := by
    refine Subtype.ext ?_
    calc
      𝒰.act γ (𝒰.act γ⁻¹ (v : E)) = (𝒰.act γ * 𝒰.act γ⁻¹) (v : E) := rfl
      _ = 𝒰.act (γ * γ⁻¹) (v : E) := by rw [map_mul]
      _ = (v : E) := by
        rw [mul_inv_cancel, map_one]
        rfl
  continuous_toFun :=
    ((𝒰.act γ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((𝒰.act γ⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

variable [DiscreteTopology Γ]

/-- The sphere prespectrum of a universe with group action: the space at `A` is `S^A` with the
action coming from the universe, and the structure maps are `i_{A,B}(x, a) = x + a`. -/
def sphereGPrespectrum :
    GPrespectrum.{w, u, u} 𝒰 where
  space A := OnePoint ↥A.1
  base _ := ∞
  structureMap A B i :=
    have fdB := B.2.1
    sphereStructureMap A.1 B.1 i
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ pt := by induction pt using OnePoint.rec <;> rfl
  structureMap_self _ pt := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (add_zero (v : E)))
  structureMap_trans _ _ _ _ _ pt x y := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (add_assoc (v : E) x y))
  act A γ :=
    (actHomeo 𝒰 A γ).onePointCongr
  continuous_act A :=
    continuous_prod_of_discrete_left.2 fun γ => (actHomeo 𝒰 A γ).onePointCongr.continuous
  act_one _ pt := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have val : 𝒰.act 1 (v : E) = (v : E) := by simp
      exact congrArg OnePoint.some (Subtype.ext val)
  act_mul _ γ δ pt := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have val : 𝒰.act (γ * δ) (v : E) = 𝒰.act γ (𝒰.act δ (v : E)) := by
        rw [map_mul]
        rfl
      exact congrArg OnePoint.some (Subtype.ext val)
  act_base _ _ := rfl
  structureMap_act _ _ _ γ pt x y hy := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have val : 𝒰.act γ v + y = 𝒰.act γ (v + x) := by rw [map_add, hy]
      exact congrArg OnePoint.some (Subtype.ext val)

variable {𝒰}
variable {f : E →ₗᵢ[ℝ] E'}

/-- The map `Q × (B - f Q) → B` sending `(x, a)` to `f x + a`. -/
def twistSum (B : Submodule ℝ E') (Q : Submodule ℝ E) (i : Q.map f.toLinearMap ≤ B) :
    ↥Q × ↥(B ⊓ (Q.map f.toLinearMap)ᗮ) → ↥B :=
  fun p => ⟨f p.1 + p.2, add_mem (i (Submodule.mem_map_of_mem p.1.2)) p.2.2.1⟩

theorem continuous_twistSum (B : Submodule ℝ E') (Q : Submodule ℝ E)
    (i : Q.map f.toLinearMap ≤ B) : Continuous (twistSum B Q i) := by
  have left : Continuous fun p : ↥Q × ↥(B ⊓ (Q.map f.toLinearMap)ᗮ) => f (p.1 : E) :=
    f.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have right : Continuous fun p : ↥Q × ↥(B ⊓ (Q.map f.toLinearMap)ᗮ) => (p.2 : E') :=
    continuous_subtype_val.comp continuous_snd
  exact (left.add right).subtype_mk _

theorem twistSum_proper (B : Submodule ℝ E') [FiniteDimensional ℝ B]
    (Q : Submodule ℝ E) [FiniteDimensional ℝ Q] (i : Q.map f.toLinearMap ≤ B)
    (L : Set ↥B) (_closedL : IsClosed L) (compactL : IsCompact L) :
    ∃ (M : Set ↥Q) (N : Set ↥(B ⊓ (Q.map f.toLinearMap)ᗮ)), IsClosed M ∧ IsCompact M ∧
      IsClosed N ∧ IsCompact N ∧ twistSum B Q i ⁻¹' L ⊆ M ×ˢ N := by
  have fdN : FiniteDimensional ℝ ↥(B ⊓ (Q.map f.toLinearMap)ᗮ) :=
    Submodule.finiteDimensional_inf_left B (Q.map f.toLinearMap)ᗮ
  obtain ⟨ρ, hρ⟩ := compactL.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, ?_⟩
  intro p hp
  have bound : ‖twistSum B Q i p‖ ≤ ρ := mem_closedBall_zero_iff.1 (hρ hp)
  obtain ⟨le₁, le₂⟩ := norm_le_of_inner_eq_zero (x := f p.1) (a := (p.2 : E'))
    (Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem p.1.2) p.2.2.2)
  rw [f.norm_map] at le₁
  have small₁ : ‖p.1‖ ≤ ρ := le₁.trans bound
  have small₂ : ‖p.2‖ ≤ ρ := le₂.trans bound
  exact ⟨mem_closedBall_zero_iff.2 small₁, mem_closedBall_zero_iff.2 small₂⟩

/-- The map `k_{Q,B} : S^Q ∧ S^{B - f Q} → S^B` with formula `(x, a) ↦ f x + a`. -/
def twistSphereMap (B : Submodule ℝ E') [FiniteDimensional ℝ B]
    (Q : Submodule ℝ E) [FiniteDimensional ℝ Q] (i : Q.map f.toLinearMap ≤ B) :
    C(OnePoint ↥Q × OnePoint ↥(B ⊓ (Q.map f.toLinearMap)ᗮ), OnePoint ↥B) where
  toFun := smashExt (twistSum B Q i)
  continuous_toFun :=
    continuous_smashExt (continuous_twistSum B Q i) (twistSum_proper B Q i)

variable (𝒰) (f)

/-- The map of sphere prespectra `f_*S_E → S_{E'}` induced by an isometry `f`. Its components are
`k_{A,B}(x, a) = f x + a`. -/
def sphereIsometryHom {Γ' : Type w} [Group Γ'] [TopologicalSpace Γ'] [DiscreteTopology Γ']
    (𝒰' : GUniverse Γ' E') :
    IsometryHom f (sphereGPrespectrum 𝒰).toPrespectrum
      (sphereGPrespectrum 𝒰').toPrespectrum where
  map A B i :=
    have fdB := B.2.1
    have fdA := A.2.1
    twistSphereMap B.1 A.1 i
  map_base _ _ _ _ := rfl
  map_infty _ _ _ pt := by induction pt using OnePoint.rec <;> rfl
  map_right _ _ _ _ _ pt x y z hz := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have val : f v + x + y = f v + z := by rw [add_assoc, hz]
      exact congrArg OnePoint.some (Subtype.ext val)
  map_left _ _ _ _ _ pt z x y hy := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have val : f (v + z) + x = f v + y := by rw [map_add, add_assoc, hy]
      exact congrArg OnePoint.some (Subtype.ext val)

end Sphere

section ChangeOfGroupSphere

variable {K Γ₁ Γ₂ : Type w} [Group K]
variable [Group Γ₁] [TopologicalSpace Γ₁] [DiscreteTopology Γ₁]
variable [Group Γ₂] [TopologicalSpace Γ₂] [DiscreteTopology Γ₂]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {E' : Type u} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- For a `K`-equivariant isometry `k`, the maps `(x, a) ↦ k x + a` assemble to a `K`-map
`φ₁*S_E → k*S_{E'}`. -/
def sphereChangeOfGroupHom (𝒱₁ : GUniverse Γ₁ E) (𝒱₂ : GUniverse Γ₂ E')
    (φ₁ : K →* Γ₁) (φ₂ : K →* Γ₂) (k : E →ₗᵢ[ℝ] E')
    (equi : ∀ η x, k (𝒱₁.act (φ₁ η) x) = 𝒱₂.act (φ₂ η) (k x)) :
    ChangeOfGroupHom φ₁ φ₂ k
      (sphereGPrespectrum 𝒱₁) (sphereGPrespectrum 𝒱₂) where
  toIsometryHom := sphereIsometryHom 𝒱₁ k 𝒱₂
  map_act η _ _ _ pt x y hy := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have val : k (𝒱₁.act (φ₁ η) v) + y = 𝒱₂.act (φ₂ η) (k v + x) := by
        rw [hy, map_add, equi]
      exact congrArg OnePoint.some (Subtype.ext val)

end ChangeOfGroupSphere

section FiniteAction

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The action of a finite group on the sphere prespectrum, by `ζ_γ(x, a) = γ x + a`. -/
def sphereFiniteGroupAction (𝒰 : GUniverse Γ E) :
    FiniteGroupAction 𝒰
      (sphereGPrespectrum 𝒰).toPrespectrum where
  zeta γ := sphereIsometryHom 𝒰 (𝒰.act γ).toLinearIsometry 𝒰
  zeta_one _ _ _ _ pt x y hxy := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have unit : 𝒰.act 1 (v : E) = (v : E) := by simp
      have val : 𝒰.act 1 v + x = v + y := by rw [unit, hxy]
      exact congrArg OnePoint.some (Subtype.ext val)
  zeta_mul γ δ _ _ _ _ _ _ pt x y z hz := by
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have val : 𝒰.act γ (𝒰.act δ v + x) + y = 𝒰.act (γ * δ) v + z := by
        rw [map_add, add_assoc, hz, map_mul]
        rfl
      exact congrArg OnePoint.some (Subtype.ext val)

end FiniteAction

section Sign

variable {P : Type u}

/-- Two points of `P ⊕ P` with the same coordinates are equal. -/
theorem dbl_ext {y z : WithLp 2 (P × P)}
    (e₁ : y.fst = z.fst) (e₂ : y.snd = z.snd) : y = z := by
  refine (WithLp.ext_iff 2).mpr ?_
  exact Prod.ext e₁ e₂

variable [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The isometry `(x, y) ↦ (x, -y)` of `P ⊕ P`. -/
def flipSnd :
    WithLp 2 (P × P) ≃ₗᵢ[ℝ] WithLp 2 (P × P) where
  toFun q := WithLp.toLp 2 (q.fst, -q.snd)
  invFun q := WithLp.toLp 2 (q.fst, -q.snd)
  map_add' _ _ := dbl_ext rfl (neg_add _ _)
  map_smul' c _ := dbl_ext rfl (smul_neg c _).symm
  left_inv _ := dbl_ext rfl (neg_neg _)
  right_inv _ := dbl_ext rfl (neg_neg _)
  norm_map' q := by simp [WithLp.prod_norm_eq_of_L2]

/-- The action of `ℤˣ` on `P ⊕ P` which is trivial on the first summand and is multiplication by
the sign on the second. -/
def signAct :
    ℤˣ →* (WithLp 2 (P × P) ≃ₗᵢ[ℝ] WithLp 2 (P × P)) where
  toFun μ := if (μ : ℤ) = 1 then 1 else flipSnd
  map_one' := if_pos rfl
  map_mul' μ ν := by
    rcases Int.units_eq_one_or μ with rfl | rfl <;>
    rcases Int.units_eq_one_or ν with rfl | rfl <;>
    refine LinearIsometryEquiv.ext fun q => dbl_ext ?_ ?_ <;>
    simp [flipSnd, LinearIsometryEquiv.coe_mul]

theorem signAct_fst (μ : ℤˣ) (q : WithLp 2 (P × P)) :
    (signAct μ q).fst = q.fst := by
  rcases Int.units_eq_one_or μ with rfl | rfl <;> simp [signAct, flipSnd]

theorem signAct_snd (μ : ℤˣ) (q : WithLp 2 (P × P)) :
    (signAct μ q).snd = ((μ : ℤ) : ℝ) • q.snd := by
  rcases Int.units_eq_one_or μ with rfl | rfl <;> simp [signAct, flipSnd]

/-- When a finite group acts by isometries, every finite-dimensional subspace lies in an invariant
one which is still finite-dimensional, namely the span of its translates. -/
theorem exists_invariant_le_of_finite {Γ : Type*} [Group Γ] [Finite Γ]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (τ : Γ →* (F ≃ₗᵢ[ℝ] F)) (A : Submodule ℝ F) (fdA : FiniteDimensional ℝ A) :
    ∃ B : Submodule ℝ F,
      FiniteDimensional ℝ B ∧ (∀ γ, ∀ b ∈ B, τ γ b ∈ B) ∧ A ≤ B := by
  have orbit (γ : Γ) : (⨆ δ : Γ, A.map (τ δ).toLinearEquiv.toLinearMap) ≤
      Submodule.comap (τ γ).toLinearEquiv.toLinearMap
        (⨆ δ : Γ, A.map (τ δ).toLinearEquiv.toLinearMap) := by
    refine iSup_le fun δ => ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem (γ * δ) ⟨a, ha, ?_⟩)
    simp [LinearIsometryEquiv.coe_mul]
  refine ⟨⨆ δ : Γ, A.map (τ δ).toLinearEquiv.toLinearMap, inferInstance, ?_, ?_⟩
  · intro γ b hb
    exact Submodule.mem_comap.1 (orbit γ hb)
  · intro a ha
    exact Submodule.mem_iSup_of_mem 1 ⟨a, ha, by simp⟩

theorem isUniverse_dbl [IsUniverse P] :
    IsUniverse (WithLp 2 (P × P)) :=
  ⟨(WithLp.linearEquiv 2 ℝ (P × P)).rank_eq.trans (by
    rw [rank_prod', IsUniverse.rank_eq_aleph0, Cardinal.aleph0_add_aleph0])⟩

/-- The complete `ℤˣ`-universe `P ⊕ P^σ` on a universe `P` with a chosen vector `p₀ ≠ 0`: the sign
acts on the second summand only. -/
def signUniverse [IsUniverse P] (p₀ : P) (nz : p₀ ≠ 0) :
    GUniverse ℤˣ (WithLp 2 (P × P)) where
  act := signAct
  continuous_act := fun _ => continuous_of_discreteTopology
  isUniverse := isUniverse_dbl
  exists_invariant_le A fdA := exists_invariant_le_of_finite signAct A fdA
  exists_fixed := by
    refine ⟨WithLp.toLp 2 (p₀, 0), fun eq0 => nz (congrArg WithLp.fst eq0), fun μ => ?_⟩
    refine dbl_ext (signAct_fst μ _) ?_
    rw [signAct_snd]
    simp
  exists_copy A B fdA fdB _ := by
    -- The two coordinates of `A` are moved off those of `B` one at a time.
    let A₁ := A.map (WithLp.fstₗ 2 ℝ P P)
    let A₂ := A.map (WithLp.sndₗ 2 ℝ P P)
    obtain ⟨j₁, off₁⟩ := exists_isometry_orthogonal A₁ (B.map (WithLp.fstₗ 2 ℝ P P))
    obtain ⟨j₂, off₂⟩ := exists_isometry_orthogonal A₂ (B.map (WithLp.sndₗ 2 ℝ P P))
    let pr₁ : A →ₗ[ℝ] A₁ :=
      (WithLp.fstₗ 2 ℝ P P).restrict fun _ ha => Submodule.mem_map_of_mem ha
    let pr₂ : A →ₗ[ℝ] A₂ :=
      (WithLp.sndₗ 2 ℝ P P).restrict fun _ ha => Submodule.mem_map_of_mem ha
    let J : A →ₗ[ℝ] WithLp 2 (P × P) :=
      (WithLp.linearEquiv 2 ℝ (P × P)).symm.toLinearMap.comp
        ((j₁.toLinearMap ∘ₗ pr₁).prod (j₂.toLinearMap ∘ₗ pr₂))
    have fstJ (a : A) : (J a).fst = j₁ (pr₁ a) := rfl
    have sndJ (a : A) : (J a).snd = j₂ (pr₂ a) := rfl
    refine ⟨⟨J, fun a => ?_⟩, fun μ a a' ha => dbl_ext ?_ ?_, fun a => ?_⟩
    · change ‖J a‖ = ‖(a : WithLp 2 (P × P))‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, fstJ, sndJ,
        j₁.norm_map, j₂.norm_map]
      rfl
    · have same : pr₁ a' = pr₁ a := by
        refine Subtype.ext ?_
        change (a' : WithLp 2 (P × P)).fst = (a : WithLp 2 (P × P)).fst
        rw [ha, signAct_fst]
      change (J a').fst = (signAct μ (J a)).fst
      rw [signAct_fst, fstJ, fstJ, same]
    · have same : pr₂ a' = ((μ : ℤ) : ℝ) • pr₂ a := by
        refine Subtype.ext ?_
        change (a' : WithLp 2 (P × P)).snd = ((μ : ℤ) : ℝ) • (a : WithLp 2 (P × P)).snd
        rw [ha, signAct_snd]
      change (J a').snd = (signAct μ (J a)).snd
      rw [signAct_snd, sndJ, sndJ, same]
      exact map_smul j₂ _ _
    · refine (Submodule.mem_orthogonal _ _).2 fun b hb => ?_
      have z₁ : inner ℝ b.fst (j₁ (pr₁ a)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hb) (off₁ _)
      have z₂ : inner ℝ b.snd (j₂ (pr₂ a)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hb) (off₂ _)
      calc
        inner ℝ b (J a) = inner ℝ b.fst (J a).fst + inner ℝ b.snd (J a).snd :=
          WithLp.prod_inner_apply ..
        _ = 0 := by rw [fstJ, sndJ, z₁, z₂, add_zero]

/-- The `ℤˣ`-universe `P ⊕ P^σ` is complete. For an orthogonal representation `X` with `-1` acting
as `s`, pick an isometry `j : X → P`. The map `x ↦ (j((x + sx)/2), j((x - sx)/2))` is equivariant,
and the parallelogram law shows that it preserves norms. -/
theorem isComplete_signUniverse [IsUniverse P] (p₀ : P) (nz : p₀ ≠ 0) :
    (signUniverse p₀ nz).IsComplete := by
  intro X _ _ _ τ _
  obtain ⟨j, -⟩ := exists_isometry_orthogonal X (⊥ : Submodule ℝ P)
  have twice (x : X) : τ (-1) (τ (-1) x) = x := by
    have invol : τ (-1) * τ (-1) = 1 := by
      rw [← map_mul]
      simp
    have atx := DFunLike.congr_fun invol x
    exact atx
  let s : X →ₗ[ℝ] X := (τ (-1)).toLinearEquiv.toLinearMap
  let J : X →ₗ[ℝ] WithLp 2 (P × P) :=
    (WithLp.linearEquiv 2 ℝ (P × P)).symm.toLinearMap.comp
      ((j.toLinearMap ∘ₗ ((1 / 2 : ℝ) • (LinearMap.id + s))).prod
        (j.toLinearMap ∘ₗ ((1 / 2 : ℝ) • (LinearMap.id - s))))
  have fstJ (x : X) : (J x).fst = j ((1 / 2 : ℝ) • (x + τ (-1) x)) := rfl
  have sndJ (x : X) : (J x).snd = j ((1 / 2 : ℝ) • (x - τ (-1) x)) := rfl
  refine ⟨⟨J, fun x => ?_⟩, fun μ x => ?_⟩
  · have par : ‖x + τ (-1) x‖ ^ 2 + ‖x - τ (-1) x‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖x‖ ^ 2) := by
      rw [parallelogram_law_with_norm ℝ, (τ (-1)).norm_map]
    have half : ‖(1 / 2 : ℝ)‖ = 1 / 2 := Real.norm_of_nonneg (by norm_num)
    have len : ‖(J x).fst‖ ^ 2 + ‖(J x).snd‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [fstJ, sndJ, j.norm_map, j.norm_map, norm_smul, norm_smul, half]
      linear_combination (1 / 4) * par
    calc
      ‖J x‖ = Real.sqrt (‖(J x).fst‖ ^ 2 + ‖(J x).snd‖ ^ 2) :=
        WithLp.prod_norm_eq_of_L2 ..
      _ = Real.sqrt (‖x‖ ^ 2) := by rw [len]
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  · change J (τ μ x) = signAct μ (J x)
    rcases Int.units_eq_one_or μ with rfl | rfl
    · rw [map_one τ, map_one]
      rfl
    · have swap : (1 / 2 : ℝ) • (τ (-1) x - x) = -((1 / 2 : ℝ) • (x - τ (-1) x)) := by
        rw [← neg_sub x, smul_neg]
      refine dbl_ext ?_ ?_
      · rw [signAct_fst, fstJ, fstJ, twice, add_comm]
      · rw [signAct_snd, sndJ, sndJ, twice, swap, map_neg j]
        simp

end Sign

section Models

/-- The first vector, of index `0`, in the standard basis of `ℝ^∞`. -/
def basisZero : ↥realInfty :=
  ⟨lp.single 2 0 1,
    Submodule.subset_span (Set.mem_range_self 0)⟩

theorem basisZero_ne_zero : basisZero ≠ 0 :=
  fun eq0 => orthonormal_single.ne_zero 0 (congrArg Subtype.val eq0)

/-- The complete `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`, where `-1` sends `(x, y)` to `(x, -y)`. Both
irreducible representations, trivial and sign, occur countably often. -/
def signRealUniverse :
    GUniverse ℤˣ (WithLp 2 (↥realInfty × ↥realInfty)) :=
  haveI univ := isUniverse_realInfty
  signUniverse (P := ↥realInfty) basisZero basisZero_ne_zero

theorem isComplete_signRealUniverse :
    signRealUniverse.IsComplete :=
  haveI univ := isUniverse_realInfty
  isComplete_signUniverse basisZero basisZero_ne_zero

/-- The sphere prespectrum over `ℝ^∞ ⊕ (ℝ^∞)^σ`, with the sphere `S^A` at each indexing
space `A`. -/
def signSphere :
    GPrespectrum.{0, 0, 0} signRealUniverse := sphereGPrespectrum signRealUniverse

/-- The map `ζ_{-1} : σ_*S → S` for the reflection `σ` by which `-1` acts on `ℝ^∞ ⊕ (ℝ^∞)^σ`. Its
components are `(x, a) ↦ σ x + a`, so it is not the identity and not constant at the basepoint. -/
def signFlipIsometryHom :
    IsometryHom
      (signRealUniverse.act (-1)).toLinearIsometry
      signSphere.toPrespectrum signSphere.toPrespectrum :=
  sphereIsometryHom signRealUniverse
    (signRealUniverse.act (-1)).toLinearIsometry signRealUniverse

/-- The `ℤˣ`-map `S → S` over `ℝ^∞ ⊕ (ℝ^∞)^σ` with components `(x, a) ↦ x + a`. Here both group
homomorphisms and the isometry are identities. -/
def signSphereChangeOfGroupHom :
    ChangeOfGroupHom (MonoidHom.id ℤˣ)
      (MonoidHom.id ℤˣ) LinearIsometry.id
      signSphere signSphere :=
  sphereChangeOfGroupHom signRealUniverse signRealUniverse
    (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ) LinearIsometry.id fun _ _ => rfl

/-- The `ℤˣ`-map `σ_*S → S` with components `(x, a) ↦ σ x + a`, for the reflection `σ` given by the
action of `-1`. Both group homomorphisms are identities, and `σ` is equivariant because `ℤˣ` is
abelian. -/
def signFlipChangeOfGroupHom :
    ChangeOfGroupHom (MonoidHom.id ℤˣ)
      (MonoidHom.id ℤˣ)
      (signRealUniverse.act (-1)).toLinearIsometry
      signSphere signSphere :=
  sphereChangeOfGroupHom signRealUniverse signRealUniverse
    (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ)
    (signRealUniverse.act (-1)).toLinearIsometry fun μ q => by
      have comm : signRealUniverse.act ((-1) * μ) = signRealUniverse.act (μ * (-1)) := by
        rw [mul_comm]
      rw [map_mul, map_mul] at comm
      have atq := DFunLike.congr_fun comm q
      exact atq

/-- The action of `ℤˣ` on the sphere prespectrum over `ℝ^∞ ⊕ (ℝ^∞)^σ`, whose maps
`ζ_μ : μ_*S → S` are `(x, a) ↦ μ x + a` (LMS Remarks II.4.15(iii)). -/
def signSphereAction :
    FiniteGroupAction signRealUniverse
      signSphere.toPrespectrum := sphereFiniteGroupAction signRealUniverse

end Models

section Subgroups

theorem units_mem_of_neg_one_mem {H : Subgroup ℤˣ}
    (neg : (-1 : ℤˣ) ∈ H) (μ : ℤˣ) : μ ∈ H := by
  rcases Int.units_eq_one_or μ with rfl | rfl
  exacts [H.one_mem, neg]

theorem eq_one_of_neg_one_notMem {H : Subgroup ℤˣ}
    (noNeg : (-1 : ℤˣ) ∉ H) (η : H) : (η : ℤˣ) = 1 := by
  obtain pos | isNeg := Int.units_eq_one_or (η : ℤˣ)
  · exact pos
  · have inH := η.2
    rw [isNeg] at inH
    exact absurd inH noNeg

variable {X : Type} [NormedAddCommGroup X]
variable [InnerProductSpace ℝ X]

/-- The restriction of a `ℤˣ`-universe to a subgroup `H` of `ℤˣ`. -/
def subgroupUniverse (𝒱 : GUniverse ℤˣ X) (H : Subgroup ℤˣ) :
    GUniverse H X where
  act := 𝒱.act.comp H.subtype
  continuous_act x := (𝒱.continuous_act x).comp continuous_subtype_val
  isUniverse := 𝒱.isUniverse
  exists_invariant_le A fdA := by
    rcases 𝒱.exists_invariant_le A fdA with ⟨B, fdB, inv, sub⟩
    exact ⟨B, fdB, fun η => inv η, sub⟩
  exists_fixed := by
    rcases 𝒱.exists_fixed with ⟨x, nz, fixed⟩
    exact ⟨x, nz, fun η => fixed η⟩
  exists_copy A B fdA fdB inv := by
    by_cases neg : (-1 : ℤˣ) ∈ H
    · -- The subgroup is everything, so the copy for `ℤˣ` serves.
      obtain ⟨j, equi, off⟩ := 𝒱.exists_copy A B fdA fdB
        fun μ a ha => inv ⟨μ, units_mem_of_neg_one_mem neg μ⟩ a ha
      exact ⟨j, fun η a a' ha => equi η a a' ha, off⟩
    · -- The subgroup acts trivially, so equivariance is no condition.
      haveI univ := 𝒱.isUniverse
      obtain ⟨j, off⟩ := exists_isometry_orthogonal A B
      have triv (η : H) (x : X) : 𝒱.act (η : ℤˣ) x = x := by
        rw [eq_one_of_neg_one_notMem neg η, map_one]
        rfl
      refine ⟨j, fun η a a' ha => ?_, off⟩
      have same : a' = a := Subtype.ext (ha.trans (triv η a))
      rw [same]
      exact (triv η (j a)).symm

/-- If a `ℤˣ`-universe is complete, then so is its restriction to each subgroup. -/
theorem isComplete_subgroupUniverse {𝒱 : GUniverse ℤˣ X}
    (full : 𝒱.IsComplete) (H : Subgroup ℤˣ) :
    (subgroupUniverse 𝒱 H).IsComplete := by
  intro Y _ _ _ τ _
  by_cases neg : (-1 : ℤˣ) ∈ H
  · let lift : ℤˣ →* H :=
      { toFun := fun μ => ⟨μ, units_mem_of_neg_one_mem neg μ⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    obtain ⟨j, equi⟩ := full Y (τ.comp lift) fun _ => continuous_of_discreteTopology
    exact ⟨j, fun η y => equi η y⟩
  · haveI univ := 𝒱.isUniverse
    obtain ⟨j, -⟩ := exists_isometry_orthogonal Y (⊥ : Submodule ℝ X)
    refine ⟨j, fun η y => ?_⟩
    obtain rfl : η = 1 := Subtype.ext (eq_one_of_neg_one_notMem neg η)
    simp

/-- The subgroups `H` of `ℤˣ` and their inclusions, with the restrictions of the complete universe
`ℝ^∞ ⊕ (ℝ^∞)^σ`, as a coherent system of universes. The isometry of every inclusion is the
identity. -/
def subgroupUniverses :
    CoherentUniverses (fun H : Subgroup ℤˣ => ↥H)
      (fun _ => WithLp 2 (↥realInfty × ↥realInfty)) where
  hom _ _ := {β | ∀ η, (β η : ℤˣ) = η}
  id_mem := fun _ _ => rfl
  comp_mem _ _ _ β ε hβ hε η := (hβ (ε η)).trans (hε η)
  continuous_hom := fun _ _ _ _ => continuous_of_discreteTopology
  gUniverse :=
    subgroupUniverse signRealUniverse
  isComplete H := isComplete_subgroupUniverse isComplete_signRealUniverse H
  iso := fun _ _ _ => LinearIsometry.id
  iso_act _ _ β hβ η x := by
    have pt : (β η : ℤˣ) = η := hβ η
    exact congrArg (fun μ : ℤˣ => signRealUniverse.act μ x) pt
  iso_id := fun _ => rfl
  iso_comp_joined _ _ _ β ε hβ hε :=
    JoinedIn.refl fun η x => by
      have pt : (β (ε η) : ℤˣ) = η := (hβ (ε η)).trans (hε η)
      exact congrArg (fun μ : ℤˣ => signRealUniverse.act μ x) pt

end Subgroups

section SphereCoherent

/-- Composition with a continuous map which agrees pointwise with a homeomorphism is a bijection on
classes of generalised loops rel boundary. The statement has the shape which
`ChangeOfGroupHom.IsEquivalence` asks for. -/
theorem bijective_genLoop_map_of_homeomorph {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (g : C(M, N)) (h : M ≃ₜ N)
    (agree : ∀ m, g m = h m) (d : ℕ) (m₀ : M) :
    Function.Bijective
      (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin d) m₀)
        (s₂ := GenLoop.Homotopic.setoid (Fin d) (g m₀))
        (fun ω => ⟨g.comp ω.1, fun t ht => congrArg g (ω.2 t ht)⟩)
        (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap _⟩)) := by
  let back : C(N, M) := h.symm
  have back_g (m : M) : back (g m) = m := by
    rw [agree m]
    exact h.symm_apply_apply m
  have g_back (n : N) : g (back n) = n := by
    rw [agree (back n)]
    exact h.apply_symm_apply n
  refine ⟨fun c c' same => ?_, fun c => ?_⟩
  · induction c using Quotient.inductionOn' with
    | h ω =>
      induction c' using Quotient.inductionOn' with
      | h ω' =>
        obtain ⟨H⟩ := Quotient.exact' same
        have cancel (κ : C(Fin d → unitInterval, M)) : back.comp (g.comp κ) = κ :=
          ContinuousMap.ext fun t => back_g (κ t)
        have H' := H.compContinuousMap back
        rw [cancel, cancel] at H'
        exact Quotient.sound' ⟨H'⟩
  · induction c using Quotient.inductionOn' with
    | h ω =>
      refine ⟨Quotient.mk'' ⟨back.comp ω.1, fun t ht => ?_⟩, ?_⟩
      · exact (congrArg back (ω.2 t ht)).trans (back_g m₀)
      · exact congrArg Quotient.mk''
          (Subtype.ext (ContinuousMap.ext fun t => g_back (ω.1 t)))

/-- The group acts on the finite points of `S^A` as it does on the universe. -/
theorem sphereGPrespectrum_act_coe {Γ : Type w} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (𝒱 : GUniverse Γ E)
    (A : 𝒱.indexingSet) (γ : Γ) (a : ↥A.1) :
    (sphereGPrespectrum 𝒱).act A γ (a : OnePoint ↥A.1) =
      ((⟨𝒱.act γ a, A.2.2 γ a a.2⟩ : ↥A.1) : OnePoint ↥A.1) :=
  rfl

/-- The map `ζ_β : β*S_L → j_β*S_H` over `subgroupUniverses` for an inclusion `β : H → L` of
subgroups of `ℤˣ`. Its components are `(x, a) ↦ j_β x + a`. -/
def sphereZeta (H L : Subgroup ℤˣ) (β : ↥H →* ↥L)
    (hβ : β ∈ subgroupUniverses.hom H L) :
    ChangeOfGroupHom β (MonoidHom.id ↥H)
      (subgroupUniverses.iso H L β)
      (sphereGPrespectrum (subgroupUniverses.gUniverse L))
      (sphereGPrespectrum (subgroupUniverses.gUniverse H)) :=
  sphereChangeOfGroupHom _ _ β (MonoidHom.id _) _
    fun η x => subgroupUniverses.iso_act H L β hβ η x

/-- Condition (a) for the sphere maps: `ζ_1` is the structure map, that is
`ζ_1(x, p) = i_{A,B}(x, p)`, so `ζ_1 = i`. -/
theorem sphereZeta_id (H : Subgroup ℤˣ)
    (A B : (subgroupUniverses.gUniverse H).indexingSet) (le le')
    (pt : OnePoint ↥A.1)
    (p : ↥(B.1 ⊓
      (A.1.map (subgroupUniverses.iso H H (MonoidHom.id _)).toLinearMap)ᗮ))
    (q : ↥(B.1 ⊓ A.1ᗮ))
    (same : (p : WithLp 2 (↥realInfty × ↥realInfty)) = q) :
    (sphereZeta H H _ (subgroupUniverses.id_mem H)).map A B le (pt, .some p) =
      (sphereGPrespectrum (subgroupUniverses.gUniverse H)).structureMap A B le'
        (pt, .some q) := by
  induction pt using OnePoint.rec with
  | infty => rfl
  | coe v =>
    have sums : (v : WithLp 2 (↥realInfty × ↥realInfty)) + p = v + q := by rw [same]
    refine congrArg OnePoint.some <| Subtype.ext ?_
    exact sums

/-- Condition (b) for the sphere maps: composing gives
`ζ_ε(ζ_β(x, p), q) = ζ_{βε}(x, j_ε p + q)`. -/
theorem sphereZeta_comp (H₀ H₁ H₂ : Subgroup ℤˣ)
    (β : ↥H₁ →* ↥H₂) (ε : ↥H₀ →* ↥H₁)
    (hβ : β ∈ subgroupUniverses.hom H₁ H₂)
    (hε : ε ∈ subgroupUniverses.hom H₀ H₁)
    (A : (subgroupUniverses.gUniverse H₂).indexingSet)
    (B : (subgroupUniverses.gUniverse H₁).indexingSet)
    (C : (subgroupUniverses.gUniverse H₀).indexingSet)
    (le le' le'') (pt : OnePoint ↥A.1)
    (p : ↥(B.1 ⊓ (A.1.map (subgroupUniverses.iso H₁ H₂ β).toLinearMap)ᗮ))
    (q : ↥(C.1 ⊓ (B.1.map (subgroupUniverses.iso H₀ H₁ ε).toLinearMap)ᗮ))
    (r : ↥(C.1 ⊓
      (A.1.map (subgroupUniverses.iso H₀ H₂ (β.comp ε)).toLinearMap)ᗮ))
    (total : (r : WithLp 2 (↥realInfty × ↥realInfty)) =
      subgroupUniverses.iso H₀ H₁ ε p + q) :
    (sphereZeta H₀ H₁ ε hε).map B C le'
        ((sphereZeta H₁ H₂ β hβ).map A B le (pt, .some p), .some q) =
      (sphereZeta H₀ H₂ (β.comp ε)
        (subgroupUniverses.comp_mem H₀ H₁ H₂ β ε hβ hε)).map A C le''
          (pt, .some r) := by
  induction pt using OnePoint.rec with
  | infty => rfl
  | coe v =>
    have sums : (v : WithLp 2 (↥realInfty × ↥realInfty)) + p + q = v + r := by
      rw [total]
      exact add_assoc _ _ _
    refine congrArg OnePoint.some <| Subtype.ext ?_
    exact sums

/-- Condition (c) for the sphere maps: for an inclusion `β : H → L` of subgroups of `ℤˣ`, the
map `ζ_β` is an `H`-equivalence, since it is a homeomorphism on the fixed points of each level. -/
theorem sphereZeta_isEquivalence (H L : Subgroup ℤˣ)
    (β : ↥H →* ↥L) (hβ : β ∈ subgroupUniverses.hom H L) :
    (sphereZeta H L β hβ).IsEquivalence := by
  intro J _ A B onto d a₀
  have fixA := map_eq_self_of_forall_eq (j := LinearIsometry.id) (fun _ => rfl) A.1
  have eqAB : A.1 = B.1 := fixA.symm.trans onto
  -- `H` acts on the universe in the same way directly and through `β`
  have agree (η : ↥H) (u : WithLp 2 (↥realInfty × ↥realInfty)) :
      (subgroupUniverses.gUniverse L).act (β η) u =
        (subgroupUniverses.gUniverse H).act η u := by
    have incl : ((β η : ↥L) : ℤˣ) = η := hβ η
    change signRealUniverse.act ((β η : ↥L) : ℤˣ) u = signRealUniverse.act (η : ℤˣ) u
    rw [incl]
  let homeo : OnePoint ↥A.1 ≃ₜ OnePoint ↥B.1 :=
    (LinearIsometryEquiv.ofEq _ _ eqAB).toHomeomorph.onePointCongr
  -- so the homeomorphism `S^A ≃ S^B` matches up the fixed points
  have matched (pt : OnePoint ↥A.1) :
      (∀ η ∈ J,
        (sphereGPrespectrum (subgroupUniverses.gUniverse L)).act A (β η) pt = pt) ↔
      ∀ η ∈ J,
        (sphereGPrespectrum (subgroupUniverses.gUniverse H)).act B
          (MonoidHom.id ↥H η) (homeo pt) = homeo pt := by
    induction pt using OnePoint.rec with
    | infty => constructor <;> exact fun _ _ _ => rfl
    | coe y =>
      have value : homeo (y : OnePoint ↥A.1) =
          ((⟨y, eqAB ▸ y.2⟩ : ↥B.1) : OnePoint ↥B.1) := rfl
      refine forall₂_congr fun η _ => ?_
      rw [value, sphereGPrespectrum_act_coe, sphereGPrespectrum_act_coe]
      refine ⟨fun fixed => ?_, fun fixed => ?_⟩
      · have fy : (subgroupUniverses.gUniverse L).act (β η) y =
            (y : WithLp 2 (↥realInfty × ↥realInfty)) :=
          congrArg Subtype.val (OnePoint.coe_injective fixed)
        exact congrArg OnePoint.some (Subtype.ext ((agree η y).symm.trans fy))
      · have fy : (subgroupUniverses.gUniverse H).act η y =
            (y : WithLp 2 (↥realInfty × ↥realInfty)) :=
          congrArg Subtype.val (OnePoint.coe_injective fixed)
        exact congrArg OnePoint.some (Subtype.ext ((agree η y).trans fy))
  let level := (sphereZeta H L β hβ).fixedLevelMap J A B onto
  have pointwise : ∀ y, level y = homeo.subtype matched y := by
    rintro ⟨pt, -⟩
    refine Subtype.ext ?_
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe y =>
      have plusZero : (y : WithLp 2 (↥realInfty × ↥realInfty)) + 0 = y := add_zero _
      exact congrArg OnePoint.some (Subtype.ext plusZero)
  exact bijective_genLoop_map_of_homeomorph level (homeo.subtype matched) pointwise d a₀

section ConstSphere

variable {D Γ₁ Γ₂ : Type w} [Group D]
variable [Group Γ₁] [TopologicalSpace Γ₁] [DiscreteTopology Γ₁]
variable [Group Γ₂] [TopologicalSpace Γ₂] [DiscreteTopology Γ₂]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {E' : Type u} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- The trivial `D`-map `χ₁*S_E → j*S_{E'}` along `j`: each of its components is constant with
value the basepoint. -/
def sphereConstChangeOfGroupHom
    (𝒱₁ : GUniverse Γ₁ E) (𝒱₂ : GUniverse Γ₂ E')
    (χ₁ : D →* Γ₁) (χ₂ : D →* Γ₂) (j : E →ₗᵢ[ℝ] E') :
    ChangeOfGroupHom χ₁ χ₂ j
      (sphereGPrespectrum 𝒱₁) (sphereGPrespectrum 𝒱₂) where
  map := fun _ _ _ => ContinuousMap.const _ ∞
  map_base := fun _ _ _ _ => rfl
  map_infty := fun _ _ _ _ => rfl
  map_right := fun _ _ _ _ _ _ _ _ _ _ => rfl
  map_left := fun _ _ _ _ _ _ _ _ _ _ => rfl
  map_act := fun _ _ _ _ _ _ _ _ => rfl

/-- The zero subspace, as an indexing space. -/
def botIndexing {Γ : Type w} [Group Γ]
    [TopologicalSpace Γ] (𝒱 : GUniverse Γ E) :
    𝒱.indexingSet :=
  ⟨⊥, inferInstance, fun γ a ha => by
    rw [Submodule.mem_bot] at ha ⊢
    subst ha
    exact map_zero _⟩

/-- The trivial map is not a `D`-equivalence: at level `0` both points of `S⁰` go to the
basepoint, so injectivity on `π_0` fails. -/
theorem not_isEquivalence_sphereConstChangeOfGroupHom
    [TopologicalSpace D] (𝒱₁ : GUniverse Γ₁ E) (𝒱₂ : GUniverse Γ₂ E')
    (χ₁ : D →* Γ₁) (χ₂ : D →* Γ₂) (j : E →ₗᵢ[ℝ] E') :
    ¬ (sphereConstChangeOfGroupHom 𝒱₁ 𝒱₂ χ₁ χ₂ j).IsEquivalence := by
  intro equiv
  let A := botIndexing 𝒱₁
  haveI single : Subsingleton ↥A.1 :=
    inferInstanceAs (Subsingleton ↥(⊥ : Submodule ℝ E))
  -- `S⁰` has two points, and both are fixed
  let Fixed : OnePoint ↥A.1 → Prop := fun y =>
    ∀ δ ∈ (⊤ : Subgroup D), (sphereGPrespectrum 𝒱₁).act A (χ₁ δ) y = y
  let far : {y // Fixed y} := ⟨∞, fun _ _ => rfl⟩
  let near : {y // Fixed y} :=
    ⟨.some 0, fun _ _ => congrArg OnePoint.some (Subsingleton.elim _ _)⟩
  have inj := (equiv ⊤ (by rw [Subgroup.coe_top]; exact isClosed_univ) A
    (botIndexing 𝒱₂) (Submodule.map_bot _) 0 far).1
  let loop : {y // Fixed y} → GenLoop (Fin 0) {y // Fixed y} far := fun y =>
    ⟨ContinuousMap.const _ y, fun _ ⟨i, _⟩ => i.elim0⟩
  have same :
      (Quotient.mk'' (loop far) : Quotient (GenLoop.Homotopic.setoid (Fin 0) far)) =
        Quotient.mk'' (loop near) :=
    inj <| congrArg Quotient.mk'' <| Subtype.ext <|
      ContinuousMap.ext fun _ => Subtype.ext rfl
  -- a homotopy between the two loops is a path in `S⁰` from `∞` to `0`
  obtain ⟨K⟩ := Quotient.exact' same
  let origin : Fin 0 → unitInterval := fun i => i.elim0
  have slice : Continuous fun t : unitInterval => (t, origin) :=
    continuous_id.prodMk continuous_const
  have path : Continuous fun t : unitInterval =>
      ((K (t, origin)).1 : OnePoint ↥A.1) :=
    continuous_subtype_val.comp (K.continuous.comp slice)
  -- there is none, because `∞` is isolated
  have isolated : IsOpen ({∞} : Set (OnePoint ↥A.1)) := by
    have one : (Set.univ : Set ↥A.1).Subsingleton := Set.subsingleton_of_subsingleton
    have outer := OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_univ, one.isCompact⟩
    rwa [Set.image_univ, OnePoint.compl_range_coe] at outer
  have clopen : IsClopen ({∞} : Set (OnePoint ↥A.1)) :=
    ⟨OnePoint.isClosed_infty, isolated⟩
  have start : ((K (0, origin)).1 : OnePoint ↥A.1) = ∞ := by
    rw [K.apply_zero]
    rfl
  have everywhere := (clopen.preimage path).eq_univ ⟨0, start⟩
  have ending : ((K (1, origin)).1 : OnePoint ↥A.1) = ∞ :=
    Set.eq_univ_iff_forall.1 everywhere 1
  rw [K.apply_one] at ending
  exact OnePoint.coe_ne_infty _ ending

end ConstSphere

end SphereCoherent

section Continuity

/-- Let `A` be locally compact and let `B` carry the colimit topology of jointly surjective maps
`qᵢ : Yᵢ → B`. A map out of `A × B` is continuous once its pullback to every `A × Yᵢ` is. -/
theorem continuous_prod_iSup {ι : Type*} {Y₀ : ι → Type*}
    [T : ∀ i, TopologicalSpace (Y₀ i)]
    {B A D : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    (tD : TopologicalSpace D) (q : ∀ i, Y₀ i → B)
    (onto : ∀ b, ∃ i p, q i p = b) (g : A → B → D)
    (cont : ∀ i, Continuous fun s : A × Y₀ i => g s.1 (q i s.2)) :
    @Continuous (A × B) D
      (@instTopologicalSpaceProd A B _
        (⨆ i, TopologicalSpace.coinduced (q i) (T i))) tD
      fun s => g s.1 s.2 := by
  let tB : TopologicalSpace B := ⨆ i, TopologicalSpace.coinduced (q i) (T i)
  have slices (b : B) : Continuous fun a => g a b := by
    obtain ⟨i, p, rfl⟩ := onto b
    have slice : Continuous fun a : A => (a, p) :=
      Continuous.prodMk continuous_id continuous_const
    exact (cont i).comp slice
  -- work with the adjoint map `B → C(A, D)`
  let adjoint : B → C(A, D) := fun b => ⟨fun a => g a b, slices b⟩
  have contAdjoint : Continuous adjoint := by
    refine continuous_iSup_dom.2 fun i => ?_
    refine continuous_coinduced_dom.2 ?_
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((cont i).comp continuous_swap)
  exact (ContinuousMap.continuous_uncurry_of_continuous
    ⟨adjoint, contAdjoint⟩).comp continuous_swap

/-- Linear maps from a finite-dimensional space are continuous for the colimit topology on the
target, because they factor through their range, which is finite-dimensional. -/
theorem continuous_colim_of_linear {M S N : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [TopologicalSpace S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (Λ : M →ₗ[ℝ] N) {G : S → M} (contG : Continuous G) :
    @Continuous S N _ (colimitTopology N) fun s => Λ (G s) := by
  let image := LinearMap.range Λ
  have incl : @Continuous image N _ (colimitTopology N) (↑) :=
    continuous_iSup_rng (i := ⟨image, inferInstance⟩) continuous_coinduced_rng
  have factor := Λ.rangeRestrict.continuous_of_finiteDimensional.comp contG
  exact @Continuous.comp S image N _ _ (colimitTopology N) _ _ incl factor

/-- To see that a family of linear isometries is continuous as a map into `J(M, N)`, it suffices
that it is jointly continuous when `M` and `N` have their colimit topologies. -/
theorem continuous_linearIsometrySpace {M N S : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    [TopologicalSpace S] (J : S → LinearIsometrySpace M N)
    (joint : @Continuous (S × M) N
      (@instTopologicalSpaceProd S M _ (colimitTopology M))
      (colimitTopology N) fun s => J s.1 s.2) :
    Continuous J := by
  refine continuous_induced_rng.2 ?_
  exact @ContinuousMap.continuous_of_continuous_uncurry _ _ _ _
    (colimitTopology _) (colimitTopology _) _ joint

end Continuity

section Rotation

variable {Q : Type}
variable [NormedAddCommGroup Q]
variable [InnerProductSpace ℝ Q]

/-- Rotation of `Q ⊕ Q` by a right angle, `(a, b) ↦ (-b, a)`. -/
def quarterTurn :
    WithLp 2 (Q × Q) →ₗ[ℝ] WithLp 2 (Q × Q) where
  toFun a := WithLp.toLp 2 (-a.snd, a.fst)
  map_add' := fun _ _ => dbl_ext (neg_add _ _) rfl
  map_smul' := fun c _ => dbl_ext (smul_neg c _).symm rfl

theorem inner_quarterTurn (a : WithLp 2 (Q × Q)) :
    inner ℝ a (quarterTurn a) = 0 := by
  have split : inner ℝ a (quarterTurn a) =
      inner ℝ a.fst (-a.snd) + inner ℝ a.snd a.fst := by
    rw [WithLp.prod_inner_apply]
    rfl
  rw [split, inner_neg_right]
  linarith [real_inner_comm a.fst a.snd]

theorem norm_quarterTurn (a : WithLp 2 (Q × Q)) :
    ‖quarterTurn a‖ = ‖a‖ := by
  calc ‖quarterTurn a‖ = √(‖-a.snd‖ ^ 2 + ‖a.fst‖ ^ 2) :=
        WithLp.prod_norm_eq_of_L2 (quarterTurn a)
    _ = √(‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2) := by rw [norm_neg, add_comm]
    _ = ‖a‖ := (WithLp.prod_norm_eq_of_L2 a).symm

/-- The projection `(x, y) ↦ (x, 0)` of `P ⊕ P`, where `P = Q ⊕ Q`. -/
def fstPart :
    WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) →ₗ[ℝ] WithLp 2
      (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) where
  toFun w := WithLp.toLp 2 (w.fst, 0)
  map_add' := fun _ _ => dbl_ext rfl (add_zero 0).symm
  map_smul' := fun c _ => dbl_ext rfl (smul_zero c).symm

/-- The projection `(x, y) ↦ (0, y)` of `P ⊕ P`. -/
def sndPart :
    WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) →ₗ[ℝ] WithLp 2
      (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) where
  toFun w := WithLp.toLp 2 (0, w.snd)
  map_add' := fun _ _ => dbl_ext (add_zero 0).symm rfl
  map_smul' := fun c _ => dbl_ext (smul_zero c).symm rfl

/-- The map `(x, y) ↦ (0, Jy)` of `P ⊕ P`, with `J` the quarter turn of `P`. -/
def turnPart :
    WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) →ₗ[ℝ] WithLp 2
      (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) where
  toFun w := WithLp.toLp 2 (0, quarterTurn w.snd)
  map_add' := fun v w =>
    dbl_ext (add_zero 0).symm (map_add quarterTurn v.snd w.snd)
  map_smul' := fun c w =>
    dbl_ext (smul_zero c).symm (map_smul quarterTurn c w.snd)

/-- The linear map `1 ⊕ R_t` of `P ⊕ P`, where `R_t = cos t + sin t J` rotates `P = Q ⊕ Q`
through the angle `t`. -/
def rotLin (t : ℝ) :
    WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) →ₗ[ℝ] WithLp 2
      (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) :=
  fstPart + Real.cos t • sndPart + Real.sin t • turnPart

theorem rotLin_fst (t : ℝ)
    (w : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    (rotLin t w).fst = w.fst := by
  have expand : (rotLin t w).fst =
      w.fst + Real.cos t • (0 : WithLp 2 (Q × Q)) +
        Real.sin t • (0 : WithLp 2 (Q × Q)) := rfl
  exact expand.trans (by simp only [smul_zero, add_zero])

theorem rotLin_snd (t : ℝ)
    (w : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    (rotLin t w).snd =
      Real.cos t • w.snd + Real.sin t • quarterTurn w.snd := by
  have expand : (rotLin t w).snd =
      0 + Real.cos t • w.snd + Real.sin t • quarterTurn w.snd := rfl
  exact expand.trans (by simp only [zero_add])

theorem norm_rotLin (t : ℝ)
    (w : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    ‖rotLin t w‖ = ‖w‖ := by
  have second : ‖(rotLin t w).snd‖ ^ 2 = ‖w.snd‖ ^ 2 := by
    rw [rotLin_snd, norm_add_sq_real, norm_smul, norm_smul]
    rw [real_inner_smul_left, real_inner_smul_right, inner_quarterTurn]
    rw [norm_quarterTurn, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    linear_combination ‖w.snd‖ ^ 2 * Real.cos_sq_add_sin_sq t
  rw [WithLp.prod_norm_eq_of_L2 (rotLin t w), WithLp.prod_norm_eq_of_L2 w]
  rw [rotLin_fst, second]

/-- The isometry `1 ⊕ R_t`, regarded as a point of `J(P ⊕ P, P ⊕ P)`. -/
def rotIso (t : ℝ) :
    LinearIsometrySpace (WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) (WithLp 2
      (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :=
  ⟨⟨rotLin t, norm_rotLin t⟩⟩

theorem rotLin_zero
    (w : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    rotLin 0 w = w := by
  refine dbl_ext (rotLin_fst 0 w) ?_
  rw [rotLin_snd, Real.cos_zero, Real.sin_zero]
  rw [one_smul, zero_smul, add_zero]

/-- The rotation `1 ⊕ R_t` is equivariant: it commutes with `σ^μ = 1 ⊕ (±1)`. -/
theorem rotLin_signAct (t : ℝ) (μ : ℤˣ)
    (w : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    rotLin t (signAct μ w) = signAct μ (rotLin t w) := by
  refine dbl_ext ?_ ?_
  · rw [rotLin_fst, signAct_fst, signAct_fst, rotLin_fst]
  · rw [rotLin_snd, signAct_snd, signAct_snd, rotLin_snd, map_smul, smul_add,
      smul_comm (Real.cos t), smul_comm (Real.sin t)]

/-- If `Y` is locally compact and `θ : Y → ℝ` is a continuous angle function, then the family
`y ↦ 1 ⊕ R_{θ(y)}` is a continuous map into `J(P ⊕ P, P ⊕ P)`. -/
theorem continuous_rotIso {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] {θ : Y → ℝ} (contθ : Continuous θ) :
    Continuous fun y => rotIso (Q := Q) (θ y) := by
  apply continuous_linearIsometrySpace
  refine continuous_prod_iSup
    (colimitTopology _)
    (fun A : {A : Submodule ℝ (WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) //
      FiniteDimensional ℝ A} => ((↑) : A.1 → WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))))
    (fun w => ⟨⟨ℝ ∙ w, inferInstance⟩, ⟨w, Submodule.mem_span_singleton_self w⟩, rfl⟩)
    (fun y w => rotIso (θ y) w) fun A => ?_
  have finite : FiniteDimensional ℝ A.1 := A.2
  have turn : Continuous fun s : Y × A.1 => θ s.1 := contθ.comp continuous_fst
  have vector : Continuous fun s : Y × A.1 => s.2 := continuous_snd
  have cosine := (Real.continuous_cos.comp turn).smul vector
  have sine := (Real.continuous_sin.comp turn).smul vector
  -- `1 ⊕ R_t` is linear in the vector and its two rescalings by `cos t` and `sin t`
  let pieces : A.1 × A.1 × A.1 →ₗ[ℝ] WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) :=
    fstPart ∘ₗ A.1.subtype ∘ₗ LinearMap.fst ℝ _ _ +
      sndPart ∘ₗ A.1.subtype ∘ₗ (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _) +
      turnPart ∘ₗ A.1.subtype ∘ₗ (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)
  have expand : (fun s : Y × A.1 => rotIso (Q := Q) (θ s.1) (s.2 : _)) =
      fun s => pieces (s.2, Real.cos (θ s.1) • s.2, Real.sin (θ s.1) • s.2) :=
    funext fun s => by simp [pieces, rotIso, rotLin]
  rw [expand]
  exact continuous_colim_of_linear pieces (vector.prodMk (cosine.prodMk sine))

end Rotation

/-- The `Δ`-universe `β*V` obtained from a `Γ`-universe `V` by pulling back along a surjection
`β : Δ → Γ` whose source is discrete. -/
def comapUniverse {Γ Δ : Type}
    [Group Γ] [TopologicalSpace Γ]
    [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (𝒱 : GUniverse Γ V) (β : Δ →* Γ)
    (surj : Function.Surjective β) : GUniverse Δ V where
  act := 𝒱.act.comp β
  continuous_act := fun _ => continuous_of_discreteTopology
  isUniverse := 𝒱.isUniverse
  exists_invariant_le A finA := by
    rcases 𝒱.exists_invariant_le A finA with ⟨B, first, second, third⟩
    exact ⟨B, first, fun d => second (β d), third⟩
  exists_fixed := by
    rcases 𝒱.exists_fixed with ⟨w, first, still⟩
    exact ⟨w, first, fun d => still (β d)⟩
  exists_copy A B finA finB stable := by
    rcases 𝒱.exists_copy A B finA finB (fun γ w inA => by
      rcases surj γ with ⟨d, rfl⟩
      exact stable d w inA) with ⟨j, first, second⟩
    exact ⟨j, fun d => first (β d), second⟩

/-- The space `P = ℝ^∞ ⊕ ℝ^∞`. -/
abbrev RealPair : Type :=
  WithLp 2 (↥realInfty × ↥realInfty)

/-- The `ℤˣ`-universe `P ⊕ P^σ` with `P = ℝ^∞ ⊕ ℝ^∞`. Here `-1` acts by `(x, y) ↦ (x, -y)`, that
is, by the rotation through `π` on the second summand. -/
def pairUniverse :
    GUniverse ℤˣ (WithLp 2 (RealPair × RealPair)) :=
  haveI summand := isUniverse_realInfty
  haveI double : IsUniverse RealPair := isUniverse_dbl
  signUniverse (P := RealPair)
    (WithLp.toLp 2 (basisZero, 0))
    fun vanish => basisZero_ne_zero (congrArg WithLp.fst vanish)

/-- For `G = π = ℤˣ`, the `(G × π)`-universe `U = P ⊕ P^σ` on which `(g, p)` acts as `σ^{gp}`.
Here `π` acts effectively. -/
def twistUniverse :
    GUniverse (ℤˣ × ℤˣ) (WithLp 2 (RealPair × RealPair)) :=
  comapUniverse pairUniverse
    (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ)
    fun μ => ⟨(μ, 1), mul_one μ⟩

/-- The `(G × π)`-universe `U' = P ⊕ P^σ` on which `(g, p)` acts as `σ^g`. Here `π` acts
trivially. -/
def fixUniverse :
    GUniverse (ℤˣ × ℤˣ) (WithLp 2 (RealPair × RealPair)) :=
  comapUniverse pairUniverse
    (MonoidHom.fst ℤˣ ℤˣ)
    Prod.fst_surjective

/-- The free `π`-orbit `π = ℤˣ`, with `(g, p)` acting as multiplication by `p`. -/
def SignOrbit : Type := ℤˣ

instance :
    TopologicalSpace SignOrbit :=
  ⊥

instance :
    DiscreteTopology SignOrbit :=
  ⟨rfl⟩

instance :
    MulAction (ℤˣ × ℤˣ) SignOrbit where
  smul s z := (s.2 * (show ℤˣ from z) : ℤˣ)
  one_smul z := one_mul (show ℤˣ from z)
  mul_smul s t z := mul_assoc s.2 t.2 (show ℤˣ from z)

instance :
    ContinuousSMul (ℤˣ × ℤˣ) SignOrbit :=
  ⟨continuous_of_discreteTopology⟩

/-- The angle of a point of the orbit, which is `0` at `1` and `π` at `-1`. -/
def angle (z : SignOrbit) : ℝ :=
  Real.pi * (1 - (((show ℤˣ from z) : ℤ) : ℝ)) / 2

/-- The map `χ : π → J(U, U')` given by `χ(1) = 1` and `χ(-1) = 1 ⊕ R_π = σ`. -/
def rotationOrbitMap :
    C(SignOrbit,
      LinearIsometrySpace (WithLp 2 (RealPair × RealPair))
        (WithLp 2 (RealPair × RealPair))) where
  toFun z := rotIso (angle z)
  continuous_toFun := continuous_of_discreteTopology

/-- Conjugation by `(μ, 1)` fixes the isometry `1 ⊕ R_t`. -/
theorem conj_rotIso (μ : ℤˣ) (t : ℝ) :
    twistUniverse.conj fixUniverse (μ, 1) (rotIso t) = rotIso t := by
  have units : μ * (μ⁻¹ * 1⁻¹) = 1 := by simp
  have cancel : (signAct μ * signAct (μ⁻¹ * 1⁻¹) :
      WithLp 2 (RealPair × RealPair) ≃ₗᵢ[ℝ] WithLp 2 (RealPair × RealPair)) = 1 := by
    rw [← map_mul, units, map_one]
  refine congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun w => ?_)
  change signAct μ (rotLin t (signAct (μ⁻¹ * 1⁻¹) w)) = rotLin t w
  rw [rotLin_signAct]
  have applied := DFunLike.congr_fun cancel (rotLin t w)
  exact applied

/-- If `t` is the angle of `z = ±1`, then `1 ⊕ R_t` is `σ^z`, since `R_0 = 1` and `R_π = -1`. -/
theorem rotLin_angle (z : SignOrbit)
    (w : WithLp 2 (RealPair × RealPair)) :
    rotLin (angle z) w = signAct (show ℤˣ from z) w := by
  refine dbl_ext (by rw [rotLin_fst, signAct_fst]) ?_
  rw [rotLin_snd, signAct_snd, angle]
  rcases Int.units_eq_one_or (show ℤˣ from z) with plus | minus
  · rw [plus]
    simp
  · rw [minus]
    have halfTurn : Real.pi * (1 - (((-1 : ℤˣ) : ℤ) : ℝ)) / 2 = Real.pi := by
      push_cast
      ring
    rw [halfTurn, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
    push_cast
    rfl

/-- The map `χ` is equivariant for `G × π`, which acts on `J(U, U')` by conjugation:
`χ(p x) = σ^g χ(x) σ^{-gp}`. -/
theorem rotationOrbitMap_equivariant (s : ℤˣ × ℤˣ)
    (z : SignOrbit) :
    rotationOrbitMap (s • z) =
      twistUniverse.conj fixUniverse s (rotationOrbitMap z) := by
  have signs (κ ν ξ : ℤˣ) : ν * ξ = κ * ξ * (κ⁻¹ * ν⁻¹) := by
    rcases Int.units_eq_one_or κ with rfl | rfl <;>
      rcases Int.units_eq_one_or ν with rfl | rfl <;>
      rcases Int.units_eq_one_or ξ with rfl | rfl <;> decide
  obtain ⟨μ, ν⟩ := s
  refine congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun w => ?_)
  change rotLin (angle (show SignOrbit from (ν * show ℤˣ from z))) w =
    signAct μ (rotLin (angle z) (signAct (μ⁻¹ * ν⁻¹) w))
  rw [rotLin_angle, rotLin_angle]
  change signAct (ν * show ℤˣ from z) w =
    ((signAct μ * signAct (show ℤˣ from z) * signAct (μ⁻¹ * ν⁻¹) :
      WithLp 2 (RealPair × RealPair) ≃ₗᵢ[ℝ] WithLp 2 (RealPair × RealPair)) w)
  rw [← map_mul, ← map_mul]
  congr 2
  exact signs μ ν (show ℤˣ from z)

/-- The `G`-homotopy `χ ≃ ω(1)` untwisting `χ` on the free `π`-orbit, for `G = π = ℤˣ`. Its formula
is `h(t, p) = 1 ⊕ R_{(1-t) θ_p}`, where `θ_1 = 0` and `θ_{-1} = π`. As `1 ⊕ R_θ` commutes with `σ`,
every stage is a `G`-fixed isometry. -/
def untwistingRotation :
    UntwistingHomotopy twistUniverse fixUniverse
      rotationOrbitMap rotationOrbitMap_equivariant
      (rotIso 0) where
  homotopy :=
    { toFun := fun s => rotIso ((1 - (s.1 : ℝ)) * angle s.2)
      continuous_toFun :=
        continuous_rotIso <|
          (continuous_const.sub <| continuous_subtype_val.comp continuous_fst).mul <|
            (continuous_of_discreteTopology (f := angle)).comp continuous_snd
      map_zero_left := fun z => by
        change rotIso ((1 - ((0 : unitInterval) : ℝ)) * angle z) = rotIso (angle z)
        rw [Set.Icc.coe_zero]
        rw [sub_zero, one_mul]
      map_one_left := fun z => by
        change rotIso ((1 - ((1 : unitInterval) : ℝ)) * angle z) = rotIso 0
        rw [Set.Icc.coe_one]
        rw [sub_self, zero_mul] }
  map_smul μ t z := by
    have still : ((μ, 1) : ℤˣ × ℤˣ) • z = z := one_mul (show ℤˣ from z)
    rw [still]
    exact (conj_rotIso μ _).symm

section SequentialColimit

open Limits

/-- In a sequence whose bonding maps are injective, all composites `S(i ≤ j)` are injective. -/
theorem injective_map_of_le (S : ℕ ⥤ TopCat.{0})
    (inj : ∀ i : ℕ, Function.Injective (S.map (homOfLE i.le_succ)))
    {i j : ℕ} (ij : i ≤ j) :
    Function.Injective (S.map (homOfLE ij)) := by
  induction j, ij using Nat.le_induction with
  | base => simpa using Function.bijective_id.injective
  | succ k ik ih =>
    have split : homOfLE (ik.trans k.le_succ) =
        homOfLE ik ≫ homOfLE k.le_succ := rfl
    rw [split, S.map_comp]
    exact (inj k).comp ih

/-- In a sequence whose bonding maps are injective, the maps from the stages to the colimit are
injective. -/
theorem injective_colimit_ι (S : ℕ ⥤ TopCat.{0})
    (inj : ∀ i : ℕ, Function.Injective (S.map (homOfLE i.le_succ)))
    (i : ℕ) : Function.Injective (colimit.ι S i) := by
  intro a b same
  obtain ⟨_, u, _, meet⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (forget TopCat) (colimit.isColimit S))).1 same
  exact injective_map_of_le S inj (leOfHom u) meet

/-- Every compact subset of the colimit of a sequence of T1 spaces with injective bonding maps lies
in the image of one stage. -/
theorem exists_stage_of_isCompact (S : ℕ ⥤ TopCat.{0})
    [∀ i, T1Space (S.obj i)]
    (inj : ∀ i : ℕ, Function.Injective (S.map (homOfLE i.le_succ)))
    {C : Set (colimit S : TopCat)} (compactC : IsCompact C) :
    ∃ i, C ⊆ Set.range (colimit.ι S i) := by
  have grow {i j : ℕ} (ij : i ≤ j) :
      Set.range (colimit.ι S i) ⊆ Set.range (colimit.ι S j) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨S.map (homOfLE ij) a, ?_⟩
    rw [← ConcreteCategory.comp_apply]
    rw [colimit.w]
  by_contra missing
  -- otherwise `C` has a point outside every stage
  have escape : ∀ i, ∃ c ∈ C, c ∉ Set.range (colimit.ι S i) := fun i =>
    Set.not_subset.1 fun sub => missing ⟨i, sub⟩
  choose pick inC out using escape
  -- sets of such points are closed, since they meet each stage in a finite set
  have closed : ∀ A ⊆ Set.range pick, IsClosed A := by
    intro A sub
    rw [TopCat.isClosed_iff_of_isColimit _ (colimit.isColimit S)]
    intro j
    have fibre (k : ℕ) : (colimit.ι S j ⁻¹' {pick k}).Finite :=
      ((Set.subsingleton_singleton (a := pick k)).preimage
        (injective_colimit_ι S inj j)).finite
    have few := (Set.finite_lt_nat j).biUnion fun k _ => fibre k
    refine Set.Finite.isClosed (few.subset ?_)
    intro a inA
    obtain ⟨k, hit⟩ := sub inA
    have early : k < j :=
      not_le.1 fun late => out k (grow late ⟨a, hit.symm⟩)
    exact Set.mem_biUnion (x := k) early hit.symm
  -- so the chosen points form a compact discrete set, which is finite
  have compactPicks : IsCompact (Set.range pick) :=
    compactC.of_isClosed_subset (closed _ le_rfl)
      (Set.range_subset_iff.2 inC)
  have singles (s : Set.range pick) : IsOpen ({s} : Set (Set.range pick)) := by
    have asPreimage : ({s} : Set (Set.range pick)) =
        Subtype.val ⁻¹' (Set.range pick \ {s.1})ᶜ := by
      ext t; simp [Subtype.ext_iff]
    have others : IsOpen (Set.range pick \ {s.1})ᶜ :=
      (closed _ Set.sdiff_subset).isOpen_compl
    rw [asPreimage]
    exact others.preimage continuous_subtype_val
  have finitePicks : (Set.range pick).Finite :=
    compactPicks.finite ⟨discreteTopology_iff_isOpen_singleton.2 singles⟩
  -- a finite set lies in one stage, which contradicts the choice
  have covered (y : (colimit S : TopCat)) :
      ∃ m, y ∈ Set.range (colimit.ι S m) := by
    obtain ⟨m, a, hit⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat) (colimit.isColimit S)) y
    exact ⟨m, a, hit⟩
  choose stage inStage using covered
  obtain ⟨N, bound⟩ := (finitePicks.image stage).bddAbove
  have below : stage (pick N) ≤ N := bound ⟨pick N, ⟨N, rfl⟩, rfl⟩
  exact out N (grow below (inStage (pick N)))

/-- In a sequence whose bonding maps are closed embeddings, all composites `S(i ≤ j)` are closed
embeddings. -/
theorem isClosedEmbedding_map_of_le (S : ℕ ⥤ TopCat.{0})
    (emb : ∀ i : ℕ, IsClosedEmbedding (S.map (homOfLE i.le_succ)))
    {i j : ℕ} (ij : i ≤ j) :
    IsClosedEmbedding (S.map (homOfLE ij)) := by
  induction j, ij using Nat.le_induction with
  | base =>
    simpa using
      IsClosedEmbedding.id
  | succ k ik ih =>
    have split : homOfLE (ik.trans k.le_succ) =
        homOfLE ik ≫ homOfLE k.le_succ := rfl
    rw [split, S.map_comp, TopCat.coe_comp]
    exact (emb k).comp ih

/-- The stages of a sequence of closed embeddings are closed subspaces of its colimit. For a closed
`C ⊆ S m`, the image of `C` pulls back to the stage `j` as `S(m ≤ j) C` or as `S(j ≤ m)⁻¹ C`. -/
theorem isClosedEmbedding_colimit_ι (S : ℕ ⥤ TopCat.{0})
    (emb : ∀ i : ℕ, IsClosedEmbedding (S.map (homOfLE i.le_succ)))
    (m : ℕ) : IsClosedEmbedding (colimit.ι S m) := by
  have glue {i j : ℕ} (ij : i ≤ j) (a : S.obj i) :
      colimit.ι S j (S.map (homOfLE ij) a) = colimit.ι S i a := by
    rw [← ConcreteCategory.comp_apply]
    rw [colimit.w]
  have inj := injective_colimit_ι S fun k => (emb k).injective
  refine .of_continuous_injective_isClosedMap
    (colimit.ι S m).hom.continuous (inj m) ?_
  intro C closedC
  rw [TopCat.isClosed_iff_of_isColimit _ (colimit.isColimit S)]
  intro j
  rcases le_total m j with mj | jm
  · have pushed : colimit.ι S j ⁻¹' (colimit.ι S m '' C) =
        S.map (homOfLE mj) '' C := by
      ext b
      constructor
      · rintro ⟨c, inC, same⟩
        refine ⟨c, inC, inj j ?_⟩
        exact (glue mj c).trans same
      · rintro ⟨c, inC, rfl⟩
        exact ⟨c, inC, (glue mj c).symm⟩
    exact pushed ▸ (isClosedEmbedding_map_of_le S emb mj).isClosedMap C closedC
  · have pulled : colimit.ι S j ⁻¹' (colimit.ι S m '' C) =
        S.map (homOfLE jm) ⁻¹' C := by
      ext b
      rw [Set.mem_preimage, Set.mem_preimage, ← glue jm b, (inj m).mem_set_image]
    exact pulled ▸ closedC.preimage (S.map (homOfLE jm)).hom.continuous

/-- For a sequence of T1 spaces bonded by closed embeddings, every continuous map from a compact
space `L` to the colimit factors continuously through some stage. -/
theorem exists_continuous_factor (S : ℕ ⥤ TopCat.{0})
    [∀ i, T1Space (S.obj i)]
    (emb : ∀ i : ℕ, IsClosedEmbedding (S.map (homOfLE i.le_succ)))
    {L : Type} [TopologicalSpace L] [CompactSpace L]
    (φ : C(L, (colimit S : TopCat))) :
    ∃ i, ∃ ψ : C(L, S.obj i), ∀ x, colimit.ι S i (ψ x) = φ x := by
  obtain ⟨i, sub⟩ := exists_stage_of_isCompact S (fun j => (emb j).injective)
    (isCompact_range φ.continuous)
  let chart := (isClosedEmbedding_colimit_ι S emb i).isEmbedding.toHomeomorph
  let corestrict : C(L, Set.range (colimit.ι S i)) :=
    { toFun := fun x => ⟨φ x, sub ⟨x, rfl⟩⟩
      continuous_toFun := φ.continuous.subtype_mk _ }
  refine ⟨i, (chart.symm : C(_, S.obj i)).comp corestrict, fun x => ?_⟩
  exact congrArg Subtype.val (chart.apply_symm_apply (corestrict x))

end SequentialColimit

section Cofree

/-- Compact subsets of an infinite-dimensional real normed space have dense complement. -/
theorem dense_compl_of_isCompact {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (infinite : ¬ FiniteDimensional ℝ M)
    {C : Set M} (compactC : IsCompact C) : Dense Cᶜ := by
  refine interior_eq_empty_iff_dense_compl.1 ?_
  refine Set.eq_empty_iff_forall_notMem.2 fun c inside => ?_
  obtain ⟨r, pos, ball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 inside)
  have compactBall : IsCompact (Metric.closedBall c r) :=
    compactC.of_isClosed_subset Metric.isClosed_closedBall ball
  exact infinite (FiniteDimensional.of_isCompact_closedBall ℝ pos compactBall)

/-- If `M` is infinite-dimensional and `Y` is regular, then a continuous map `S^M → Y` takes only the
value it has at `∞`. -/
theorem eq_infty_of_continuous
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (infinite : ¬ FiniteDimensional ℝ M)
    {Y : Type*} [TopologicalSpace Y] [T3Space Y]
    (φ : C(OnePoint M, Y)) (p : OnePoint M) :
    φ p = φ ∞ := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x =>
    by_contra differ
    -- separate `φ x` from `φ ∞` by a closed neighbourhood `N` of the latter
    have apart : {y : Y | y ≠ φ x} ∈ 𝓝 (φ ∞) :=
      isOpen_ne.mem_nhds (Ne.symm differ)
    obtain ⟨N, ⟨near, closedN⟩, avoid⟩ :=
      (closed_nhds_basis (φ ∞)).mem_iff.1 apart
    have nearInfty : φ ⁻¹' N ∈ 𝓝 (∞ : OnePoint M) := φ.continuousAt ∞ near
    obtain ⟨C, ⟨-, compactC⟩, far⟩ := hasBasis_nhds_infty.mem_iff.1 nearInfty
    -- the preimage of `N` in `M` is closed and contains a dense set, so it contains `x`
    have pulled : IsClosed {e : M | φ e ∈ N} :=
      closedN.preimage (φ.continuous.comp continuous_coe)
    have outside : Cᶜ ⊆ {e : M | φ e ∈ N} :=
      fun e out => far (Or.inl ⟨e, out, rfl⟩)
    have hit : φ x ∈ N :=
      closure_minimal outside pulled (dense_compl_of_isCompact infinite compactC x)
    exact avoid hit rfl

/-- If `M` is infinite-dimensional and `Y` is regular, then any two based maps `S^M → Y` agree, both
being constant. -/
theorem subsingleton_basedMap
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (infinite : ¬ FiniteDimensional ℝ M)
    {Y : Type*} [TopologicalSpace Y] [T3Space Y] (base : Y) :
    Subsingleton (ContinuousMap.BasedMap (∞ : OnePoint M) base) := by
  refine ⟨fun φ ψ => Subtype.ext (ContinuousMap.ext fun p => ?_)⟩
  calc
    φ.1 p = φ.1 ∞ := eq_infty_of_continuous infinite φ.1 p
    _ = base := φ.2
    _ = ψ.1 ∞ := Eq.symm ψ.2
    _ = ψ.1 p := (eq_infty_of_continuous infinite ψ.1 p).symm

/-- In a universe, the orthogonal complement of a finite-dimensional subspace is
infinite-dimensional. -/
theorem not_finiteDimensional_orthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [IsUniverse H]
    (A : Submodule ℝ H) [FiniteDimensional ℝ A] :
    ¬ FiniteDimensional ℝ Aᗮ := by
  intro finite
  have whole : A ⊔ Aᗮ = ⊤ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
  have total : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := by
    rw [← whole]
    exact Submodule.finiteDimensional_sup A Aᗮ
  have ambient : FiniteDimensional ℝ H :=
    Submodule.topEquiv.finiteDimensional
  exact (Module.rank_lt_aleph0 ℝ H).ne IsUniverse.rank_eq_aleph0

/-- The candidate cofree level `map_*(S^{H-A}, Y)` over a `G`-universe `H` has at most one point when
`Y` is regular. -/
theorem subsingleton_cofreeLevel
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (𝒲 : GUniverse Γ H) (A : 𝒲.indexingSet)
    {Y : Type*} [TopologicalSpace Y] [T3Space Y] (base : Y) :
    Subsingleton (ContinuousMap.BasedMap (∞ : OnePoint ↥A.1ᗮ) base) := by
  have big := 𝒲.isUniverse
  have small := 𝒲.indexingSet.finiteDimensional_of_mem A.1 A.2
  refine subsingleton_basedMap ?_ base
  exact not_finiteDimensional_orthogonal A.1

end Cofree
