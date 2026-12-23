import Canon.AlgebraicGeometry.HodgeStructure.NonabelianHodge
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Sheaves.Limits
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

noncomputable section

open TensorProduct HopfAlgebra AddMonoidAlgebra Complex CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
open scoped ComplexConjugate Manifold Topology UpperHalfPlane

namespace NonabelianHodgeSanity

/-- `1 ⊗ 1 ≠ 0` in `ℂ ⊗_ℝ ℝ`. -/
theorem one_tmul_one_ne_zero : (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) ≠ 0 := fun h => by
  have h' := congrArg (TensorProduct.rid ℝ ℂ) h
  rw [TensorProduct.rid_tmul, map_zero, one_smul] at h'
  exact one_ne_zero h'

/-- Every element of `ℂ ⊗_ℝ ℝ` is `z ⊗ 1`. -/
theorem exists_tmul_one (x : ℂ ⊗[ℝ] ℝ) : ∃ z : ℂ, z ⊗ₜ[ℝ] (1 : ℝ) = x := by
  refine ⟨TensorProduct.rid ℝ ℂ x, ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z r => rw [TensorProduct.rid_tmul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]

/-- Every `ℂ`-algebra map `ℂ → ℂ` is the identity. -/
theorem algHom_complex_apply (g : ℂ →ₐ[ℂ] ℂ) (z : ℂ) : g z = z := by simpa using g.commutes z

/-- `i ∈ U(1)`. -/
def circleI : Circle := Circle.exp (Real.pi / 2)

/-- `i² = -1` in `U(1)`. -/
theorem circleI_mul_self : circleI * circleI = -1 := by
  rw [circleI, ← Circle.exp_add, add_halves]
  ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  simp

/-- An endomorphism of `ℤ` is multiplication by its value at `1`. -/
theorem addMonoidHom_int (f : ℤ →+ ℤ) (n : ℤ) : f n = n * f 1 := by
  simpa [zsmul_eq_mul] using map_zsmul f n 1

/-- `K → ℂ` factors through `ℝ`, so its values are fixed by conjugation. -/
theorem conj_algebraMap {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
    [IsScalarTower K ℝ ℂ] (c : K) : starRingEnd ℂ (algebraMap K ℂ c) = algebraMap K ℂ c := by
  rw [IsScalarTower.algebraMap_apply K ℝ ℂ, Complex.coe_algebraMap, Complex.conj_ofReal]

/-- `τ - τ̄ = 2i Im τ ≠ 0` on `ℍ`. -/
theorem sub_conj_ne_zero (τ : ℍ) : (τ : ℂ) - starRingEnd ℂ τ ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at this
  linarith [τ.im_pos, UpperHalfPlane.coe_im τ]

/-- Every vector of `ℂ²` is `α(1, τ) + β(1, τ̄)`. -/
theorem exists_coord_decomp (τ : ℍ) (v : Fin 2 → ℂ) :
    ∃ α β : ℂ, v = α • ![1, (τ : ℂ)] + β • ![1, starRingEnd ℂ τ] := by
  have hd := sub_conj_ne_zero τ
  refine ⟨(v 1 - v 0 * starRingEnd ℂ τ) / ((τ : ℂ) - starRingEnd ℂ τ),
    (v 0 * τ - v 1) / ((τ : ℂ) - starRingEnd ℂ τ), funext fun i => ?_⟩
  fin_cases i
  · simp; field_simp; ring
  · simp; field_simp; ring

section ConstantSheaf

variable {K : Type} [Field K] {S : TopCat.{0}}

/-- The constant presheaf with value `M`. -/
abbrev constPresheaf (M : ModuleCat.{0} K) : S.Presheaf (ModuleCat.{0} K) :=
  (Functor.const _).obj M

/-- The constant sheaf with value `M`. -/
abbrev constSheaf (M : ModuleCat.{0} K) : S.Sheaf (ModuleCat.{0} K) :=
  (constantSheaf (Opens.grothendieckTopology S) (ModuleCat.{0} K)).obj M

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant sheaf with value `M` is `M`. -/
def constSheafStalkIso (M : ModuleCat.{0} K) (s : S) :
    TopCat.Presheaf.stalk (sheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)) s ≅
      M :=
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat.{0} K)
    (constPresheaf (S := S) M)
  (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) s).map
    (toSheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)))).symm ≪≫
      colimit.isoColimitCocone ⟨constCocone _ M, isColimitConstCocone _ M⟩

/-- The restriction of a constant sheaf to an open is constant. -/
theorem isConstant_sheafRestrict_constSheaf (U : Opens S) (M : ModuleCat.{0} K) :
    (U.sheafRestrict.obj (constSheaf (S := S) M)).IsConstant (Opens.grothendieckTopology U) := by
  have hU : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := hU.functor_isContinuous
  have : hU.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology S) := by
    rw [hU.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := S)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((hU.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} K)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology S)).app
        ((Functor.const _).obj M)).symm

/-- The germ at `t` of the image of the constant `m ∈ M` is `m`. -/
theorem constSheafStalkIso_germ (M : ModuleCat.{0} K) (V : Opens S) (t : S) (ht : t ∈ V) :
    (constPresheaf (S := S) M).germ V t ht ≫ (TopCat.Presheaf.stalkFunctor _ t).map
      (toSheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)) ≫
        (constSheafStalkIso M t).hom = 𝟙 M := by
  rw [constSheafStalkIso]
  erw [Iso.trans_hom, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc]
  exact (colimit.isoColimitCocone_ι_hom (F := (OpenNhds.inclusion t).op ⋙ constPresheaf (S := S) M)
    ⟨constCocone _ M, isColimitConstCocone _ M⟩ (op ⟨V, ht⟩)).trans rfl

/-- The germ at `t` of the image of the constant `m ∈ M` is `m`, as a map out of `M`. -/
theorem constSheafStalkIso_germ' (M : ModuleCat.{0} K) (V : Opens S) (t : S) (ht : t ∈ V) :
    (toSheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)).app (op V) ≫
      TopCat.Presheaf.germ (sheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M))
        V t ht ≫
        (constSheafStalkIso M t).hom = 𝟙 M := by
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ V t ht
    (toSheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (constSheafStalkIso M t).hom)
    h1.symm).trans ((Category.assoc _ _ _).trans (constSheafStalkIso_germ M V t ht)))

/-- Every section of the constant sheaf is locally constant. -/
theorem isLocallyConstant_constSheafStalkIso (M : ModuleCat.{0} K) (U : Opens S)
    (x : (sheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)).obj (op U)) :
    IsLocallyConstant fun s : U => (constSheafStalkIso M s.1).hom (TopCat.Presheaf.germ
      (sheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)) U s s.2 x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro s
  have hls : TopCat.Presheaf.IsLocallySurjective
      (toSheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)) := by
    rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro t
    have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso t (ModuleCat.{0} K)
      (constPresheaf (S := S) M)
    exact (ConcreteCategory.bijective_of_isIso _).2
  obtain ⟨W, hWU, ⟨m, hm⟩, hsW⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 hls U x s.1 s.2
  have key : ∀ t : U, t.1 ∈ W →
      (constSheafStalkIso M t.1).hom (TopCat.Presheaf.germ
        (sheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)) U t t.2 x) = m :=
    fun t ht => by
      rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) t.1 ht]
      simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] at hm
      erw [← hm]
      have := ConcreteCategory.congr_hom (constSheafStalkIso_germ' M W t.1 ht) m
      simp only [ConcreteCategory.comp_apply] at this
      exact this.trans rfl
  exact ⟨Subtype.val ⁻¹' (W : Set S), W.isOpen.preimage continuous_subtype_val, hsW,
    fun t ht => by rw [key t ht, key s hsW]⟩

/-- Near `s₀ ∈ U`, the stalk value of a section is that at `s₀`. -/
theorem eventually_constSheafStalkIso_eq (M : ModuleCat.{0} K) (U : Opens S)
    (x : (sheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)).obj (op U))
    (s₀ : S) (hs₀ : s₀ ∈ U) : ∀ᶠ s in 𝓝 s₀, ∀ hs : s ∈ U,
      (constSheafStalkIso M s).hom (TopCat.Presheaf.germ
        (sheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)) U s hs x) =
      (constSheafStalkIso M s₀).hom (TopCat.Presheaf.germ
        (sheafify (Opens.grothendieckTopology S) (constPresheaf (S := S) M)) U s₀ hs₀ x) := by
  obtain ⟨W, hW, hsW, hWeq⟩ := (IsLocallyConstant.iff_exists_open _).1
    (isLocallyConstant_constSheafStalkIso M U x) ⟨s₀, hs₀⟩
  obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
  filter_upwards [hW'.mem_nhds hsW] with s hs hsU using hWeq ⟨s, hsU⟩ hs

end ConstantSheaf

/-- The upper half-plane `ℍ`, a complex manifold. -/
abbrev halfPlane : TopCat.{0} := TopCat.of ℍ

instance : ChartedSpace ℂ halfPlane := inferInstanceAs (ChartedSpace ℂ ℍ)

instance : IsManifold 𝓘(ℂ, ℂ) ⊤ halfPlane := inferInstanceAs (IsManifold 𝓘(ℂ, ℂ) ⊤ ℍ)

/-- `ζ ↦ z^{val ζ}` on `ℤ/4`, for `z⁴ = 1`. -/
def zmodFourPowHom (z : ℂ) (hz : z ^ 4 = 1) : Multiplicative (ZMod 4) →* ℂ where
  toFun k := z ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, ZMod.val_add]
    conv_rhs => rw [← pow_add, ← Nat.mod_add_div ((Multiplicative.toAdd a).val +
      (Multiplicative.toAdd b).val) 4, pow_add, pow_mul, hz, one_pow, mul_one]

/-- The antilinear conjugation `z ⊗ v ↦ z̄ ⊗ v` of `ℂ ⊗_ℝ W`. -/
def conjₛₗ (W : Type*) [AddCommGroup W] [Module ℝ W] :
    ℂ ⊗[ℝ] W →ₛₗ[starRingEnd ℂ] ℂ ⊗[ℝ] W where
  toFun := TensorProduct.complexConj ℝ W
  map_add' := map_add _
  map_smul' c x := by
    show TensorProduct.complexConj ℝ W (c • x) = starRingEnd ℂ c • TensorProduct.complexConj ℝ W x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul z v => simp [TensorProduct.complexConj, TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- The form `⟨u, v⟩ = i² S(u, v̄)` of an `ℝ`-bilinear form `S` on `ℝ`, as `B x y = ⟨y, x⟩`. -/
def weightTwoForm (S : LinearMap.BilinForm ℝ ℝ) : (ℂ ⊗[ℝ] ℝ) →ₗ⋆[ℂ] (ℂ ⊗[ℝ] ℝ) →ₗ[ℂ] ℂ :=
  (Complex.I ^ (2 : ℤ)) • ((S.baseChange ℂ).flip ∘ₛₗ conjₛₗ ℝ)

/-- `⟨z' ⊗ 1, z ⊗ 1⟩ = -S(1, 1) z' z̄`. -/
theorem weightTwoForm_tmul (S : LinearMap.BilinForm ℝ ℝ) (z z' : ℂ) :
    weightTwoForm S (z ⊗ₜ 1) (z' ⊗ₜ 1) = -((S 1 1 : ℂ) * (z' * conj z)) := by
  simp [weightTwoForm, conjₛₗ, TensorProduct.complexConj, Complex.real_smul]

/-- Type `(0, 1)` on `ℂ` (weight `1`). -/
def hodge01 : {pq : ℤ × ℤ // pq.1 + pq.2 = 1} → Submodule ℂ ℂ :=
  fun i => if i.1.2 = 1 then ⊤ else ⊥

/-- Type `(1, 1)` on `ℂ ⊗_ℝ ℝ` (weight `2`): the Tate structure `ℝ(-1)`. -/
def hodge11 : {pq : ℤ × ℤ // pq.1 + pq.2 = 2} → Submodule ℂ (ℂ ⊗[ℝ] ℝ) :=
  fun i => if i.1.1 = 1 then ⊤ else ⊥

/-- Type `(0, 0)` on `ℂ ⊗_ℝ ℝ` (weight `0`). -/
def hodge00 : {pq : ℤ × ℤ // pq.1 + pq.2 = 0} → Submodule ℂ (ℂ ⊗[ℝ] ℝ) :=
  fun i => if i.1.1 = 0 then ⊤ else ⊥

/-- Type `(1, 0)` on `ℂ ⊗_ℝ ℝ` (weight `1`). -/
def hodge10 : {pq : ℤ × ℤ // pq.1 + pq.2 = 1} → Submodule ℂ (ℂ ⊗[ℝ] ℝ) :=
  fun i => if i.1.1 = 1 then ⊤ else ⊥

/-- Complex conjugation, the real structure of the trivial group `Spec ℂ`. -/
def conjRealStructure : RealStructure ℂ where
  toSemilinearMap :=
    { toFun := starRingEnd ℂ
      map_add' := map_add _
      map_smul' := fun c z => by simp }
  map_one := by simp
  map_mul := by simp
  involutive h := by simp
  comul_apply h := by simp [CommSemiring.comul_apply]
  counit_apply h := by simp [CommSemiring.counit_apply]

/-- The trivial representation of the trivial group on `ℂ ⊗_ℝ ℝ`: `v ↦ v ⊗ 1`. -/
def trivialCoaction : ℂ ⊗[ℝ] ℝ →ₗ[ℂ] (ℂ ⊗[ℝ] ℝ) ⊗[ℂ] ℂ :=
  (TensorProduct.rid ℂ (ℂ ⊗[ℝ] ℝ)).symm.toLinearMap

/-- On `ℂ` of type `(0, 1)`, `B x y = -x̄y` is a polarization:
`(-1)^1 ⟨u, u⟩ = |u|² > 0`. -/
theorem isHodgePolarization_neg_inner :
    LinearMap.IsHodgePolarization (fun _ : Unit => (1 : Module.End ℂ ℂ)) hodge01
      (-innerₛₗ ℂ) := by
  refine ⟨fun _ x y => rfl, ⟨fun x y => ?_⟩, fun i j hij x hx y hy => ?_, fun i x hx hx0 => ?_⟩
  · simp [RCLike.inner_apply, mul_comm]
  · by_cases hi : i.1.2 = 1
    · by_cases hj : j.1.2 = 1
      · exact absurd (Subtype.ext (Prod.ext (by have := i.2; have := j.2; omega)
          (hi.trans hj.symm))) hij
      · simp [hodge01, hj] at hy
        simp [hy]
    · simp [hodge01, hi] at hx
      simp [hx]
  · by_cases hi : i.1.2 = 1
    · rw [hi, zpow_one]
      have : (-1 : ℂ) * (-innerₛₗ ℂ) x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        simp
      rw [this, Complex.ofReal_re]
      exact pow_pos (norm_pos_iff.2 hx0) 2
    · simp [hodge01, hi] at hx
      exact absurd hx hx0

/-- Non-instance: the untwisted `x̄y` does not polarize type `(0, 1)`: `(-1)^1 |1|² < 0`. -/
theorem not_isHodgePolarization_inner :
    ¬ LinearMap.IsHodgePolarization (fun _ : Unit => (1 : Module.End ℂ ℂ)) hodge01
      (innerₛₗ ℂ) := by
  rintro ⟨-, -, -, h⟩
  have h1 := h ⟨(0, 1), by norm_num⟩ 1 (by simp [hodge01]) one_ne_zero
  norm_num [RCLike.inner_apply] at h1

/-- Non-instance: `-x̄y` is not a polarization when the real points act by `2 · id`, which does not
preserve it. -/
theorem not_isHodgePolarization_neg_inner_two :
    ¬ LinearMap.IsHodgePolarization (fun _ : Unit => (2 : ℂ) • (1 : Module.End ℂ ℂ)) hodge01
      (-innerₛₗ ℂ) := by
  rintro ⟨h, -⟩
  have h1 := h () 1 1
  norm_num [RCLike.inner_apply] at h1

/-- Degenerate case: when every `V^{p,q}` is `0` (e.g. `V = 0`), every Hermitian form preserved by
the `ρ g` is a polarization: orthogonality and positivity are vacuous. -/
theorem isHodgePolarization_of_forall_eq_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    {G : Type*} {w : ℤ} (ρ : G → Module.End ℂ V)
    (hodge : {pq : ℤ × ℤ // pq.1 + pq.2 = w} → Submodule ℂ V) (hbot : ∀ i, hodge i = ⊥)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hB : B.IsSymm) :
    LinearMap.IsHodgePolarization ρ hodge B :=
  ⟨hρ, hB, fun i _ _ x hx _ _ => by rw [hbot i, Submodule.mem_bot] at hx; simp [hx],
    fun i x hx hx0 => absurd (by rwa [hbot i, Submodule.mem_bot] at hx) hx0⟩

/-- `S(x, y) = xy` is a real polarization of the Tate structure `ℝ(-1)` (type `(1, 1)`,
weight `2`): `(u, u) = (-1)^1 i² S(u, ū) = |u|² > 0`. -/
theorem isRealHodgePolarization_mul :
    LinearMap.BilinForm.IsRealHodgePolarization
      (fun _ : Unit => (1 : Module.End ℂ (ℂ ⊗[ℝ] ℝ))) hodge11 (LinearMap.mul ℝ ℝ) := by
  refine ⟨weightTwoForm (LinearMap.mul ℝ ℝ), fun x y => rfl, fun _ x y => rfl, ⟨fun x y => ?_⟩,
    fun i j hij x hx y hy => ?_, fun i x hx hx0 => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_tmul_one x
    obtain ⟨z', rfl⟩ := exists_tmul_one y
    simp [weightTwoForm_tmul, mul_comm]
  · by_cases hi : i.1.1 = 1
    · by_cases hj : j.1.1 = 1
      · exact absurd (Subtype.ext (Prod.ext (hi.trans hj.symm)
          (by have := i.2; have := j.2; omega))) hij
      · simp [hodge11, hj] at hy
        simp [hy]
    · simp [hodge11, hi] at hx
      simp [hx]
  · by_cases hi : i.1.1 = 1
    · have hq : i.1.2 = 1 := by have := i.2; omega
      obtain ⟨z, rfl⟩ := exists_tmul_one x
      have hz : z ≠ 0 := by rintro rfl; exact hx0 (by simp)
      rw [hq, zpow_one, weightTwoForm_tmul]
      have : (-1 : ℂ) * -(((LinearMap.mul ℝ ℝ) 1 1 : ℝ) * (z * conj z)) =
          ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this, Complex.ofReal_re]
      exact pow_pos (norm_pos_iff.2 hz) 2
    · simp [hodge11, hi] at hx
      exact absurd hx hx0

/-- Non-instance: `-xy` is not a real polarization of `ℝ(-1)`: `(1 ⊗ 1, 1 ⊗ 1) = -1`. -/
theorem not_isRealHodgePolarization_neg_mul :
    ¬ LinearMap.BilinForm.IsRealHodgePolarization
      (fun _ : Unit => (1 : Module.End ℂ (ℂ ⊗[ℝ] ℝ))) hodge11 (-LinearMap.mul ℝ ℝ) := by
  rintro ⟨B, hB, -, -, -, h⟩
  have h1 := h ⟨(1, 1), by norm_num⟩ ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) (by simp [hodge11])
    one_tmul_one_ne_zero
  rw [hB] at h1
  norm_num [TensorProduct.complexConj, Complex.real_smul] at h1

/-- Degenerate case: on `W = 0` every `S` is a real polarization, for any `ρ` and decomposition
(`B = 0`). -/
theorem isRealHodgePolarization_of_subsingleton {W : Type*} [AddCommGroup W] [Module ℝ W]
    [Subsingleton W] {G : Type*} {w : ℤ} (ρ : G → Module.End ℂ (ℂ ⊗[ℝ] W))
    (hodge : {pq : ℤ × ℤ // pq.1 + pq.2 = w} → Submodule ℂ (ℂ ⊗[ℝ] W))
    (S : LinearMap.BilinForm ℝ W) : S.IsRealHodgePolarization ρ hodge := by
  have hV : ∀ x : ℂ ⊗[ℝ] W, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul z v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  refine ⟨0, fun x y => by rw [hV y]; simp, fun _ x y => by simp, ⟨fun x y => by simp⟩,
    fun i j _ x _ y _ => by simp, fun i x _ hx0 => absurd (hV x) hx0⟩

/-- Type `(0, 0)` on `ℂ ⊗_ℝ ℝ` is a real Hodge representation of the trivial group. -/
theorem isRealHodgeRepresentation_type00 :
    IsRealHodgeRepresentation conjRealStructure trivialCoaction hodge00 := by
  refine ⟨fun g g' _ x => by simp [trivialCoaction], fun p q hpq x hx => ?_⟩
  by_cases hp : p = 0
  · have hq : q = 0 := by omega
    simp [hodge00, hq]
  · simp [hodge00, hp] at hx
    simp [hx]

/-- Non-instance: type `(1, 0)` on `ℂ ⊗_ℝ ℝ` is not real:
`conj(1 ⊗ 1) = 1 ⊗ 1 ∉ V^{0,1} = 0`. -/
theorem not_isRealHodgeRepresentation_type10 :
    ¬ IsRealHodgeRepresentation conjRealStructure trivialCoaction hodge10 := by
  rintro ⟨-, h⟩
  have h1 := h 1 0 (by norm_num) ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) (by simp [hodge10])
  have h2 : TensorProduct.complexConj ℝ ℝ ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) = (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) := by
    simp [TensorProduct.complexConj]
  rw [h2] at h1
  simp only [hodge10] at h1
  simp at h1

/-- The empty complex manifold. -/
abbrev emptyBase : TopCat.{0} := TopCat.of PEmpty

instance : IsEmpty emptyBase := inferInstanceAs (IsEmpty PEmpty)

instance : ChartedSpace ℂ emptyBase := ChartedSpace.empty ℂ emptyBase

/-- The variation of `K`-Hodge structure on the empty manifold. -/
def emptyVariation (K : Type) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] :
    PolarizableVariationOfHodgeStructure K 𝓘(ℂ, ℂ) emptyBase where
  sheaf := ⊤_ (emptyBase.Sheaf (ModuleCat.{0} K))
  isLocallyConstant s := isEmptyElim s
  finiteDimensional_stalk s := isEmptyElim s
  hodge s := isEmptyElim s
  weight _ := 0
  isLocallyConstant_weight := IsLocallyConstant.const 0
  isOfWeight s := isEmptyElim s
  isVariation _ _ _ := ⟨0, fun s _ => isEmptyElim s⟩
  exists_polarization := ⟨fun s => isEmptyElim s, fun s => isEmptyElim s, fun U _ _ t => by
    have : IsEmpty U := ⟨fun s => isEmptyElim s.1⟩
    rw [Set.eq_empty_of_isEmpty (_ ⁻¹' t)]
    exact isOpen_empty⟩

/-- Degenerate case: the empty manifold carries a real variation of Hodge structure. -/
theorem nonempty_realVariationOfHodgeStructure_empty :
    Nonempty (RealVariationOfHodgeStructure 𝓘(ℂ, ℂ) emptyBase) :=
  ⟨emptyVariation ℝ⟩

/-- Degenerate case: the empty manifold carries a rational variation of Hodge structure. -/
theorem nonempty_rationalVariationOfHodgeStructure_empty :
    Nonempty (RationalVariationOfHodgeStructure 𝓘(ℂ, ℂ) emptyBase) :=
  ⟨emptyVariation ℚ⟩

section Helpers

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

/-- `h(z)` acts on `V^{p,q}` by `z^{-p} z̄^{-q}`. -/
theorem hodgeAction_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z : ℂ) ^ (-p) * (starRingEnd ℂ z) ^ (-q)) • x := by
  rw [show h.hodgeAction z = h.hodgeActionC (z, Units.map (starRingEnd ℂ : ℂ →* ℂ) z) from rfl,
    hodgeActionC_apply_of_mem h _ hx]
  rfl

/-- Conjugation on `ℂ ⊗_R V` is an involution. -/
theorem complexConj_complexConj (x : ℂ ⊗[R] V) :
    TensorProduct.complexConj R V (TensorProduct.complexConj R V x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp [TensorProduct.complexConj]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Non-instance: a Hodge structure on a line has no odd weight: conjugation exchanges `V^{p,q}`
and `V^{q,p}`, which on a line forces `p = q`. -/
theorem not_isOfWeight_of_finrank_eq_one {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
    [IsScalarTower K ℝ ℂ] {V : Type*} [AddCommGroup V] [Module K V] (h : HodgeStructure K V)
    (hV : Module.finrank K V = 1) {n : ℤ} (hn : Odd n) : ¬ h.IsOfWeight n := by
  intro hw
  have hC : Module.finrank ℂ (ℂ ⊗[K] V) = 1 := by rw [Module.finrank_baseChange, hV]
  have hbot : ∀ p q : ℤ, p ≠ q → h.component (p, q) = ⊥ := by
    intro p q hpq
    refine eq_bot_iff.2 fun y hy => ?_
    rw [Submodule.mem_bot]
    by_contra hy0
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy0).1 hC
      (TensorProduct.complexConj K V y)
    have hmem : TensorProduct.complexConj K V y ∈ h.component (p, q) :=
      hc ▸ Submodule.smul_mem _ c hy
    have hne : ((p, q) : ℤ × ℤ) ≠ (q, p) := fun he => hpq (Prod.mk.inj he).1
    have h0 := (Submodule.disjoint_def.1
      (h.isInternal.submodule_iSupIndep.pairwiseDisjoint hne)) _ hmem (h.conj_mem p q y hy)
    apply hy0
    rw [← complexConj_complexConj y, h0, map_zero]
  have hsup : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), h.component pq) = ⊥ := by
    refine eq_bot_iff.2 (iSup₂_le fun pq hpq => (hbot pq.1 pq.2 fun he => ?_).le)
    obtain ⟨k, hk⟩ := hn
    omega
  have h1 : ∀ v : V, (1 : ℂ) ⊗ₜ[K] v = 0 := fun v => by
    have hv : v ∈ h.weightComponent n := by rw [hw]; trivial
    simpa [HodgeStructure.weightComponent, hsup] using hv
  have : Subsingleton (ℂ ⊗[K] V) := ⟨fun x y => by
    have hz : ∀ x : ℂ ⊗[K] V, x = 0 := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul z v => rw [← mul_one z, ← smul_eq_mul, ← TensorProduct.smul_tmul', h1, smul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [hz x, hz y]⟩
  rw [Module.finrank_zero_of_subsingleton] at hC
  exact zero_ne_one hC

end Helpers

section EllipticH1

variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module K V]

/-- `ℂ ⊗_K V ≅ ℂ²` through `e : V ≃ K²`. -/
def coordC (e : V ≃ₗ[K] (Fin 2 → K)) : ℂ ⊗[K] V ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  e.baseChange K ℂ V (Fin 2 → K) ≪≫ₗ TensorProduct.piScalarRight K ℂ ℂ (Fin 2)

/-- `coordC e (z ⊗ v) = (e(v)₀ z, e(v)₁ z)`. -/
theorem coordC_tmul (e : V ≃ₗ[K] (Fin 2 → K)) (z : ℂ) (v : V) :
    coordC e (z ⊗ₜ v) = fun i => algebraMap K ℂ (e v i) * z := by
  funext i
  simp [coordC, Algebra.smul_def]

/-- Under `coordC e`, conjugation is coordinatewise. -/
theorem coordC_complexConj (e : V ≃ₗ[K] (Fin 2 → K)) (x : ℂ ⊗[K] V) (i : Fin 2) :
    coordC e (TensorProduct.complexConj K V x) i = starRingEnd ℂ (coordC e x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    simp only [TensorProduct.complexConj, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
      AlgEquiv.restrictScalars_apply, Complex.conjAe_coe, LinearMap.id_apply, coordC_tmul,
      map_mul, conj_algebraMap]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The line `ℂ(1, τ)` of `ℂ ⊗_K V`. -/
def line (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℂ) : Submodule ℂ (ℂ ⊗[K] V) :=
  (ℂ ∙ ![1, τ]).comap (coordC e).toLinearMap

/-- Membership in `ℂ(1, τ)`. -/
theorem mem_line_iff (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℂ) (x : ℂ ⊗[K] V) :
    x ∈ line e τ ↔ ∃ c : ℂ, c • ![1, τ] = coordC e x := by
  change coordC e x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- `ℂ(1, τ)` is spanned by the preimage of `(1, τ)`. -/
theorem line_eq_span (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℂ) (w : ℂ ⊗[K] V)
    (hw : coordC e w = ![1, τ]) : line e τ = ℂ ∙ w := by
  ext x
  rw [mem_line_iff, Submodule.mem_span_singleton, ← hw]
  exact exists_congr fun c => by rw [← map_smul, (coordC e).injective.eq_iff]

/-- `ℂ(1, τ) ≠ 0`. -/
theorem line_ne_bot (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℂ) : line e τ ≠ ⊥ := by
  intro h
  have hm : (coordC e).symm ![1, τ] ∈ line e τ :=
    (mem_line_iff e τ _).2 ⟨1, by rw [LinearEquiv.apply_symm_apply, one_smul]⟩
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- Conjugation carries `ℂ(1, τ)` into `ℂ(1, τ̄)`. -/
theorem conj_mem_line (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℂ) {x} (hx : x ∈ line e τ) :
    TensorProduct.complexConj K V x ∈ line e (starRingEnd ℂ τ) := by
  obtain ⟨c, hc⟩ := (mem_line_iff e τ x).1 hx
  refine (mem_line_iff e _ _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [coordC_complexConj, ← hc]
  fin_cases i <;> simp

/-- The components of `H¹`: `V^{1,0} = ℂ(1, τ)`, `V^{0,1} = ℂ(1, τ̄)`, zero elsewhere. -/
def h1Component (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[K] V) :=
  if pq = (1, 0) then line e τ else if pq = (0, 1) then line e (starRingEnd ℂ τ) else ⊥

theorem h1Component_one_zero (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) :
    h1Component e τ (1, 0) = line e τ := by simp [h1Component]

theorem h1Component_zero_one (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) :
    h1Component e τ (0, 1) = line e (starRingEnd ℂ τ) := by simp [h1Component]

theorem h1Component_eq_bot (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) {pq : ℤ × ℤ} (h1 : pq ≠ (1, 0))
    (h2 : pq ≠ (0, 1)) : h1Component e τ pq = ⊥ := by
  rw [h1Component, if_neg h1, if_neg h2]

/-- `ℂ(1, τ) ⊕ ℂ(1, τ̄) = ℂ ⊗_K V`. -/
theorem isCompl_line (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) :
    IsCompl (line e τ) (line e (starRingEnd ℂ τ)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    obtain ⟨a, ha⟩ := (mem_line_iff e _ x).1 h1
    obtain ⟨b, hb⟩ := (mem_line_iff e _ x).1 h2
    have h0 := congrFun (ha.trans hb.symm) 0
    have h1' := congrFun (ha.trans hb.symm) 1
    simp at h0 h1'
    subst h0
    have : a * ((τ : ℂ) - starRingEnd ℂ τ) = 0 := by rw [mul_sub, h1', sub_self]
    have ha0 : a = 0 := (mul_eq_zero.1 this).resolve_right (sub_conj_ne_zero τ)
    apply (coordC e).injective
    rw [← ha, ha0, zero_smul, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨α, β, hx⟩ := exists_coord_decomp τ (coordC e x)
    rw [Submodule.mem_sup]
    refine ⟨(coordC e).symm (α • ![1, (τ : ℂ)]), (mem_line_iff e _ _).2 ⟨α, by simp⟩,
      (coordC e).symm (β • ![1, starRingEnd ℂ τ]), (mem_line_iff e _ _).2 ⟨β, by simp⟩, ?_⟩
    rw [← map_add, ← hx, LinearEquiv.symm_apply_apply]

/-- The decomposition is internal. -/
theorem isInternal_h1Component (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) :
    DirectSum.IsInternal (h1Component e τ) := by
  rw [← DirectSum.isInternal_ne_bot_iff]
  have hi : h1Component e τ (1, 0) ≠ ⊥ := by rw [h1Component_one_zero]; exact line_ne_bot e _
  have hj : h1Component e τ (0, 1) ≠ ⊥ := by rw [h1Component_zero_one]; exact line_ne_bot e _
  refine (DirectSum.isInternal_submodule_iff_isCompl _ (i := ⟨(1, 0), hi⟩) (j := ⟨(0, 1), hj⟩)
    (by simp) ?_).2 ?_
  · ext ⟨k, hk⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
      true_iff]
    by_contra hne
    push Not at hne
    exact hk (h1Component_eq_bot e τ hne.1 hne.2)
  · rw [h1Component_one_zero, h1Component_zero_one]
    exact isCompl_line e τ

/-- The Hodge structure of `H¹(ℂ/(ℤτ + ℤ), K) ≅ K²` (weight `1`): `V^{1,0} = ℂ(1, τ)` (the line of
`dz`, whose periods on the lattice basis `(τ, 1)` are `(τ, 1)`), `V^{0,1} = ℂ(1, τ̄)`. -/
def h1Hodge (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) : HodgeStructure K V where
  component := h1Component e τ
  isInternal := isInternal_h1Component e τ
  conj_mem p q x hx := by
    by_cases h1 : (p, q) = ((1 : ℤ), (0 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [h1Component_one_zero] at hx
      rw [h1Component_zero_one]
      exact conj_mem_line e _ hx
    by_cases h2 : (p, q) = ((0 : ℤ), (1 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [h1Component_zero_one] at hx
      rw [h1Component_one_zero]
      simpa using conj_mem_line e _ hx
    rw [h1Component_eq_bot e τ h1 h2, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

/-- Elements of the components of `h1Hodge`. -/
theorem mem_h1Hodge_component (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) {pq : ℤ × ℤ}
    {x : ℂ ⊗[K] V} (hx : x ∈ (h1Hodge e τ).component pq) :
    (pq = (1, 0) ∧ ∃ c : ℂ, c • ![1, (τ : ℂ)] = coordC e x) ∨
      (pq = (0, 1) ∧ ∃ c : ℂ, c • ![1, starRingEnd ℂ τ] = coordC e x) ∨ x = 0 := by
  by_cases h1 : pq = (1, 0)
  · subst h1
    exact Or.inl ⟨rfl, (mem_line_iff e _ x).1 (by rwa [← h1Component_one_zero e τ])⟩
  by_cases h2 : pq = (0, 1)
  · subst h2
    exact Or.inr (Or.inl ⟨rfl, (mem_line_iff e _ x).1 (by rwa [← h1Component_zero_one e τ])⟩)
  change x ∈ h1Component e τ pq at hx
  rw [h1Component_eq_bot e τ h1 h2, Submodule.mem_bot] at hx
  exact Or.inr (Or.inr hx)

/-- `F^p` of `H¹`: everything for `p ≤ 0`, `ℂ(1, τ)` for `p = 1`, zero above. -/
theorem filtration_h1Hodge (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) (p : ℤ) :
    (h1Hodge e τ).filtration p = if p ≤ 0 then ⊤ else if p = 1 then line e τ else ⊥ := by
  have hle : ∀ pq : ℤ × ℤ, p ≤ pq.1 → (h1Hodge e τ).component pq ≤
      (h1Hodge e τ).filtration p := fun pq hpq =>
    le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : p ≤ pq.1) => (h1Hodge e τ).component pq) pq hpq
      le_rfl
  split_ifs with hp hp1
  · refine eq_top_iff.2 ?_
    rw [← (isCompl_line e τ).sup_eq_top]
    exact sup_le ((h1Component_one_zero e τ).ge.trans (hle (1, 0) (by simp; omega)))
      ((h1Component_zero_one e τ).ge.trans (hle (0, 1) (by simpa using hp)))
  · subst hp1
    refine le_antisymm (iSup₂_le fun pq hpq => ?_) ((h1Component_one_zero e τ).ge.trans
      (hle (1, 0) le_rfl))
    by_cases h1 : pq = (1, 0)
    · subst h1; exact (h1Component_one_zero e τ).le
    · have h2 : pq ≠ (0, 1) := by rintro rfl; simp at hpq
      exact (h1Component_eq_bot e τ h1 h2).le.trans bot_le
  · refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
    have h1 : pq ≠ (1, 0) := by rintro rfl; simp at hpq; omega
    have h2 : pq ≠ (0, 1) := by rintro rfl; simp at hpq; omega
    exact (h1Component_eq_bot e τ h1 h2).le

/-- `H¹` has weight `1`. -/
theorem isOfWeight_h1Hodge (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) : (h1Hodge e τ).IsOfWeight 1 := by
  refine eq_top_iff.2 fun v _ => ?_
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap, Submodule.restrictScalars_mem,
    TensorProduct.mk_apply]
  have htop : (⊤ : Submodule ℂ (ℂ ⊗[K] V)) ≤
      ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1), (h1Hodge e τ).component pq := by
    rw [← (isCompl_line e τ).sup_eq_top]
    refine sup_le ?_ ?_
    · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1) =>
        (h1Hodge e τ).component pq) (1, 0) (by norm_num) (h1Component_one_zero e τ).ge
    · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1) =>
        (h1Hodge e τ).component pq) (0, 1) (by norm_num) (h1Component_zero_one e τ).ge
  exact htop Submodule.mem_top

/-- The Weil operator `C = h(i)`: `-i` on `V^{1,0}`, `i` on `V^{0,1}`. -/
theorem coordC_weil (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) (x : ℂ ⊗[K] V) (α β : ℂ)
    (hx : coordC e x = α • ![1, (τ : ℂ)] + β • ![1, starRingEnd ℂ τ]) :
    coordC e (((h1Hodge e τ).hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
      Module.End ℂ (ℂ ⊗[K] V)) x) =
      (-Complex.I * α) • ![1, (τ : ℂ)] + (Complex.I * β) • ![1, starRingEnd ℂ τ] := by
  set y := (coordC e).symm (α • ![1, (τ : ℂ)])
  set z := (coordC e).symm (β • ![1, starRingEnd ℂ τ])
  have hy : y ∈ (h1Hodge e τ).component (1, 0) := by
    change y ∈ h1Component e τ (1, 0)
    rw [h1Component_one_zero]; exact (mem_line_iff e _ _).2 ⟨α, by simp [y]⟩
  have hz : z ∈ (h1Hodge e τ).component (0, 1) := by
    change z ∈ h1Component e τ (0, 1)
    rw [h1Component_zero_one]; exact (mem_line_iff e _ _).2 ⟨β, by simp [z]⟩
  have hxyz : x = y + z := (coordC e).injective (by simp [y, z, hx])
  rw [hxyz, map_add, hodgeAction_apply_of_mem _ _ hy, hodgeAction_apply_of_mem _ _ hz, map_add,
    map_smul, map_smul]
  simp only [y, z, LinearEquiv.apply_symm_apply, Units.val_mk0, Complex.conj_I, smul_smul]
  congr 2 <;> simp [zpow_neg, Complex.inv_I]

/-- The symplectic form `ψ(x, y) = x₀ y₁ - x₁ y₀` on `K²`, read on `V` through `e`. -/
def sympForm (e : V ≃ₗ[K] (Fin 2 → K)) : LinearMap.BilinForm K V :=
  (LinearMap.mk₂ K (fun x y : Fin 2 → K => x 0 * y 1 - x 1 * y 0) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring)).compl₁₂ e.toLinearMap e.toLinearMap

/-- The complexified symplectic form in coordinates. -/
theorem sympForm_baseChange (e : V ≃ₗ[K] (Fin 2 → K)) (x y : ℂ ⊗[K] V) :
    (sympForm e).baseChange ℂ x y = coordC e x 0 * coordC e y 1 - coordC e x 1 * coordC e y 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Pi.add_apply]; ring
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', Pi.add_apply]; ring
    | tmul b w =>
      rw [LinearMap.BilinForm.baseChange_tmul, coordC_tmul, coordC_tmul]
      simp [sympForm, Algebra.smul_def]; ring

/-- `ψ(x, y) = x₀ y₁ - x₁ y₀` polarizes `H¹` in weight `1`:
`ψ(x, Cx) = 4 Im τ |α|²` for real `x = α(1, τ) + ᾱ(1, τ̄)`. -/
theorem isPolarization_h1Hodge (e : V ≃ₗ[K] (Fin 2 → K)) (τ : ℍ) :
    (h1Hodge e τ).IsPolarization 1 (sympForm e) := by
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    rw [sympForm_baseChange]
    rcases mem_h1Hodge_component e τ hx with ⟨h1, c, hc⟩ | ⟨h1, c, hc⟩ | rfl
    · rcases mem_h1Hodge_component e τ hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · rw [← hc, ← hd]; simp; ring
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · simp
    · rcases mem_h1Hodge_component e τ hy with ⟨h2, d, hd⟩ | ⟨h2, d, hd⟩ | rfl
      · simp only [Prod.mk.injEq] at h1 h2; omega
      · rw [← hc, ← hd]; simp; ring
      · simp
    · simp
  · intro x _ y _
    obtain ⟨α, β, hx⟩ := exists_coord_decomp τ (coordC e x)
    obtain ⟨γ, δ, hy⟩ := exists_coord_decomp τ (coordC e y)
    rw [sympForm_baseChange, sympForm_baseChange, coordC_weil e τ x α β hx,
      coordC_weil e τ y γ δ hy, hx, hy]
    simp; ring
  · intro x _ hconj hx0
    obtain ⟨α, β, hx⟩ := exists_coord_decomp τ (coordC e x)
    have hr : ∀ i, starRingEnd ℂ (coordC e x i) = coordC e x i := fun i => by
      rw [← coordC_complexConj, hconj]
    have h0 := hr 0
    have h1 := hr 1
    rw [hx] at h0 h1
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, map_add, map_mul, Complex.conj_conj] at h0 h1
    have hβ : β = starRingEnd ℂ α := by
      have : (β - starRingEnd ℂ α) * ((τ : ℂ) - starRingEnd ℂ τ) = 0 := by
        linear_combination h1 - (τ : ℂ) * h0
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_conj_ne_zero τ))
    have hα : α ≠ 0 := by
      rintro rfl
      apply hx0
      apply (coordC e).injective
      rw [hx, hβ]; simp
    rw [sympForm_baseChange, coordC_weil e τ x α β hx, hx, hβ]
    have key : (α • ![1, (τ : ℂ)] + starRingEnd ℂ α • ![1, starRingEnd ℂ τ]) 0 *
        ((-Complex.I * α) • ![1, (τ : ℂ)] + (Complex.I * starRingEnd ℂ α) •
          ![1, starRingEnd ℂ τ]) 1 -
        (α • ![1, (τ : ℂ)] + starRingEnd ℂ α • ![1, starRingEnd ℂ τ]) 1 *
        ((-Complex.I * α) • ![1, (τ : ℂ)] + (Complex.I * starRingEnd ℂ α) •
          ![1, starRingEnd ℂ τ]) 0 = ((4 * τ.im * Complex.normSq α : ℝ) : ℂ) := by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_one]
      have hs : starRingEnd ℂ (τ : ℂ) = τ - 2 * τ.im * Complex.I := by
        apply Complex.ext <;> simp
        ring
      rw [show ((4 * τ.im * Complex.normSq α : ℝ) : ℂ) =
          4 * (τ.im : ℂ) * (α * starRingEnd ℂ α) by rw [Complex.mul_conj]; push_cast; ring]
      linear_combination (2 * Complex.I * α * starRingEnd ℂ α) * hs -
        4 * (τ.im : ℂ) * α * starRingEnd ℂ α * Complex.I_sq
    rw [key, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have := τ.im_pos
    have := Complex.normSq_pos.2 hα
    positivity

end EllipticH1

section Tautological

variable (K : Type) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

/-- The stalk at `s` of the constant sheaf `K²` on `ℍ`, identified with `K²`. -/
def stalkEquiv (s : halfPlane) :
    (constSheaf (S := halfPlane) (ModuleCat.of K (Fin 2 → K))).presheaf.stalk s ≃ₗ[K] (Fin 2 → K) :=
  (constSheafStalkIso (ModuleCat.of K (Fin 2 → K)) s).toLinearEquiv

/-- The tautological variation of `K`-Hodge structure on `ℍ`: the constant local system
`K² = H¹(E_τ, K)` (`E_τ = ℂ/(ℤτ + ℤ)`), with `V^{1,0}_τ = ℂ(1, τ)` (the line of `dz`),
`V^{0,1}_τ = ℂ(1, τ̄)`, weight `1`, and the flat symplectic polarization `x₀y₁ - x₁y₀`. The frame
`(1, τ)` of `F¹` is holomorphic in `τ`; Griffiths transversality holds since `F⁰` is everything. -/
def tautologicalVariation : PolarizableVariationOfHodgeStructure K 𝓘(ℂ, ℂ) halfPlane where
  sheaf := constSheaf (ModuleCat.of K (Fin 2 → K))
  isLocallyConstant _ := ⟨⊤, _root_.trivial, isConstant_sheafRestrict_constSheaf ⊤ _⟩
  finiteDimensional_stalk s := Module.Finite.equiv (stalkEquiv K s).symm
  hodge s := h1Hodge (stalkEquiv K s) s
  weight _ := 1
  isLocallyConstant_weight := IsLocallyConstant.const _
  isOfWeight s := isOfWeight_h1Hodge _ _
  isVariation := by
    intro U hU p
    let M := ModuleCat.of K (Fin 2 → K)
    let F : halfPlane.Sheaf (ModuleCat.{0} K) := constSheaf M
    by_cases hp : p ≤ 0
    · by_cases hne : ∃ s₁, s₁ ∈ U
      · obtain ⟨s₁, hs₁⟩ := hne
        have : Module.Finite K (F.presheaf.stalk s₁) :=
          Module.Finite.equiv (stalkEquiv K s₁).symm
        have : Module.Finite K (F.presheaf.obj (op U)) :=
          Module.Finite.equiv (LinearEquiv.ofBijective _ (hU s₁ hs₁)).symm
        have : Module.Free ℂ (ℂ ⊗[K] F.presheaf.obj (op U)) := Module.Free.of_divisionRing _ _
        have : Module.Finite ℂ (ℂ ⊗[K] F.presheaf.obj (op U)) := Module.Finite.base_change _ _ _
        let b := Module.finBasis ℂ (ℂ ⊗[K] F.presheaf.obj (op U))
        refine ⟨Module.finrank ℂ (ℂ ⊗[K] F.presheaf.obj (op U)), fun s₀ hs₀ =>
          ⟨fun j _ => b j, ?_⟩⟩
        filter_upwards [U.isOpen.mem_nhds hs₀] with s hs
        let g := LinearEquiv.ofBijective _ (hU s hs)
        have hg : (F.presheaf.germ U s hs).hom.baseChange ℂ =
            (g.baseChange K ℂ _ _).toLinearMap := rfl
        refine ⟨hs, ?_, ?_, fun φ j => ⟨mdifferentiableAt_const, fun _ => mfderiv_const⟩⟩
        · rw [hg]
          exact b.linearIndependent.map' _ (LinearEquiv.ker _)
        · rw [filtration_h1Hodge, if_pos hp, hg, Set.range_comp', Submodule.span_image,
            b.span_eq, Submodule.map_top, LinearEquiv.range]
      · exact ⟨0, fun s₀ hs₀ => absurd ⟨s₀, hs₀⟩ hne⟩
    by_cases hp1 : p = 1
    · subst hp1
      refine ⟨1, fun s₀ hs₀ => ?_⟩
      let Φ : F.presheaf.obj (op U) ≃ₗ[K] (Fin 2 → K) :=
        LinearEquiv.ofBijective _ (hU s₀ hs₀) ≪≫ₗ stalkEquiv K s₀
      let x₀ := Φ.symm (Pi.single 0 1)
      let x₁ := Φ.symm (Pi.single 1 1)
      refine ⟨fun _ t => (1 : ℂ) ⊗ₜ x₀ + ((t : ℍ) : ℂ) • (1 : ℂ) ⊗ₜ x₁, ?_⟩
      filter_upwards [U.isOpen.mem_nhds hs₀, eventually_constSheafStalkIso_eq M U x₀ s₀ hs₀,
        eventually_constSheafStalkIso_eq M U x₁ s₀ hs₀] with s hs h₀ h₁
      have hw : coordC (stalkEquiv K s) ((F.presheaf.germ U s hs).hom.baseChange ℂ
          ((1 : ℂ) ⊗ₜ x₀ + ((s : ℍ) : ℂ) • (1 : ℂ) ⊗ₜ x₁)) = ![1, ((s : ℍ) : ℂ)] := by
        have e₀ : stalkEquiv K s ((F.presheaf.germ U s hs).hom x₀) = Pi.single 0 1 :=
          (h₀ hs).trans (Φ.apply_symm_apply _)
        have e₁ : stalkEquiv K s ((F.presheaf.germ U s hs).hom x₁) = Pi.single 1 1 :=
          (h₁ hs).trans (Φ.apply_symm_apply _)
        rw [map_add, map_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, map_add,
          map_smul, coordC_tmul, coordC_tmul, e₀, e₁]
        funext i
        fin_cases i <;> simp
      refine ⟨hs, ?_, ?_, fun φ j => ⟨?_, fun hφ => ?_⟩⟩
      · rw [linearIndependent_unique_iff]
        intro h0
        have := congrFun ((congrArg (coordC (stalkEquiv K s)) h0).symm.trans hw) 0
        simp at this
      · rw [filtration_h1Hodge, if_neg hp, if_pos rfl,
          line_eq_span (stalkEquiv K s) _ _ hw, Set.range_const]
      · have hd : DifferentiableAt ℂ (fun z : ℂ => φ ((1 : ℂ) ⊗ₜ x₀) + z * φ ((1 : ℂ) ⊗ₜ x₁))
            ((s : ℍ) : ℂ) := (differentiableAt_const _).add (differentiableAt_id.mul_const _)
        have := hd.mdifferentiableAt.comp (I := 𝓘(ℂ)) s (UpperHalfPlane.mdifferentiable_coe s)
        simpa [Function.comp_def] using this
      · have h0 : ∀ x, φ x = 0 := fun x => hφ x (by
          rw [filtration_h1Hodge, if_pos (by norm_num)]; trivial)
        have hf : ∀ f : halfPlane → ℂ, (∀ t, f t = 0) → mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f s = 0 :=
          fun f hf => by rw [funext hf]; exact mfderiv_const
        exact hf _ fun t => h0 _
    · refine ⟨0, fun s₀ hs₀ => ⟨fun j => Fin.elim0 j, ?_⟩⟩
      filter_upwards [U.isOpen.mem_nhds hs₀] with s hs
      refine ⟨hs, linearIndependent_empty_type, ?_, fun _ j => Fin.elim0 j⟩
      rw [filtration_h1Hodge, if_neg hp, if_neg hp1, Set.range_eq_empty, Submodule.span_empty]
  exists_polarization := ⟨fun s => sympForm (stalkEquiv K s),
    fun s => isPolarization_h1Hodge _ _, fun U x y =>
      (isLocallyConstant_constSheafStalkIso _ U x).comp₂
        (isLocallyConstant_constSheafStalkIso _ U y) (fun a b : Fin 2 → K => a 0 * b 1 - a 1 * b 0)⟩

/-- Both Hodge types `(1, 0)` and `(0, 1)` occur at every point of the tautological variation. -/
theorem tautologicalVariation_hodgeTypes (s : halfPlane) :
    ((tautologicalVariation K).hodge s).component (1, 0) ≠ ⊥ ∧
      ((tautologicalVariation K).hodge s).component (0, 1) ≠ ⊥ :=
  ⟨fun h => line_ne_bot (stalkEquiv K s) _ ((h1Component_one_zero (stalkEquiv K s) s).symm.trans h),
    fun h => line_ne_bot (stalkEquiv K s) _
      ((h1Component_zero_one (stalkEquiv K s) s).symm.trans h)⟩

end Tautological

/-- The tautological real variation on `ℍ` has Hodge types `(1, 0)` and `(0, 1)` at `i`. -/
theorem realVariationOfHodgeStructure_tautological_hodgeTypes :
    let V : RealVariationOfHodgeStructure 𝓘(ℂ, ℂ) halfPlane := tautologicalVariation ℝ
    (V.hodge UpperHalfPlane.I).component (1, 0) ≠ ⊥ ∧
      (V.hodge UpperHalfPlane.I).component (0, 1) ≠ ⊥ :=
  tautologicalVariation_hodgeTypes ℝ _

/-- The tautological rational variation on `ℍ` has Hodge types `(1, 0)` and `(0, 1)` at
`i`. -/
theorem rationalVariationOfHodgeStructure_tautological_hodgeTypes :
    let V : RationalVariationOfHodgeStructure 𝓘(ℂ, ℂ) halfPlane := tautologicalVariation ℚ
    (V.hodge UpperHalfPlane.I).component (1, 0) ≠ ⊥ ∧
      (V.hodge UpperHalfPlane.I).component (0, 1) ≠ ⊥ :=
  tautologicalVariation_hodgeTypes ℚ _

/-- The tautological variation on `ℍ` is a polarizable variation of `ℚ`-Hodge structure. -/
theorem nonempty_polarizableVariationOfHodgeStructure_tautological :
    Nonempty (PolarizableVariationOfHodgeStructure ℚ 𝓘(ℂ, ℂ) halfPlane) :=
  ⟨tautologicalVariation ℚ⟩

section Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℂ E M} [I.Boundaryless] {S : TopCat.{0}} [ChartedSpace M S]
  [IsManifold I ⊤ S]

/-- Non-instance: no real variation has odd weight at a point where its stalk is a line. -/
theorem RealVariation.not_odd_weight_of_finrank_eq_one (V : RealVariationOfHodgeStructure I S)
    (s : S) (hs : Module.finrank ℝ (V.sheaf.presheaf.stalk s) = 1) : ¬ Odd (V.weight s) :=
  fun h => not_isOfWeight_of_finrank_eq_one (V.hodge s) hs h (V.isOfWeight s)

/-- Non-instance: no rational variation has odd weight at a point where its stalk is a line. -/
theorem RationalVariation.not_odd_weight_of_finrank_eq_one
    (V : RationalVariationOfHodgeStructure I S) (s : S)
    (hs : Module.finrank ℚ (V.sheaf.presheaf.stalk s) = 1) : ¬ Odd (V.weight s) :=
  fun h => not_isOfWeight_of_finrank_eq_one (V.hodge s) hs h (V.isOfWeight s)

/-- Non-instance (the flat polarization on a connected base): a variation of type `(0, 0)` has no
monodromy `c` with `c² ≠ 1`, e.g. the rank-one local system on `ℂ^×` with monodromy `2` underlies
no variation. Sections `x` over `U` and `y` over `U'` (both preconnected) with `x = y` at `a` and
`x = c y` at `b`: `ψ(x, x)` is constant on `U` and `ψ(y, y)` on `U'`, so `ψ_a(y, y) = c² ψ_a(y, y)`,
and `ψ_a(y, y) > 0` (`C = 1` on type `(0, 0)`) forces `c² = 1`. -/
theorem PolarizableVariation.monodromy_mul_self_eq_one {K : Type} [Field K] [Algebra K ℝ]
    [Algebra K ℂ] [IsScalarTower K ℝ ℂ] (V : PolarizableVariationOfHodgeStructure K I S)
    (hw : ∀ s, V.weight s = 0) (h00 : ∀ s, (V.hodge s).component (0, 0) = ⊤)
    {U U' : Opens S} (hU : IsPreconnected (U : Set S)) (hU' : IsPreconnected (U' : Set S))
    (x : V.sheaf.presheaf.obj (op U)) (y : V.sheaf.presheaf.obj (op U')) {a b : S}
    (ha : a ∈ U) (ha' : a ∈ U') (hb : b ∈ U) (hb' : b ∈ U') (c : K)
    (hxa : (V.sheaf.presheaf.germ U a ha).hom x = (V.sheaf.presheaf.germ U' a ha').hom y)
    (hxb : (V.sheaf.presheaf.germ U b hb).hom x = c • (V.sheaf.presheaf.germ U' b hb').hom y)
    (hy : (V.sheaf.presheaf.germ U' a ha').hom y ≠ 0) : c * c = 1 := by
  obtain ⟨ψ, hpol, hflat⟩ := V.exists_polarization
  set v := (V.sheaf.presheaf.germ U' a ha').hom y
  have hpos : ψ a v v ≠ 0 := by
    intro h0
    have hP := hpol a
    dsimp only [HodgeStructure.IsPolarization] at hP
    rw [hw a] at hP
    have hmem : (1 : ℂ) ⊗ₜ[K] v ∈ (V.hodge a).component (0, 0) := by rw [h00 a]; trivial
    have hW : (1 : ℂ) ⊗ₜ[K] v ∈ ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 0), (V.hodge a).component pq :=
      le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 0) => (V.hodge a).component pq)
        (0, 0) (by norm_num) le_rfl hmem
    have hne : (1 : ℂ) ⊗ₜ[K] v ≠ 0 := fun h =>
      hy (Module.Flat.tensorProduct_mk_injective K _ ℂ
        (by rw [TensorProduct.mk_apply, TensorProduct.mk_apply, h, TensorProduct.tmul_zero]))
    have h1 := (hP.2.2 _ hW (by simp [TensorProduct.complexConj]) hne).2
    rw [hodgeAction_apply_of_mem _ _ hmem] at h1
    simp [LinearMap.BilinForm.baseChange_tmul, h0] at h1
  have := Subtype.preconnectedSpace hU
  have := Subtype.preconnectedSpace hU'
  have hx := (hflat U x x).apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
  have hy' := (hflat U' y y).apply_eq_of_preconnectedSpace ⟨a, ha'⟩ ⟨b, hb'⟩
  simp only at hx hy'
  rw [hxa, hxb, LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, ← hy'] at hx
  have : (c * c - 1) * ψ a v v = 0 := by linear_combination -hx
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hpos)

end Variation

/-- Conjugation defines a compact real form of the trivial group. -/
theorem isCompactRealForm_conjRealStructure :
    IsCompactRealForm (fun h : ℂ => (BialgEquiv.refl ℂ ℂ) (conjRealStructure h)) := by
  have hall : realPoints (fun h : ℂ => (BialgEquiv.refl ℂ ℂ) (conjRealStructure h)) = Set.univ :=
    Set.eq_univ_of_forall fun g => by
      simp [realPoints, conjRealStructure, algHom_complex_apply]
  have : Subsingleton (ℂ →ₐ[ℂ] ℂ) :=
    ⟨fun g₁ g₂ => AlgHom.ext fun z => by rw [algHom_complex_apply, algHom_complex_apply]⟩
  unfold IsCompactRealForm IsCompactRealLocus
  rw [hall]
  exact ⟨(Set.finite_univ.image _).isCompact,
    fun g => ⟨g, trivial, JoinedIn.refl (Set.mem_range_self g)⟩⟩

/-- The pure nonabelian Hodge structure of the trivial group: `Γ = 1`, trivial action. -/
def trivialPureNonabelianHodgeStructure : PureNonabelianHodgeStructure ℂ where
  σ := conjRealStructure
  Γ := ⊥
  fg := ⟨∅, by simp⟩
  real_mem γ _ := by simp [realPoints, conjRealStructure, algHom_complex_apply]
  act _ := BialgEquiv.refl ℂ ℂ
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_comm _ _ := rfl
  zariskiDense h hh := by
    have := hh 1 (Subgroup.one_mem _)
    rwa [algHom_complex_apply] at this
  continuous_act _ _ := @continuous_const _ _ _ (proAnalyticTopology ℂ ℂ) _
  isCartanInvolution := ⟨fun _ => rfl, fun _ => rfl, isCompactRealForm_conjRealStructure⟩

/-- Degenerate case: the trivial group carries a pure nonabelian Hodge structure. -/
theorem nonempty_pureNonabelianHodgeStructure_trivial :
    Nonempty (PureNonabelianHodgeStructure ℂ) :=
  ⟨trivialPureNonabelianHodgeStructure⟩

section GroupAlgebra

variable {A : Type} [AddCommGroup A]

/-- The ring map `Σ a_x x ↦ Σ conj(a_x) f(x)` on `ℂ[A]`. -/
def conjMapRingHom (f : A →+ A) : AddMonoidAlgebra ℂ A →+* AddMonoidAlgebra ℂ A :=
  (mapDomainRingHom ℂ f).comp (mapRingHom A (starRingEnd ℂ))

/-- `σ_f` on a basis vector. -/
theorem conjMapRingHom_single (f : A →+ A) (x : A) (a : ℂ) :
    conjMapRingHom f (single x a) = single (f x) (starRingEnd ℂ a) := by
  simp [conjMapRingHom]

/-- `σ_f` as an antilinear map. -/
def conjMapₛₗ (f : A →+ A) : AddMonoidAlgebra ℂ A →ₛₗ[starRingEnd ℂ] AddMonoidAlgebra ℂ A where
  toFun := conjMapRingHom f
  map_add' := map_add _
  map_smul' c h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | single m r => simp [conjMapRingHom_single, smul_single]

/-- `σ_f` on a basis vector. -/
@[simp] theorem conjMapₛₗ_single (f : A →+ A) (x : A) (a : ℂ) :
    conjMapₛₗ f (single x a) = single (f x) (starRingEnd ℂ a) := conjMapRingHom_single f x a

/-- The real structure `σ_f` on `ℂ[A]`, for an involutive `f`. -/
def conjMap (f : A →+ A) (hf : ∀ x, f (f x) = x) : RealStructure (AddMonoidAlgebra ℂ A) where
  toSemilinearMap := conjMapₛₗ f
  map_one := map_one (conjMapRingHom f)
  map_mul := map_mul (conjMapRingHom f)
  involutive h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [hf]
  comul_apply h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [comul_single, CommSemiring.comul_apply]
  counit_apply h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m r => simp [CommSemiring.counit_apply]

end GroupAlgebra

/-- `𝔾_m = Spec ℂ[ℤ]`. -/
abbrev Gm := AddMonoidAlgebra ℂ ℤ

/-- The split real structure `t ↦ t̄` on `𝔾_m` (real form `ℝ^×`). -/
def splitGm : RealStructure Gm := conjMap (AddMonoidHom.id _) fun _ => rfl

/-- `σ_id` on a basis vector of `ℂ[ℤ]`. -/
@[simp] theorem splitGm_single (x : ℤ) (a : ℂ) :
    splitGm (single x a) = single x (starRingEnd ℂ a) := conjMapRingHom_single _ x a

/-- The point `t ↦ r` of `𝔾_m`, `r ∈ ℝ^×`. -/
def pointReal (r : ℝ) (hr : r ≠ 0) : Gm →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ
    ((Units.coeHom ℂ).comp (zpowersHom ℂˣ (Units.mk0 (r : ℂ) (by exact_mod_cast hr))))

/-- `pointReal r` on a basis vector. -/
theorem pointReal_single (r : ℝ) (hr : r ≠ 0) (m : ℤ) (a : ℂ) :
    pointReal r hr (single m a) = a * (r : ℂ) ^ m := by
  rw [pointReal, lift_single]
  simp

/-- Real points of `𝔾_m` for `t ↦ t̄`: every `r ∈ ℝ^×`. -/
theorem pointReal_mem (r : ℝ) (hr : r ≠ 0) :
    pointReal r hr ∈ realPoints (splitGm : Gm → Gm) := by
  simp only [realPoints, Set.mem_ofPred_eq]
  intro h
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a =>
    rw [splitGm_single, pointReal_single, pointReal_single, map_mul, map_zpow₀,
      Complex.conj_ofReal]

/-- The split form `ℝ^×` of `𝔾_m` is not compact. -/
theorem not_isCompactRealForm_splitGm : ¬ IsCompactRealForm (splitGm : Gm → Gm) := by
  unfold IsCompactRealForm IsCompactRealLocus
  rintro ⟨hK, -⟩
  obtain ⟨C, hC⟩ :=
    (hK.image (continuous_apply (single (1 : ℤ) (1 : ℂ)))).isBounded.subset_closedBall 0
  have hn : (0 : ℝ) < ⌈C⌉₊ + 1 := by positivity
  have hmem := hC (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (pointReal_mem _ hn.ne')))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  simp only [pointReal_single, one_mul, zpow_one] at hmem
  rw [Complex.norm_real, Real.norm_of_nonneg hn.le] at hmem
  linarith [Nat.le_ceil C]

/-- A bialgebra automorphism of `ℂ[ℤ]` moves basis vectors by an endomorphism of `ℤ`. -/
theorem bialgEquiv_single (e : Gm ≃ₐc[ℂ] Gm) (n : ℤ) (a : ℂ) :
    e (single n a) = single (mapDomainOfBialgHom (e : Gm →ₐc[ℂ] Gm) n) a :=
  (single_mapDomainOfBialgHom (e : Gm →ₐc[ℂ] Gm) n a).symm

/-- In a pure nonabelian Hodge structure on `𝔾_m`, `C = 1`: `C = φ_i²` and `φ_i` is `t ↦ tᶜ`, so
`C` is `t ↦ t^{c²}`, and `C² = 1` forces `c² = 1`. -/
theorem act_neg_one_eq (P : PureNonabelianHodgeStructure Gm) (h : Gm) : P.act (-1) h = h := by
  obtain ⟨c, hc⟩ : ∃ c, c = mapDomainOfBialgHom (P.act circleI : Gm →ₐc[ℂ] Gm) 1 := ⟨_, rfl⟩
  have hJ : ∀ n a, P.act circleI (single n a) = single (n * c) a := by
    intro n a; rw [bialgEquiv_single, addMonoidHom_int, ← hc]
  have hN : ∀ n a, P.act (-1) (single n a) = single (n * (c * c)) a := by
    intro n a; rw [← circleI_mul_self, P.act_mul, hJ, hJ, mul_assoc]
  have h1 := P.isCartanInvolution.involutive (single 1 1)
  rw [hN, hN] at h1
  have h2 : 1 * (c * c) * (c * c) = 1 := single_left_injective (one_ne_zero (α := ℂ)) h1
  have hk : 0 ≤ c * c := mul_self_nonneg c
  have h3 : (c * c - 1) * (c * c + 1) = 0 := by linear_combination h2
  have hcc : c * c = 1 := by
    rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single m a => rw [hN, hcc, mul_one]

/-- Non-instance: on `𝔾_m`, `Γ = 1` is not Zariski dense: `t - 1 ≠ 0` vanishes on it. -/
theorem gamma_ne_bot (P : PureNonabelianHodgeStructure Gm) : P.Γ ≠ ⊥ := by
  intro hΓ
  have h0 := P.zariskiDense (single 1 1 - single 0 1) fun γ hγ => by
    rw [hΓ, Subgroup.mem_bot] at hγ
    subst hγ
    change algebraMap ℂ ℂ (Coalgebra.counit (single (1 : ℤ) (1 : ℂ) - single 0 1)) = 0
    simp
  have h1 := congrArg (pointReal 2 two_ne_zero) h0
  rw [map_sub, pointReal_single, pointReal_single, map_zero] at h1
  norm_num at h1

/-- Non-instance: the split real form `ℝ^×` of `𝔾_m` underlies no pure nonabelian Hodge structure:
`C = 1`, so `τ = σ` would have to be compact. -/
theorem sigma_ne_splitGm (P : PureNonabelianHodgeStructure Gm) : P.σ ≠ splitGm := by
  intro hσ
  have hc := P.isCartanInvolution.isCompactRealForm
  have heq : (fun h => P.act (-1) (P.σ h)) = (splitGm : Gm → Gm) :=
    funext fun h => by rw [act_neg_one_eq, hσ]
  rw [heq] at hc
  exact not_isCompactRealForm_splitGm hc

/-- `f = e₁ + i e₂ ∈ ℂ ⊗_ℝ ℝ²`. -/
def fPlus : ℂ ⊗[ℝ] (Fin 2 → ℝ) := (1 : ℂ) ⊗ₜ Pi.single 0 1 + Complex.I ⊗ₜ Pi.single 1 1

/-- `f̄ = e₁ - i e₂ ∈ ℂ ⊗_ℝ ℝ²`. -/
def fMinus : ℂ ⊗[ℝ] (Fin 2 → ℝ) := (1 : ℂ) ⊗ₜ Pi.single 0 1 + (-Complex.I) ⊗ₜ Pi.single 1 1

/-- `ℂ ⊗_ℝ ℝ² ≅ ℂ²`. -/
def coordR : ℂ ⊗[ℝ] (Fin 2 → ℝ) ≃ₗ[ℂ] (Fin 2 → ℂ) := TensorProduct.piScalarRight ℝ ℂ ℂ (Fin 2)

theorem coordR_fPlus : coordR fPlus = ![1, Complex.I] := by
  funext i; fin_cases i <;> simp [fPlus, coordR, Pi.single_apply]

theorem coordR_fMinus : coordR fMinus = ![1, -Complex.I] := by
  funext i; fin_cases i <;> simp [fMinus, coordR, Pi.single_apply]

theorem complexConj_fPlus : TensorProduct.complexConj ℝ (Fin 2 → ℝ) fPlus = fMinus := by
  simp [fPlus, fMinus, TensorProduct.complexConj]

/-- The coordinates of `x = α f + β f̄`: `α = (x₀ - i x₁)/2`. -/
def coeffPlus : ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] ℂ :=
  ((1 / 2 : ℂ) • ((LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) - Complex.I • LinearMap.proj 1)) ∘ₗ
    coordR.toLinearMap

/-- `β = (x₀ + i x₁)/2`. -/
def coeffMinus : ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] ℂ :=
  ((1 / 2 : ℂ) • ((LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) + Complex.I • LinearMap.proj 1)) ∘ₗ
    coordR.toLinearMap

/-- The representation `δ(α f + β f̄) = α f ⊗ a + β f̄ ⊗ b` on `ℂ ⊗_ℝ ℝ²`. -/
def pairCoaction {H : Type*} [CommRing H] [HopfAlgebra ℂ H] (a b : H) :
    ℂ ⊗[ℝ] (Fin 2 → ℝ) →ₗ[ℂ] (ℂ ⊗[ℝ] (Fin 2 → ℝ)) ⊗[ℂ] H :=
  coeffPlus.smulRight (fPlus ⊗ₜ a) + coeffMinus.smulRight (fMinus ⊗ₜ b)

theorem coeffPlus_fPlus : coeffPlus fPlus = 1 := by
  simp [coeffPlus, coordR_fPlus, Complex.ext_iff]
  try norm_num

theorem coeffMinus_fPlus : coeffMinus fPlus = 0 := by
  simp [coeffMinus, coordR_fPlus, Complex.ext_iff]

theorem coeffPlus_fMinus : coeffPlus fMinus = 0 := by
  simp [coeffPlus, coordR_fMinus, Complex.ext_iff]

theorem coeffMinus_fMinus : coeffMinus fMinus = 1 := by
  simp [coeffMinus, coordR_fMinus, Complex.ext_iff]
  try norm_num

theorem pairCoaction_fPlus {H : Type*} [CommRing H] [HopfAlgebra ℂ H] (a b : H) :
    pairCoaction a b fPlus = fPlus ⊗ₜ a := by
  simp [pairCoaction, coeffPlus_fPlus, coeffMinus_fPlus]

theorem pairCoaction_fMinus {H : Type*} [CommRing H] [HopfAlgebra ℂ H] (a b : H) :
    pairCoaction a b fMinus = fMinus ⊗ₜ b := by
  simp [pairCoaction, coeffPlus_fMinus, coeffMinus_fMinus]

/-- Type `(0, 0)` on `ℂ ⊗_ℝ ℝ²` (weight `0`). -/
def hodge00Plane : {pq : ℤ × ℤ // pq.1 + pq.2 = 0} → Submodule ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)) :=
  fun i => if i.1.1 = 0 then ⊤ else ⊥

/-- If `pairCoaction a b` is a real Hodge representation, then `conj(g(a)) = g^σ(b)` for every
point `g`: the condition on `x = f`. -/
theorem conj_apply_eq_of_isRealHodgeRepresentation {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (σ : RealStructure H) (a b : H) {w : ℤ}
    (hodge : {pq : ℤ × ℤ // pq.1 + pq.2 = w} → Submodule ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)))
    (hR : IsRealHodgeRepresentation σ (pairCoaction a b) hodge) (g g' : H →ₐ[ℂ] ℂ)
    (hg : ∀ h, g' h = starRingEnd ℂ (g (σ h))) : starRingEnd ℂ (g a) = g' b := by
  have h := hR.1 g g' hg fPlus
  rw [complexConj_fPlus, pairCoaction_fPlus, pairCoaction_fMinus, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul] at h
  simp only [AlgHom.toLinearMap_apply] at h
  have h' : starRingEnd ℂ (g a) • fMinus = g' b • fMinus := by
    rw [← h, ← complexConj_fPlus]
    exact ((conjₛₗ (Fin 2 → ℝ)).map_smulₛₗ _ _).symm
  have h0 := congrArg (fun v => coordR v 0) h'
  simpa [coordR_fMinus] using h0

/-- Non-instance: on the split `𝔾_m` (real points `ℝ^×`), `f ↦ f ⊗ t`, `f̄ ↦ f̄ ⊗ t⁻¹` is not
real: the real point `2` acts by `2` on `f` and by `1/2` on `f̄ = conj f`. -/
theorem not_isRealHodgeRepresentation_splitGm :
    ¬ IsRealHodgeRepresentation splitGm (pairCoaction (single 1 1 : Gm) (single (-1) 1))
      hodge00Plane := fun hR => by
  have := conj_apply_eq_of_isRealHodgeRepresentation splitGm _ _ _ hR (pointReal 2 two_ne_zero)
    (pointReal 2 two_ne_zero) fun h => by rw [pointReal_mem 2 two_ne_zero h, Complex.conj_conj]
  rw [pointReal_single, pointReal_single] at this
  norm_num [Complex.ext_iff] at this

/-- `μ_4 = Spec ℂ[ℤ/4]`. -/
abbrev MuFour := AddMonoidAlgebra ℂ (ZMod 4)

/-- The split real structure on `μ_4` (real points `±1`). -/
def splitMuFour : RealStructure MuFour := conjMap (AddMonoidHom.id _) fun _ => rfl

/-- The point `t ↦ z` of `μ_4`, `z⁴ = 1`. -/
def pointMuFour (z : ℂ) (hz : z ^ 4 = 1) : MuFour →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ZMod 4) (zmodFourPowHom z hz)

theorem pointMuFour_single (z : ℂ) (hz : z ^ 4 = 1) (k : ZMod 4) (a : ℂ) :
    pointMuFour z hz (single k a) = a * z ^ k.val := by
  rw [pointMuFour, lift_single]
  simp [zmodFourPowHom]

theorem neg_I_pow_four : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num

/-- The `σ`-conjugate of the point `i` of `μ_4` is the point `-i`. -/
theorem pointMuFour_neg_I_apply (h : MuFour) :
    pointMuFour (-Complex.I) neg_I_pow_four h =
      starRingEnd ℂ (pointMuFour Complex.I Complex.I_pow_four (splitMuFour h)) := by
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, map_add]
  | single m a =>
    rw [splitMuFour, show conjMap (AddMonoidHom.id (ZMod 4)) (fun _ => rfl) (single m a) =
      single m (starRingEnd ℂ a) from conjMapₛₗ_single _ m a, pointMuFour_single,
      pointMuFour_single]
    simp

/-- Non-instance: on the split `μ_4`, `f ↦ f ⊗ t`, `f̄ ↦ f̄ ⊗ t³` (type `(0, 0)`) is not real. Its
real points `±1` act by `±1`, which commute with conjugation, but `δ` is not defined over `ℝ`: the
point `i` sends `f` to `i f`, its conjugate `-i` sends `f̄` to `(-i)³ f̄ = i f̄ ≠ conj(i f)`. -/
theorem not_isRealHodgeRepresentation_splitMuFour :
    ¬ IsRealHodgeRepresentation splitMuFour
      (pairCoaction (single 1 1 : MuFour) (single 3 1)) hodge00Plane := fun hR => by
  have := conj_apply_eq_of_isRealHodgeRepresentation splitMuFour _ _ _ hR
    (pointMuFour Complex.I Complex.I_pow_four) (pointMuFour (-Complex.I) neg_I_pow_four)
    pointMuFour_neg_I_apply
  rw [pointMuFour_single, pointMuFour_single, show (1 : ZMod 4).val = 1 from rfl,
    show (3 : ZMod 4).val = 3 from rfl] at this
  simp [pow_succ, Complex.ext_iff] at this
  norm_num at this

end NonabelianHodgeSanity

