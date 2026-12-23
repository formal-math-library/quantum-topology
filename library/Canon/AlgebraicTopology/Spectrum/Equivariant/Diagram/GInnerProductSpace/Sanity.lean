import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GInnerProductSpace
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe.Sanity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for `G`-inner product spaces

* Examples: the plane with the circle group acting by rotations, the sign line of `ℤˣ`, and the
  trivial action on any real inner product space of finite dimension; their actions are computed.
* `GInnerProductSpace`: the group acts by a left action through isometries, so no element
  dilates a nonzero vector, and the action map `G × V → V` is continuous.
* The classical notion is recovered: in an orthonormal basis a `G`-inner product space is the
  same as a continuous homomorphism `G → O(n)`; the circle group is a compact Lie group.
* Continuity constrains the action: inseparable elements act alike and a preconnected group
  fixes every line pointwise, so it has no sign line.
* The collection `V(U)` of a `G`-universe `U` is given back: its members are the `G`-inner product
  spaces with an equivariant isometric isomorphism onto an indexing space of `U`; it is closed
  under isomorphism; the sign line lies in it for a complete universe of `ℤˣ` and not for a
  trivial one.
* `GInnerProductSpace.IsEquivariant`: identities, composites and inverses of equivariant maps are
  equivariant, and equivariant maps carry fixed vectors to fixed vectors; multiplication by a
  complex number is equivariant for the rotation action and complex conjugation is not; the
  identity from the trivial line to the sign line is not equivariant.
-/

namespace GInnerProductSpaceSanity

open GInnerProductSpace

universe w v

noncomputable section

variable {G : Type w} [Group G] [TopologicalSpace G]

/-! ### Examples -/

/-- The plane `ℂ` with the circle group acting by rotations, `g • z = g z`. -/
abbrev rotC : GInnerProductSpace.{0, 0} Circle where
  carrier := ℂ
  act := rotation
  continuous_act z := by
    simp only [rotation_apply]
    exact continuous_subtype_val.mul continuous_const

/-- The action of `ℤˣ` on the line by sign. -/
def sgnAct : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g := if (g : ℤ) = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun x => ?_ <;>
      simp [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_neg]

/-- The sign line of `ℤˣ`: the line `ℝ` on which `-1` acts by `x ↦ -x`. -/
abbrev signZ : GInnerProductSpace.{0, 0} ℤˣ where
  carrier := ℝ
  act := sgnAct
  continuous_act _ := continuous_of_discreteTopology

/-- A real inner product space of finite dimension with the trivial action of `G`. -/
abbrev triv (G : Type w) [Group G] [TopologicalSpace G] (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : GInnerProductSpace.{w, v} G where
  carrier := E
  act := 1
  continuous_act _ := continuous_const

/-- The circle group acts on `ℂ` by multiplication. -/
theorem rotC_act (g : Circle) (z : ℂ) : rotC.act g z = g * z :=
  rotation_apply g z

/-- On the sign line `-1` acts by `x ↦ -x`. -/
theorem signZ_act_neg_one (x : ℝ) : signZ.act (-1) x = -x := by
  change sgnAct (-1) x = -x
  simp [sgnAct, LinearIsometryEquiv.coe_neg]

/-- Every element acts as the identity on a space with the trivial action. -/
theorem triv_act (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (g : G) (x : E) : (triv G E).act g x = x :=
  rfl

/-- The point `i` of the circle group. -/
def circleI : Circle := Circle.exp (Real.pi / 2)

theorem coe_circleI : (circleI : ℂ) = Complex.I := by
  rw [circleI, Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.ofReal_div, Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-! ### `G`-inner product spaces -/

/-- The group acts through isometries: norms are kept. -/
theorem norm_act (V : GInnerProductSpace.{w, v} G) (g : G) (x : V) : ‖V.act g x‖ = ‖x‖ :=
  (V.act g).norm_map x

/-- The group acts through isometries: inner products are kept. -/
theorem inner_act_act (V : GInnerProductSpace.{w, v} G) (g : G) (x y : V) :
    inner ℝ (V.act g x) (V.act g y) = inner ℝ x y :=
  (V.act g).inner_map_map x y

/-- The action is a left action: `(g h) • x = g • (h • x)` and `1 • x = x`. -/
theorem act_mul_apply (V : GInnerProductSpace.{w, v} G) (g h : G) (x : V) :
    V.act (g * h) x = V.act g (V.act h x) ∧ V.act 1 x = x := by
  rw [map_mul, map_one]
  exact ⟨rfl, rfl⟩

/-- No element of the group dilates a nonzero vector: an action by the scalings `x ↦ 2 x` is not
an action through isometries. -/
theorem eq_zero_of_act_eq_two_smul (V : GInnerProductSpace.{w, v} G) (g : G) (x : V)
    (h : V.act g x = (2 : ℝ) • x) : x = 0 := by
  have h1 := norm_act V g x
  rw [h, norm_smul, Real.norm_ofNat] at h1
  exact norm_eq_zero.1 (by linarith)

/-- The action map `G × V → V`, `(g, x) ↦ g • x`, is continuous. -/
theorem continuous_act_uncurry (V : GInnerProductSpace.{w, v} G) :
    Continuous fun p : G × V => V.act p.1 p.2 := by
  have hρ : Continuous fun g : G => (V.act g).toLinearIsometry.toContinuousLinearMap :=
    continuous_clm_apply.2 fun x => V.continuous_act x
  exact isBoundedBilinearMap_apply.continuous.comp (hρ.prodMap continuous_id)

/-! ### Continuous homomorphisms to the orthogonal group -/

variable {n : ℕ}

/-- The isometry of Euclidean space given by an orthogonal matrix. -/
def orthIsometry : Matrix.orthogonalGroup (Fin n) ℝ →*
    (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp
    { toFun := fun A => ⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A.1,
        Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun A B => Subtype.ext (map_mul _ A.1 B.1) }

/-- The `G`-inner product space `ℝⁿ` of a continuous homomorphism `G → O(n)`. -/
def ofOrthogonalHom (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ) :
    GInnerProductSpace.{w, 0} G where
  carrier := EuclideanSpace ℝ (Fin n)
  act := orthIsometry.comp ρ
  continuous_act x := by
    change Continuous fun g => WithLp.toLp 2 ((ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp)
    exact (PiLp.continuous_toLp 2 _).comp
      ((continuous_subtype_val.comp hρ).matrix_mulVec continuous_const)

/-- The space of a homomorphism `ρ` is `ℝⁿ`, on which `g` acts by the matrix `ρ g`. -/
theorem ofOrthogonalHom_act (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (hρ : Continuous ρ)
    (g : G) (x : EuclideanSpace ℝ (Fin n)) :
    ((ofOrthogonalHom ρ hρ).act g x).ofLp =
      (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp :=
  rfl

/-- In an orthonormal basis every `G`-inner product space is given by a continuous homomorphism
`G → O(n)`: for a compact Lie group this is an orthogonal representation in the classical
sense. -/
theorem exists_orthogonalHom (V : GInnerProductSpace.{w, v} G) :
    ∃ (ρ : G →* Matrix.orthogonalGroup (Fin (Module.finrank ℝ V)) ℝ) (hρ : Continuous ρ)
      (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))),
      ∀ g x, e (V.act g x) = (ofOrthogonalHom ρ hρ).act g (e x) := by
  let b := stdOrthonormalBasis ℝ V
  have hmem : ∀ g, LinearMap.toMatrix b.toBasis b.toBasis
      (V.act g).toLinearIsometry.toLinearMap ∈
      Matrix.orthogonalGroup (Fin (Module.finrank ℝ V)) ℝ := fun g => by
    have h := b.toMatrix_orthonormalBasis_mem_orthogonal (b.map (V.act g))
    convert h using 1
    ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  let ρ : G →* Matrix.orthogonalGroup (Fin (Module.finrank ℝ V)) ℝ :=
    { toFun := fun g => ⟨_, hmem g⟩
      map_one' := Subtype.ext (by
        change LinearMap.toMatrix b.toBasis b.toBasis (V.act 1).toLinearIsometry.toLinearMap = 1
        rw [map_one]
        exact LinearMap.toMatrix_id b.toBasis)
      map_mul' := fun g h => Subtype.ext (by
        change LinearMap.toMatrix b.toBasis b.toBasis (V.act (g * h)).toLinearIsometry.toLinearMap =
          LinearMap.toMatrix b.toBasis b.toBasis (V.act g).toLinearIsometry.toLinearMap *
            LinearMap.toMatrix b.toBasis b.toBasis (V.act h).toLinearIsometry.toLinearMap
        rw [map_mul]
        exact LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis
          (V.act g).toLinearIsometry.toLinearMap (V.act h).toLinearIsometry.toLinearMap) }
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    exact (PiLp.continuous_apply 2 _ i).comp (b.repr.continuous.comp (V.continuous_act (b j)))
  refine ⟨ρ, hρ, b.repr, fun g x => WithLp.ofLp_injective 2 ?_⟩
  rw [ofOrthogonalHom_act]
  exact (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
    (V.act g).toLinearIsometry.toLinearMap x).symm

/-- The tautological representation of `O(n)` on `ℝⁿ`. -/
theorem tautological_act (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ((ofOrthogonalHom (MonoidHom.id _) continuous_id).act A x).ofLp =
      (A : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp :=
  rfl

open scoped Manifold ContDiff in
/-- The group of the rotation example is a compact Lie group, as the source asks. -/
theorem circle_compact_lieGroup :
    CompactSpace Circle ∧ LieGroup (𝓡 1) ω Circle :=
  ⟨inferInstance, inferInstance⟩

/-! ### What continuity rules out -/

/-- An element inseparable from the identity acts as the identity: over an indiscrete group
every action is trivial. -/
theorem act_eq_self_of_inseparable (V : GInnerProductSpace.{w, v} G) {g : G}
    (h : Inseparable g 1) (x : V) : V.act g x = x := by
  have := (h.map (V.continuous_act x)).eq
  rwa [map_one] at this

/-- A preconnected group fixes every line pointwise: it has no sign line. -/
theorem act_eq_self_of_preconnected [PreconnectedSpace G] (V : GInnerProductSpace.{w, v} G)
    (hV : Module.finrank ℝ V = 1) (g : G) (x : V) : V.act g x = x := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hsign : ∀ h : G, V.act h u = u ∨ V.act h u = -u := fun h => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu0).1 hV (V.act h u)
    have hn := norm_act V h u
    rw [← hc, norm_smul, hu, mul_one, Real.norm_eq_abs] at hn
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.1 hn with rfl | rfl
    · exact Or.inl (by rw [← hc, one_smul])
    · exact Or.inr (by rw [← hc, neg_one_smul])
  have hclopen : IsClopen {h : G | V.act h u = u} := by
    refine ⟨isClosed_eq (V.continuous_act u) continuous_const, ?_⟩
    have : {h : G | V.act h u = u} = {h : G | V.act h u ≠ -u} := by
      ext h
      refine ⟨fun he hn => hu0 ?_, fun hn => (hsign h).resolve_right hn⟩
      have hneg : u + u = 0 := eq_neg_iff_add_eq_zero.1 (he.symm.trans hn)
      rw [← two_smul ℝ] at hneg
      exact (smul_eq_zero.1 hneg).resolve_left two_ne_zero
    rw [this]
    exact isOpen_ne_fun (V.continuous_act u) continuous_const
  have hall : V.act g u = u := by
    have h1 : (1 : G) ∈ {h : G | V.act h u = u} := by simp
    exact (hclopen.eq_univ ⟨1, h1⟩).symm.subset (Set.mem_univ g)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu0).1 hV x
  rw [map_smul, hall]

/-! ### Equivariant maps -/

/-- The identity is equivariant. -/
theorem isEquivariant_id (V : GInnerProductSpace.{w, v} G) : IsEquivariant V V id :=
  fun _ _ => rfl

/-- A composite of equivariant maps is equivariant. -/
theorem isEquivariant_comp {V W X : GInnerProductSpace.{w, v} G} {f : V → W} {k : W → X}
    (hf : IsEquivariant V W f) (hk : IsEquivariant W X k) : IsEquivariant V X (k ∘ f) :=
  fun g x => (congrArg k (hf g x)).trans (hk g (f x))

/-- The inverse of an equivariant isometric isomorphism is equivariant. -/
theorem isEquivariant_symm {V W : GInnerProductSpace.{w, v} G} (e : V ≃ₗᵢ[ℝ] W)
    (he : IsEquivariant V W e) : IsEquivariant W V e.symm := fun g y => by
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

/-- An equivariant map carries the vectors fixed by `g` to vectors fixed by `g`. -/
theorem act_apply_eq_of_isEquivariant {V W : GInnerProductSpace.{w, v} G} {f : V → W}
    (hf : IsEquivariant V W f) {g : G} {x : V} (hx : V.act g x = x) : W.act g (f x) = f x := by
  rw [← hf g x, hx]

/-- A central element of the group acts by an equivariant map. -/
theorem isEquivariant_act (V : GInnerProductSpace.{w, v} G) (h : G) (hc : ∀ g, g * h = h * g) :
    IsEquivariant V V (V.act h) := fun g x => by
  rw [← (act_mul_apply V h g x).1, ← (act_mul_apply V g h x).1, hc]

/-- Multiplication by a complex number commutes with the rotations of the plane. -/
theorem isEquivariant_mul_rotC (w : ℂ) : IsEquivariant rotC rotC fun z : ℂ => w * z :=
  fun g z => by
    change w * rotC.act g z = rotC.act g (w * z)
    rw [rotC_act, rotC_act]
    ring

/-- Complex conjugation, an isometry of the plane, does not commute with the rotations. -/
theorem not_isEquivariant_conj_rotC : ¬ IsEquivariant rotC rotC (starRingEnd ℂ) := by
  intro h
  have h1 : (starRingEnd ℂ) (rotC.act circleI 1) = rotC.act circleI ((starRingEnd ℂ) 1) :=
    h circleI 1
  rw [rotC_act, rotC_act, coe_circleI, map_one, mul_one, Complex.conj_I] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2

/-- The identity of the line is not equivariant from the trivial line to the sign line. -/
theorem not_isEquivariant_id_triv_signZ : ¬ IsEquivariant (triv ℤˣ ℝ) signZ id := by
  intro h
  have h1 : (1 : ℝ) = signZ.act (-1) 1 := h (-1) 1
  rw [signZ_act_neg_one] at h1
  norm_num at h1

/-- Every map between spaces with the trivial action is equivariant. -/
theorem isEquivariant_triv (E F : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) : IsEquivariant (triv G E) (triv G F) f :=
  fun _ _ => rfl

/-! ### The collection `V(U)` of a universe -/

section Collection

open CoordinateFree HT.Witnesses.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup

universe u

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The collection `V(U)` consists of the `G`-inner product spaces that have an isomorphism of
`G`-inner product spaces onto an indexing `G`-space of `U`. -/
theorem mem_reps_iff (𝒰 : GUniverse G U) (V : GInnerProductSpace.{w, u} G) :
    V ∈ 𝒰.reps ↔ ∃ (S : Submodule ℝ U) (hS : S ∈ 𝒰.indexingSet.carrier)
      (e : V ≃ₗᵢ[ℝ] 𝒰.subRep S hS), IsEquivariant V (𝒰.subRep S hS) e :=
  ⟨fun ⟨S, hS, e, he⟩ => ⟨S, hS, e, fun g x => Subtype.ext (he g x)⟩,
    fun ⟨S, hS, e, he⟩ => ⟨S, hS, e, fun g x => congrArg Subtype.val (he g x)⟩⟩

/-- Every indexing `G`-space, with the restricted inner product and action, lies in `V(U)`. -/
theorem subRep_mem_collection (𝒰 : GUniverse G U) (S : Submodule ℝ U)
    (hS : S ∈ 𝒰.indexingSet.carrier) : 𝒰.subRep S hS ∈ 𝒰.reps :=
  ⟨S, hS, LinearIsometryEquiv.refl ℝ S, fun _ _ => rfl⟩

/-- `V(U)` is closed under isomorphism of `G`-inner product spaces. -/
theorem mem_reps_of_equiv (𝒰 : GUniverse G U) {V W : GInnerProductSpace.{w, v} G}
    (e : V ≃ₗᵢ[ℝ] W) (he : IsEquivariant V W e) (hW : W ∈ 𝒰.reps) : V ∈ 𝒰.reps := by
  obtain ⟨S, hS, f, hf⟩ := hW
  refine ⟨S, hS, e.trans f, fun g x => ?_⟩
  show (f (e (V.act g x)) : U) = 𝒰.act g (f (e x))
  rw [he g x, hf g (e x)]

/-- Two representations of `ℤˣ` of equal dimension on which `-1` acts by negation are
isomorphic. -/
theorem exists_isEquivariant_of_neg (V W : GInnerProductSpace.{0, 0} ℤˣ)
    (h : Module.finrank ℝ V = Module.finrank ℝ W) (hV : ∀ x, V.act (-1) x = -x)
    (hW : ∀ x, W.act (-1) x = -x) : ∃ e : V ≃ₗᵢ[ℝ] W, IsEquivariant V W e := by
  refine ⟨(stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ W) (finCongr h), fun g x => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one, map_one]
    rfl
  · rw [hV, hW, map_neg]

/-- The sign line is in `V(U)` for the complete `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
theorem signZ_mem_reps : signZ ∈ signRealUniverse.reps.{0, 0, 0} := by
  obtain ⟨e, he⟩ := exists_isEquivariant_of_neg signZ
    (signRealUniverse.subRep _ UniverseSanity.signLine_mem)
    ((Module.finrank_self ℝ).trans UniverseSanity.subRep_signLine.1.symm)
    signZ_act_neg_one UniverseSanity.subRep_signLine.2
  exact (mem_reps_iff _ _).2 ⟨_, UniverseSanity.signLine_mem, e, he⟩

/-- The sign line is not in `V(U)` for a universe with trivial action. -/
theorem signZ_notMem_reps_of_isTrivial {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (𝒰 : GUniverse ℤˣ U) (h : 𝒰.IsTrivial) : signZ ∉ 𝒰.reps.{0, 0, 0} := fun hV => by
  have h1 : signZ.act (-1) (1 : ℝ) = (1 : ℝ) := UniverseSanity.act_eq_of_mem_reps 𝒰 h hV (-1) 1
  rw [signZ_act_neg_one] at h1
  norm_num at h1

end Collection

end

end GInnerProductSpaceSanity
