import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Orientation
import Canon.AlgebraicTopology.KTheory.Twisted.DonovanKaroubi.Sanity
import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.LocalTrivialityRealInfinity
import Canon.Lemmas.ComplementaryLemmas.EmbeddedBundle.GaussMap
import Canon.Lemmas.ComplementaryLemmas.EmbeddedBundle.Stages
import Canon.Lemmas.ComplementaryLemmas.EmbeddedBundle.UniversalLine

open CategoryTheory Matrix PointedTopCat unitInterval Bundle KTheory Manifold
open scoped ContDiff Manifold

noncomputable section

universe u

namespace FlatConnection

/-- The representation `t ↦ eᵗ` of `Multiplicative ℝ` on `ℝ`. -/
def expAd : Multiplicative ℝ →* (ℝ →L[ℝ] ℝ) where
  toFun t := Real.exp (Multiplicative.toAdd t) • ContinuousLinearMap.id ℝ ℝ
  map_one' := by ext; simp
  map_mul' s t := by ext; simp [Real.exp_add]; ring

/-- The lattice `ℤ² ⊂ ℝ²`, `n ↦ (n₀, n₁)`. -/
def latticeHom : Multiplicative (Fin 2 → ℤ) →* Multiplicative (EuclideanSpace ℝ (Fin 2)) :=
  AddMonoidHom.toMultiplicative
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toAddMonoidHom.comp
      ((Int.castAddHom ℝ).compLeft (Fin 2)))

/-- The deck action of `π₁ T² = ℤ²` on `ℝ²` by translations, `T² = ℝ²/ℤ²`. -/
local instance torusDeck : MulAction (Multiplicative (Fin 2 → ℤ)) (EuclideanSpace ℝ (Fin 2)) :=
  MulAction.compHom _ latticeHom

lemma torus_smul_apply (γ : Multiplicative (Fin 2 → ℤ)) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : (γ • x) i = (Multiplicative.toAdd γ i : ℝ) + x i := rfl

lemma torus_contDiff (γ : Multiplicative (Fin 2 → ℤ)) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => γ • x :=
  contDiff_const.add contDiff_id

lemma torus_free (γ : Multiplicative (Fin 2 → ℤ)) (x : EuclideanSpace ℝ (Fin 2))
    (h : γ • x = x) : γ = 1 := by
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h
  simp only [torus_smul_apply, add_eq_right] at this
  exact_mod_cast this

lemma torus_cocompact : ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧
    ∀ x, ∃ γ : Multiplicative (Fin 2 → ℤ), γ • x ∈ K := by
  refine ⟨WithLp.toLp 2 '' Set.Icc 0 1, isCompact_Icc.image (PiLp.continuous_toLp 2 _),
    fun x => ⟨Multiplicative.ofAdd fun i => -⌊x i⌋, fun i => Int.fract (x i),
      ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩⟩
  refine PiLp.ext fun i => ?_
  simp only [torus_smul_apply, Int.fract, toAdd_ofAdd, Int.cast_neg]
  ring

instance : ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ)) (EuclideanSpace ℝ (Fin 2)) where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨R, hR⟩ := (hK.isBounded.union hL.isBounded).subset_closedBall 0
    refine ((Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (-⌈2 * R⌉) ⌈2 * R⌉)
      fun _ => Set.finite_Icc _ _).preimage Multiplicative.toAdd.injective.injOn).subset ?_
    rintro γ ⟨_, ⟨k, hk, rfl⟩, hl⟩ i -
    have hk' := mem_closedBall_zero_iff.1 (hR (Or.inl hk))
    have hl' := mem_closedBall_zero_iff.1 (hR (Or.inr hl))
    have hv : |(Multiplicative.toAdd γ i : ℝ)| ≤ 2 * R := by
      have h1 := PiLp.norm_apply_le (γ • k - k) i
      have h2 := norm_sub_le (γ • k) k
      simp only [PiLp.sub_apply, torus_smul_apply, add_sub_cancel_right,
        Real.norm_eq_abs] at h1
      linarith
    have hc := Int.le_ceil (2 * R)
    rw [abs_le] at hv
    constructor
    · have : ((-⌈2 * R⌉ : ℤ) : ℝ) ≤ (Multiplicative.toAdd γ i : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (Multiplicative.toAdd γ i : ℝ) ≤ (⌈2 * R⌉ : ℤ) := by linarith
      exact_mod_cast this

/-- The holonomy `n ↦ n₀` of a flat bundle on `T² = ℝ²/ℤ²`. -/
def holFirst : Multiplicative (Fin 2 → ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative ((Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom (fun _ => ℤ) 0))

/-- On `T²`, the constant function `1` is not a section of the flat bundle with holonomy
`e^{n₀}`. -/
theorem one_not_mem_deformationComplex :
    (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 0)
      (1 : ℝ)) ∉ deformationComplex torus_contDiff torus_free torus_cocompact expAd holFirst 0 := by
  rintro ⟨-, h⟩
  have := congrArg (fun f => f ![]) (h (Multiplicative.ofAdd (Pi.single 0 1)) 0)
  simp [expAd, holFirst] at this
  exact (by rw [Ne, Real.exp_eq_one_iff]; norm_num : Real.exp 1 ≠ 1) this.symm

/-- On `T²`, `x ↦ e^{x₀}` is a flat section (a `0`-form) of the bundle with holonomy `e^{n₀}`. -/
theorem exp_mem_deformationComplex :
    (fun x : EuclideanSpace ℝ (Fin 2) => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Real.exp (x 0))) ∈
      deformationComplex torus_contDiff torus_free torus_cocompact expAd holFirst 0 := by
  refine ⟨(ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
    (ι := Fin 0) (F := ℝ)).contDiff.comp (Real.contDiff_exp.comp
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff), ?_⟩
  intro γ x
  ext
  simp [expAd, holFirst, torus_smul_apply, Real.exp_add]

/-- Test, degree `0`, on `T² = ℝ²/ℤ²` with trivial holonomy: the flat `0`-forms
(`d_A a = extDeriv a = 0`) of the deformation complex are exactly the constants `v ∈ 𝔤`, so
`H⁰(T²; 𝔤) = 𝔤`. -/
theorem deformationComplex_torus_flat_zero_iff {G 𝔤 : Type*} [Group G] [NormedAddCommGroup 𝔤]
    [NormedSpace ℝ 𝔤] (Ad : G →* (𝔤 →L[ℝ] 𝔤))
    (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] 𝔤) :
    (a ∈ deformationComplex torus_contDiff torus_free torus_cocompact Ad 1 0 ∧
      extDeriv a = 0) ↔
      ∃ v : 𝔤, a = fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) v := by
  have ha : a = fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (a x 0) := by
    funext x
    ext m
    simp [Subsingleton.elim m 0]
  constructor
  · rintro ⟨⟨hs, -⟩, hd⟩
    have hdiff : Differentiable ℝ fun x => a x 0 :=
      (hs.differentiable (by simp)).continuousAlternatingMap_apply_const 0
    have hf : ∀ x, fderiv ℝ (fun x => a x 0) x = 0 := fun x => by
      have h := congrFun hd x
      rw [ha, extDeriv_constOfIsEmpty] at h
      ext v
      simpa using congrArg (fun φ => φ ![v]) h
    refine ⟨a 0 0, funext fun x => ?_⟩
    ext m
    rw [Subsingleton.elim m 0]
    simpa using is_const_of_fderiv_eq_zero hdiff hf x 0
  · rintro ⟨v, rfl⟩
    refine ⟨⟨contDiff_const, fun γ x => ?_⟩, funext fun x => ?_⟩
    · ext m
      simp
    · rw [extDeriv_constOfIsEmpty (f := fun _ => v)]
      ext w
      simp

/-- On the circle with holonomy `e`, the constant `0`-form `1` is not flat. -/
theorem one_not_mem_circleDeformationComplex :
    (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ)) ∉
      circleDeformationComplex expAd (Multiplicative.ofAdd 1) 0 := by
  rintro ⟨-, h⟩
  have := congrArg (fun f => f ![]) (h 0)
  simp [expAd] at this
  exact (by rw [Ne, Real.exp_eq_one_iff]; norm_num : Real.exp 1 ≠ 1) this.symm

/-- On the circle with holonomy `e` (`ω(x + 1) = e ω(x)`), `x ↦ eˣ` is a flat `0`-form. -/
theorem exp_mem_circleDeformationComplex :
    (fun x : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (Real.exp x)) ∈
      circleDeformationComplex expAd (Multiplicative.ofAdd 1) 0 := by
  refine ⟨(ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := ℝ) (ι := Fin 0)
    (F := ℝ)).contDiff.comp Real.contDiff_exp, fun x => ?_⟩
  ext
  simp [expAd, Real.exp_add, mul_comm]

end FlatConnection

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] (IG : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup IG ∞ G] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] (IE : ModelWithCorners ℝ E' H')

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]
  (P : PrincipalBundle.{u} G X) [ChartedSpace H' P.E] [IsManifold IE ∞ P.E]

/-- `d_A η` of (3.1) vanishes as soon as one argument is vertical (it is the covariant, not the
plain, exterior derivative of `η`). -/
theorem deformationDifferential_vertical [CompactSpace X] [BoundarylessManifold (𝓡 2) X]
    (o : HQFT.ManifoldOrientation (𝓡 2) X)
    (hP : P.IsSmooth (𝓡 2) IG IE)
    (Θ : P.connections IG IE hP)
    (hflat : ∀ p v w, LieGroup.curvatureForm IG IE Θ.1 p v w = 0)
    {k : ℕ} (η : P.E → E' [⋀^Fin k]→L[ℝ] E) (p : P.E) (w : Fin (k + 1) → E') (i : Fin (k + 1))
    (ξ : GroupLieAlgebra IG G)
    (hw : w i = mfderiv IG IE (fun a : G ↦ MulOpposite.op a • p) 1 ξ) :
    P.deformationDifferential IG IE o hP Θ hflat η p w = 0 := by
  have hΘ : P.IsConnection IG IE hP Θ.1 := Θ.2
  unfold PrincipalBundle.deformationDifferential PrincipalBundle.covariantExtDeriv
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine ContinuousAlternatingMap.map_coord_zero _ i ?_
  rw [Function.comp_apply, hw]
  exact sub_eq_zero.2
    (congrArg (mfderiv IG IE (fun a : G ↦ MulOpposite.op a • p) 1) (hΘ.vertical p ξ)).symm

/-- A `0`-form of (3.1) restricts on each fibre `P_x` to a point of `(ad P)_x`: `Ω⁰_X(𝔤_P)` is the
space of sections of `𝔤_P`. -/
theorem deformationComplex_zero_mem_adjointFiber [CompactSpace X] [BoundarylessManifold (𝓡 2) X]
    (o : HQFT.ManifoldOrientation (𝓡 2) X)
    {η : P.E → E' [⋀^Fin 0]→L[ℝ] E} (hη : η ∈ P.deformationComplex IG IE o 0) (x : X) :
    (fun p : P.proj ⁻¹' {x} ↦ η p.1 0) ∈ P.adjointFiber IG x := fun g p ↦
  (congrArg (η (MulOpposite.op g • p.1)) (Subsingleton.elim _ _)).trans (hη.2.2 g p.1 0)

end Surface

section Curve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y]
  [IsManifold (𝓡 1) ∞ Y]
  (Q : PrincipalBundle.{u} G Y) [ChartedSpace H' Q.E] [IsManifold IE ∞ Q.E]

/-- `d_a f` of (3.32) vanishes on vertical vectors (it is the covariant derivative of `f`). -/
theorem boundaryDeformationDifferential_vertical [CompactSpace Y] [BoundarylessManifold (𝓡 1) Y]
    (o : HQFT.ManifoldOrientation (𝓡 1) Y)
    (hP : Q.IsSmooth (𝓡 1) IG IE)
    (Θ : Q.connections IG IE hP)
    (hflat : ∀ p v w, LieGroup.curvatureForm IG IE Θ.1 p v w = 0)
    (η : Q.E → E' [⋀^Fin 0]→L[ℝ] E) (p : Q.E) (ξ : GroupLieAlgebra IG G) :
    Q.boundaryDeformationDifferential IG IE o hP Θ hflat η p
      ![mfderiv IG IE (fun a : G ↦ MulOpposite.op a • p) 1 ξ] = 0 := by
  have hΘ : Q.IsConnection IG IE hP Θ.1 := Θ.2
  unfold PrincipalBundle.boundaryDeformationDifferential PrincipalBundle.covariantExtDeriv
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine ContinuousAlternatingMap.map_coord_zero _ 0 ?_
  rw [Function.comp_apply]
  exact sub_eq_zero.2
    (congrArg (mfderiv IG IE (fun a : G ↦ MulOpposite.op a • p) 1) (hΘ.vertical p ξ)).symm

/-- A `0`-form of (3.32) restricts on each fibre `Q_y` to a point of `(ad Q)_y`. -/
theorem boundaryDeformationComplex_zero_mem_adjointFiber [CompactSpace Y]
    [BoundarylessManifold (𝓡 1) Y]
    (o : HQFT.ManifoldOrientation (𝓡 1) Y)
    {η : Q.E → E' [⋀^Fin 0]→L[ℝ] E} (hη : η ∈ Q.boundaryDeformationComplex IG IE o 0) (y : Y) :
    (fun p : Q.proj ⁻¹' {y} ↦ η p.1 0) ∈ Q.adjointFiber IG y := fun g p ↦
  (congrArg (η (MulOpposite.op g • p.1)) (Subsingleton.elim _ _)).trans (hη.2.2 g p.1 0)

end Curve

end PrincipalBundle

section Ranks

/-- Test (stated, not proved), degree `0`, on the realisation `(deformationComplex,
deformationDifferential)`: for `G` commutative, `X` connected and `Θ` horizontal along a smooth
global section `s` (the trivial flat connection), `H⁰(X; ad P) = P.adjointCohomology … 0 ≅ 𝔤`. -/
def PrincipalBundle.DeformationComplexTestZero.{u₁, u₂, u₃, u₄, u₅, u₆, u₇} : Prop :=
  ∀ {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {H : Type u₂} [TopologicalSpace H] (IG : ModelWithCorners ℝ E H)
    {G : Type u₃} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup IG ∞ G]
    {E' : Type u₄} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type u₅} [TopologicalSpace H'] (IE : ModelWithCorners ℝ E' H')
    {X : Type u₆} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [BoundarylessManifold (𝓡 2) X] [ConnectedSpace X]
    (P : PrincipalBundle.{u₇} G X) [ChartedSpace H' P.E] [IsManifold IE ∞ P.E]
    (_o : HQFT.ManifoldOrientation (𝓡 2) X)
    (hP : P.IsSmooth (𝓡 2) IG IE)
    (Θ : P.connections IG IE hP)
    (hflat : ∀ p v w, LieGroup.curvatureForm IG IE Θ.1 p v w = 0),
    (∀ g h : G, g * h = h * g) →
    ∀ s : X → P.E, (∀ x, P.proj (s x) = x) → ContMDiff (𝓡 2) IE ∞ s →
    (∀ x v, Θ.1 (s x) (mfderiv (𝓡 2) IE s x v) = 0) →
    Nonempty (P.adjointCohomology IG IE hP Θ hflat 0 ≃ₗ[ℝ] GroupLieAlgebra IG G)

end Ranks

namespace Manifold

/-- A map `MTξ ∧ B₊ → Σ^k Y` (i.e. `Σ^{-k}MTξ ∧ B₊ → Y`) that is trivial at level `p` is trivial
on the image of `Σ MTξ_p` at level `p + 1`. -/
theorem GrassmannTower.ThomMap.app_succ_eq_pt {d : ℕ} {T : GrassmannTower.{0} d} {B : Type}
    [TopologicalSpace B] {Y : LoopSequence.{0} ⊤} {k : ℕ} (g : T.ThomMap B Y k) (p : ℕ)
    (h0 : ∀ x b, g.app p (x, b) = (Y.obj ⟨k + p, le_top⟩).pt) (x : (T.space p).right) (s : I)
    (b : B) : g.app (p + 1) ((T.structureMap p).right.hom (Quot.mk _ (x, s)), b) =
      (Y.obj ⟨k + (p + 1), le_top⟩).pt := by
  have hf : (Y.iso (k + p) le_top).hom.right.hom (Y.obj ⟨k + p, le_top⟩).pt =
      (loop.obj (Y.obj ⟨k + p + 1, le_top⟩)).pt :=
    ConcreteCategory.congr_hom (Under.w (Y.iso (k + p) le_top).hom) PUnit.unit
  rw [g.app_struct, h0, hf]
  rfl

/-- The constant map `MTξ ∧ B₊ → Σ^k Y` (i.e. `Σ^{-k}MTξ ∧ B₊ → Y`) to the basepoint. -/
def GrassmannTower.constThomMap {d : ℕ} (T : GrassmannTower.{0} d) (B : Type)
    [TopologicalSpace B] (Y : LoopSequence.{0} ⊤) (k : ℕ) : T.ThomMap B Y k where
  app p := ContinuousMap.const _ (Y.obj ⟨k + p, le_top⟩).pt
  app_base _ _ := rfl
  app_struct p _ s _ := by
    have hf : (Y.iso (k + p) le_top).hom.right.hom (Y.obj ⟨k + p, le_top⟩).pt =
        (loop.obj (Y.obj ⟨k + p + 1, le_top⟩)).pt :=
      ConcreteCategory.congr_hom (Under.w (Y.iso (k + p) le_top).hom) PUnit.unit
    simp only [ContinuousMap.const_apply]
    rw [hf]
    rfl

/-- Two maps `MTξ ∧ B₊ → Σ^k Y` with the same level maps are equal (the compatibility laws are
properties, not data). -/
theorem GrassmannTower.ThomMap.ext_app {d : ℕ} {T : GrassmannTower.{0} d} {B : Type}
    [TopologicalSpace B] {Y : LoopSequence.{0} ⊤} {k : ℕ} {g g' : T.ThomMap B Y k}
    (h : g.app = g'.app) : g = g' := by
  obtain ⟨app, _, _⟩ := g
  obtain ⟨app', _, _⟩ := g'
  cases h
  rfl

/-- A map `MTξ ∧ B₊ → Σ^k Y` (i.e. `Σ^{-k}MTξ ∧ B₊ → Y`) that is trivial at level `p + 1` is
trivial at level `p`: `Y_{k+p} ≅ ΩY_{k+p+1}` is a homeomorphism, and the loop `g_p(x, b)` is
`s ↦ g_{p+1}([x, s], b) = *`. -/
theorem GrassmannTower.ThomMap.app_eq_pt_of_succ {d : ℕ} {T : GrassmannTower.{0} d} {B : Type}
    [TopologicalSpace B] {Y : LoopSequence.{0} ⊤} {k : ℕ} (g : T.ThomMap B Y k) (p : ℕ)
    (h : ∀ z b, g.app (p + 1) (z, b) = (Y.obj ⟨k + (p + 1), le_top⟩).pt) :
    ∀ x b, g.app p (x, b) = (Y.obj ⟨k + p, le_top⟩).pt := by
  intro x b
  set e := Y.iso (k + p) le_top
  have hinv : ∀ y, e.inv.right.hom (e.hom.right.hom y) = y := fun y => by
    change ((e.hom ≫ e.inv).right).hom y = y
    rw [e.hom_inv_id]
    rfl
  have hf : e.hom.right.hom (Y.obj ⟨k + p, le_top⟩).pt =
      (loop.obj (Y.obj ⟨k + p + 1, le_top⟩)).pt :=
    ConcreteCategory.congr_hom (Under.w e.hom) PUnit.unit
  have hpath : e.hom.right.hom (g.app p (x, b)) = e.hom.right.hom (Y.obj ⟨k + p, le_top⟩).pt := by
    rw [hf]
    refine Path.ext (funext fun s => ?_)
    exact (g.app_struct p x s b).symm.trans (h _ b)
  rw [← hinv (g.app p (x, b)), hpath, hinv]

/-- Degenerate case: over the empty base there is exactly one map `MTξ ∧ ∅₊ = * → Σ^k Y`. -/
theorem GrassmannTower.ThomMap.subsingleton_empty {d : ℕ} (T : GrassmannTower.{0} d)
    (Y : LoopSequence.{0} ⊤) (k : ℕ) : Subsingleton (T.ThomMap Empty Y k) :=
  ⟨fun _ _ => GrassmannTower.ThomMap.ext_app (funext fun _ => ContinuousMap.ext fun x => x.2.elim)⟩

/-- The pullback `g ∘ (id × φ)` of `g : MTξ ∧ B₊ → Σ^k Y` (i.e. `Σ^{-k}MTξ ∧ B₊ → Y`)
along `φ : B' → B`. -/
def GrassmannTower.ThomMap.comapBase {d : ℕ} {T : GrassmannTower.{0} d} {B B' : Type}
    [TopologicalSpace B] [TopologicalSpace B'] {Y : LoopSequence.{0} ⊤} {k : ℕ}
    (g : T.ThomMap B Y k) (φ : C(B', B)) : T.ThomMap B' Y k where
  app p := (g.app p).comp ((ContinuousMap.id _).prodMap φ)
  app_base p b := g.app_base p (φ b)
  app_struct p x s b := g.app_struct p x s (φ b)

/-- The constant map to the basepoint is reduced at every `b₀`. -/
theorem GrassmannTower.constThomMap_isReduced {d : ℕ} (T : GrassmannTower.{0} d) {B : Type}
    [TopologicalSpace B] (Y : LoopSequence.{0} ⊤) (k : ℕ) (b₀ : B) :
    (T.constThomMap B Y k).IsReduced b₀ := fun _ _ => rfl

/-- Agreement: at level `0`, `levelMul` is the loop product `loopMul` of `ko₀`. -/
theorem KTheory.levelMul_zero_eq_loopMul (Y : LoopSequence.{0} ⊤) : levelMul Y 0 = loopMul Y :=
  rfl

/-- A reduced map is homotopic to itself relative to `b₀` (the constant homotopy). -/
theorem GrassmannTower.ThomMap.RelHomotopic.refl {d : ℕ} {T : GrassmannTower.{0} d} {B : Type}
    [TopologicalSpace B] {Y : LoopSequence.{0} ⊤} {k : ℕ} {b₀ : B} {g : T.ThomMap B Y k}
    (hg : g.IsReduced b₀) : GrassmannTower.ThomMap.RelHomotopic b₀ g g :=
  ⟨g.comapBase ⟨Prod.fst, continuous_fst⟩, fun p x _ => hg p x, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Over `BG = *` the reduced symbol is trivial: `σ̄ = *` at every level. -/
theorem GrassmannTower.ThomMap.Reduction.bar_point {d : ℕ} {T : GrassmannTower.{0} d}
    {Y : LoopSequence.{0} ⊤} {sym : T.ThomMap Unit Y 0} (r : sym.Reduction ()) (p : ℕ) :
    r.bar.app p = ContinuousMap.const _ (Y.obj ⟨0 + p, le_top⟩).pt :=
  ContinuousMap.ext fun ⟨x, ⟨⟩⟩ => r.isReduced p x

/-- Non-vacuity: the constant `σ = *` has the reduction `σ̄ = *`, for every tower, base, Ω-spectrum
and `b₀` (`* + * = *` because the structure isomorphisms are based and `refl · refl = refl`). -/
theorem GrassmannTower.ThomMap.Reduction.nonempty_const {d : ℕ} (T : GrassmannTower.{0} d)
    (B : Type) [TopologicalSpace B] (Y : LoopSequence.{0} ⊤) (b₀ : B) :
    Nonempty ((T.constThomMap B Y 0).Reduction b₀) := by
  refine ⟨⟨T.constThomMap B Y 0, T.constThomMap_isReduced Y 0 b₀, fun p => ?_⟩⟩
  have hf : (Y.iso (0 + p) le_top).hom.right.hom (Y.obj ⟨0 + p, le_top⟩).pt =
      (loop.obj (Y.obj ⟨0 + p + 1, le_top⟩)).pt :=
    ConcreteCategory.congr_hom (Under.w (Y.iso (0 + p) le_top).hom) PUnit.unit
  have hg : (Y.iso (0 + p) le_top).inv.right.hom (loop.obj (Y.obj ⟨0 + p + 1, le_top⟩)).pt =
      (Y.obj ⟨0 + p, le_top⟩).pt :=
    ConcreteCategory.congr_hom (Under.w (Y.iso (0 + p) le_top).inv) PUnit.unit
  convert ContinuousMap.Homotopic.refl _ using 1
  ext x
  change (Y.iso (0 + p) le_top).inv.right.hom
    (((Y.iso (0 + p) le_top).hom.right.hom (Y.obj ⟨0 + p, le_top⟩).pt).trans
      ((Y.iso (0 + p) le_top).hom.right.hom (Y.obj ⟨0 + p, le_top⟩).pt)) = _
  rw [hf]
  exact (congrArg _ Path.refl_trans_refl).trans hg

end Manifold

namespace OrientationSanity

section LoopFamily

variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] {x : X}

/-- The pointwise product `z ↦ a z · b z` of two families of loops at `x`. -/
def loopFamMul (a b : C(Z, Path x x)) : C(Z, Path x x) :=
  ⟨fun z => (a z).trans (b z), a.continuous.path_trans b.continuous⟩

/-- The pointwise inverse `z ↦ (a z)⁻¹` of a family of loops at `x`. -/
def loopFamInv (a : C(Z, Path x x)) : C(Z, Path x x) :=
  ⟨fun z => (a z).symm, Path.continuous_symm.comp a.continuous⟩

/-- The family `z ↦ A z ∘ θ(s, ·)` of loops at `x`, reparametrised at time `s`. -/
def loopFamReparam (A : C(Z, Path x x)) (θ : C(I × I, I)) (h0 : ∀ s, θ (s, 0) = 0)
    (h1 : ∀ s, θ (s, 1) = 0 ∨ θ (s, 1) = 1) (s : I) : C(Z, Path x x) where
  toFun z :=
    { toFun := fun t => A z (θ (s, t))
      continuous_toFun := by fun_prop
      source' := by simp [h0]
      target' := by rcases h1 s with h | h <;> simp [h] }
  continuous_toFun := Path.continuous_uncurry_iff.mp (by
    change Continuous fun q : Z × I => A q.1 (θ (s, q.2))
    fun_prop)

/-- The reparametrised families at times `0` and `1` are homotopic. -/
theorem loopFamReparam_homotopic (A : C(Z, Path x x)) (θ : C(I × I, I))
    (h0 : ∀ s, θ (s, 0) = 0) (h1 : ∀ s, θ (s, 1) = 0 ∨ θ (s, 1) = 1) :
    (OrientationSanity.loopFamReparam A θ h0 h1 0).Homotopic
      (OrientationSanity.loopFamReparam A θ h0 h1 1) :=
  ⟨{ toFun := fun q => OrientationSanity.loopFamReparam A θ h0 h1 q.1 q.2
     continuous_toFun := Path.continuous_uncurry_iff.mp (by
       change Continuous fun q : (I × Z) × I => A q.1.2 (θ (q.1.1, q.2))
       fun_prop)
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

/-- The pointwise product respects homotopy in each factor. -/
theorem loopFamMul_congr {a a' b b' : C(Z, Path x x)} (ha : a.Homotopic a')
    (hb : b.Homotopic b') :
    (OrientationSanity.loopFamMul a b).Homotopic (OrientationSanity.loopFamMul a' b') := by
  obtain ⟨F⟩ := ha
  obtain ⟨G⟩ := hb
  exact ⟨{ toFun := fun q => (F q).trans (G q)
           continuous_toFun := F.continuous.path_trans G.continuous
           map_zero_left := fun z => by simp [OrientationSanity.loopFamMul]
           map_one_left := fun z => by simp [OrientationSanity.loopFamMul] }⟩

/-- The straight-line homotopy in `I` from `f` to the identity. -/
def lineToId (f : C(I, I)) : C(I × I, I) where
  toFun q := ⟨(1 - (q.1 : ℝ)) * f q.2 + q.1 * q.2, by
    have := q.1.2; have := q.2.2; have := (f q.2).2
    simp only [Set.mem_Icc] at *
    constructor <;> nlinarith⟩
  continuous_toFun := by fun_prop

/-- The pointwise product is associative up to homotopy. -/
theorem loopFamMul_assoc (a b c : C(Z, Path x x)) :
    (OrientationSanity.loopFamMul (OrientationSanity.loopFamMul a b) c).Homotopic
      (OrientationSanity.loopFamMul a (OrientationSanity.loopFamMul b c)) := by
  let f : C(I, I) := ⟨fun t => ⟨Path.Homotopy.transAssocReparamAux t,
    Path.Homotopy.transAssocReparamAux_mem_I t⟩, by fun_prop⟩
  let A := OrientationSanity.loopFamMul a (OrientationSanity.loopFamMul b c)
  have h0 : ∀ s, OrientationSanity.lineToId f (s, 0) = 0 := fun s => Subtype.ext (by
    simp [OrientationSanity.lineToId, f, Path.Homotopy.transAssocReparamAux_zero])
  have h1 : ∀ s, OrientationSanity.lineToId f (s, 1) = 0 ∨
      OrientationSanity.lineToId f (s, 1) = 1 := fun s => Or.inr
    (Subtype.ext (by simp [OrientationSanity.lineToId, f, Path.Homotopy.transAssocReparamAux_one]))
  have e0 : OrientationSanity.loopFamReparam A (OrientationSanity.lineToId f) h0 h1 0 =
      OrientationSanity.loopFamMul (OrientationSanity.loopFamMul a b) c := by
    ext z t
    change (a z).trans ((b z).trans (c z)) (OrientationSanity.lineToId f (0, t)) = _
    rw [show OrientationSanity.loopFamMul (OrientationSanity.loopFamMul a b) c z =
      ((a z).trans (b z)).trans (c z) from rfl, Path.Homotopy.trans_assoc_reparam]
    exact congrArg _ (Subtype.ext (by simp [OrientationSanity.lineToId, f]))
  have e1 : OrientationSanity.loopFamReparam A (OrientationSanity.lineToId f) h0 h1 1 = A := by
    ext z t
    exact congrArg (A z) (Subtype.ext (by simp [OrientationSanity.lineToId]))
  have key := OrientationSanity.loopFamReparam_homotopic A (OrientationSanity.lineToId f) h0 h1
  rwa [e0, e1] at key

/-- The constant loop is a right unit up to homotopy. -/
theorem loopFamMul_refl (a : C(Z, Path x x)) :
    (OrientationSanity.loopFamMul a (ContinuousMap.const Z (Path.refl x))).Homotopic a := by
  let f : C(I, I) := ⟨fun t => ⟨Path.Homotopy.transReflReparamAux t,
    Path.Homotopy.transReflReparamAux_mem_I t⟩, by fun_prop⟩
  have h0 : ∀ s, OrientationSanity.lineToId f (s, 0) = 0 := fun s => Subtype.ext (by
    simp [OrientationSanity.lineToId, f, Path.Homotopy.transReflReparamAux_zero])
  have h1 : ∀ s, OrientationSanity.lineToId f (s, 1) = 0 ∨
      OrientationSanity.lineToId f (s, 1) = 1 := fun s => Or.inr
    (Subtype.ext (by simp [OrientationSanity.lineToId, f, Path.Homotopy.transReflReparamAux_one]))
  have e0 : OrientationSanity.loopFamReparam a (OrientationSanity.lineToId f) h0 h1 0 =
      OrientationSanity.loopFamMul a (ContinuousMap.const Z (Path.refl x)) := by
    ext z t
    change a z (OrientationSanity.lineToId f (0, t)) = ((a z).trans (Path.refl x)) t
    rw [Path.Homotopy.trans_refl_reparam]
    exact congrArg _ (Subtype.ext (by simp [OrientationSanity.lineToId, f]))
  have e1 : OrientationSanity.loopFamReparam a (OrientationSanity.lineToId f) h0 h1 1 = a := by
    ext z t
    exact congrArg (a z) (Subtype.ext (by simp [OrientationSanity.lineToId]))
  have key := OrientationSanity.loopFamReparam_homotopic a (OrientationSanity.lineToId f) h0 h1
  rwa [e0, e1] at key

/-- `a · a⁻¹` is homotopic to the constant loop. -/
theorem loopFamMul_inv (a : C(Z, Path x x)) :
    (ContinuousMap.const Z (Path.refl x)).Homotopic
      (OrientationSanity.loopFamMul a (OrientationSanity.loopFamInv a)) := by
  let θ : C(I × I, I) := ⟨fun q => ⟨Path.Homotopy.reflTransSymmAux q,
    Path.Homotopy.reflTransSymmAux_mem_I q⟩, by fun_prop⟩
  have h0 : ∀ s, θ (s, 0) = 0 := fun s => Subtype.ext (by
    simp [θ, Path.Homotopy.reflTransSymmAux])
  have h1 : ∀ s, θ (s, 1) = 0 ∨ θ (s, 1) = 1 := fun s => Or.inl (Subtype.ext (by
    norm_num [θ, Path.Homotopy.reflTransSymmAux]))
  have e0 : OrientationSanity.loopFamReparam a θ h0 h1 0 =
      ContinuousMap.const Z (Path.refl x) := by
    ext z t
    change a z (θ (0, t)) = x
    rw [show θ (0, t) = 0 from Subtype.ext (by simp [θ, Path.Homotopy.reflTransSymmAux])]
    exact (a z).source
  have e1 : OrientationSanity.loopFamReparam a θ h0 h1 1 =
      OrientationSanity.loopFamMul a (OrientationSanity.loopFamInv a) := by
    ext z t
    exact (Path.Homotopy.reflTransSymm (a z)).apply_one t
  have key := OrientationSanity.loopFamReparam_homotopic a θ h0 h1
  rwa [e0, e1] at key

end LoopFamily

end OrientationSanity

namespace Manifold

/-- Uniqueness of the reduced symbol up to levelwise homotopy: any two reductions of `σ` at `b₀`
have homotopic level maps (cancel `σ|_{b₀}` in the group-like H-space `Y_p ≅ ΩY_{p+1}`). -/
theorem GrassmannTower.ThomMap.Reduction.bar_homotopic {d : ℕ} {T : GrassmannTower.{0} d}
    {B : Type} [TopologicalSpace B] {Y : LoopSequence.{0} ⊤} {sym : T.ThomMap B Y 0} {b₀ : B}
    (r r' : sym.Reduction b₀) (p : ℕ) : (r.bar.app p).Homotopic (r'.bar.app p) := by
  let e := Y.iso (0 + p) le_top
  let φ : C((Y.obj ⟨0 + p, le_top⟩).right,
      Path (Y.obj ⟨0 + p + 1, le_top⟩).pt (Y.obj ⟨0 + p + 1, le_top⟩).pt) := e.hom.right.hom
  let ψ : C(Path (Y.obj ⟨0 + p + 1, le_top⟩).pt (Y.obj ⟨0 + p + 1, le_top⟩).pt,
      (Y.obj ⟨0 + p, le_top⟩).right) := e.inv.right.hom
  have hψφ : ψ.comp φ = ContinuousMap.id _ := by
    ext y
    change ((e.hom ≫ e.inv).right).hom y = y
    rw [e.hom_inv_id]
    rfl
  have hφψ : φ.comp ψ = ContinuousMap.id _ := by
    ext γ t
    have h : ((e.inv ≫ e.hom).right).hom γ = γ := by
      rw [e.inv_hom_id]
      rfl
    exact congrArg (fun q => (show Path (Y.obj ⟨0 + p + 1, le_top⟩).pt
      (Y.obj ⟨0 + p + 1, le_top⟩).pt from q) t) h
  let S := sym.app p
  let c := φ.comp (S.comp ((ContinuousMap.id _).prodMap (ContinuousMap.const B b₀)))
  have key : ∀ rr : sym.Reduction b₀, (φ.comp (rr.bar.app p)).Homotopic
      (OrientationSanity.loopFamMul (φ.comp S) (OrientationSanity.loopFamInv c)) := by
    intro rr
    have hs : (OrientationSanity.loopFamMul (φ.comp (rr.bar.app p)) c).Homotopic
        (φ.comp S) := by
      have h := (ContinuousMap.Homotopic.refl φ).comp (rr.split p)
      have h' : φ.comp ((levelMul Y (0 + p)).comp ((rr.bar.app p).prodMk
          (S.comp ((ContinuousMap.id _).prodMap (ContinuousMap.const B b₀))))) =
          OrientationSanity.loopFamMul (φ.comp (rr.bar.app p)) c := by
        change (φ.comp ψ).comp (OrientationSanity.loopFamMul (φ.comp (rr.bar.app p)) c) = _
        rw [hφψ]
        rfl
      rw [h'] at h
      exact h.symm
    exact ((OrientationSanity.loopFamMul_refl _).symm.trans
      (OrientationSanity.loopFamMul_congr (ContinuousMap.Homotopic.refl _)
        (OrientationSanity.loopFamMul_inv c))).trans
      ((OrientationSanity.loopFamMul_assoc _ _ _).symm.trans
        (OrientationSanity.loopFamMul_congr hs (ContinuousMap.Homotopic.refl _)))
  have h := (ContinuousMap.Homotopic.refl ψ).comp ((key r).trans (key r').symm)
  rwa [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, hψφ, ContinuousMap.id_comp,
    ContinuousMap.id_comp] at h

end Manifold

namespace ComplementaryLemmas

/-! ### Copies of pullbacks in trivial bundles -/

section PullbackCopy

variable {K X : Type} [TopologicalSpace K] [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Two copies of a pullback are isomorphic. -/
theorem IsPullbackCopy.isomorphic {V : EmbeddedBundle K ι} {W : EmbeddedBundle K κ} {g : C(K, X)}
    (hV : IsPullbackCopy V g F E) (hW : IsPullbackCopy W g F E) : V.Isomorphic W :=
  GaussMap.isomorphic_of_vectorBundleIso hV.some hW.some

/-- A copy of a pullback pulls back to a copy of the further pullback. -/
theorem IsPullbackCopy.pullback {K' : Type} [TopologicalSpace K'] {V : EmbeddedBundle K ι}
    {g : C(K, X)} (hV : IsPullbackCopy V g F E) (h : C(K', K)) :
    IsPullbackCopy (V.pullback h) (g.comp h) F E := by
  obtain ⟨e⟩ := hV
  let L (v : TotalSpace F (g.comp h *ᵖ E)) : TotalSpace F (g *ᵖ E) := ⟨h v.proj, v.snd⟩
  have hL : Continuous L := (inducing_pullbackTotalSpaceEmbedding F E g).continuous_iff.2
    ((h.continuous.comp (Pullback.continuous_proj F E (g.comp h))).prodMk
      (Pullback.continuous_lift F E (g.comp h)))
  let S (k : K) : Submodule ℝ (Trivial K (ι → ℝ) k) := LinearMap.range (V.proj k).mulVecLin
  let S' (k : K') : Submodule ℝ (Trivial K' (ι → ℝ) k) := S (h k)
  let M (w : TotalSpace (ι → ℝ) (VectorSubbundle.Fiber (ι → ℝ) S')) :
    TotalSpace (ι → ℝ) (VectorSubbundle.Fiber (ι → ℝ) S) := ⟨h w.proj, w.snd⟩
  have hS' := (GaussMap.isInducing_subbundle S').continuous
  have hM : Continuous M := (GaussMap.isInducing_subbundle S).continuous_iff.2
    ((h.continuous.comp (continuous_fst.comp hS')).prodMk (continuous_snd.comp hS'))
  refine ⟨⟨fun k => e.fiberEquiv (h k), ?_, ?_⟩⟩
  · exact (GaussMap.isInducing_subbundle S').continuous_iff.2
      ((Pullback.continuous_proj F E (g.comp h)).prodMk (continuous_snd.comp
        ((GaussMap.isInducing_subbundle S).continuous.comp (e.continuous_toFun.comp hL))))
  · exact (inducing_pullbackTotalSpaceEmbedding F E (g.comp h)).continuous_iff.2
      ((continuous_fst.comp hS').prodMk ((Pullback.continuous_lift F E g).comp
        (e.continuous_invFun.comp hM)))

/-- Over a compact Hausdorff space all copies of a pullback have one class. -/
theorem IsPullbackCopy.classify_homotopic {Pic : PicardModel} (tw : Pic.TwistingMap)
    [CompactSpace K] [T2Space K] {V : EmbeddedBundle K ι} {W : EmbeddedBundle K κ} {g : C(K, X)}
    (hV : IsPullbackCopy V g F E) (hW : IsPullbackCopy W g F E) :
    (tw.classify V).Homotopic (tw.classify W) :=
  (tw.classify_homotopic_iff V W).2
    (DonovanKaroubiSanity.stablyIsomorphic_of_isomorphic (hV.isomorphic hW))

end PullbackCopy

section VectorBundle

variable {K X : Type} [TopologicalSpace K] [TopologicalSpace X] (F : Type*) [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Over a compact Hausdorff space every pullback of a vector bundle has a copy in a trivial bundle
of finite rank. -/
theorem exists_isPullbackCopy [CompactSpace K] [T2Space K] (E : X → Type*)
    [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] (g : C(K, X)) :
    ∃ (ι : Type) (_ : Fintype ι) (V : EmbeddedBundle K ι), IsPullbackCopy V g F E :=
  GaussMap.exists_embeddedBundle F (g *ᵖ E)

/-- The trivial bundle `ℝⁿ` is a copy of the pullbacks of trivial bundles of rank `n`. -/
theorem isPullbackCopy_trivial (g : C(K, X)) :
    IsPullbackCopy (.trivial K (Fin (Module.finrank ℝ F))) g F (Trivial X F) := by
  refine GaussMap.nonempty_vectorBundleIso (E := g *ᵖ (Trivial X F))
    (φ := fun _ => (Module.finBasis ℝ F).equivFun.toLinearMap)
    (fun _ => (Module.finBasis ℝ F).equivFun.injective) ?_ fun k => ?_
  · exact (Module.finBasis ℝ F).equivFun.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_snd.comp ((Trivial.isInducing_toProd X F).continuous.comp
        (Pullback.continuous_lift F (Trivial X F) g)))
  · exact (LinearEquiv.range _).trans (LinearMap.range_eq_top.2 fun v =>
      ⟨v, one_mulVec v⟩).symm

/-- The pullback of a vector bundle along a constant map is trivial. -/
theorem isPullbackCopy_const (E : X → Type*) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (x : X) :
    IsPullbackCopy (.trivial K (Fin (Module.finrank ℝ F))) (.const K x) F E := by
  let t := trivializationAt F E x
  have hx : x ∈ t.baseSet := mem_baseSet_trivializationAt F E x
  refine GaussMap.nonempty_vectorBundleIso (E := (ContinuousMap.const K x) *ᵖ E)
    (φ := fun _ => (Module.finBasis ℝ F).equivFun.toLinearMap ∘ₗ
      (t.continuousLinearEquivAt ℝ x hx).toLinearEquiv.toLinearMap)
    (fun _ => (Module.finBasis ℝ F).equivFun.injective.comp
      (t.continuousLinearEquivAt ℝ x hx).injective) ?_ fun k => ?_
  · refine (Module.finBasis ℝ F).equivFun.toLinearMap.continuous_of_finiteDimensional.comp ?_
    have h : Continuous fun v : TotalSpace F ((ContinuousMap.const K x) *ᵖ E) =>
        t (Pullback.lift _ v) :=
      t.continuousOn.comp_continuous (Pullback.continuous_lift F E (ContinuousMap.const K x))
        fun v => t.mem_source.2 hx
    exact h.snd
  · refine Eq.trans (LinearMap.range_eq_top.2 ?_) (LinearMap.range_eq_top.2 fun v =>
      ⟨v, one_mulVec v⟩).symm
    exact (Module.finBasis ℝ F).equivFun.surjective.comp
      (t.continuousLinearEquivAt ℝ x hx).surjective

end VectorBundle

/-! ### The reduced adjoint classifier -/

section LoopProduct

variable {Z : Type} [TopologicalSpace Z] (Y : LoopSequence.{0} ⊤)

/-- The identification `Y₀ ≅ ΩY₁`, backwards. -/
def loopZeroInv : C(Path (Y.obj ⟨1, le_top⟩).pt (Y.obj ⟨1, le_top⟩).pt, (zeroSpace Y).right) :=
  (Y.iso 0 le_top).inv.right.hom

theorem loopZero_comp_loopZeroInv : (loopZero Y).comp (loopZeroInv Y) = .id _ := by
  ext γ t
  have h : (((Y.iso 0 le_top).inv ≫ (Y.iso 0 le_top).hom).right).hom γ = γ := by
    rw [Iso.inv_hom_id]
    rfl
  exact congrArg (fun q => (show Path _ _ from q) t) h

theorem loopZeroInv_comp_loopZero : (loopZeroInv Y).comp (loopZero Y) = .id _ :=
  ContinuousMap.ext fun y => DonovanKaroubiSanity.iso_inv_hom_apply Y y

/-- Maps to `Y₀` are homotopic if their families of loops are. -/
theorem homotopic_of_loopZero {a b : C(Z, (zeroSpace Y).right)}
    (h : ((loopZero Y).comp a).Homotopic ((loopZero Y).comp b)) : a.Homotopic b := by
  have h' := (ContinuousMap.Homotopic.refl (loopZeroInv Y)).comp h
  rwa [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, loopZeroInv_comp_loopZero] at h'

/-- The loop product is the product of the loops. -/
theorem loopZero_comp_loopMul (a b : C(Z, (zeroSpace Y).right)) :
    (loopZero Y).comp ((loopMul Y).comp (a.prodMk b)) =
      OrientationSanity.loopFamMul ((loopZero Y).comp a) ((loopZero Y).comp b) := by
  change ((loopZero Y).comp (loopZeroInv Y)).comp
    (OrientationSanity.loopFamMul ((loopZero Y).comp a) ((loopZero Y).comp b)) = _
  rw [loopZero_comp_loopZeroInv]
  rfl

/-- In the loop product a factor can be cancelled up to homotopy. -/
theorem loopMul_right_cancel {a a' c : C(Z, (zeroSpace Y).right)}
    (h : ((loopMul Y).comp (a.prodMk c)).Homotopic ((loopMul Y).comp (a'.prodMk c))) :
    a.Homotopic a' := by
  have hcancel (x : C(Z, (zeroSpace Y).right)) : ((loopZero Y).comp x).Homotopic
      (OrientationSanity.loopFamMul ((loopZero Y).comp ((loopMul Y).comp (x.prodMk c)))
        (OrientationSanity.loopFamInv ((loopZero Y).comp c))) := by
    rw [loopZero_comp_loopMul]
    exact ((OrientationSanity.loopFamMul_refl _).symm.trans (OrientationSanity.loopFamMul_congr
      (.refl _) (OrientationSanity.loopFamMul_inv ((loopZero Y).comp c)))).trans
        (OrientationSanity.loopFamMul_assoc _ _ _).symm
  exact homotopic_of_loopZero Y (((hcancel a).trans (OrientationSanity.loopFamMul_congr
    ((ContinuousMap.Homotopic.refl _).comp h) (.refl _))).trans (hcancel a').symm)

/-- In the loop product one can divide up to homotopy. -/
theorem exists_loopMul_homotopic (b c : C(Z, (zeroSpace Y).right)) :
    ∃ a : C(Z, (zeroSpace Y).right), ((loopMul Y).comp (a.prodMk c)).Homotopic b := by
  let c' := OrientationSanity.loopFamInv ((loopZero Y).comp c)
  refine ⟨(loopZeroInv Y).comp (OrientationSanity.loopFamMul ((loopZero Y).comp b) c'),
    homotopic_of_loopZero Y ?_⟩
  rw [loopZero_comp_loopMul, ← ContinuousMap.comp_assoc, loopZero_comp_loopZeroInv]
  have hc : OrientationSanity.loopFamInv c' = (loopZero Y).comp c :=
    ContinuousMap.ext fun z => Path.symm_symm _
  have h := OrientationSanity.loopFamMul_inv c'
  rw [hc] at h
  exact ((OrientationSanity.loopFamMul_assoc _ _ _).trans
    (OrientationSanity.loopFamMul_congr (.refl _) h.symm)).trans
      (OrientationSanity.loopFamMul_refl _)

end LoopProduct

section Classifier

variable {Pic : PicardModel} (tw : Pic.TwistingMap) {S BG : Type} [TopologicalSpace S]
  [TopologicalSpace BG] {b₀ : BG} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ad : BG → Type*} [∀ b, AddCommMonoid (ad b)] [∀ b, Module ℝ (ad b)]
  [∀ b, TopologicalSpace (ad b)] [TopologicalSpace (TotalSpace F ad)] [FiberBundle F ad]
  [VectorBundle ℝ F ad]

/-- Over a one-point space there is only one map `S₊ ∧ B → Y`. -/
theorem subsingleton_halfSmashMap (S : Type) [TopologicalSpace S] (Y : PointedTopCat.{0}) :
    Subsingleton (HalfSmashMap S () Y) :=
  ⟨fun f g => Subtype.ext (ContinuousMap.ext fun ⟨s, ⟨⟩⟩ => (f.2 s).trans (g.2 s).symm)⟩

variable (S b₀) in
/-- The constant map `S₊ ∧ B → Y`. -/
def constHalfSmashMap (Y : PointedTopCat.{0}) : HalfSmashMap S b₀ Y :=
  ⟨.const (S × BG) Y.pt, fun _ => rfl⟩

variable (S b₀ F) in
/-- The constant map is the classifier of a trivial bundle. So for a torus `G`, whose adjoint
representation is trivial, `σ̄'` is null. -/
theorem isReducedAdjointClassifier_const :
    tw.IsReducedAdjointClassifier F (Trivial BG F) (constHalfSmashMap S b₀ (zeroSpace tw.ko)) := by
  intro K _ _ _ g ι _ V hV
  refine .trans ?_ ((isPullbackCopy_trivial F (ContinuousMap.snd.comp g)).classify_homotopic tw hV)
  exact (DonovanKaroubiSanity.loopMul_unit_left tw.ko).comp
    (.refl (tw.classify (.trivial K (Fin (Module.finrank ℝ F)))))

/-- On compact Hausdorff spaces the classifier is unique up to homotopy. -/
theorem IsReducedAdjointClassifier.comp_homotopic {f f' : HalfSmashMap S b₀ (zeroSpace tw.ko)}
    (hf : tw.IsReducedAdjointClassifier F ad f) (hf' : tw.IsReducedAdjointClassifier F ad f')
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : C(K, S × BG)) :
    (f.1.comp g).Homotopic (f'.1.comp g) := by
  obtain ⟨ι, _, V, hV⟩ := exists_isPullbackCopy F ad (ContinuousMap.snd.comp g)
  exact loopMul_right_cancel tw.ko ((hf K g ι V hV).trans (hf' K g ι V hV).symm)

/-- If `ad` has a copy `V` in a trivial bundle over `BG` itself, and `S` and `BG` are compact and
Hausdorff, then a classifier is a map that adds up with the class of `ℝⁿ` to that of `V`. -/
theorem isReducedAdjointClassifier_iff [CompactSpace S] [T2Space S] [CompactSpace BG] [T2Space BG]
    {ι : Type} [Fintype ι] {V : EmbeddedBundle BG ι} (hV : IsPullbackCopy V (.id BG) F ad)
    {f : HalfSmashMap S b₀ (zeroSpace tw.ko)} :
    tw.IsReducedAdjointClassifier F ad f ↔
      ((loopMul tw.ko).comp (f.1.prodMk (tw.classify
        (.trivial (S × BG) (Fin (Module.finrank ℝ F)))))).Homotopic
          (tw.classify (V.pullback .snd)) := by
  refine ⟨fun h => h _ (.id _) ι _ (hV.pullback .snd), ?_⟩
  intro h K _ _ _ g κ _ W hW
  have hV' : IsPullbackCopy ((V.pullback .snd).pullback g) (ContinuousMap.snd.comp g) F ad :=
    (hV.pullback .snd).pullback g
  refine .trans ?_ (((tw.classify_pullback _ g).symm).trans (hV'.classify_homotopic tw hW))
  refine .trans ?_ (h.comp (.refl g))
  exact (ContinuousMap.Homotopic.refl (loopMul tw.ko)).comp
    ((ContinuousMap.Homotopic.refl (f.1.comp g)).prodMk (tw.classify_pullback
      (.trivial (S × BG) (Fin (Module.finrank ℝ F))) g))


variable (S F) in
/-- Classifiers exist if the space `BG` is the union of an increasing sequence of compact subspaces,
each a cofibration into the next, with the weak topology, and the base point is nondegenerate.
Classifying spaces of compact Lie groups are of this kind, the stages being compact manifolds. -/
theorem exists_isReducedAdjointClassifier [T2Space BG] (ad : BG → Type*)
    [∀ b, AddCommMonoid (ad b)] [∀ b, Module ℝ (ad b)] [∀ b, TopologicalSpace (ad b)]
    [TopologicalSpace (TotalSpace F ad)] [FiberBundle F ad] [VectorBundle ℝ F ad] {B : ℕ → Set BG}
    (hB : Monotone B) (hU : ∀ x, ∃ n, x ∈ B n)
    (hO : ∀ U : Set BG, (∀ n, IsOpen ((↑) ⁻¹' U : Set (B n))) → IsOpen U)
    (hK : ∀ n, IsCompact (B n)) (hcof : ∀ n, (Stages.incl hB n).IsHCofibration) {b : B 0}
    (hb : IsWellPointed b) :
    ∃ f : HalfSmashMap S b.1 (zeroSpace tw.ko), tw.IsReducedAdjointClassifier F ad f := by
  have (n : ℕ) : CompactSpace (B n) := isCompact_iff_compactSpace.1 (hK n)
  let val (n : ℕ) : C(B n, BG) := ⟨_, continuous_subtype_val⟩
  choose ι hι V hV using fun n => exists_isPullbackCopy F ad (val n)
  choose h hh using fun n => exists_loopMul_homotopic tw.ko (tw.classify (V n))
    (tw.classify (.trivial (B n) (Fin (Module.finrank ℝ F))))
  have hres {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {n : ℕ} (k : C(K, B n))
      {κ : Type} [Fintype κ] {W : EmbeddedBundle K κ}
      (hW : IsPullbackCopy W ((val n).comp k) F ad) :
      ((loopMul tw.ko).comp (((h n).comp k).prodMk
        (tw.classify (.trivial K (Fin (Module.finrank ℝ F)))))).Homotopic (tw.classify W) := by
    refine .trans ?_ ((tw.classify_pullback (V n) k).symm.trans
      (((hV n).pullback k).classify_homotopic tw hW))
    refine .trans ?_ ((hh n).comp (.refl k))
    exact (ContinuousMap.Homotopic.refl (loopMul tw.ko)).comp ((ContinuousMap.Homotopic.refl
      ((h n).comp k)).prodMk (tw.classify_pullback (.trivial (B n) (Fin (Module.finrank ℝ F))) k))
  have hstep (n : ℕ) : ((h (n + 1)).comp (Stages.incl hB n)).Homotopic (h n) :=
    loopMul_right_cancel tw.ko ((hres (Stages.incl hB n) (hV n)).trans (hh n).symm)
  have hy : Joined (h 0 b) (zeroSpace tw.ko).pt := by
    have h₁ := hres (.const Unit b) (isPullbackCopy_const F ad b.1)
    have h₂ := (DonovanKaroubiSanity.loopMul_unit_left tw.ko).comp
      (.refl (tw.classify (.trivial Unit (Fin (Module.finrank ℝ F)))))
    exact ⟨(loopMul_right_cancel tw.ko (a' := .const Unit (zeroSpace tw.ko).pt)
      (h₁.trans h₂.symm)).some.evalAt ()⟩
  obtain ⟨f, hfb, hf⟩ := Stages.exists_map hB hU hO hcof h hstep hb hy
  refine ⟨⟨f.comp .snd, fun _ => hfb⟩, fun K _ _ _ g κ _ W hW => ?_⟩
  obtain ⟨n, hn⟩ := Stages.exists_subset hB hU hO
    (isCompact_range (ContinuousMap.snd.comp g).continuous)
  let k : C(K, B n) := ⟨fun x => ⟨(g x).2, hn ⟨x, rfl⟩⟩, by fun_prop⟩
  refine .trans ?_ (hres k hW)
  exact (ContinuousMap.Homotopic.refl (loopMul tw.ko)).comp
    (((hf n).comp (.refl k)).prodMk (.refl _))

end Classifier

/-- The class of the bundle `ad` itself is no classifier: the class of `ℝⁿ` has to be subtracted.
Here `BG` is a point and `ad` is `ℝ`. -/
theorem not_homotopic_classify {Pic : PicardModel} (tw : Pic.TwistingMap)
    (f : HalfSmashMap Unit () (zeroSpace tw.ko)) :
    tw.IsReducedAdjointClassifier ℝ (Trivial Unit ℝ) f ∧
      ¬ f.1.Homotopic (tw.classify (.trivial (Unit × Unit) (Fin 1))) := by
  obtain rfl := (subsingleton_halfSmashMap Unit (zeroSpace tw.ko)).elim f (constHalfSmashMap _ _ _)
  refine ⟨isReducedAdjointClassifier_const tw Unit () ℝ, fun h => ?_⟩
  have hn := (tw.classify_null_iff (.trivial (Unit × Unit) (Fin 1))).1 h.symm
  exact one_ne_zero (congrFun (congrFun (DFunLike.congr_fun hn ((), ())) 0) 0)

section UniversalLine

open DonovanKaroubiSanity

/-- The squaring map of the circle. -/
def circleSquare : C(UnitCircle, UnitCircle) where
  toFun w := ⟨(w : ℂ) ^ 2, by
    rw [mem_sphere_zero_iff_norm, norm_pow, mem_sphere_zero_iff_norm.1 w.2, one_pow]⟩
  continuous_toFun := by fun_prop

theorem isQuotientMap_circleSquare : Topology.IsQuotientMap circleSquare := by
  refine .of_surjective_continuous (fun z => ?_) circleSquare.continuous
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) two_pos
  refine ⟨⟨w, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext hw⟩
  have h := congrArg norm hw
  rw [norm_pow, mem_sphere_zero_iff_norm.1 z.2] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 h

theorem circleVec_ne_zero (w : UnitCircle) : circleVec w ≠ 0 := fun h => by
  have := circleVec_dot w
  rw [h, dotProduct_zero] at this
  exact zero_ne_one this

theorem mobiusMat_circleSquare (w : UnitCircle) : mobiusMat (circleSquare w) = radialMat w := by
  have h := circle_sq w
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mobiusMat, halfTurn, zR, xR, radialMat, circleVec, vecMulVec_apply, circleSquare, pow_two]
  all_goals linarith

/-- The line of a vector of the plane in `ℝ^∞`. -/
def circleLine : C(UnitCircle, BO 1) where
  toFun w := StiefelManifold.span ⟨fun _ => RealInfty.incl 2 (circleVec w),
    linearIndependent_unique_iff.2 fun h => circleVec_ne_zero w <| by
      refine (map_eq_zero_iff (RealInfty.extendByZero 2) ?_).1 h
      exact (Finsupp.mapDomain_injective Fin.val_injective).comp (LinearEquiv.injective _)⟩
  continuous_toFun := by
    have h : Continuous (StiefelManifold.span (K := ℝ) (V := RealInfinity) (n := 1)) :=
      continuous_coinduced_rng
    refine h.comp ((continuous_pi fun _ => ?_).subtype_mk _)
    exact (RealInfty.incl 2).continuous_of_finiteDimensional.comp
      (continuous_pi continuous_circleVec)


theorem circleLine_factorsThrough : Function.FactorsThrough circleLine circleSquare := by
  intro w w' h
  have h' : (w : ℂ) = w' ∨ (w : ℂ) = -w' := sq_eq_sq_iff_eq_or_eq_neg.1 (congrArg Subtype.val h)
  rcases h' with h' | h'
  · rw [Subtype.ext h']
  have hv : circleVec w = -circleVec w' := by
    ext i
    fin_cases i <;> simp [circleVec, h']
  refine Subtype.ext ?_
  change Submodule.span ℝ (Set.range fun _ => RealInfty.incl 2 (circleVec w)) =
    Submodule.span ℝ (Set.range fun _ => RealInfty.incl 2 (circleVec w'))
  rw [hv, map_neg, Set.range_const, Set.range_const, ← Submodule.span_neg, Set.neg_singleton,
    neg_neg]

/-- The classifying map of the Möbius bundle. -/
def mobiusLine : C(UnitCircle, BO 1) :=
  isQuotientMap_circleSquare.lift circleLine circleLine_factorsThrough

theorem mobiusLine_circleSquare (w : UnitCircle) : mobiusLine (circleSquare w) = circleLine w :=
  DFunLike.congr_fun (isQuotientMap_circleSquare.lift_comp circleLine circleLine_factorsThrough) w

open scoped RealInfinity BO.universalBundle in
/-- The Möbius bundle is a copy of a pullback of the universal line bundle. -/
theorem isPullbackCopy_mobius :
    IsPullbackCopy mobius mobiusLine (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1) := by
  let c : RealInfinity →ₗ[ℝ] Fin 2 → ℝ := LinearMap.pi fun i => Finsupp.lapply (i : ℕ)
  have hc : Continuous c := continuous_pi fun i => RealInfinity.continuous_of_forall_stage
    fun k => RealInfinity.continuous_stage_apply k i
  have hci (v : Fin 2 → ℝ) : c (RealInfty.incl 2 v) = v :=
    funext fun i => Finsupp.extendByZero_apply 2 v i
  have hline (w : UnitCircle) : (mobiusLine (circleSquare w)).1 =
      Submodule.span ℝ {RealInfty.incl 2 (circleVec w)} := by
    rw [mobiusLine_circleSquare, ← Set.range_const (ι := Fin 1)]
    rfl
  let φ (z : UnitCircle) : (mobiusLine z).1 →ₗ[ℝ] Fin 2 → ℝ := c ∘ₗ (mobiusLine z).1.subtype
  have hφ (z : UnitCircle) : Function.Injective (φ z) := by
    obtain ⟨w, rfl⟩ := isQuotientMap_circleSquare.surjective z
    refine (injective_iff_map_eq_zero (φ _)).2 fun v hv => Subtype.ext ?_
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hline w).le v.2)
    have hv' : c v.1 = 0 := hv
    rw [← ha, map_smul, hci] at hv'
    rw [← ha, (smul_eq_zero.1 hv').resolve_right (circleVec_ne_zero w), zero_smul]
    rfl
  have hrange (z : UnitCircle) : LinearMap.range (φ z) =
      LinearMap.range (mobius.proj z).mulVecLin := by
    obtain ⟨w, rfl⟩ := isQuotientMap_circleSquare.surjective z
    rw [LinearMap.range_comp, Submodule.range_subtype, hline, Submodule.map_span,
      Set.image_singleton, hci, mobius_proj, mobiusMat_circleSquare]
    have hv (v : Fin 2 → ℝ) : (radialMat w).mulVecLin v = (circleVec w ⬝ᵥ v) • circleVec w := by
      rw [mulVecLin_apply, radialMat, vecMulVec_mulVec, op_smul_eq_smul]
    refine le_antisymm (Submodule.span_le.2 (Set.singleton_subset_iff.2 ⟨circleVec w, ?_⟩)) ?_
    · rw [hv, circleVec_dot, one_smul]
    · rintro _ ⟨v, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨_, (hv v).symm⟩
  have h : Continuous fun v : TotalSpace (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1) =>
      (v.proj, (v.snd : RealInfinity)) := continuous_induced_dom
  exact GaussMap.nonempty_vectorBundleIso (E := mobiusLine *ᵖ (BO.universalBundle 1)) (φ := φ) hφ
    (hc.comp (h.snd.comp (Pullback.continuous_lift _ _ mobiusLine))) hrange

open scoped RealInfinity BO.universalBundle in
/-- The constant map does not classify the universal line bundle over `BO(1)`, the projective space
of infinite dimension: over the circle there is the Möbius bundle. -/
theorem not_isReducedAdjointClassifier_const {Pic : PicardModel} (tw : Pic.TwistingMap) {S : Type}
    [TopologicalSpace S] [Nonempty S] (b₀ : BO 1) :
    ¬ tw.IsReducedAdjointClassifier (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1)
      (constHalfSmashMap S b₀ (zeroSpace tw.ko)) := by
  intro h
  have h₁ := h UnitCircle ((ContinuousMap.const _ (Classical.arbitrary S)).prodMk mobiusLine) _
    mobius isPullbackCopy_mobius
  let r := Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))
  have h₂ := (DonovanKaroubiSanity.loopMul_unit_left tw.ko).comp
    (.refl (tw.classify (.trivial UnitCircle (Fin r))))
  let e : Fin r ≃ Unit := Fintype.equivOfCardEq (by simp [r])
  have h₃ : (EmbeddedBundle.trivial UnitCircle (Fin r)).Isomorphic (.trivial UnitCircle Unit) := by
    refine ⟨.const _ ((1 : Matrix Unit Unit ℝ).submatrix id e), .const _
      ((1 : Matrix Unit Unit ℝ).submatrix e id), fun _ => ?_⟩
    have he := submatrix_mul (1 : Matrix Unit Unit ℝ) 1 e id e Function.bijective_id
    simp [EmbeddedBundle.trivial, ← he]
  exact mobius_not_stablyIsomorphic_line ((tw.classify_homotopic_iff _ _).1
    ((h₁.symm.trans h₂).trans ((tw.classify_homotopic_iff _ _).2
      (stablyIsomorphic_of_isomorphic h₃))))

/-- The universal line bundle over `BO(1)` has no copy in a trivial bundle of finite rank, though by
`exists_isPullbackCopy` its pullbacks to compact Hausdorff spaces have. -/
theorem not_isPullbackCopy_universalLine {ι : Type} [Fintype ι] (V : EmbeddedBundle (BO 1) ι) :
    ¬ IsPullbackCopy V (.id _) (EuclideanSpace ℝ (Fin 1)) (BO.universalBundle 1) := by
  rintro ⟨e⟩
  let S (x : BO 1) : Submodule ℝ (Trivial (BO 1) (ι → ℝ) x) := LinearMap.range (V.proj x).mulVecLin
  let F := EuclideanSpace ℝ (Fin 1)
  let L (v : TotalSpace F (BO.universalBundle 1)) :
    TotalSpace F ((ContinuousMap.id (BO 1)) *ᵖ (BO.universalBundle 1)) := ⟨v.proj, v.snd⟩
  have hv : Continuous fun v : TotalSpace F (BO.universalBundle 1) =>
      (v.proj, (v.snd : RealInfinity)) := continuous_induced_dom
  have hL : Continuous L := (inducing_pullbackTotalSpaceEmbedding F _ _).continuous_iff.2
    (hv.fst.prodMk continuous_id)
  have h := ((GaussMap.isInducing_subbundle S).continuous.comp (e.continuous_toFun.comp hL)).snd
  obtain ⟨x, hx⟩ := GaussMap.exists_not_injective_universalLine
    (fun x => (S x).subtype ∘ₗ (e.fiberEquiv x).toLinearMap) h
  exact hx (Subtype.val_injective.comp (e.fiberEquiv x).injective)

end UniversalLine

end ComplementaryLemmas
