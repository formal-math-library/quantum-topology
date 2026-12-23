/-
Tests for the first Pontryagin class.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginExistence
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginInvariance
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ProjectivePlane
import Canon.Lemmas.ComparisonTheorems.FramingNumber.Realification
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SphereSum
import Canon.Lemmas.ComparisonTheorems.FramingNumber.StableSum
import Canon.FurtherNotions.IntegralChernClass.Sanity
import Canon.FurtherNotions.PontryaginClass
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tests for `ComparisonTheorems.FramingNumber.IsFirstPontryaginClass`

* The complexification of a vector space is its tensor product with `ℂ`.
* A real vector bundle over a compact space has exactly one first Pontryagin class.
* Naturality: a map of bundles that is an isomorphism on the fibres pulls the class back.
* The class of a line bundle and that of a trivial bundle are zero, and a trivial line summand does
  not change the class.  So the class of the tangent bundle of a sphere is zero.
* The class of the real bundle of a complex line bundle `L` is `c_1(L)^2`.
* The complex projective plane has the first Pontryagin number three.
-/

namespace ComparisonTheorems.FramingNumber.PontryaginClassSanity

open AlgebraicTopology Bundle Module TensorProduct

set_option maxSynthPendingDepth 3

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

/-- **The complexification.**  The tensor product `ℂ ⊗ T` is the space of the real linear maps from
the dual of `T` to `ℂ`: the vector `z ⊗ v` is the map `ℓ ↦ ℓ v • z`. -/
theorem exists_tensorProduct_equiv_complexified (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] :
    ∃ e : ℂ ⊗[ℝ] T ≃ₗ[ℂ] Complexified T, ∀ z v (ℓ : T →L[ℝ] ℝ), e (z ⊗ₜ v) ℓ = ℓ v • z := by
  let r : T →ₗ[ℝ] Complexified T :=
    { toFun := realVector
      map_add' := fun v w => ContinuousLinearMap.ext fun ℓ => by
        change ((ℓ (v + w) : ℝ) : ℂ) = (ℓ v : ℂ) + (ℓ w : ℂ)
        rw [map_add, Complex.ofReal_add]
      map_smul' := fun a v => ContinuousLinearMap.ext fun ℓ => by
        change ((ℓ (a • v) : ℝ) : ℂ) = a • (ℓ v : ℂ)
        rw [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul] }
  let ε : ℂ ⊗[ℝ] T →ₗ[ℂ] Complexified T := r.liftBaseChange ℂ
  have hε : ∀ z v (ℓ : T →L[ℝ] ℝ), ε (z ⊗ₜ v) ℓ = ℓ v • z := fun z v ℓ => by
    rw [LinearMap.liftBaseChange_tmul]
    exact mul_comm _ _
  have hs : Function.Surjective ε := by
    intro L
    let β := finBasis ℝ T
    refine ⟨∑ i, L (β.coord i).toContinuousLinearMap ⊗ₜ β i, ContinuousLinearMap.ext fun ℓ => ?_⟩
    have hℓ : ℓ = ∑ i, ℓ (β i) • (β.coord i).toContinuousLinearMap := by
      refine ContinuousLinearMap.coe_injective (β.ext fun i => ?_)
      simp [Finsupp.single_apply]
    rw [map_sum, sum_apply]
    conv_rhs => rw [hℓ, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hε _ _ _).trans (by rw [map_smulₛₗ]; rfl)
  have hd : finrank ℂ (ℂ ⊗[ℝ] T) = finrank ℂ (Complexified T) := by
    rw [finrank_baseChange, finrank_complexified]
  exact ⟨LinearEquiv.ofBijective ε
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩, hε⟩

section General

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]
  {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [FiniteDimensional ℝ F'] {E' : B' → Type} [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℝ F' E']

/-- **Existence and uniqueness.**  A real vector bundle over a compact space has exactly one first
Pontryagin class. -/
theorem existsUnique_isFirstPontryaginClass_of_compactSpace [CompactSpace B] [Nonempty B] :
    ∃! p, IsFirstPontryaginClass F E p :=
  existsUnique_isFirstPontryaginClass

/-- **Naturality.**  If a continuous map `f` of the bases is covered by a map of real vector bundles
that is an isomorphism on every fibre, then `p₁(E) = f^* p₁(E')`. -/
theorem isFirstPontryaginClass_eq_map (Φ : BundleMap ℝ F E F' E') (hF : finrank ℝ F = finrank ℝ F')
    (f : C(B, B')) (hf : ∀ b, Φ.baseMap b = f b) {p : singularCohomologyB ℤ B ℤ 4}
    {p' : singularCohomologyB ℤ B' ℤ 4} (hp : IsFirstPontryaginClass F E p)
    (hp' : IsFirstPontryaginClass F' E' p') : p = singularCohomologyB.map ℤ ℤ 4 f p' := by
  obtain rfl : BundleMap.base Φ = f := ContinuousMap.ext hf
  exact hp.eq_map Φ hF hp'

/-- The first Pontryagin class of a **line bundle** is zero, and no other class. -/
theorem isFirstPontryaginClass_iff_of_finrank_le_one (h : finrank ℝ F ≤ 1)
    (p : singularCohomologyB ℤ B ℤ 4) : IsFirstPontryaginClass F E p ↔ p = 0 :=
  (IntegralChernClassSanity.isChernClass_iff_of_finrank_lt (F := Complexified F)
    (V := fun b => Complexified (E b)) (i := 2)
    (by rw [finrank_complexified]; omega) (-p)).trans neg_eq_zero

/-- **A trivial line summand** does not change the first Pontryagin class: `p₁(E ⊕ ℝ) = p₁(E)`. -/
theorem isFirstPontryaginClass_prod_trivial {p p' : singularCohomologyB ℤ B ℤ 4}
    (hp : IsFirstPontryaginClass F E p)
    (hp' : IsFirstPontryaginClass (F × ℝ) (E ×ᵇ Trivial B ℝ) p') : p' = p := by
  have := continuousSMul_fibre F E
  have h := IsChernClass.map (complexifiedSumMap F E) .id
    (by rw [finrank_prod, finrank_self, finrank_complexified, finrank_complexified, finrank_prod,
      finrank_self]) hp'
  have e := IntegralChernClassSanity.isChernClass_prod_trivial (i := 2) hp h
  exact neg_injective ((LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ 4) _).symm.trans e)

/-- The first Pontryagin class of a bundle **pulled back from a point** is zero. -/
theorem isFirstPontryaginClass_eq_zero (Φ : BundleMap ℝ F E F' (Trivial Unit F'))
    (hF : finrank ℝ F = finrank ℝ F') {p : singularCohomologyB ℤ B ℤ 4}
    (hp : IsFirstPontryaginClass F E p) : p = 0 := by
  obtain ⟨p₀, hp₀, -⟩ := existsUnique_isFirstPontryaginClass (F := F') (E := Trivial Unit F')
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ Unit ℤ (n := 4) (by omega)
  rw [hp.eq_map Φ hF hp₀, Subsingleton.elim p₀ 0, map_zero]

omit [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The first Pontryagin class of a **trivial bundle** is zero. -/
theorem isFirstPontryaginClass_trivial {p : singularCohomologyB ℤ B ℤ 4}
    (hp : IsFirstPontryaginClass F (Trivial B F) p) : p = 0 :=
  isFirstPontryaginClass_eq_zero ⟨fun _ => (), fun _ => LinearEquiv.refl ℝ F,
    (Trivial.isInducing_toProd Unit F).continuous_iff.2 (continuous_const.prodMk
      (continuous_snd.comp (Trivial.homeomorphProd B F).continuous))⟩ rfl hp

end General

open scoped Manifold in
/-- The first Pontryagin class of the tangent bundle of a **sphere** is zero. -/
theorem isFirstPontryaginClass_sphere {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} [Fact (finrank ℝ V = n + 1)] {p : singularCohomologyB ℤ (Metric.sphere (0 : V) 1) ℤ 4}
    (hp : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 n) x) p) : p = 0 := by
  have hV : finrank ℝ V = n + 1 := Fact.out
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := V) n
  have := nontrivial_of_finrank_eq_succ hV
  have : Nonempty (Metric.sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨q, hq, -⟩ := existsUnique_isFirstPontryaginClass (F := EuclideanSpace ℝ (Fin n) × ℝ)
    (E := (fun x : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 n) x) ×ᵇ Trivial _ ℝ)
  rw [← isFirstPontryaginClass_prod_trivial hp hq]
  exact isFirstPontryaginClass_eq_zero (sphereSum V n)
    (by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, hV]) hq

attribute [local instance] vectorBundle_real in
/-- **The real bundle of a complex line bundle** `L` has the first Pontryagin class `c_1(L)^2`. -/
theorem isFirstPontryaginClass_complexLine {B : Type} [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {L : B → Type} [∀ b, AddCommGroup (L b)] [∀ b, Module ℂ (L b)] [∀ b, TopologicalSpace (L b)]
    [TopologicalSpace (TotalSpace F L)] [FiberBundle F L] [VectorBundle ℂ F L]
    (hF : finrank ℂ F = 1) {c : singularCohomologyB ℤ B ℤ 2} (hc : IsChernClass F L 1 c)
    {p : singularCohomologyB ℤ B ℤ 4} (hp : IsFirstPontryaginClass F L p) :
    p = cupProductB (LinearMap.mul ℤ ℤ) c c :=
  neg_injective (eq_neg_cup_of_isChernClass_complexified hF hc hp)

open scoped Manifold in
/-- **The complex projective plane** has the first Pontryagin number three. -/
theorem isFirstPontryaginClass_projectivePlane {p : singularCohomologyB ℤ Kirby.ProjectivePlane ℤ 4}
    (hp : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 4))
      (fun x : Kirby.ProjectivePlane => TangentSpace (𝓡 4) x) p)
    {φ : singularCocyclesB ℤ Kirby.ProjectivePlane ℤ 4} (hφ : Submodule.Quotient.mk φ = p)
    {z : singularChain Kirby.ProjectivePlane 4}
    (hz : Manifold.IsFundamentalCycle Kirby.ProjectivePlane.orientation z) :
    Finsupp.linearCombination ℤ φ.1 z = 3 :=
  linearCombination_projectivePlane (hφ ▸ hp) hz

end ComparisonTheorems.FramingNumber.PontryaginClassSanity
