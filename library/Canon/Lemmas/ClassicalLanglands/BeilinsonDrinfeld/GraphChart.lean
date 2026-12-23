import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveCoordinate
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Unramified

/-!
# Charts around the graphs of a tuple of moving points

A graph chart over `R` is an `R`-algebra `A` with a coordinate `x`, flat over `R[x]`, and sections
whose graphs are cut out by `x - sᵢ x`.  Graph charts are stable under base change, so their
divisors `∏ (x - sᵢ x) ^ m` are non-zero-divisors with quotient free on powers of `x` after every
base change.  Near a rational point of the base at which the coordinate separates the values of
the sections, an affine curve with an unramified coordinate gives a graph chart.
-/

noncomputable section

namespace BeilinsonDrinfeldGrassmannian

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- A graph chart: a coordinate `x`, flat over `R[x]`, in which the graph of each section is cut
out by `x - s x`. -/
structure IsGraphChart (x : A) (l : List (A →ₐ[R] R)) : Prop where
  /-- The coordinate is flat. -/
  flat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat
  /-- The graphs are cut out by the coordinate. -/
  ker_le : ∀ s ∈ l, RingHom.ker s ≤ Ideal.span {x - algebraMap R A (s x)}

variable (R' : Type*) [CommRing R'] [Algebra R R']

/-- The base change of a section. -/
def baseChangeSection (s : A →ₐ[R] R) : R' ⊗[R] A →ₐ[R'] R' :=
  Algebra.TensorProduct.lift (AlgHom.id R' R') ((Algebra.ofId R R').comp s)
    fun _ _ => .all _ _

/-- The base change of a section on a pure tensor. -/
@[simp]
theorem baseChangeSection_tmul (s : A →ₐ[R] R) (r : R') (a : A) :
    baseChangeSection R' s (r ⊗ₜ a) = r * algebraMap R R' (s a) := by
  simp [baseChangeSection, Algebra.ofId_apply]

/-- The coordinate after base change, as a composite with the base change of `R[X]`. -/
theorem aeval_one_tmul_eq (x : A) :
    (Polynomial.aeval ((1 : R') ⊗ₜ[R] x) : R'[X] →ₐ[R'] R' ⊗[R] A) =
      (Algebra.TensorProduct.map (AlgHom.id R' R') (Polynomial.aeval x)).comp
        (polyEquivTensor' R R').toAlgHom := by
  refine Polynomial.algHom_ext ?_
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coe_polyEquivTensor', polyEquivTensor_apply,
    eval₂_X, Algebra.TensorProduct.map_tmul, aeval_X, aeval_X, map_one]

/-- Flatness of a coordinate is stable under base change. -/
theorem flat_aeval_one_tmul {x : A}
    (hflat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat) :
    (Polynomial.aeval ((1 : R') ⊗ₜ[R] x) : R'[X] →ₐ[R'] R' ⊗[R] A).toRingHom.Flat := by
  rw [aeval_one_tmul_eq]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective (polyEquivTensor' R R').bijective)
    (RingHom.Flat.tensorProductMap (RingHom.Flat.id R') hflat)

/-- An unramified coordinate stays unramified after base change. -/
theorem formallyUnramified_aeval_one_tmul {x : A}
    (hunr : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.FormallyUnramified) :
    (Polynomial.aeval ((1 : R') ⊗ₜ[R] x) :
      R'[X] →ₐ[R'] R' ⊗[R] A).toRingHom.FormallyUnramified := by
  let _ : Algebra R[X] A := (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified R[X] A := hunr
  let _ : Algebra R'[X] (R' ⊗[R] A) :=
    (Polynomial.aeval ((1 : R') ⊗ₜ[R] x) : R'[X] →ₐ[R'] R' ⊗[R] A).toRingHom.toAlgebra
  show Algebra.FormallyUnramified R'[X] (R' ⊗[R] A)
  refine Algebra.FormallyUnramified.iff_comp_injective.2 fun B _ _ I hI g₁ g₂ h => ?_
  let φ : R[X] →+* R'[X] := Polynomial.mapRingHom (algebraMap R R')
  let _ : Algebra R[X] B := ((algebraMap R'[X] B).comp φ).toAlgebra
  have hφ : ∀ p : R[X], algebraMap R'[X] (R' ⊗[R] A) (φ p) = 1 ⊗ₜ[R] (aeval x p) := by
    intro p
    show Polynomial.aeval ((1 : R') ⊗ₜ[R] x) (p.map (algebraMap R R')) = _
    rw [Polynomial.aeval_map_algebraMap,
      show ((1 : R') ⊗ₜ[R] x) =
        (Algebra.TensorProduct.includeRight : A →ₐ[R] R' ⊗[R] A) x from rfl,
      Polynomial.aeval_algHom_apply]
    rfl
  let res : (R' ⊗[R] A →ₐ[R'[X]] B) → (A →ₐ[R[X]] B) := fun g =>
    { toRingHom := g.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[R] R' ⊗[R] A).toRingHom
      commutes' := fun p => (congrArg g (hφ p).symm).trans (g.commutes (φ p)) }
  have heq : res g₁ = res g₂ := Algebra.FormallyUnramified.ext (I := I) ⟨2, hI⟩ fun a => by
    exact AlgHom.congr_fun h ((1 : R') ⊗ₜ a)
  refine AlgHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    have hr : (r ⊗ₜ[R] a) = algebraMap R'[X] (R' ⊗[R] A) (C r) * ((1 : R') ⊗ₜ[R] a) := by
      show r ⊗ₜ[R] a = Polynomial.aeval ((1 : R') ⊗ₜ[R] x) (C r) * _
      rw [aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hr, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
    exact congrArg _ (AlgHom.congr_fun heq a)
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- **Graph charts are stable under base change.** -/
theorem IsGraphChart.baseChange {x : A} {l : List (A →ₐ[R] R)} (h : IsGraphChart x l) :
    IsGraphChart ((1 : R') ⊗ₜ[R] x) (l.map (baseChangeSection R')) := by
  refine ⟨flat_aeval_one_tmul R' h.flat, fun s' hs' z hz => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
  set T := Ideal.span {(1 : R') ⊗ₜ[R] x -
    algebraMap R' (R' ⊗[R] A) (baseChangeSection R' s ((1 : R') ⊗ₜ[R] x))}
  have key : ∀ z, z - algebraMap R' (R' ⊗[R] A) (baseChangeSection R' s z) ∈ T := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r a =>
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
        (h.ker_le s hs (show a - algebraMap R A (s a) ∈ RingHom.ker s by simp))
      refine Ideal.mem_span_singleton'.2 ⟨r ⊗ₜ c, ?_⟩
      have halg : ∀ b : R, ∀ q : R', (q * algebraMap R R' b) ⊗ₜ[R] (1 : A) =
          q ⊗ₜ[R] algebraMap R A b := fun b q => by
        rw [mul_comm q, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rw [baseChangeSection_tmul, baseChangeSection_tmul,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, halg, halg,
        ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, hc]
    | add a b ha hb =>
      have := add_mem ha hb
      rwa [sub_add_sub_comm, ← map_add, ← map_add] at this
  simpa [RingHom.mem_ker.1 hz] using key z

variable {R'}

/-- Graph charts are invariant under isomorphisms. -/
theorem IsGraphChart.map_algEquiv {B : Type*} [CommRing B] [Algebra R B] {x : A}
    {l : List (A →ₐ[R] R)} (h : IsGraphChart x l) (e : A ≃ₐ[R] B) :
    IsGraphChart (e x) (l.map fun s => s.comp e.symm.toAlgHom) := by
  refine ⟨?_, fun t ht z hz => ?_⟩
  · have : (aeval (e x) : R[X] →ₐ[R] B) = e.toAlgHom.comp (aeval x) :=
      Polynomial.algHom_ext (by simp)
    rw [this]
    exact RingHom.Flat.comp h.flat (RingHom.Flat.of_bijective e.bijective)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
      (h.ker_le s hs (show e.symm z ∈ RingHom.ker s from hz))
    exact Ideal.mem_span_singleton'.2 ⟨e c, by simpa using congrArg e hc⟩

/-- The divisor of a graph chart to any power is a non-zero-divisor. -/
theorem IsGraphChart.isSMulRegular_pow {x : A} {l : List (A →ₐ[R] R)} (h : IsGraphChart x l)
    (m : ℕ) : IsSMulRegular A (aeval x (graphPoly x l) ^ m) := by
  rw [← map_pow]
  exact isSMulRegular_aeval x h.flat ((graphPoly_monic x l).pow m)

/-- The quotient by a power of the divisor of a graph chart is free on powers of the
coordinate. -/
theorem IsGraphChart.quotient_pow_bijective {x : A} {l : List (A →ₐ[R] R)} (h : IsGraphChart x l)
    (m : ℕ) :
    Function.Bijective
      ((Ideal.Quotient.mkₐ R (Ideal.span {aeval x (graphPoly x l) ^ m})).toLinearMap ∘ₗ
        (aeval x).toLinearMap ∘ₗ
        (Polynomial.degreeLT R (List.replicate m l).flatten.length).subtype) := by
  rw [← map_pow, ← graphPoly_replicate_flatten]
  exact quotient_graphPoly_bijective x _ h.flat fun s hs => h.ker_le s (by
    obtain ⟨l', hl', hs'⟩ := List.mem_flatten.1 hs
    rwa [List.eq_of_mem_replicate hl'] at hs')

/-- Sections whose values at a rational point of the base are separated by an unramified
coordinate: one element `g` is invertible on all graphs near that point and lies in the ideals
`(x - sᵢ x, 1 - eᵢ)` that cut out the graphs. -/
theorem exists_graphCutter {k : Type*} [Field k] [Infinite k] [Algebra k R] [Algebra.FiniteType R A]
    {x : A} (hunr : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.FormallyUnramified)
    {ι : Type*} [Fintype ι] (s : ι → A →ₐ[R] R) (b : R →ₐ[k] k)
    (hsep : ∀ i j, b (s i x) = b (s j x) → ∀ a, b (s i a) = b (s j a)) :
    ∃ (g : A) (e : ι → A), (∀ i, b (s i g) ≠ 0) ∧ ∀ i, e i ∈ RingHom.ker (s i) ∧
      (∀ j ∈ RingHom.ker (s i), (1 - e i) * j ∈ Ideal.span {x - algebraMap R A (s i x)}) ∧
      g ∈ Ideal.span {x - algebraMap R A (s i x), 1 - e i} := by
  classical
  choose e he hmul using fun i => exists_mem_ker_mul_mem_span x hunr (s i)
  have hh : ∀ i, ∃ h ∈ Ideal.span {x - algebraMap R A (s i x), 1 - e i}, ∀ j, b (s j h) ≠ 0 := by
    intro i
    let a : ι → k := fun j => b (s j (1 - e i))
    let d : ι → k := fun j => b (s j (x - algebraMap R A (s i x)))
    have had : ∀ j, d j = 0 → a j = 1 := by
      intro j hj
      simp only [d, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        sub_eq_zero] at hj
      simp only [a, map_sub, map_one, hsep j i hj (e i), RingHom.mem_ker.1 (he i), map_zero,
        sub_zero]
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
      (Finset.univ.image fun j => -a j / d j)
    refine ⟨(1 - e i) + algebraMap R A (algebraMap k R c) * (x - algebraMap R A (s i x)),
      add_mem (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))),
      fun j hj => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hj
    by_cases hdj : d j = 0
    · change a j + c * d j = 0 at hj
      rw [hdj, mul_zero, add_zero, had j hdj] at hj
      exact one_ne_zero hj
    · change a j + c * d j = 0 at hj
      refine hc (Finset.mem_image.2 ⟨j, Finset.mem_univ j, ?_⟩)
      field_simp
      linear_combination -hj
  choose h hmem hne using hh
  refine ⟨∏ i, h i, e, fun j => ?_, fun i => ⟨he i, hmul i, ?_⟩⟩
  · simp only [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hne i j
  · exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem h (Finset.mem_univ i)) (hmem i)

/-- **Inverting the cutter gives a graph chart**, after any base change in which it becomes
invertible on the graphs. -/
theorem isGraphChart_of_isLocalizationAway {x g : A} {ι : Type*} [Fintype ι]
    (s : ι → A →ₐ[R] R) (e : ι → A)
    (hflat : (Polynomial.aeval x : R[X] →ₐ[R] A).toRingHom.Flat)
    (hcut : ∀ i, e i ∈ RingHom.ker (s i) ∧
      (∀ j ∈ RingHom.ker (s i), (1 - e i) * j ∈ Ideal.span {x - algebraMap R A (s i x)}) ∧
      g ∈ Ideal.span {x - algebraMap R A (s i x), 1 - e i})
    {A' : Type*} [CommRing A'] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
    [IsLocalization.Away g A'] (s' : ι → A' →ₐ[R] R)
    (hs' : ∀ i a, s' i (algebraMap A A' a) = s i a) :
    IsGraphChart (algebraMap A A' x) (Finset.univ.toList.map s') := by
  refine ⟨?_, fun t ht => ?_⟩
  · have : (Polynomial.aeval (algebraMap A A' x) : R[X] →ₐ[R] A') =
        (IsScalarTower.toAlgHom R A A').comp (Polynomial.aeval x) :=
      Polynomial.algHom_ext (by simp)
    rw [this]
    exact RingHom.Flat.comp hflat
      (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat A' (Submonoid.powers g)))
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
    exact ker_le_span_of_isLocalizationAway x (e i) g (s i) (hcut i).1 (hcut i).2.1 (hcut i).2.2
      (s' i) (hs' i)

end BeilinsonDrinfeldGrassmannian
