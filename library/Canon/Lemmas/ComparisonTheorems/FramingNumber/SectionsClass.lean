/-
The second Chern class of the complexification of a real bundle of rank three from three sections.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CoordinateVectors
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TwoSections
import Canon.Lemmas.Geometry.Manifold.InteriorSmoothing
import Canon.Lemmas.Manifold.ChernWeil.FrameChange

/-!
# The second Chern class from complex sections

Let `Z` be a real vector bundle of rank three and `s₀`, `s₁`, `s₂` sections of its complexification
of which the first vanishes nowhere.  The second Chern class comes from a class relative to the set
where `s₀` and `s₁` are independent.  Where `s₀` and `s₂` are independent, this class is the
pull-back of the complex orientation of `ℂ²` along two coefficients of `s₁`.

## Main results

* `ComparisonTheorems.FramingNumber.exists_relative_chernClass_of_sections`
-/

open AlgebraicTopology Bundle ChernWeil Manifold Matrix Module Set TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

variable {M : Type} [TopologicalSpace M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin 3)) ι}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N] {j : N → M}

/-- The second Chern class of the complexification comes from a class relative to the set where two
sections are independent. -/
theorem exists_relative_chernClass_of_sections (hj : Continuous j) {s : Fin 3 → ι → N → Fin 3 → ℂ}
    (hs : ∀ k, IsComplexSection J Z j (s k))
    (h0 : ∀ y, s 0 (Z.indexAt (j y)) y ≠ 0) {O O' : Opens N}
    (hO : ∀ y ∈ O,
      LinearIndependent ℂ ![s 0 (Z.indexAt (j y)) y, s 1 (Z.indexAt (j y)) y])
    (hT : IsComplexFrame J Z (fun y : O' => j y) fun i y => crossFrame (s 0 i y) (s 2 i y))
    {f : O' → Fin 3 → ℂ} (hf : ∀ i (y : O'), j y ∈ Z.baseSet i →
      s 1 i y = crossFrame (s 0 i y) (s 2 i y) *ᵥ f y)
    {F : C(O', Fin 2 → ℂ)} (hF : ∀ y, F y = ![f y 1, f y 2])
    {p : singularCohomologyB ℤ M ℤ 4} (hp : IsChernClass (Complexified (EuclideanSpace ℝ (Fin 3)))
      (fun x => Complexified (Z.Fiber x)) 2 p) :
    ∃ (e : relativeCohomology ℤ N ℤ (O : Set N) 4)
      (hFO : MapsTo F (opensIncl O' ⁻¹' O) {0}ᶜ),
      relativeCohomology.forget ℤ N ℤ (O : Set N) 4 e =
        singularCohomologyB.map ℤ ℤ 4 (⟨j, hj⟩ : C(N, M)) p ∧
      relativeCohomology.map ℤ ℤ 4 (opensIncl O') (mapsTo_preimage (opensIncl O') O) e =
        relativeCohomology.map ℤ ℤ 4 F hFO (relativeCohomology.complexGenerator 2) := by
  have hfin : finrank ℂ (Complexified (EuclideanSpace ℝ (Fin 3))) = 3 := by
    rw [finrank_complexified, finrank_euclideanSpace_fin]
  let v (k : Fin 3) (y : N) : Complexified (Z.Fiber (j y)) :=
    coordinateVector Z (j y) (s k (Z.indexAt (j y)) y)
  have hli (y : N) (hy : y ∈ (O : Set N)) : LinearIndependent ℂ ![v 0 y, v 1 y] := by
    have h1 := (hO y hy).map' (coordinateVector Z (j y))
      (LinearMap.ker_eq_bot.2 (coordinateVector_injective Z (j y)))
    refine Eq.subst (motive := fun w => LinearIndependent ℂ w) (funext fun k => ?_) h1
    fin_cases k <;> rfl
  obtain ⟨e, he, he'⟩ := exists_relative_chernClass_of_two hfin hp ⟨j, hj⟩ (s₁ := v 0) (s₂ := v 1)
    (continuous_coordinateVector hj (hs 0)) (continuous_coordinateVector hj (hs 1))
    (fun y h => h0 y (coordinateVector_injective Z (j y) (h.trans (map_zero _).symm)))
    (A := (O : Set N)) hli
  have hsum (y : O') : f y = f y 0 • Pi.single 0 1 + f y 1 • Pi.single 1 1 +
      f y 2 • Pi.single 2 1 := by
    ext k
    fin_cases k <;> simp
  have hFO : MapsTo F (opensIncl O' ⁻¹' O) {0}ᶜ := by
    intro y hy h
    have h1 : f y 1 = 0 := (congrFun (hF y) 0).symm.trans (congrFun h 0)
    have h2 : f y 2 = 0 := (congrFun (hF y) 1).symm.trans (congrFun h 1)
    have h3 := hf _ y (Z.mem_baseSet_at _)
    rw [hsum, h1, h2, zero_smul, zero_smul, add_zero, add_zero, mulVec_smul,
      crossFrame_mulVec_single_zero] at h3
    have h4 := LinearIndependent.pair_iff.1 (hO y hy) (f y 0) (-1) (by
      rw [h3, neg_one_smul]
      exact add_neg_cancel _)
    exact neg_ne_zero.2 one_ne_zero h4.2
  refine ⟨e, hFO, he, ?_⟩
  let L (y : O') := (coordinateVector Z (j y)).comp
    (crossFrame (s 0 (Z.indexAt (j y)) y) (s 2 (Z.indexAt (j y)) y)).mulVecLin
  have hL (y : O') : L y (Pi.single 0 1) = v 0 y :=
    congrArg (coordinateVector Z (j y)) (crossFrame_mulVec_single_zero _ _)
  refine he' (opensIncl O') (mapsTo_preimage (opensIncl O') O)
    (fun k y => L y (Pi.single k.succ 1)) (fun k => ?_) (fun y => ?_) F hFO (fun y => f y 0)
    fun y => ?_
  · exact continuous_coordinateVector (hj.comp continuous_subtype_val)
      (hT.isComplexSection_mulVec (Pi.single k.succ 1))
  · have h1 := (Pi.basisFun ℂ (Fin 3)).linearIndependent.map' (L y)
      (LinearMap.ker_eq_bot.2 (coordinateVector_mulVec_injective hT y))
    refine Eq.subst (motive := fun w => LinearIndependent ℂ w) (funext fun k => ?_) h1
    refine (congrArg (L y) (Pi.basisFun_apply ℂ (Fin 3) k)).trans ?_
    fin_cases k
    exacts [hL y, rfl, rfl]
  · have h1 : v 1 y = L y (f y) :=
      congrArg (coordinateVector Z (j y)) (hf _ y (Z.mem_baseSet_at _))
    rw [hsum, map_add, map_add, map_smul, map_smul, map_smul, hL] at h1
    refine h1.trans ?_
    rw [hF]
    exact (add_rotate _ _ _)

end ComparisonTheorems.FramingNumber
