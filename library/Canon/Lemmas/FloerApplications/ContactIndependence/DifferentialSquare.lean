/-
The square of the differential on the torsion generators of a pointed Heegaard diagram.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Lemmas.FloerTheory.TopGenerator.Torsion
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedTopCorner

/-!
# The square of the differential at the levels below one

The differential of `FarFloer.ContactIndependence.IsIntegralTopGenerator` counts with signs the
discs of index one.  On the torsion generators, which have a relative grading, it is given by these
counts at all levels below one, so that its square is the composite of the counts with themselves.

## Main results

* `FarFloer.ContactIndependence.signedNonPositiveDifferential_sq_eq_zero_of_convolve`: the
  differential squares to zero on the torsion generators where the counts do.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FurtherProofs.ContactClass

noncomputable section

namespace FarFloer.ContactIndependence

variable {P : PointedDiagram} {B : Set P.Surface} {V : Set (SymmetricProductSpace P.Surface P.d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : P.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  {o : CoherentOrientation (nearlySymmetricFor V g) (torus (range ∘ P.lower))
    (torus (range ∘ P.upper))}
  {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
  {θ v : ↥(torus (range ∘ P.lower) ∩ torus (range ∘ P.upper)) × ↥(Iic (0 : ℤ)) →₀ ℤ}

/-- Where the signed counts of discs of index one square to zero, so does the differential on the
torsion generators, at every path for which there is a top generator. -/
theorem signedNonPositiveDifferential_sq_eq_zero_of_convolve (m : Fin P.k)
    (hsq : convolve (discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J)
      (discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J) = 0)
    (h : IsIntegralTopGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) B o J θ)
    (hv : ∀ p ∈ v.support, IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) p.1) :
    signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J
      (signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J v) = 0 := by
  classical
  have := P.finite_generator
  obtain ⟨-, -, M, -, hM, -⟩ := h
  set c := discCount (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J
  let T := IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m)
  -- a count that is not zero comes from a class of index one
  have hc : ∀ y y' n, c y y' n ≠ 0 → T y → 0 ≤ n ∧ T y' ∧ M y - M y' = 1 - 2 * n := by
    intro y y' n h hy
    simp only [c, AnalyticDiagram.integralHomology.count] at h
    split_ifs at h with hn
    · exact absurd rfl h
    obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
    split_ifs at hφ with hc
    · have h1 := (hc.1 1).2 rfl
      have h2 := (hc.2 n).2 rfl
      have hy' : T y' := FloerTheory.TopGenerator.isTorsionGenerator_of_areInOneSpinClass
        P.isCurveFamily_lower P.isCurveFamily_upper P.crosses (P.w_notMem m) hy ⟨φ, 1, n, h1, h2⟩
      exact ⟨not_lt.1 hn, hy', hM y y' hy hy' φ 1 n h1 h2⟩
    · exact absurd rfl hφ
  -- the counts of the torsion generators
  let c' : P.Generator → P.Generator → ℤ → ℤ := fun y y' n => if T y then c y y' n else 0
  have hc' : ∀ y y' n, c' y y' n ≠ 0 → 0 ≤ n ∧ T y' ∧ M y - M y' = 1 - 2 * n := fun y y' n h => by
    by_cases hy : T y
    · exact hc y y' n (by simpa [c', hy] using h) hy
    · simp [c', hy] at h
  have hneg : ∀ y y' n, n < 0 → c' y y' n = 0 := fun y y' n hn =>
    by_contra fun h => (hc' y y' n h).1.not_gt hn
  have hs : IsSummable c' (Iic 0) := fun y y' i _ => Set.Subsingleton.finite fun k hk k' hk' => by
    have := (hc' _ _ _ hk.2).2.2
    have := (hc' _ _ _ hk'.2).2.2
    omega
  have hsq' : convolve c' c' = 0 := by
    funext y z n
    by_cases hy : T y
    · refine Eq.trans (finsum_congr fun y' => Finset.sum_congr rfl fun k _ => ?_)
        (congrFun₃ hsq y z n)
      by_cases h : c y y' k = 0
      · simp [c', hy, h, c]
      · simp [c', hy, (hc y y' k h hy).2.1, c]
    · simp [convolve, c', hy]
  have key : ∀ v : P.Generator × ↥(Iic (0 : ℤ)) →₀ ℤ, (∀ p ∈ v.support, T p.1) →
      signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J v =
        levelMap c' (Iic 0) v := fun v hv => by
    refine Finsupp.sum_congr fun p hp => ?_
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
    exact congrArg (v p • ·) (finsum_congr fun q => by simp only [c', if_pos (hv p hp)]; rfl)
  rw [key v hv, key _ fun p hp => ?_, ← LinearMap.comp_apply, levelMap_comp hneg hneg hs hs, hsq']
  · exact Eq.trans (LinearMap.congr_fun (Finsupp.lhom_ext fun p r => by simp [levelMap]) v)
      (LinearMap.zero_apply v)
  · exact fun y y' i _ => (finite_empty (α := ℤ)).subset fun k hk => hk.2 (by rw [hsq']; rfl)
  · by_contra hT
    refine Finsupp.mem_support_iff.1 hp ?_
    rw [levelMap_apply hs]
    exact Finset.sum_eq_zero fun q hq =>
      mul_eq_zero_of_right _ (by_contra fun h => hT (hc' _ _ _ h).2.1)

end FarFloer.ContactIndependence
