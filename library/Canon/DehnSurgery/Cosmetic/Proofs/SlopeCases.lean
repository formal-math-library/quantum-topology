/-
The arithmetic outcome for a cosmetic pair of opposite slopes.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.BoyerLines
import Canon.Lemmas.FloerApplications.Cosmetic.ConeEquation
import Canon.Lemmas.FloerApplications.Cosmetic.DedekindDivisibility
import Canon.Lemmas.FloerApplications.Cosmetic.RankCase
import Canon.Lemmas.FloerApplications.Cosmetic.SupportTop
import Canon.Lemmas.FloerApplications.Cosmetic.WeightCase
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.DehnSurgery.HookGenus
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.DehnSurgery.LSpaceTrivial
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.OuterHooks

/-!
# The cases of opposite cosmetic slopes

For a knot of genus other than one the class equations of the cones of `P / q` and `-P / q`,
`P ≥ 2`, leave `P / q = 2` and the slopes with `q ≤ 2 < P` whose bijection of the classes keeps
the first `q mod P` residues; the vanishing of the Dedekind sum gives `P ∣ q ^ 2 + 1`.

## Main results

* `FarFloer.Cosmetic.two_one_or_keeps_of_cones`: the cases.
* `FarFloer.Cosmetic.dvd_sq_add_one_of_opposite`: the divisibility.
-/

noncomputable section

open HeegaardFloer KnotFloer
open Metric (sphere)
open scoped Manifold ContDiff
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FarFloer.Cosmetic

namespace FarFloer.Cosmetic

/-- **The cases.**  If the cones of `P / q` and `-P / q` correspond on a non-trivial knot of genus
other than one, then `P / q = 2`, or `q ≤ 2`, `q < P` and the bijection of the classes keeps the
residues below `q mod P`. -/
theorem two_one_or_keeps_of_cones
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (hgenus : Knot.genus K ≠ 1) {G : Type}
    {C : KnotComplex G} (hC : HasFlipEquivalence C) (hcol : SurgeryFormula.HasSphereColumn C)
    (hmodel : GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C))
    (h0 : PlusCone.eulerMoment C 0 = 1) (h1 : PlusCone.eulerMoment C 1 = 0)
    (h2 : PlusCone.eulerMoment C 2 = 0) (hV : PlusCone.vee C 0 = 0)
    {P q : ℕ} (hP : 2 ≤ P) (hq : 1 ≤ q) (hco : Nat.Coprime P q) (π : Fin P ≃ Fin P)
    (hequiv : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)
      (coneHomologyDegree C hC (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q) 1)) :
    (P = 2 ∧ q = 1) ∨
      (q < P ∧ q ≤ 2 ∧ ∀ x : Fin P, (π x : ℕ) < q % P ↔ (x : ℕ) < q % P) := by
  obtain ⟨R, B, hB, hcard, hW, hE⟩ :=
    exists_classEquations hC hcol h0 h1 h2 (by omega) hq π hequiv
  have hW' : ∀ N : ℤ, R (N / (q : ℤ)) ≠ 0 → N ∈ Finset.Ico (-((q : ℤ) * B)) (q * B) := fun N h =>
    not_not.1 (mt (hW N) h)
  have hσ₀ : ∀ N : ℤ, 0 ≤ N → N < P → labelShift P q N = 0 := fun N => labelShift_eq_zero
  have hσ : ∀ N : ℤ, labelShift P q (N + P) = labelShift P q N + 2 * (N / q) :=
    labelShift_add (by omega)
  have hzero : ∀ s, Module.finrank (ZMod 2) (HatCone.hatSpace C s) = 1 ↔ R s = 0 := fun s => by
    rw [← hcard s, add_eq_right, Multiset.card_eq_zero]
  obtain ⟨s, hs⟩ : ∃ s, R s ≠ 0 := not_forall.1 fun h => hK <|
    DehnSurgery.isotopicB_unknot_of_finrank_hatSpace_eq_one hmodel h2 fun s => (hzero s).2 (h s)
  have hg : 2 ≤ Knot.genus K := by
    by_contra hg
    refine hs ((hzero s).1 (DehnSurgery.finrank_hatSpace_eq_one_of_genus_le hmodel hcol hC ?_))
    have : Knot.genus K = 0 := by omega
    rw [this]
    exact abs_nonneg s
  obtain ⟨hg1, hg2⟩ := one_lt_finrank_hatSpace_outer hmodel hcol hC hV (by omega)
  have hout : (∀ s : ℤ, 2 ≤ |s| → R s = 0) → (R 1 = 0 ↔ R (-1) = 0) := fun h => by
    have : Knot.genus K = 2 := by
      by_contra h3
      exact hg1.ne' ((hzero _).2 (h _ (by rw [abs_of_pos] <;> omega)))
    rw [this] at hg1 hg2
    exact ⟨fun h1 => absurd ((hzero _).2 h1) hg1.ne', fun h1 => absurd ((hzero _).2 h1) hg2.ne'⟩
  rcases residues_lt_iff_or_eq_two hW' hE hσ₀ hσ (by omega) hq hco hout with hπ | h | h
  · refine Or.inr ?_
    have htop := top_degree_bound hσ₀ hσ (by omega) hq hco hW' hE
      (fun t ht => by_contra fun hd =>
        ht (eq_zero_of_not_dvd hσ₀ hσ hW' hE (by omega) hq hco hπ hd)) hs
    rcases le_or_gt P q with hPq | hPq
    · exact absurd (htop.1 hPq) (by omega)
    · exact ⟨hPq, htop.2 hPq, hπ⟩
  · exact Or.inl h
  · exact absurd ((hzero _).2 (h ((Knot.genus K : ℤ) - 1) (by omega))) hg1.ne'

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- **The Dedekind sum of the slope vanishes**, so the numerator divides `q ^ 2 + 1`. -/
theorem dvd_sq_add_one_of_opposite (hT : T.IsZeroFramed) {P q : ℕ} (hP : 2 ≤ P) (hq : 1 ≤ q)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (P : ℤ))
      (fun _ => (q : ℤ)) oM)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -(P : ℤ))
      (fun _ => (q : ℤ)) oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    Nat.Coprime P q ∧ (P : ℤ) ∣ (q : ℤ) ^ 2 + 1 := by
  have hco : Nat.Coprime P q := Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_slope hM)
  refine ⟨hco, dvd_sq_add_one_of_dedekindSum_neg_eq (by omega) hq hco.symm ?_⟩
  exact dedekindSum_eq (r := -(q : ℤ)) (by omega) hM
    (hM'.neg_coefficients fun _ => Or.inr ⟨(neg_neg _).symm, rfl⟩) hT he

end FarFloer.Cosmetic

end
