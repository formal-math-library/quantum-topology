/-
Knots that no Vassiliev invariant separates have the same Jones polynomial.
-/
import Canon.Knot.FiniteType.Separation.Statements
import Canon.JonesUnknot.Proofs.SimpleDiagrams
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.VassilievSphere
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Canon.Lemmas.Vassiliev.BirmanLin
import Canon.LinkPoly.ColoredJonesRatio

/-!
# Vassiliev invariants and the Jones polynomial of knots in the sphere

By Birman and Lin the coefficients of the Jones polynomial at `t = e ^ h` are Vassiliev
invariants, and the expansion determines the polynomial.  So the hypothesis of each of Vassiliev's
two conjectures makes the Jones polynomials equal, and the conjecture for the unknot holds for the
knots with an adequate diagram.  These are partial results, not proofs of the conjectures.
-/

open scoped Manifold
open Metric

namespace ConjectureProofs.Separation

open Knot Diagram LinkPoly LaurentPolynomial

/- The links of `ℝ³` in the statements carry the charts of a normed space on itself. -/
attribute [local instance 2000] chartedSpaceSelf

variable {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {P₁ P₂ : PD} {o₁ : P₁.Orientation} {o₂ : P₂.Orientation}

/-- Each coefficient of the expansion of the Jones polynomial is a Vassiliev invariant of the
knots of the sphere. -/
theorem exists_isVassilievOfOrderLE_coeff_jones_sphere (n : ℕ) :
    ∃ v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℚ,
      Link.IsVassilievOfOrderLE n v ∧
        ∀ K (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
          v K = PowerSeries.coeff n (expExpansion (1 / 2) (jones P o)) := by
  obtain ⟨S, hS, hV⟩ := Vassiliev.exists_isVassilievOfOrderLE_coeff_jones ℚ
  choose k hk using fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 =>
    K.exists_isotopic_toSphere
  have hinv : ∀ L L', L.IsotopicB L' → PowerSeries.coeff n (S L) = PowerSeries.coeff n (S L') := by
    intro L L' h
    simpa using (hV n).1 L L' h
  refine ⟨fun K => PowerSeries.coeff n (S (k K)), ?_, fun K P o ⟨L, hKL, hPL⟩ => ?_⟩
  · refine Link.isVassilievOfOrderLE_of_comp_toSphere
      (fun A B h => hinv _ _ (Link.isotopic_of_isotopic_toSphere
        ((hk A).symm.trans (h.trans (hk B))))) ?_
    have he : (fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
        PowerSeries.coeff n (S (k L.toSphere))) =
        fun L => algebraMap ℚ ℚ (PowerSeries.coeff n (S L)) := funext fun L => by
      simpa using hinv _ _ (Link.isotopic_of_isotopic_toSphere (hk L.toSphere).symm)
    rw [he]
    exact hV n
  · rw [hS L P o hPL]
    exact hinv _ _ (Link.isotopic_of_isotopic_toSphere ((hk K).symm.trans hKL))

/-- Knots that no rational Vassiliev invariant separates have the same Jones polynomial. -/
theorem jones_eq_of_forall_isVassilievOfOrderLE
    (h : ∀ (d : ℕ) (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℚ),
      Link.IsVassilievOfOrderLE d v → v K₁ = v K₂)
    (h₁ : P₁.IsDiagramOfSphere o₁ K₁) (h₂ : P₂.IsDiagramOfSphere o₂ K₂) :
    jones P₁ o₁ = jones P₂ o₂ := by
  refine expExpansion_injective (c := 1 / 2) (by norm_num) (PowerSeries.ext fun n => ?_)
  obtain ⟨v, hv, hval⟩ := exists_isVassilievOfOrderLE_coeff_jones_sphere n
  rw [← hval K₁ P₁ o₁ h₁, ← hval K₂ P₂ o₂ h₂]
  exact h n v hv

/-- A knot that no rational Vassiliev invariant separates from the unknot has Jones polynomial
`1`. -/
theorem jones_eq_one_of_forall_isVassilievOfOrderLE
    (h : ∀ (d : ℕ) (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℚ),
      Link.IsVassilievOfOrderLE d v → v K₁ = v unknot.toSphere)
    (h₁ : P₁.IsDiagramOfSphere o₁ K₁) : jones P₁ o₁ = 1 := by
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOfSphere_link unknot.toSphere
  rw [jones_eq_of_forall_isVassilievOfOrderLE h h₁ hP]
  have hU : LinkPoly.roundCircle.IsDiagramOfSphere roundCircleOrientation
      (Knot.unlink 1).toSphere :=
    PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl
  have hu : (Knot.unlink 1).IsotopicB Knot.unknot :=
    (Knot.unlink_isotopic_trivialLink 1).trans Knot.trivialLink_one_isotopic_unknot
  obtain ⟨L, hL, hR⟩ := hU
  rw [ConjectureProofs.JonesUnknot.jones_eq_of_isDiagramOfSphere hP
    ⟨L, hu.toSphere.symm.trans hL, hR⟩]
  exact jones_of_crossingless_of_loops_eq_one _ _ rfl rfl

/-- Vassiliev's conjecture for the unknot holds for the knots with an adequate diagram. -/
theorem isotopic_unknot_of_forall_isVassilievOfOrderLE_of_isAdequate
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v K₁ = v unknot.toSphere)
    (h₁ : P₁.IsDiagramOfSphere o₁ K₁) (ha : P₁.IsAdequate) :
    K₁.IsotopicB unknot.toSphere :=
  ConjectureProofs.JonesUnknot.isotopic_unknot_of_jones_eq_one_of_isAdequate h₁
    (jones_eq_one_of_forall_isVassilievOfOrderLE (fun d v => h ℚ d v) h₁) h₁ ha

end ConjectureProofs.Separation
