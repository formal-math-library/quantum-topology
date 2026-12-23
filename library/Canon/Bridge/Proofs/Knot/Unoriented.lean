import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Knot.Standard
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# Oriented and unoriented link types in periods `2π` and one

Reversing and relabelling components commute with the change of
parameter `Knot.Link.toPeriodOne`; under it equivalence of oriented and of unoriented links are
`Canon.Link.IsIsotopic` and `Canon.Link.IsIsotopicUnoriented`, and the trivial knots and links
correspond.
-/

noncomputable section

open scoped Manifold
open Real

namespace Knot

namespace Link

variable {n : ℕ}

/-- Every link of period one is the period-one form of a link. -/
theorem toPeriodOne_ofPeriodOne (M : Canon.Link) :
    (ofPeriodOne M (Equiv.refl _)).toPeriodOne = M := by
  obtain ⟨m, c, _, _, _, _⟩ := M
  refine Canon.Link.mk_congr ?_ ..
  change ∀ (i : Fin m) (t : ℝ), c i ((2 * π)⁻¹ * (2 * π * t)) = c i t
  intro i t
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- Reversing components commutes with passing to period one. -/
theorem toPeriodOne_reorient (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (ε : Fin n → Bool) :
    (L.reorient ε).toPeriodOne = L.toPeriodOne.reverseComponents ε := by
  refine Canon.Link.mk_congr ?_ ..
  intro i t
  change L i (flip (ε i) (2 * π * t)) = if ε i then L i (2 * π * -t) else L i (2 * π * t)
  cases ε i
  · simp [flip]
  · simp [flip, mul_neg]

/-- Reversing every component commutes with passing to period one. -/
theorem toPeriodOne_reverse (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.toPeriodOne = L.toPeriodOne.reverse :=
  toPeriodOne_reorient L _

/-- A relabelled link keeps its type after passing to period one. -/
theorem isIsotopic_toPeriodOne_reindex
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (σ : Equiv.Perm (Fin n))
    :
    L.toPeriodOne.IsIsotopic (L.reindex σ).toPeriodOne :=
  Canon.Link.isIsotopic_of_curve_eq σ (Equiv.refl _) fun _ => rfl

/-- Equivalence of oriented links is isotopy after passing to period one. -/
theorem isIsotopic_toPeriodOne_iff_equivalent
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toPeriodOne.IsIsotopic L'.toPeriodOne ↔ L.Equivalent L' := by
  refine ⟨equivalent_of_isIsotopic_toPeriodOne, ?_⟩
  rintro ⟨σ, h⟩
  exact (isIsotopic_toPeriodOne_reindex L σ).trans (isIsotopic_toPeriodOne h)

/-- Equivalence of unoriented links is unoriented isotopy after passing to period one. -/
theorem isIsotopicUnoriented_toPeriodOne_iff
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toPeriodOne.IsIsotopicUnoriented L'.toPeriodOne ↔ L.UnorientedEquivalent L' := by
  constructor
  · rintro ⟨(r : Fin n → Bool), h⟩
    rw [← toPeriodOne_reorient, isIsotopic_toPeriodOne_iff_equivalent] at h
    exact (unorientedEquivalent_reorient L r).trans h.unorientedEquivalent
  · rintro ⟨σ, ε, h⟩
    refine (isIsotopic_toPeriodOne_reindex L σ).isIsotopicUnoriented.trans ⟨ε, ?_⟩
    rw [← toPeriodOne_reorient]
    exact isIsotopic_toPeriodOne h

/-- The model `Knot.unlink` of the trivial link is the unlink of period one. -/
theorem toPeriodOne_unlink (n : ℕ) : (Knot.unlink n).toPeriodOne = Canon.Link.unlink n :=
  Canon.Link.mk_congr (fun _ _ => rfl) ..

/-- A link is an unlink in period one exactly when it is, unoriented, the trivial link. -/
theorem isUnlink_toPeriodOne_iff
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toPeriodOne.IsUnlink ↔ L.UnorientedEquivalent (trivialLink n) := by
  have he := (unlink_isotopic_trivialLink n).equivalent.unorientedEquivalent
  change L.toPeriodOne.IsIsotopicUnoriented (Canon.Link.unlink n) ↔ _
  rw [← toPeriodOne_unlink, isIsotopicUnoriented_toPeriodOne_iff]
  exact ⟨fun h => h.trans he, fun h => h.trans he.symm⟩

/-- A knot is an unknot in period one exactly when it is isotopic to the plane circle. -/
theorem isUnknot_toPeriodOne_iff
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOne.IsUnknot ↔ K.IsUnknot := by
  have hu : Knot.unlink 1 = unknot := by
    refine Link.ext fun i t => ?_
    change unlinkCurve i t = unknotCurve t
    simp [unlinkCurve, unknotCurve, Fin.fin_one_eq_zero i]
  change K.toPeriodOne.IsIsotopicUnoriented (Canon.Link.unlink 1) ↔ _
  rw [← toPeriodOne_unlink, hu, isIsotopicUnoriented_toPeriodOne_iff, unorientedEquivalent_iff]
  refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
  have h' := h.reverse
  rw [reverse_reverse] at h'
  exact h'.trans unknot_isotopic_reverse.symm

end Link

end Knot
