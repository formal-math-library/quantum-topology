/-
Tests for the Khovanov–Rozansky homology of an oriented link.
-/
import Canon.KhovanovRozansky.HomologyOfLink
import Canon.KhovanovRozansky.LinkHomology.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.KhovanovRozansky.LinkHomologyDiagrams
import Canon.Lemmas.Diagram.KinkedUnlink

/-!
# Tests for the Khovanov–Rozansky homology of an oriented link

Every link has a diagram, so the homology is defined for every link.  The homology of the unknot
is computed for every `n` from any diagram without crossings, such as the round diagram: the
cohomology ring of the projective space of dimension `n - 1` with its grading shifted, in
cohomological degree `0`.

For `n = 2` the homology is computed from every diagram: two diagrams of isotopic links give
isomorphic spaces in every bidegree, the spaces are the rational Khovanov homology of the mirror
image with the second degree reversed, and the values for the unknot, for the Hopf link with
linking number `-1` and for two unlinked circles are found from an arbitrary diagram.  For
`n = 1` the diagram of the unknot with one crossing gives the homology of the round diagram.
-/

namespace KhovanovRozansky.HomologyOfLinkSanity

open scoped Manifold TensorProduct

open Diagram Diagram.Example

/-- The round diagram of the unknot, without crossings, with the direction `dir`. -/
def roundUnknot (dir : Fin 1 → Bool) : DiagramOf Knot.unknot :=
  ⟨unlink 1, unlinkOrientation 1 dir, PD.PresentsSanity.isDiagramOf_unknot _⟩

/-- The diagram of the unknot with one crossing. -/
def kinkUnknot : DiagramOf Knot.unknot :=
  ⟨kink, kinkOrientation, PD.PresentsSanity.isDiagramOf_kinkCode_unknot⟩

/-- The standard diagram, with two crossings, of the Hopf link whose components have linking
number `-1`. -/
def hopfDiagram : DiagramOf Knot.hopfLink :=
  ⟨hopf, hopfOrientationNeg, PD.PresentsSanity.isDiagramOf_hopfLink.1⟩

/-- Existence. Every oriented link in `ℝ³` has a diagram, so its homology is defined. -/
theorem nonempty_diagramOf {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    Nonempty (DiagramOf L) := by
  obtain ⟨D, o, h⟩ := PD.exists_isDiagramOf_link L
  exact ⟨⟨D, o, h⟩⟩

/-- Example, the value of the source. For every `n` the homology of the unknot, computed from any
diagram without crossings, is the cohomology ring of the projective space of dimension `n - 1`
with its grading shifted by `1 - n`, in cohomological degree `0`: one dimension in each of the
degrees `1 - n, 3 - n, …, n - 1`, and nothing else. -/
theorem finrank_homologyOfLink_unknot (n : ℕ) (d : DiagramOf Knot.unknot)
    (hd : d.code.numCrossings = 0) (i j : ℤ) :
    Module.finrank ℚ (homologyOfLink n d i j)
      = if i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 :=
  finrank_linkHomology_of_isDiagramOf_unknot d.isDiagramOf hd n i j

/-- Example. The round diagram, with either direction, is a diagram of the unknot without
crossings: for `n = 3` its homology has dimension one in the bidegrees `(0, -2)`, `(0, 0)` and
`(0, 2)`, and vanishes in the bidegrees `(0, 1)` and `(1, 0)`. -/
theorem finrank_homologyOfLink_three_roundUnknot (dir : Fin 1 → Bool) :
    Module.finrank ℚ (homologyOfLink 3 (roundUnknot dir) 0 (-2)) = 1 ∧
      Module.finrank ℚ (homologyOfLink 3 (roundUnknot dir) 0 0) = 1 ∧
      Module.finrank ℚ (homologyOfLink 3 (roundUnknot dir) 0 2) = 1 ∧
      Module.finrank ℚ (homologyOfLink 3 (roundUnknot dir) 0 1) = 0 ∧
      Module.finrank ℚ (homologyOfLink 3 (roundUnknot dir) 1 0) = 0 := by
  have h (i j : ℤ) := finrank_homologyOfLink_unknot 3 (roundUnknot dir) rfl i j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h, if_pos ⟨rfl, 0, by norm_num, by norm_num⟩]
  · rw [h, if_pos ⟨rfl, 1, by norm_num, by norm_num⟩]
  · rw [h, if_pos ⟨rfl, 2, by norm_num, by norm_num⟩]
  · rw [h, if_neg]
    rintro ⟨-, a, -, ha⟩
    omega
  · rw [h, if_neg fun h' => absurd h'.1 one_ne_zero]

/-- Outside the range of the source. For `n = 0` the homology of the unknot, computed from a
diagram without crossings, vanishes in every bidegree. -/
theorem finrank_homologyOfLink_zero_unknot (d : DiagramOf Knot.unknot)
    (hd : d.code.numCrossings = 0) (i j : ℤ) :
    Module.finrank ℚ (homologyOfLink 0 d i j) = 0 := by
  rw [finrank_homologyOfLink_unknot 0 d hd, if_neg]
  rintro ⟨-, a, ha, -⟩
  exact absurd ha (Nat.not_lt_zero a)

/-- Property, for `n = 2`. The homology does not depend on the diagram, and it is an invariant
of the link: two diagrams of isotopic links give isomorphic spaces in every bidegree. -/
theorem nonempty_homologyOfLink_two_linearEquiv {k : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (d : DiagramOf L) (d' : DiagramOf L') (hL : L.IsotopicB L') (i j : ℤ) :
    Nonempty (homologyOfLink 2 d i j ≃ₗ[ℚ] homologyOfLink 2 d' i j) :=
  nonempty_linkHomology_two_linearEquiv_of_isDiagramOf d.isDiagramOf d'.isDiagramOf hL i j

/-- Property, for `n = 2`. The homology of `L` in the bidegree `(i, j)` is the Khovanov homology
with integer coefficients, tensored with `ℚ`, of the mirror image of `L` in the bidegree
`(i, -j)`, computed from any diagram of the mirror image. -/
theorem nonempty_homologyOfLink_two_linearEquiv_khovanov {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (d : DiagramOf L) (D' : Diagram.PD) (o' : D'.Orientation) (hD' : D'.IsDiagramOf o' L.mirror)
    (i j : ℤ) :
    Nonempty (homologyOfLink 2 d i j ≃ₗ[ℚ] ℚ ⊗[ℤ] KhovanovB.homology ℤ D' o' i (-j)) :=
  nonempty_linkHomology_two_linearEquiv_rat_tensor d.isDiagramOf hD' i j

/-- Value, for `n = 2`. Every diagram of the unknot gives the homology of the round diagram: one
dimension in the bidegrees `(0, -1)` and `(0, 1)`, and nothing else. -/
theorem finrank_homologyOfLink_two_unknot (d : DiagramOf Knot.unknot) (i j : ℤ) :
    Module.finrank ℚ (homologyOfLink 2 d i j) = if i = 0 ∧ (j = -1 ∨ j = 1) then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_homologyOfLink_two_linearEquiv d (roundUnknot fun _ => false)
    (Knot.Link.IsotopicB.refl _) i j
  rw [e.finrank_eq, finrank_homologyOfLink_unknot 2 _ rfl]
  refine if_congr (and_congr Iff.rfl ⟨?_, ?_⟩) rfl rfl
  · rintro ⟨a, ha, rfl⟩
    interval_cases a
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩

/-- Value, for `n = 2`. Every diagram of the Hopf link whose components have linking number `-1`
gives one dimension in the bidegrees `(0, 0)`, `(0, -2)`, `(2, -4)` and `(2, -6)`, and nothing
else: the classes outside the cohomological degree `0` lie in the degree `2`. -/
theorem finrank_homologyOfLink_two_hopfLink (d : DiagramOf Knot.hopfLink) (i j : ℤ) :
    Module.finrank ℚ (homologyOfLink 2 d i j)
      = if (i = 0 ∧ (j = 0 ∨ j = -2)) ∨ (i = 2 ∧ (j = -4 ∨ j = -6)) then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_homologyOfLink_two_linearEquiv d hopfDiagram
    (Knot.Link.IsotopicB.refl _) i j
  rw [e.finrank_eq]
  exact finrank_linkHomology_two_hopf_neg i j

/-- Value, for `n = 2`. Every diagram of two unlinked circles gives two dimensions in the
bidegree `(0, 0)`, one dimension in each of the bidegrees `(0, -2)` and `(0, 2)`, and nothing
else: the tensor square of the homology of the unknot. -/
theorem finrank_homologyOfLink_two_unlink_two (d : DiagramOf (Knot.unlink 2)) (i j : ℤ) :
    Module.finrank ℚ (homologyOfLink 2 d i j)
      = if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ (j = -2 ∨ j = 2) then 1 else 0 := by
  have h0 : (unlink 2).IsDiagramOf (unlinkOrientation 2 fun _ => false)
      (Knot.unlink 2).mirror := by
    rw [Diagram.mirror_unlink_eq]
    exact (PD.PresentsSanity.isDiagramOf_unlink_iff 2 _ _).2 (Knot.Link.IsotopicB.refl _)
  obtain ⟨e⟩ : Nonempty (homologyOfLink 2 d i j ≃ₗ[ℚ]
      KhovanovB.homology ℚ (unlink 2) (unlinkOrientation 2 fun _ => false) i (-j)) :=
    nonempty_linkHomology_two_linearEquiv_homology_of_isDiagramOf_mirror d.isDiagramOf h0 i j
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := KhovanovB.HomologySanity.homology_unlink_two ℚ
    (unlinkOrientation 2 fun _ => false)
  by_cases h : i = 0 ∧ (j = 0 ∨ j = -2 ∨ j = 2)
  · obtain ⟨rfl, rfl | rfl | rfl⟩ := h
    · rw [if_pos ⟨rfl, rfl⟩, (e.trans e2).finrank_eq, Module.finrank_prod, Module.finrank_self]
    · rw [if_neg (by norm_num), if_pos ⟨rfl, Or.inl rfl⟩, (e.trans e3).finrank_eq,
        Module.finrank_self]
    · rw [if_neg (by norm_num), if_pos ⟨rfl, Or.inr rfl⟩, (e.trans e1).finrank_eq,
        Module.finrank_self]
  · have := KhovanovB.HomologySanity.homology_unlink_two_eq_zero ℚ
      (unlinkOrientation 2 fun _ => false) i (-j) (by
        simp only [ne_eq, Prod.mk.injEq, not_and]
        omega)
    have : Subsingleton (homologyOfLink 2 d i j) := e.toEquiv.subsingleton
    rw [Module.finrank_zero_of_subsingleton, if_neg (fun h' => h ⟨h'.1, Or.inl h'.2⟩),
      if_neg fun h' => h ⟨h'.1, Or.inr h'.2⟩]

/-- Value, for `n = 1`. The diagram of the unknot with one crossing gives the homology of the
round diagram, the ground field in the bidegree `(0, 0)` and nothing else. -/
theorem finrank_homologyOfLink_one_kinkUnknot (dir : Fin 1 → Bool) (i j : ℤ) :
    Module.finrank ℚ (homologyOfLink 1 kinkUnknot i j) = (if i = 0 ∧ j = 0 then 1 else 0) ∧
      Module.finrank ℚ (homologyOfLink 1 (roundUnknot dir) i j)
        = if i = 0 ∧ j = 0 then 1 else 0 := by
  refine ⟨(finrank_linkHomology_one_kink i j).1, ?_⟩
  rw [finrank_homologyOfLink_unknot 1 _ rfl]
  refine if_congr (and_congr Iff.rfl ⟨?_, ?_⟩) rfl rfl
  · rintro ⟨a, ha, rfl⟩
    interval_cases a
    norm_num
  · rintro rfl
    exact ⟨0, by norm_num, by norm_num⟩

end KhovanovRozansky.HomologyOfLinkSanity
