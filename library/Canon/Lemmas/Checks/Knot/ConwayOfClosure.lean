/-
The Conway polynomial of a braid is Conway's invariant of the closed braid.
-/
import Canon.Alexander.ConwayPolynomial
import Canon.Lemmas.KhovanovRozansky.UnknotDiagram
import Canon.Lemmas.MelvinMorton.ConwayDiagram
import Canon.Lemmas.SkeinInduction.Unique

/-!
# The Conway polynomial of a closed braid as an invariant of links

In the book of Chmutov, Duzhin and Mostovoy the Conway polynomial is the invariant `C` of oriented
links with the properties `C(unknot) = 1` and `C(L₊) - C(L₋) = t C(L₀)`, the three links having
diagrams that differ at one crossing. In the library `Burau.conwayPolynomial` is a function of
braids. It is shown here that exactly one invariant of the oriented links of `ℝ³` has the two
properties, and that its value on a closure of a braid `β` is `Burau.conwayPolynomial β`. Every
link is a closure of a braid (`Braid.exists_isClosure_mk`), so the two notions are the same.

## Main definitions

* `IsConway C`: `C` is an isotopy invariant of oriented links with Conway's two properties.

## Main results

* `existsUnique_isConway`: there is exactly one such invariant.
* `IsConway.apply_eq`: its value on a closure of a braid.
-/

open scoped Manifold

open Diagram

namespace Checks.ConwayOfClosure

/-- An invariant of the oriented links of `ℝ³` with at least one component, with values in the
polynomials over `ℤ`, that is `1` on the unknot and satisfies Conway's relation: if `L₊`, `L₋` and
`L₀` have diagrams that are the same outside one crossing, which is positive, negative and smoothed,
then `C(L₊) - C(L₋) = t C(L₀)`. -/
structure IsConway
    (C : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → Polynomial ℤ) : Prop where
  /-- Isotopic links have the same value. -/
  isotopic : ∀ n L L', L.IsotopicB L' → C n L = C n L'
  /-- The unknot has the value one. -/
  unknot : C 0 Knot.unknot = 1
  /-- Conway's relation. -/
  skein : ∀ (n m : ℕ) (Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (L0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)) (P M Z : Σ D : PD, D.Orientation),
    PD.IsSkeinTriple P M Z → P.1.IsDiagramOf P.2 Lp → M.1.IsDiagramOf M.2 Lm →
      Z.1.IsDiagramOf Z.2 L0 → C n Lp - C n Lm = Polynomial.X * C m L0

/-- The Conway polynomial of a diagram of a closure of a braid is the one of the braid. -/
theorem conway_eq_of_isClosure {m : ℕ} [NeZero m] {β : Braid.BraidGroup m} {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : Braid.IsClosure β L) {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOf o L) :
    LinkPoly.conway D o = Burau.conwayPolynomial β := by
  obtain ⟨w, rfl, hw⟩ := h.exists_isDiagramOf
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [LinkPoly.conway_eq_of_isDiagramOf hD hw]
  exact LinkPoly.isHomflyPT_conway.apply_closureDiagram_eq_conwayPolynomial w

/-- The Conway polynomial of diagrams has Conway's two properties. -/
theorem exists_isConway : ∃ C, IsConway C ∧ ∀ n L, ∀ (D : PD) (o : D.Orientation),
    D.IsDiagramOf o L → C n L = LinkPoly.conway D o := by
  choose D o hD using fun (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) =>
    PD.exists_isDiagramOf_link L
  have key (n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (D' : PD)
      (o' : D'.Orientation) (h : D'.IsDiagramOf o' L) :
      LinkPoly.conway (D n L) (o n L) = LinkPoly.conway D' o' :=
    LinkPoly.conway_eq_of_isDiagramOf (hD n L) h
  refine ⟨fun n L => LinkPoly.conway (D n L) (o n L), ⟨fun n L L' h => ?_, ?_, ?_⟩, key⟩
  · exact (key n L' _ _ ((hD n L).of_isotopic h)).symm
  · obtain ⟨D', o', h, h0⟩ := KhovanovRozansky.exists_isDiagramOf_unknot
    exact (key 0 _ D' o' h).trans (LinkPoly.isHomflyPT_conway.unknot ⟨D', o'⟩ h0
      (KhovanovRozansky.loops_eq_of_isDiagramOf_of_numCrossings_eq_zero h h0))
  · intro n m Lp Lm L0 P M Z h hP hM hZ
    have := LinkPoly.isHomflyPT_conway.skein P M Z P.1.planar.out h
    simp only [key n Lp _ _ hP, key n Lm _ _ hM, key m L0 _ _ hZ]
    simpa using this

/-- Two invariants with Conway's properties are equal. -/
theorem IsConway.eq {C C' : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) →
    Polynomial ℤ} (h : IsConway C) (h' : IsConway C') : C = C' :=
  funext fun n => funext fun L => Knot.skein_unique isUnit_one isUnit_one
    Polynomial.isRegular_X.left h.isotopic h'.isotopic
    (fun n m Lp Lm L0 P M Z t hP hM hZ => by
      simpa using h.skein n m Lp Lm L0 P M Z t hP hM hZ)
    (fun n m Lp Lm L0 P M Z t hP hM hZ => by
      simpa using h'.skein n m Lp Lm L0 P M Z t hP hM hZ)
    (h.unknot.trans h'.unknot.symm) n L

/-- **The Conway polynomial exists and is unique.** -/
theorem existsUnique_isConway : ∃! C, IsConway C :=
  let ⟨C, h, _⟩ := exists_isConway
  ⟨C, h, fun _ h' => h'.eq h⟩

/-- The value of the Conway polynomial on a closure of a braid. -/
theorem IsConway.apply_eq {C : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) →
    Polynomial ℤ} (hC : IsConway C) {m : ℕ} [NeZero m] {β : Braid.BraidGroup m} {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} (h : Braid.IsClosure β L) :
    C n L = Burau.conwayPolynomial β := by
  obtain ⟨C', h', hv⟩ := exists_isConway
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link L
  rw [hC.eq h', hv n L D o hD, conway_eq_of_isClosure h hD]

end Checks.ConwayOfClosure
