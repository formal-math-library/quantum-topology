import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Steps
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Gamma
import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointNarrow

/-!
# One step of the filtration by index

In a step of the filtration the bordisms inside one allowed open set include locally in the
narrow bordisms, these in a class given by critical data on which an open condition has been
imposed, and that class in the one without the condition.  So the bordisms inside one allowed
open set include locally in the larger class, and cancelling pairs attached to reach a subdiagram
are attached to reach one in which it includes locally.

## Main results

* `CobordismLow.Local.IsPairAttached.comp_isLocal` and its form for inclusions of subdiagrams,
  `homOfLE_trans`.
* `CobordismLow.DimensionTwo.Generation.isLocal_singleSub_le_criticalSub`: the three inclusions.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherCat

namespace CobordismLow.Local

variable {N : ℕ} {O L B X Y Z : Diagram N} {w : O ⟶ X} {inc : X ⟶ Y} {q : Y ⟶ Z}

/-- A step of pairs followed by a local map is one. -/
theorem IsPairAttached.comp_isLocal {l : O ⟶ L} {b : L ⟶ B} (h : IsPairAttached w l b inc)
    (hq : IsLocal q) : IsPairAttached w l b (inc ≫ q) := by
  obtain ⟨P, W, X', R, Y', a, w', b', w'', e, j, c, d, f, hP, hW, he, hj, hk, hk', hY', hf, hd,
    rfl⟩ := h
  exact ⟨P, W, X', R, Y', a, w', b', w'', e, j, c, d, f ≫ q, hP, hW, he, hj, hk, hk', hY',
    hf.comp hq, hd, (Category.assoc _ _ _).symm⟩

section Subdiagrams

variable {F : Diagram N} {U V W : Sub F}

/-- Composites of local inclusions are local inclusions. -/
theorem IsLocal.homOfLE_trans {h : U ≤ V} {h' : V ≤ W} (hl : IsLocal (Sub.homOfLE h))
    (hl' : IsLocal (Sub.homOfLE h')) : IsLocal (Sub.homOfLE (h.trans h')) :=
  Sub.homOfLE_comp h h' ▸ hl.comp hl'

/-- A step of pairs into a subdiagram which includes locally in another is one into that one. -/
theorem IsPairAttached.homOfLE_trans {w : O ⟶ U.toDiagram} {l : O ⟶ L} {b : L ⟶ B} {h : U ≤ V}
    {h' : V ≤ W} (hp : IsPairAttached w l b (Sub.homOfLE h)) (hl : IsLocal (Sub.homOfLE h')) :
    IsPairAttached w l b (Sub.homOfLE (h.trans h')) :=
  Sub.homOfLE_comp h h' ▸ hp.comp_isLocal hl

end Subdiagrams

end CobordismLow.Local

namespace CobordismLow.DimensionTwo.Generation

open Framed Opens
open Local (Sub IsLocal)

variable {G : Tower.PartProperty labelType} {Q Q₀ : CriticalData → Prop}
  (hG : Tower.IsPartProperty G) (hQ₀ : IsOpenCondition Q₀)
  (hGP : ∀ {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W : Set (Point 2 a.len)), IsOpen W →
      G σ W → ∀ p : σ.family.total, p.1 ∈ W → IsCriticalIn Q₀ σ p)
  (hallowed : ∀ {m : ℕ} {k : Fin 2 → ℕ} (y : StructuredFamily (fieldStructure labelType) m k ⦋0⦌),
    (∀ p, IsCriticalIn Q₀ y p) → ∀ e : Ambient 2,
      ((e, stdSimplex.vertex 0) : Point 2 0) ∈ y.family.total →
        ∃ W : Set (Point 2 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ G y W)
  (hle : criticalSub Q₀ ≤ criticalSub Q) (hslope : IsLocal (Local.Sub.homOfLE hle))

include hQ₀ hGP hallowed hle hslope

/-- **The three inclusions of a step.** Let the allowed parts have critical data in the open
condition `Q₀`, let each point of a bordism with such data have an allowed neighbourhood, and let
the bordisms with data in `Q₀` include locally in those with data in `Q`.  Then the bordisms
inside one allowed open set include locally in the latter. -/
theorem isLocal_singleSub_le_criticalSub (h : Tower.singleSub hG ≤ criticalSub Q) :
    IsLocal (Local.Sub.homOfLE h) := by
  revert hle hslope
  rw [criticalSub_eq_pointSub hQ₀]
  intro hle hslope
  exact ((Tower.isLocal_singleSub_le_narrowSub hG).homOfLE_trans
    (Tower.isLocal_narrowSub_pointSub hG (isPointProperty_isCriticalIn hQ₀) hGP
      hallowed)).homOfLE_trans hslope

end CobordismLow.DimensionTwo.Generation
