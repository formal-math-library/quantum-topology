import Canon.CobordismLow.DimensionTwo.Proofs.Small.NarrowLocal
import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointConditions

/-!
# Narrow bordisms inside a class given at points

When the allowed parts only contain points with a condition and every point with the condition has
an allowed neighbourhood at one parameter, the narrow bordisms include locally in the bordisms all
of whose points satisfy the condition: slabs decide such a class, so it contains all stages.

## Main results

* `CobordismLow.Tower.narrowSub_le_pointSub`, `CobordismLow.Tower.isLocal_narrowSub_pointSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord)

variable {n : ℕ} {D : FieldType n} {G : PartProperty D} {P : PointProperty D}
  (hG : IsPartProperty G) (hP : IsPointProperty P)
  (hGP : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) (W : Set (Point n a.len)), IsOpen W →
      G σ W → ∀ p : σ.family.total, p.1 ∈ W → P σ p)

include hGP in
/-- Families coloured by allowed parts near each parameter satisfy the condition everywhere. -/
theorem narrowSub_le_pointSub : narrowSub hG ≤ pointSub hP := by
  intro d L σ hσ
  refine isLocalInParameter_pointSub hP (l := L.unop.len) σ fun s ↦ ?_
  obtain ⟨S, O, hO, hs, h⟩ := hσ s
  refine ⟨O, hO, hs, fun u hu q ↦ ?_⟩
  obtain ⟨N, c, -, W, hW, hWc⟩ := h u hu
  exact hGP _ _ (hW (c q)) (hWc q).2 q (hWc q).1

include hGP in
/-- **Narrow bordisms are local in a class given at points** when each point with the condition
has an allowed neighbourhood at one parameter. -/
theorem isLocal_narrowSub_pointSub
    (hallowed : ∀ {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌),
      (∀ p, P y p) → ∀ e : Bordism.Ambient n, (e, stdSimplex.vertex 0) ∈ y.family.total →
        ∃ W : Set (Point n 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ G y W) :
    Local.IsLocal (Local.Sub.homOfLE (narrowSub_le_pointSub hG hP hGP)) :=
  isLocal_narrowSub hG (isHereditary_pointSub hP 0) (isLocalInParameter_pointSub hP)
    (hasMargin_pointSub hP) (stageTower_le_pointSub hP (narrowSub_le_pointSub hG hP hGP) n)
    (narrowSub_le_pointSub hG hP hGP) fun y hy e he ↦ hallowed y hy e he

end CobordismLow.Tower
