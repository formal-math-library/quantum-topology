/-
The 2-simplex of the turn around a puncture.
-/
import Canon.Lemmas.FactorizationHomology.PunctureTurn

/-!
# The cell of the turn around a puncture

## Main results

* `FactorizationHomology.Mfld2Op.isPunctureTurnCell_iff_eq_homotopy`
* `FactorizationHomology.Mfld2Op.existsUnique_isPunctureTurnCell`
-/

universe u

open CategoryTheory InfinityCat Simplicial

namespace FactorizationHomology.Mfld2Op

open Surface

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{u} false ⟶ S'} {x : (Mfld2Op.{u} false).1 _⦋2⦌}

/-- The cell of the turn is the homotopy that the loop of embeddings of a disc carried once around
the puncture gives. -/
theorem isPunctureTurnCell_iff_eq_homotopy {hc : IsProperAtEnd c}
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn e j c hc γ) :
    IsPunctureTurnCell e j c x ↔ x = OperadicNerve.homotopy γ :=
  ⟨fun ⟨_, _, hγ', hx⟩ => isPunctureTurn_unique hγ hγ' ▸ hx, fun hx => ⟨hc, γ, hγ, hx⟩⟩

/-- **The turn around a puncture is one cell:** beside a puncture there is exactly one 2-simplex of
surfaces of the turn. -/
theorem existsUnique_isPunctureTurnCell (h : IsPlaneBesidePuncture e j c) :
    ∃! x, IsPunctureTurnCell e j c x := by
  obtain ⟨γ, hγ⟩ := exists_isPunctureTurn h (isProperAtEnd_of_comp_eq h.1 h.2)
  exact ⟨_, (isPunctureTurnCell_iff_eq_homotopy hγ).2 rfl,
    fun _ => (isPunctureTurnCell_iff_eq_homotopy hγ).1⟩

end FactorizationHomology.Mfld2Op
