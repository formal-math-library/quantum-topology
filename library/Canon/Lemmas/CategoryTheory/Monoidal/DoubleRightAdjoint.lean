import Canon.Lemmas.DerivedGeometry.ProperPushforward.PairingBoxes
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# A right adjoint of the right adjoint of a monoidal functor

Let `F ⊣ G ⊣ H` be adjunctions with `F` monoidal and with the projection formula. Then `H` commutes
with products with objects that have duals, and if `G 1` has a dual, `H` followed by `G` is the
product with it. If `H 1` has a dual, so have all values of `H` at objects with duals.

## Main results

* `CategoryTheory.Adjunction.nonempty_tensorRight_comp_iso`
* `CategoryTheory.Adjunction.nonempty_comp_iso_tensorRight`
* `CategoryTheory.Adjunction.exists_exactPairing_rightAdjoint`
-/

namespace CategoryTheory.Adjunction

open Category MonoidalCategory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} {H : C ⥤ D} (adj : F ⊣ G) (adj' : G ⊣ H)

include adj adj'

/-- A right adjoint of `G` commutes with products with objects that have duals. -/
theorem nonempty_tensorRight_comp_iso (b b' : C) [ExactPairing b b']
    [∀ Y, IsIso (adj.projectionMapRight Y b)] :
    Nonempty (tensorRight b' ⋙ H ≅ H ⋙ tensorRight (F.obj b')) := by
  let := Functor.Monoidal.mapExactPairing F b b'
  let i : G ⋙ tensorRight b ≅ tensorRight (F.obj b) ⋙ G :=
    NatIso.ofComponents (fun Y => asIso (adj.projectionMapRight Y b)) fun g =>
      ProperPushforward.projectionMapRight_naturality_left adj g b
  exact ⟨conjugateIsoEquiv (adj'.comp (tensorRightAdjunction b b'))
    ((tensorRightAdjunction (F.obj b) (F.obj b')).comp adj') i.symm⟩

/-- A right adjoint of `G`, followed by `G`, is a product with a dual. -/
theorem nonempty_comp_iso_tensorRight (V : C) [ExactPairing (G.obj (𝟙_ D)) V]
    [∀ X, IsIso (adj.projectionMap X (𝟙_ D))] : Nonempty (H ⋙ G ≅ tensorRight V) := by
  let i : tensorRight (G.obj (𝟙_ D)) ≅ F ⋙ G :=
    NatIso.ofComponents (fun X => asIso (adj.projectionMap X (𝟙_ D)) ≪≫ G.mapIso (ρ_ _))
      fun {X X'} f => by
        dsimp
        rw [← assoc, adj.projectionMap_naturality_left, assoc, assoc, ← G.map_comp, ← G.map_comp,
          rightUnitor_naturality]
  exact ⟨conjugateIsoEquiv (adj.comp adj') (tensorRightAdjunction _ V) i⟩

/-- A right adjoint of `G` keeps objects with duals if its value at the unit has one. -/
theorem exists_exactPairing_rightAdjoint [BraidedCategory C]
    [∀ Y X, IsIso (adj.projectionMapRight Y X)]
    (h : ∃ X', Nonempty (ExactPairing (H.obj (𝟙_ C)) X')) (X X' : C) [ExactPairing X X'] :
    ∃ X', Nonempty (ExactPairing (H.obj X) X') := by
  obtain ⟨D', ⟨_⟩⟩ := h
  let := BraidedCategory.exactPairing_swap X X'
  obtain ⟨i⟩ := adj.nonempty_tensorRight_comp_iso adj' X' X
  let := Functor.Monoidal.mapExactPairing F X X'
  let : ExactPairing (H.obj (𝟙_ C) ⊗ F.obj X) (F.obj X' ⊗ D') := ExactPairing.tensor
  let j : H.obj X ≅ H.obj (𝟙_ C) ⊗ F.obj X := H.mapIso (λ_ X).symm ≪≫ i.app (𝟙_ C)
  exact ⟨F.obj X' ⊗ D', ⟨exactPairingCongrLeft j⟩⟩

end CategoryTheory.Adjunction
