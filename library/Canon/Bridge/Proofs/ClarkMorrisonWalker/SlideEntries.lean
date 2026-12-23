/-
Allowed corrections of a third move as units times formal ones.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalSeams

/-!
# The allowed corrections of a third move

If a comparison reads each allowed local surface of a third move as a unit times the formal link
of its two states, then each allowed correction of a straight state is such a multiple, for some
surface is allowed there.

## Main results

* `ClarkMorrisonWalker.FormalComparison.exists_unit_of_isRetractEntry_three`
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.FormalComparison

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- If some surface is allowed and each allowed one is a unit times a morphism, then so is each
allowed entry. -/
private theorem exists_unit_of_isEntryOf {X Y : UndottedDisorientedCob R ω}
    {allowed : R → DisorientedSurface X.smoothing Y.smoothing → Prop} {x y : X ⟶ Y}
    (hex : ∃ c f, allowed c f)
    (hall : ∀ c f, allowed c f → IsUnit c ∧ ∀ hf, ∃ u : Rˣ,
      UndottedDisorientedCob.ofSurface (ω := ω) f hf = (u : R) • y)
    (hx : Triangle.IsEntryOf R ω allowed x) : ∃ u : Rˣ, x = (u : R) • y := by
  rcases hx with ⟨c, f, hcf, hf, rfl⟩ | ⟨hno, -⟩
  · obtain ⟨⟨v, rfl⟩, hf'⟩ := hall c f hcf
    obtain ⟨u, hu⟩ := hf' hf
    exact ⟨v * u, by rw [hu, smul_smul, Units.val_mul]⟩
  · obtain ⟨c, f, hcf⟩ := hex
    exact absurd hcf (hno c f)

/-- An allowed correction of a straight state in the first configuration is a unit times the
formal one, if every allowed local surface is. -/
theorem exists_unit_of_isRetractEntry_three (M : ReidemeisterThreeData D D')
    (κ : FormalComparison G hD)
    (hleft : ∀ B, (Triangle.ofThree M).IsStraight B →
      ∀ (f : DisorientedSurface (disorientedSmoothing D B)
        (disorientedSmoothing D ((Triangle.ofThree M).toggle B))),
      IsMinimalSeamSurface id (Triangle.ofThree M).corners (Triangle.ofThree M).keepOuter B
        ((Triangle.ofThree M).toggle B) f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f hf = (u : R) •
        κ.entry κ (linkEntry R hD hD B ((Triangle.ofThree M).toggle B)
          (M.leftLink B ((Triangle.ofThree M).toggle B))))
    {B : Finset (Fin D.numCrossings)} (hB : (Triangle.ofThree M).IsStraight B)
    {x : StateHom (D := D) (D' := D) R ω B ((Triangle.ofThree M).toggle B)}
    (hx : Triangle.IsEntryOf R ω
      ((Triangle.ofThree M).IsRetractEntry R B ((Triangle.ofThree M).toggle B)) x) :
    ∃ u : Rˣ, x = (u : R) • κ.entry κ (linkEntry R hD hD B ((Triangle.ofThree M).toggle B)
      (M.leftLink B ((Triangle.ofThree M).toggle B))) := by
  set T := Triangle.ofThree M with hT
  have hne : T.toggle B ≠ B := fun e => by
    obtain ⟨-, -, hb⟩ := (three_isStraight_iff M).1 hB
    exact hb (e ▸ three_toggle_eq M hB ▸ Finset.mem_insert_self _ _)
  have hiff : ∀ c f, T.IsRetractEntry R B (T.toggle B) c f ↔ IsUnit c ∧
      IsMinimalSeamSurface id T.corners T.keepOuter B (T.toggle B) f := fun c f => by
    rw [Triangle.IsRetractEntry, if_neg hne, if_pos ⟨hB, rfl⟩]
  have hP := (ReidemeisterThreeData.isFramedPair_of_isStraight hB).1
  obtain ⟨u, hu⟩ := exists_unit_of_isEntryOf
    ⟨1, _, (hiff _ _).2 ⟨isUnit_one, M.isMinimalSeamSurface_retract hP⟩⟩
    (fun c f hcf => ⟨((hiff c f).1 hcf).1, hleft B hB f ((hiff c f).1 hcf).2⟩) hx
  exact ⟨u, hu⟩

end Canon.ClarkMorrisonWalker.FormalComparison

end
