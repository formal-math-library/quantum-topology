/-
Records of the mirror images of drawn links.
-/
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lasagna.KhovanovTheory.Proofs.DrawnRecord
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Diagram.PlaneNatural

/-!
# Records of mirror images

The `gl₂` foam homology of a drawn link is the Khovanov homology of its mirror image, so we choose
for every drawn link a record of its mirror image, drawn on the mirrored link itself.

## Main definitions

* `KhRTwo.mirrorRecord`: the record.
* `KhRTwo.mirrorDrawn`: the mirrored link with the code of the record drawn on it.
-/

noncomputable section

open BarNatan FoamCat
open scoped Manifold

namespace KhRTwo

/-- A record of a link, with what places it there. -/
structure Placed {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) where
  /-- The record. -/
  record : OrientedTangleDiagram []
  /-- The plane diagram of the link. -/
  diagram : Diagram.PlaneDiagram n
  isProjectionOf : diagram.IsProjectionOf L
  /-- The component of a dart. -/
  comp : record.toCode.1.Dart → Fin n
  /-- The parameter of a dart. -/
  par : record.toCode.1.Dart → ℝ
  isMarking : record.toCode.1.IsMarking record.toCode.2 diagram comp par
  /-- The component of a free curve. -/
  loop : Fin record.toCode.1.loops ≃ {i // ∀ θ, diagram i θ ∉ diagram.crossings}

/-- Every link with a regular projection has a record. -/
theorem nonempty_placed {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) : Nonempty (Placed L) := by
  obtain ⟨Q, o, comp, par, hm⟩ := Diagram.PD.exists_presents P
  let F : Knot.Frame ⟨Q, o⟩ := ⟨n, L, P, hP, comp, par, hm,
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  obtain ⟨T, hT⟩ := OrientedTangleDiagram.exists_toCode_eq Q o
  suffices key : ∀ (C : Σ P : Diagram.PD, P.Orientation), C = T.toCode →
      ∀ (comp : C.1.Dart → Fin n) (par : C.1.Dart → ℝ), C.1.IsMarking C.2 P comp par →
        (Fin C.1.loops ≃ {i // ∀ θ, P i θ ∉ P.crossings}) → Nonempty (Placed L) from
    key ⟨Q, o.out, o.out_edge, o.out_opp, fun _ => false⟩ hT.symm comp par hm F.loop
  intro C hC comp par hm loop
  subst hC
  exact ⟨⟨T, P, hP, comp, par, hm, loop⟩⟩

/-- The frame of a placed record. -/
def Placed.frame {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Placed L) :
    Knot.Frame T.record.toCode :=
  ⟨n, L, T.diagram, T.isProjectionOf, T.comp, T.par, T.isMarking, T.loop⟩

/-- A placed record of the mirror image of a drawn link. -/
def mirrorPlaced (X : DrawnLink) : Placed X.link.mirror :=
  (nonempty_placed (X.draws.2.1.choose_spec.mirror)).some

/-- **The record of the mirror image** of a drawn link, drawn on the mirrored link. -/
def mirrorRecord (X : DrawnLink) : Lasagna.DrawnRecord where
  diagram := (mirrorPlaced X).record.ofFrame (mirrorPlaced X).frame
  frame := (mirrorPlaced X).record.frameOfFrame (mirrorPlaced X).frame
  shows' := (mirrorPlaced X).record.isPlaneRecord_ofFrame _

/-- The mirrored link with the code of its record drawn on it. -/
abbrev mirrorDrawn (X : DrawnLink) : Canon.DrawnDiagram :=
  (mirrorRecord X).frame.drawnDiagram

end KhRTwo

end
