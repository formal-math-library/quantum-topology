/-
The loops of handles and necks carried by the standard cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.JoinTracks
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Loops

/-!
# Loops carried by the standard cells

A handle inserted carries the loops of the handles and necks of the first component to those one
place further and keeps the loops of the others; two components joined carry the loops of the
first to those at the same places and the necks of the second to those shifted by the handles of
the first, and keep the others.

## Main results

* `carried_genus_handleLoop`, `carried_genus_neckLoop`, `carried_genus_inTail`.
* `carried_join_handleLoop`, `carried_join_neckLoop`, `carried_join_snd_neckLoop`,
  `carried_join_inTail`.
-/

open scoped Manifold ContDiff
open Set Function Topology CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open TwoBordism Oriented.CobBicat

variable {J : BuildInput} (hA : J.data.IsAnomalyFree) {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)

/-- What the paragraph of a standard cell tracks is carried by its class. -/
theorem carried_cls (c : Cell) {i : Circle → (closedValue (builtModel hA) c.src).carrier}
    {j : Circle → (closedValue (builtModel hA) c.tgt).carrier}
    (h : Tracks ((builtModel hA).paragraph c.para) i j)
    {γ : C(Circle, (standardSurface (builtModel hA) c.src).carrier)}
    {δ : C(Circle, (standardSurface (builtModel hA) c.tgt).carrier)}
    (hγ : ∀ u, γ u = surfaceEquiv _ (i u)) (hδ : ∀ u, δ u = surfaceEquiv _ (j u)) :
    Carried (Cell.cls (builtModel hA) c) (some γ) (some δ) :=
  Tracks.carried ((congrArg (Tracks · i j) (Cell.toClass_cls (builtModel hA) c)).mpr h) hγ hδ

variable (a b : ℕ) (hs : List ℕ)

/-- **A handle inserted carries a longitude one place further.** -/
theorem carried_genus_handleLoop (i : Fin a) :
    Carried (Cell.cls (builtModel hA) (.genus a hs)) (some (inHead hA hs (handleLoop hA hι a i)))
      (some (inHead hA hs (handleLoop hA hι (a + 1) i.succ))) :=
  carried_cls hA (.genus a hs) ((tracks_genusPara hA a hs i).comp
    (isSimpleClosedCurve_handleLongitude hι).choose_spec.1.continuous) (fun _ => rfl) fun _ => rfl

/-- **A handle inserted carries a neck one place further.** -/
theorem carried_genus_neckLoop (j : Fin (a + 1)) :
    Carried (Cell.cls (builtModel hA) (.genus a hs)) (some (inHead hA hs (neckLoop hA a j)))
      (some (inHead hA hs (neckLoop hA (a + 1) j.succ))) :=
  carried_cls hA (.genus a hs) (tracks_genusPara_neck hA a hs j) (fun _ => rfl) fun _ => rfl

/-- **A handle inserted keeps the later components.** -/
theorem carried_genus_inTail (γ : C(Circle, (closedValue (builtModel hA) hs).carrier)) :
    Carried (Cell.cls (builtModel hA) (.genus a hs)) (some (inTail hA hs a γ))
      (some (inTail hA hs (a + 1) γ)) :=
  carried_cls hA (.genus a hs) ((tracks_genusPara_rest hA a hs).comp γ.continuous)
    (fun _ => rfl) fun _ => rfl

/-- **Two components joined carry a longitude of the first to that at the same place.** -/
theorem carried_join_handleLoop (i : Fin a) :
    Carried (Cell.cls (builtModel hA) (.join a b hs))
      (some (inHead hA (b :: hs) (handleLoop hA hι a i)))
      (some (inHead hA hs (handleLoop hA hι (b + a) ⟨i, by omega⟩))) :=
  carried_cls hA (.join a b hs) ((tracks_joinPara_fst hA a b hs i).comp
    (isSimpleClosedCurve_handleLongitude hι).choose_spec.1.continuous) (fun _ => rfl) fun _ => rfl

/-- **Two components joined carry a neck of the first to that at the same place.** -/
theorem carried_join_neckLoop (j : Fin (a + 1)) :
    Carried (Cell.cls (builtModel hA) (.join a b hs))
      (some (inHead hA (b :: hs) (neckLoop hA a j)))
      (some (inHead hA hs (neckLoop hA (b + a) ⟨j, by omega⟩))) :=
  carried_cls hA (.join a b hs) (tracks_joinPara_fst_neck hA a b hs j) (fun _ => rfl) fun _ => rfl

/-- **Two components joined carry a neck of the second past the handles of the first.** -/
theorem carried_join_snd_neckLoop (j : Fin (b + 1)) :
    Carried (Cell.cls (builtModel hA) (.join a b hs))
      (some (inTail hA (b :: hs) a (inNext hA hs b (neckLoop hA b j))))
      (some (inHead hA hs (neckLoop hA (b + a) ⟨j + a, by omega⟩))) :=
  carried_cls hA (.join a b hs) (tracks_joinPara_snd_neck hA a b hs j) (fun _ => rfl) fun _ => rfl

/-- **Two components joined keep the later ones.** -/
theorem carried_join_inTail (γ : C(Circle, (closedValue (builtModel hA) hs).carrier)) :
    Carried (Cell.cls (builtModel hA) (.join a b hs))
      (some (inTail hA (b :: hs) a (inLater hA hs b γ)))
      (some (inTail hA hs (b + a) γ)) :=
  carried_cls hA (.join a b hs) ((tracks_joinPara_rest hA a b hs).comp γ.continuous)
    (fun _ => rfl) fun _ => rfl

end BordismPresentation.StandardPiece
