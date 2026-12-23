/-
Cut paths of B2 webs that are given by lists of slices.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.CutPath
import Canon.Lemmas.Skein.Spider.B2.LocalMoves

/-!
# Cut paths in lists of slices

A web whose slices are, up to isotopy, those of a web beyond a path, of the thin strip along it and
of a web between the strip and some ends, has a cut path around these ends.

* `AdditionalLemmas.B2Clasp.slicesOf_strip_append`: the slices of the strip.
* `AdditionalLemmas.B2Clasp.hasCutPath_of_sliceIso`: the cut path.
-/

namespace AdditionalLemmas.B2Clasp

open Skein.B2 Skein.PlanarWebSignature PresentedBicategory

open Strand

/-- The ends along a path that is put together from two. -/
@[simp]
theorem pathEnds_append (p r : List (Option Strand)) :
    pathEnds (p ++ r) = pathEnds p ++ pathEnds r :=
  List.flatMap_append

/-- The slices of layers beside further strands. -/
theorem slicesOf_whiskLayers (l r : List Strand) (d : List extendedSignature.Layer) :
    slicesOf (whiskLayers l r d) = shift l.length (slicesOf d) := by
  simp [slicesOf, whiskLayers, shift]

/-- The slices of layers put after others. -/
theorem slicesOf_append (d e : List extendedSignature.Layer) :
    slicesOf (d ++ e) = slicesOf d ++ slicesOf e :=
  List.map_append

/-- The slices of the strip along a path, which bisects its vertices from left to right. -/
theorem slicesOf_strip_append (p r : List (Option Strand)) :
    slicesOf (strip (p ++ r)) =
      slicesOf (strip p) ++ shift (pathEnds p).length (slicesOf (strip r)) := by
  induction p with
  | nil => simp [strip, pathEnds, slicesOf]
  | cons c p ih =>
    have e : (pathEnds (none :: p)).length = 2 + (pathEnds p).length := by simp [pathEnds]; omega
    have e' (c : Strand) : (pathEnds (some c :: p)).length = 1 + (pathEnds p).length := by
      simp [pathEnds, Nat.add_comm 1]
    cases c <;>
      simp [strip, slicesOf_append, slicesOf_whiskLayers, ih, shift_append, shift_shift, e, e']

/-- The slices of the strip at one bisected vertex. -/
theorem slicesOf_strip_none : slicesOf (strip [none]) = crossOp 0 := by
  decide +kernel

/-- The layers of slices that fit have these slices. -/
private theorem slicesOf_layersOf : ∀ {w t : List Strand} {l : Slices},
    run w l = some t → slicesOf (layersOf w l) = l
  | _, _, [], _ => rfl
  | _, _, (i, p) :: l, h => by
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, y, rfl, rfl, rfl⟩ := exists_of_step hr
    rw [layersOf_cons]
    exact congrArg _ (slicesOf_layersOf hl)

/-- A web that is isotopic to a part beyond a path, the strip along it and a part between the strip
and the ends `s` has a cut path. -/
theorem hasCutPath_of_sliceIso {A s B x : List Strand} {p : List (Option Strand)} {l y z : Slices}
    (hl : run [] l = some x) (hy : run [] y = some (A ++ pathEnds p ++ B))
    (hz : run (pathEnds p) z = some s)
    (h : SliceIso [] l (y ++ shift A.length (slicesOf (strip p) ++ z))) :
    HasCutPath A s B p (Quot.mk _ (webOf l hl)) := by
  have hw := (isWeb_strip p).append (isWeb_layersOf hz)
  have hx := h.runs_eq.symm.trans hl
  have e : layersOf [] (y ++ shift A.length (slicesOf (strip p) ++ z)) =
      layersOf [] y ++ whiskLayers A B (strip p ++ layersOf (pathEnds p) z) := by
    rw [layersOf_append hy, ← layersOf_shift A B hw, slicesOf_append, slicesOf_layersOf hz]
  refine ⟨layersOf [] y, layersOf (pathEnds p) z, e ▸ isWeb_layersOf hx, isWeb_layersOf hy,
    isWeb_layersOf hz, ?_⟩
  rw [h.class_eq hl hx]
  exact congrArg _ (Subtype.ext e.symm)

end AdditionalLemmas.B2Clasp
