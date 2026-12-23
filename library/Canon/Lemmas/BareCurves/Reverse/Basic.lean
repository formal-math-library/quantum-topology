/-
The coloured invariants of a reversed knot.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.ColouredKnot
import Canon.Lemmas.BareCurves.Reverse.Space
import Canon.Lemmas.BareCurves.Reverse.Trace
import Canon.Lemmas.Homfly.Satellite.TubeExistence

/-!
# The coloured invariants of a reversed knot

A knot and the reversed knot have the same coloured invariants: the closed idempotent is a
combination of closed braids, and a braid has the same closure as the braid with the letters in the
other order.

## Main result

* `BareCurves.isColouredInvariant_reverse`.
-/

open Homfly SkeinCount
open Braid (BraidGroup)

noncomputable section

namespace BareCurves

variable {K L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
  (hL : ∀ t, L.toFun 0 t = K.toFun 0 (-t) ∧ L.framing 0 t = K.framing 0 (-t))

include hL

/-- **A knot and the reversed knot** have the same coloured invariants. -/
theorem isColouredInvariant_reverse {v : Scalarsˣ} {μ : YoungDiagram} {x : Scalars}
    (h : IsColouredInvariant v rootVar K μ x) : IsColouredInvariant v rootVar L μ x := by
  obtain ⟨T, hT, W, hW, hx⟩ := h
  obtain ⟨T', hT'⟩ := exists_isTubularFamily L
  refine ⟨T', hT', W, hW, Eq.trans ?_ hx⟩
  obtain ⟨α, -, hα⟩ := hW
  let P {T} (hT : IsEmbeddingFamily (fun _ : Fin 1 => Annulus.region) Set.univ T) :=
    (MultilinearMap.ofSubsingleton Scalars _ _ (0 : Fin 1)).symm
      (ClosedSkein.pushMap hT 1 v (↑rootVar - ↑rootVar⁻¹))
  have h1 : P hT'.1 ∘ₗ Annulus.closure 1 v _ μ.cells.card =
      P hT.1 ∘ₗ Annulus.closure 1 v _ μ.cells.card := by
    refine SkeinAlgebra.linearMap_ext 1 _ fun β => ?_
    obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Annulus.closure_ofBraid]
    refine (pushMap_braidClosure_reverse hL hT hT' v w).trans ?_
    rw [braidClosure_reverse]
    rfl
  have h2 := LinearMap.congr_fun h1 (aistonMortonElement 1 rootVar μ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hα, map_smul, map_smul] at h2
  exact α.isUnit.smul_left_cancel.1 h2

end BareCurves
