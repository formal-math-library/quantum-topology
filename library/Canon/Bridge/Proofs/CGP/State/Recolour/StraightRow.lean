import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# Straight rows under new colours

New colours commute with restriction of pictures, so a straight row keeps its places under them.

## Main results

* `Canon.Skein.RibbonPicture.restrict_mapColours`
* `Canon.Skein.IsStraightRow.mapColours`
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

universe u u' v v' w

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (f : κ → κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f id)) (t.map (Prod.map f id)))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

namespace RibbonPicture

/-- New colours commute with restriction. -/
theorem restrict_mapColours (P : RibbonPicture κ Coupon I M) (U : Set M) :
    (P.mapColours f g).restrict U = (P.restrict U).mapColours f g :=
  restrict_mapEnds _ _ P U

end RibbonPicture

variable {f g}

/-- A straight row keeps its places under new colours. -/
theorem IsStraightRow.mapColours {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {a b : ℝ} (h : IsStraightRow P s x a b) :
    IsStraightRow (P.mapColours f g) (s.map (Prod.map f id))
      (x ∘ Fin.cast (List.length_map _)) a b where
  strictMono i j hij := h.strictMono hij
  abs_lt j := h.abs_lt _
  coupons := by
    rw [RibbonPicture.restrict_mapColours]
    exact (congrArg _ h.coupons).trans (image_empty _)
  covered j y hy := by
    rw [show RibbonPicture.ribbonSet (P.mapColours f g) = P.ribbonSet from
      RibbonPicture.ribbonSet_mapEnds _ _ P]
    exact h.covered _ y hy
  straight := by
    rintro _ ⟨d, hd, rfl⟩ hp
    obtain ⟨j, h0, h2, hl, ⟨hc, hdir⟩, h0', h2'⟩ := h.straight d hd hp
    refine ⟨Fin.cast (List.length_map _).symm j, h0.trans ?_, h2, hl, ⟨?_, ?_⟩, h0', h2'⟩
    · simp
    · rw [List.get_eq_getElem, List.getElem_map]
      exact congrArg f hc
    · rw [List.get_eq_getElem, List.getElem_map]
      exact hdir

end Canon.Skein
