/-
Gluing respects the relations between second cells.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.AbsorbBivalent
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.AbsorbUnit
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Order
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Rename
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Units

/-!
# Gluing respects the relations between second cells

Reorderings and renamings of the second cell are carried through the insertions, discs with one
or two slots absorbed there leave the terms of the composite as they are, and units at components
with room stay there.

* `ChainFactorization.CellList.respects_glueSum_right`: gluing respects the relations between
  second cells.
-/

universe w u

namespace ChainFactorization

namespace CellList

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) {α β γ : OpenClosedBoundary L}

/-- **Gluing respects the relations between second cells.** -/
theorem respects_glueSum_right {l : CellList α β} (hl : l.IsNodal) :
    RespectsRelations K d fun r : CellList β γ => glueSum K d l r := by
  intro r c r' hr h
  suffices e : glueSum K d l r = (c : K) • glueSum K d l r' by
    refine ⟨fun _ _ => e, fun hr' => ?_⟩
    obtain rfl : c = 0 := by_contra fun hc => hr' ⟨h.isNodal hr hc, h.degree_eq hc⟩
    simp only
    rw [e, Int.cast_zero]
    exact zero_smul K (A := SurfaceChains K d α γ) _
  have hone : ∀ x : SurfaceChains K d α γ, ((1 : ℤ) : K) • x = x := fun x => by
    rw [Int.cast_one]
    exact one_smul K x
  have hzero : ∀ x : SurfaceChains K d α γ, ((0 : ℤ) : K) • x = 0 := fun x => by
    rw [Int.cast_zero]
    exact zero_smul K (A := SurfaceChains K d α γ) x
  have hsurf := fun hc : c ≠ 0 => h.isNodal hr hc
  cases h with
  | rename r f => rw [hone]; exact glueSum_rename K d hl hr f
  | exchange pre post x y => exact glueSum_exchange K d hl hr
  | rotate pre post a t => exact glueSum_rotate K d hl hr
  | reverse pre post a b => exact glueSum_reverse K d hl hr
  | absorbBivalent pre post a b y la lb hy =>
    rw [hone]
    exact glueSum_absorbBivalent K d hl hy hr
  | absorbUnit pre post a b la lb q q₁ hla hlast =>
    rw [hone]
    exact glueSum_absorbUnit K hl hr (hsurf one_ne_zero)
  | absorbUnitPair pre post a b m lb hlb =>
    rw [hone]
    exact glueSum_absorbUnitPair K hl hr (hsurf one_ne_zero)
  | unitAtDisc pre post a b la lb v hv hla hlast =>
    rw [hzero]
    exact glueSum_unitAtDisc K hl hv hr
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    rw [hzero]
    exact glueSum_unitAtAnnulus K hl hv hr

end CellList

end ChainFactorization
