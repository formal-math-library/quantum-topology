import Canon.Lyubashenko.Proofs.Bichrome.Reversal

/-!
# Words of minima, maxima and crossings with new ends

A map of ends that commutes with turning round takes the words of nested minima and maxima and of
crossing bundles to those with the new ends.
-/

namespace Canon.SlicedTangle

universe u u' v v'

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (T : TangleEnd κ → TangleEnd κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t → Coupon' (s.map T) (t.map T))

theorem map_mapEnds_whisker (l r : List (TangleEnd κ)) (w : List (Slice κ Coupon)) :
    (w.map (Slice.whisker · l r)).map (Slice.mapEnds T g) =
      (w.map (Slice.mapEnds T g)).map (Slice.whisker · (l.map T) (r.map T)) := by
  simp [Slice.whisker, Slice.mapEnds, Function.comp_def]

theorem map_mapEnds_passRight (x : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    (passRight (Coupon := Coupon) x o s).map (Slice.mapEnds T g) = passRight (T x) o (s.map T)
  | [] => rfl
  | a :: s => by
    rw [passRight, List.map_cons, map_mapEnds_whisker, map_mapEnds_passRight x o s]
    rfl

theorem map_mapEnds_braidWord (o : Bool) (s t : List (TangleEnd κ)) :
    (braidWord (Coupon := Coupon) o s t).map (Slice.mapEnds T g) =
      braidWord o (s.map T) (t.map T) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [braidWord, List.map_append, map_mapEnds_whisker, map_mapEnds_whisker, ih,
      map_mapEnds_passRight]
    rfl

variable (hT : ∀ a, T a.flip = (T a).flip)
include hT

theorem dualEnds_map_ends (s : List (TangleEnd κ)) : (dualEnds s).map T = dualEnds (s.map T) := by
  simp [dualEnds, List.map_reverse, Function.comp_def, hT]

theorem map_mapEnds_cupsWord : ∀ s : List (TangleEnd κ),
    (cupsWord (Coupon := Coupon) s).map (Slice.mapEnds T g) = cupsWord (s.map T)
  | [] => rfl
  | a :: s => by
    rw [cupsWord, List.map_cons, map_mapEnds_whisker, map_mapEnds_cupsWord s]
    simp [cupsWord, hT, Slice.mapEnds, Generator.mapEnds]

theorem map_mapEnds_capsWord : ∀ s : List (TangleEnd κ),
    (capsWord (Coupon := Coupon) s).map (Slice.mapEnds T g) = capsWord (s.map T)
  | [] => rfl
  | a :: s => by
    rw [capsWord, List.map_append, map_mapEnds_whisker, map_mapEnds_capsWord s]
    simp [capsWord, hT, Slice.mapEnds, Generator.mapEnds]

end Canon.SlicedTangle
