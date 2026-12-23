/-
Symmetries of discs and the crossings on their rims.
-/
import Canon.JonesUnknot.Proofs.Halves.Relabel
import Canon.JonesUnknot.Proofs.Halves.Symmetry

/-!
# Adding crossings to turned discs

A crossing on the rim of a disc is a crossing on the rim of its mirror image, and of the disc seen
from the other side.  So what is known of a disc and of the discs that arise from it by adding
crossings is known of its mirror image and of the disc seen from the other side.

## Main results

* `RefinedNotions.JonesUnknot.Disc.mirror_equiv`, `RefinedNotions.JonesUnknot.Disc.turnOver_equiv`:
  discs that can take each other's place can do so after a symmetry.
* `RefinedNotions.JonesUnknot.Disc.mirror_attach`, `RefinedNotions.JonesUnknot.Disc.turnOver_attach`: a
  crossing is added before or after a symmetry.
-/

namespace RefinedNotions.JonesUnknot.Disc

variable {A A' : Disc} {r : ℕ}

/-- Discs that can take each other's place can do so after all crossings are changed. -/
theorem mirror_equiv (h : A ≈ A') : A.mirror ≈ A'.mirror :=
  ⟨h.1, fun K B => by
    rw [← draws_mirror_iff, ← draws_mirror_iff (A := A'.mirror), A.mirror_mirror, A'.mirror_mirror,
      h.2]⟩

/-- Discs that can take each other's place can do so when they are turned over. -/
theorem turnOver_equiv (h : A ≈ A') : A.turnOver ≈ A'.turnOver :=
  ⟨by rw [length_rim_turnOver, length_rim_turnOver, h.1], fun K B => by
    rw [← draws_turnOver_iff, ← draws_turnOver_iff (A := A'.turnOver), A.turnOver_turnOver,
      A'.turnOver_turnOver, h.2]⟩

theorem Shrinks.mirror (h : A.Shrinks) : A.mirror.Shrinks := fun K B hB =>
  h K.sphereMirror B.mirror (by simpa only [mirror_mirror] using hB.mirror)

theorem Shrinks.turnOver (h : A.Shrinks) : A.turnOver.Shrinks := fun K B hB =>
  h K B.turnOver (by simpa only [turnOver_turnOver] using hB.turnOver)

/-- The mirror image of a disc with a crossing on its rim. -/
theorem mirror_attach (A : Disc) (r : ℕ) (b : Bool) :
    (A.attach r b).mirror = A.mirror.attach r !b := by
  simp [mirror, attach]

/-- A disc with a crossing on its rim, seen from behind. -/
theorem turnOver_attach (hA : A.IsWellFormed) (h0 : 0 < r) (h4 : r < 4)
    (hr : r ≤ A.rim.length) (b : Bool) :
    (A.attach r b).turnOver ≈
      ((A.turnOver.rotate (A.rim.length - r)).attach r (b ^^ decide (r % 2 = 1))).rotate
        (4 - r) := by
  -- the first dart of the new crossing gets another number
  let k : ℕ → ℕ := fun c => if c = A.size then 5 - r else 0
  let σ : ℕ → ℕ := rename (Equiv.refl ℕ) k
  have hold : ∀ d < 4 * A.size, σ d = d := fun d hd => by
    have h1 : k (d / 4) = 0 := if_neg (by lia)
    change 4 * (d / 4) + (k (d / 4) + d % 4) % 4 = d
    lia
  have hnew : ∀ j < 4, σ (4 * A.size + j) = 4 * A.size + (5 - r + j) % 4 :=
    fun j hj => (rename_add hj).trans (by
      rw [Equiv.refl_apply, show k A.size = 5 - r from if_pos rfl])
  have hrim : A.turnOver.rim = ((A.rim.drop r).map turnedDart).reverse ++
      ((A.rim.take r).map turnedDart).reverse := by
    rw [← List.reverse_append, ← List.map_append, List.take_append_drop]
    rfl
  have hrot : (A.turnOver.rotate (A.rim.length - r)).rim =
      ((A.rim.take r).map turnedDart).reverse ++ ((A.rim.drop r).map turnedDart).reverse := by
    have e : ((A.rim.drop r).map turnedDart).reverse.length = A.rim.length - r := by simp
    change A.turnOver.rim.rotate _ = _
    rw [hrim, ← e, List.rotate_append_length_eq]
  have hrange : ∀ s n t : ℕ, s + n ≤ 4 → t + n ≤ 4 →
      (∀ j < n, (5 - r + (s + j)) % 4 = (4 - (t + (n - 1 - j))) % 4) →
      (List.range' (4 * A.size + s) n).map σ =
        ((List.range' (4 * A.size + t) n).map turnedDart).reverse := by
    intro s n t hs ht h
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < n := by simpa using h1
    rw [List.getElem_map, List.getElem_range', one_mul, add_assoc, hnew _ (by lia),
      List.getElem_reverse, List.getElem_map, List.getElem_range', h j hj]
    simp only [List.length_map, List.length_range', one_mul, turnedDart]
    lia
  have hinj : Function.Injective σ := Function.LeftInverse.injective rename_symm_rename
  have hedge : ((((A.turnOver.rotate (A.rim.length - r)).attach r
      (b ^^ decide (r % 2 = 1))).rotate (4 - r)).edges.map
        (Prod.map σ σ)).Perm
      (A.attach r b).turnOver.edges := by
    change ((A.turnOver.edges ++ ((A.turnOver.rotate (A.rim.length - r)).rim.take r).zip
      (List.range' (4 * A.size) r).reverse).map _).Perm
        ((A.edges ++ (A.rim.take r).zip (List.range' (4 * A.size) r).reverse).map _)
    rw [List.map_append, List.map_append]
    refine List.Perm.append (List.Perm.of_eq ?_) ?_
    · refine (List.map_congr_left fun e he => ?_).trans (List.map_id' _)
      obtain ⟨h1, h2⟩ := hA.turnOver.edge_lt e he
      exact Prod.ext (hold _ h1) (hold _ h2)
    · have e1 : ((A.rim.take r).map turnedDart).reverse.map σ =
          ((A.rim.take r).map turnedDart).reverse :=
        (List.map_congr_left fun d hd => hold d (hA.turnOver.rim_lt d (by
          rw [hrim]
          exact List.mem_append_right _ hd))).trans (List.map_id' _)
      have e2 := hrange 0 r 0 (by lia) (by omega) fun j hj => by omega
      rw [add_zero] at e2
      rw [hrot, List.take_left' (by simp [hr]), ← List.zip_map, ← List.zip_map, e1,
        List.map_reverse, e2, List.reverse_reverse, List.map_reverse]
      refine (List.reverse_perm _).symm.trans (List.Perm.of_eq ?_)
      exact (List.reverse_zipWith (by simp [hr])).trans (by rw [List.reverse_reverse]; rfl)
  have hmem : ∀ x y, (σ x, σ y) ∈
      (A.attach r b).turnOver.edges ↔ (x, y) ∈ (((A.turnOver.rotate (A.rim.length - r)).attach r
        (b ^^ decide (r % 2 = 1))).rotate (4 - r)).edges := fun x y => by
    rw [← hedge.mem_iff]
    exact List.mem_map_of_injective (hinj.prodMap hinj) (a := (x, y))
  refine Setoid.symm (IsRenamed.equiv (f := Equiv.refl ℕ) (k := k) ⟨rfl, fun _ => Iff.rfl,
    fun c => ?_, fun x y => by rw [hmem, hmem], ?_⟩ (hA.attach h4.le b).turnOver
      (((hA.turnOver.rotate _).attach h4.le _).rotate _))
  · change ((A.over ++ [b]).map not)[c]? = (A.over.map not ++ [b ^^ decide (r % 2 = 1)])[c]?.map _
    rcases lt_trichotomy c A.size with hc | rfl | hc
    · have h1 : k c = 0 := if_neg hc.ne
      rw [← hA.length_over] at hc
      rw [List.map_append, List.getElem?_append_left (by simpa using hc),
        List.getElem?_append_left (by simpa using hc), h1]
      simp [Function.comp_def]
    · have h1 : k A.size = 5 - r := if_pos rfl
      have h2 : (!b) = (b ^^ decide (r % 2 = 1) ^^ decide ((5 - r) % 2 = 1)) := by
        interval_cases r <;> cases b <;> rfl
      rw [h1, ← hA.length_over]
      simpa using h2
    · rw [List.getElem?_eq_none (by simp [hA.length_over]; omega),
        List.getElem?_eq_none (by simp [hA.length_over]; omega)]
      rfl
  · change ((List.range' (4 * A.size + r) (4 - r) ++
      (A.turnOver.rotate (A.rim.length - r)).rim.drop r).rotate (4 - r)).map _ =
        ((List.range' (4 * A.size + r) (4 - r) ++ A.rim.drop r).map turnedDart).reverse
    have e := List.rotate_append_length_eq (List.range' (4 * A.size + r) (4 - r))
      ((A.rim.drop r).map turnedDart).reverse
    rw [List.length_range'] at e
    rw [hrot, List.drop_left' (by simp [hr]), e, List.map_append, List.map_append,
      List.reverse_append, hrange r (4 - r) r (by lia) (by omega) fun j hj => by lia,
      List.map_congr_left (g := id) fun d hd => hold d (hA.turnOver.rim_lt d (by
        rw [hrim]
        exact List.mem_append_left _ hd)), List.map_id]

end RefinedNotions.JonesUnknot.Disc
