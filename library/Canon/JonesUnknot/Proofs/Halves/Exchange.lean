/-
Two crossings can be added to a disc in either order.
-/
import Canon.JonesUnknot.Proofs.Halves.Relabel

/-!
# The order in which crossings are added

Let two crossings be added to a disc one after the other, both of them joined to the disc itself.
Then they can be added in the other order too.  Arcs between the two crossings belong to the one
that is added later; so it is joined to the rim by more arcs, and the other one by fewer.

## Main results

* `RefinedNotions.JonesUnknot.Disc.exchange`: the codes for the two orders are equivalent.
-/

namespace RefinedNotions.JonesUnknot.Disc

variable {A : Disc}

/-- The code of a disc with one more crossing, from the parts of the rim. -/
theorem attach_mk {s r : ℕ} {o : List Bool} {E : List (ℕ × ℕ)} {l u w : List ℕ} (h : l = u ++ w)
    (hr : u.length = r) (b : Bool) : (⟨s, o, E, l⟩ : Disc).attach r b = ⟨s + 1, o ++ [b],
      E ++ u.zip (List.range' (4 * s) r).reverse, List.range' (4 * s + r) (4 - r) ++ w⟩ := by
  subst hr h
  rw [attach, List.take_left, List.drop_left]

/-- The code of a disc with its rim read from another place, from the parts of the rim. -/
theorem rotate_mk {s r : ℕ} {o : List Bool} {E : List (ℕ × ℕ)} {l u w : List ℕ} (h : l = u ++ w)
    (hr : u.length = r) : (⟨s, o, E, l⟩ : Disc).rotate r = ⟨s, o, E, w ++ u⟩ := by
  subst hr h
  rw [rotate, List.rotate_append_length_eq]

/-- A list of consecutive numbers cut in two. -/
theorem _root_.List.range'_add (a m n : ℕ) :
    List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n :=
  List.range'_append_1.symm

/-- The arcs that join two parts of a rim to the consecutive darts of a crossing. -/
theorem _root_.List.zip_append_reverse_range' {u v : List ℕ} {m n : ℕ} (hu : u.length = m) (a : ℕ) :
    (u ++ v).zip (List.range' a (m + n)).reverse =
      u.zip (List.range' (a + n) m).reverse ++ v.zip (List.range' a n).reverse := by
  rw [add_comm m n, List.range'_add, List.reverse_append, List.zip_append (by simp [hu])]

/-- The codes for the two orders differ by the names of the darts of the two crossings. -/
theorem isRenamed_exchange {u x v y : List ℕ} (hA : A.IsWellFormed)
    (h : A.rim = u ++ x ++ v ++ y) {r r' t : ℕ} (hu : u.length = r) (hv : v.length = r')
    (ht : t = 0 ∨ x = []) (hr : r + t ≤ 4) (hr' : r' + t ≤ 4) (b b' : Bool) :
    IsRenamed (Equiv.swap A.size (A.size + 1)) (fun c => if c = A.size + 1 then 4 - t else 0)
      (((((A.rotate (r + x.length)).attach r' b').rotate (4 - r' + y.length)).attach (r + t)
        (b ^^ decide (t % 2 = 1))).rotate (4 - r - t + x.length))
      (((A.attach r b).rotate (4 - r - t + x.length)).attach (t + r') b') := by
  obtain ⟨s, o, E, l⟩ := A
  dsimp only at h ⊢
  have e1 : List.range' (4 * s + r) (4 - r) =
      List.range' (4 * s + r) (4 - r - t) ++ List.range' (4 * s + 4 - t) t := by
    rw [show 4 - r = 4 - r - t + t by lia, List.range'_add]
    congr 2 <;> lia
  have e2 : List.range' (4 * s + r') (4 - r') = List.range' (4 * s + r') t ++
      List.range' (4 * s + (t + r')) (4 - (t + r')) := by
    rw [show 4 - r' = t + (4 - (t + r')) by lia, List.range'_add]
    congr 2
    lia
  -- the codes for the two orders
  rw [attach_mk (s := s) (u := u) (w := x ++ v ++ y) (by simp [h]) hu,
    rotate_mk (s := s + 1) (o := o ++ [b]) (u := List.range' (4 * s + r) (4 - r - t) ++ x)
      (w := List.range' (4 * s + 4 - t) t ++ v ++ y)
      (by rw [e1]; rcases ht with rfl | rfl <;> simp) (by simp),
    attach_mk (s := s + 1) (o := o ++ [b]) (u := List.range' (4 * s + 4 - t) t ++ v)
      (w := y ++ List.range' (4 * s + r) (4 - r - t) ++ x) (by simp) (by simp [hv]),
    rotate_mk (s := s) (o := o) (u := u ++ x) (w := v ++ y) (by simp [h]) (by simp [hu]),
    attach_mk (s := s) (o := o) (u := v) (w := y ++ u ++ x) (by simp) hv,
    rotate_mk (s := s + 1) (o := o ++ [b']) (u := List.range' (4 * s + r') (4 - r') ++ y)
      (w := u ++ x) (by simp) (by simp),
    attach_mk (s := s + 1) (o := o ++ [b']) (u := u ++ List.range' (4 * s + r') t)
      (w := x ++ List.range' (4 * s + (t + r')) (4 - (t + r')) ++ y)
      (by rw [e2]; rcases ht with rfl | rfl <;> simp) (by simp [hu]),
    rotate_mk (s := s + 1 + 1) (o := o ++ [b'] ++ [b ^^ decide (t % 2 = 1)])
      (u := List.range' (4 * (s + 1) + (r + t)) (4 - (r + t)) ++ x)
      (w := List.range' (4 * s + (t + r')) (4 - (t + r')) ++ y) (by simp)
      (by simp; lia), List.zip_append_reverse_range' hu,
    List.zip_append_reverse_range' (by simp)]
  set σ := rename (Equiv.swap s (s + 1)) fun c => if c = s + 1 then 4 - t else 0 with hσ
  have hs' : ∀ d < 4 * s, σ d = d := fun d hd => by
    rw [hσ, rename, if_neg (by lia), Equiv.swap_apply_of_ne_of_ne (by lia) (by omega)]
    lia
  have hs : ∀ l : List ℕ, (∀ d ∈ l, d < 4 * s) → l.map σ = l := fun l hl =>
    (List.map_congr_left fun d hd => hs' d (hl d hd)).trans (List.map_id' l)
  have hs0 : ∀ i < 4, σ (4 * s + i) = 4 * (s + 1) + i := fun i hi => by
    rw [hσ, rename_add hi, if_neg (by lia), Equiv.swap_apply_left]
    lia
  have hs1 : ∀ i < 4, σ (4 * (s + 1) + i) = 4 * s + (4 - t + i) % 4 := fun i hi => by
    rw [hσ, rename_add hi, if_pos rfl, Equiv.swap_apply_right]
  have hr : ∀ (a a' n : ℕ), (∀ i < n, σ (a + i) = a' + i) →
      (List.range' a n).map σ = List.range' a' n := fun a a' n hf =>
    List.ext_getElem (by simp) fun i hi _ => by simpa using hf i (by simpa using hi)
  have hzip : ∀ l l' : List ℕ, (l.zip l').map (Prod.map σ σ) = (l.map σ).zip (l'.map σ) :=
    fun _ _ => List.zip_map.symm
  have hmem : ∀ (L L' : List (ℕ × ℕ)), L.map (Prod.map σ σ) = L' →
      ∀ x y, (σ x, σ y) ∈ L' ↔ (x, y) ∈ L := by
    rintro L _ rfl x y
    have hinj : Function.Injective σ := Function.LeftInverse.injective rename_symm_rename
    exact List.mem_map_of_injective (hinj.prodMap hinj) (a := (x, y))
  have hl : ∀ d ∈ u ++ x ++ v ++ y, d < 4 * s := fun d hd => hA.rim_lt d (h ▸ hd)
  have hcomm : ∀ (l l' : List ℕ) (a b : ℕ), l.length = l'.length →
      ((a, b) ∈ l.zip l'.reverse ↔ (b, a) ∈ l'.zip l.reverse) := fun l l' a b h => by
    rw [← List.mem_reverse, List.zip, List.reverse_zipWith (by simp [h]), List.reverse_reverse,
      ← List.zip, ← List.zip_swap]
    exact List.mem_map_of_injective Prod.swap_injective (a := (b, a))
  refine ⟨rfl, fun c => ?_, fun c => ?_, fun a b => ?_, ?_⟩
  · dsimp only
    rw [Equiv.swap_apply_def]
    split_ifs <;> lia
  · have ho : o.length = s := hA.length_over
    dsimp only
    obtain hc | rfl | rfl | hc : c < s ∨ c = s ∨ c = s + 1 ∨ s + 2 ≤ c := by lia
    · rw [Equiv.swap_apply_of_ne_of_ne (by lia) (by lia), if_neg (by omega), List.append_assoc,
        List.append_assoc, List.getElem?_append_left (by lia),
        List.getElem?_append_left (by omega)]
      simp
    · simp [ho]
    · have h5 : decide ((4 - t) % 2 = 1) = decide (t % 2 = 1) := decide_eq_decide.2 (by lia)
      simp [ho, h5]
    · rw [Equiv.swap_apply_of_ne_of_ne (by lia) (by omega),
        List.getElem?_eq_none (by simp; lia), List.getElem?_eq_none (by simp; omega),
        Option.map_none]
  · have hE := hmem E E ((List.map_congr_left fun e he => Prod.ext (hs' _ (hA.edge_lt e he).1)
      (hs' _ (hA.edge_lt e he).2)).trans (List.map_id' E))
    have h1 := hmem (v.zip (List.range' (4 * s) r').reverse)
      (v.zip (List.range' (4 * (s + 1)) r').reverse)
      (by rw [hzip, List.map_reverse, hs v fun d hd => hl d (by simp [hd]),
        hr _ _ _ fun i hi => hs0 i (by lia)])
    have h2 := hmem (u.zip (List.range' (4 * (s + 1) + t) r).reverse)
      (u.zip (List.range' (4 * s) r).reverse)
      (by
        rw [hzip, List.map_reverse, hs u fun d hd => hl d (by simp [hd]), hr _ _ _ fun i hi => ?_]
        rw [add_assoc, hs1 _ (by lia)]
        lia)
    have h3 := hmem ((List.range' (4 * s + r') t).zip (List.range' (4 * (s + 1)) t).reverse)
      ((List.range' (4 * (s + 1) + r') t).zip (List.range' (4 * s + 4 - t) t).reverse)
      (by
        rw [hzip, List.map_reverse, hr _ (4 * (s + 1) + r') _ fun i hi => ?_,
          hr _ (4 * s + 4 - t) _ fun i hi => ?_]
        · rw [hs1 _ (by lia)]
          lia
        · rw [add_assoc, hs0 _ (by omega)]
          lia)
    have h4 := fun a b => hcomm (List.range' (4 * s + 4 - t) t)
      (List.range' (4 * (s + 1) + r') t) a b (by simp)
    rw [← hσ]
    simp only [List.mem_append, hE, h1, h2, h4, h3]
    tauto
  · rw [← hσ, List.map_append, List.map_append, List.map_append,
      hs x fun d hd => hl d (by simp [hd]), hs y fun d hd => hl d (by simp [hd]),
      hr _ (4 * (s + 1) + (t + r')) _ fun i hi => ?_,
      hr _ (4 * s + r) _ fun i hi => ?_]
    · simp [Nat.sub_add_eq]
    · rw [add_assoc (4 * (s + 1)), hs1 _ (by omega)]
      lia
    · rw [add_assoc (4 * s), hs0 _ (by omega)]
      lia

/-- **Two crossings are added in either order.**  A first crossing is added to the disc `A` at the
places `0`, …, `r - 1` of its rim, a second one at the places `q`, …, `q + r' - 1`.  If the second
one is also joined to the first one by `t` arcs, then there is no place between them.  The same disc
arises when the second crossing is added first, and then the first one together with these arcs. -/
theorem exchange (hA : A.IsWellFormed) {r r' t q : ℕ} (hq : r ≤ q) (hm : q + r' ≤ A.rim.length)
    (ht : t = 0 ∨ q = r) (hr : r + t ≤ 4) (hr' : r' + t ≤ 4) (b b' : Bool) :
    ((A.attach r b).rotate (q + 4 - 2 * r - t)).attach (t + r') b' ≈
      ((((A.rotate q).attach r' b').rotate (A.rim.length + 4 - 2 * r' - q)).attach (r + t)
        (b ^^ decide (t % 2 = 1))).rotate (q + 4 - 2 * r - t) := by
  have h : A.rim = A.rim.take r ++ (A.rim.drop r).take (q - r) ++ (A.rim.drop q).take r' ++
      A.rim.drop (q + r') := by
    rw [← List.take_add, Nat.add_sub_cancel' hq, ← List.take_add, List.take_append_drop]
  have h1 := isRenamed_exchange hA h (r := r) (r' := r') (t := t) (by simp; lia)
    (by simp; omega) (ht.imp_right fun h => by simp [h]) hr hr' b b'
  have h2 : r + ((A.rim.drop r).take (q - r)).length = q := by simp; lia
  have h3 : 4 - r' + (A.rim.drop (q + r')).length = A.rim.length + 4 - 2 * r' - q := by
    simp; lia
  have h4 : 4 - r - t + ((A.rim.drop r).take (q - r)).length = q + 4 - 2 * r - t := by
    simp; lia
  rw [h2, h3, h4] at h1
  exact Setoid.symm (h1.equiv (((hA.attach (by lia) b).rotate _).attach (by lia) b')
    ((((((hA.rotate q).attach (by lia) b').rotate _).attach (by omega) _).rotate _)))

end RefinedNotions.JonesUnknot.Disc
