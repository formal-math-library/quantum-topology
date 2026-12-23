import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles

/-!
# The slices of the word that sorts a row

The word that sorts a row of bundles has no minima, and its slices see neither the entries with
empty bundles nor the names of the entries.

## Main results

* `Canon.ShadowRow.slices_sortBundles_filter`, `Canon.ShadowRow.slices_sortBundles_map`;
* `Canon.ShadowRow.gen_ne_cup_of_mem_sortBundles`.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open ChainMail (sortBundles crossBundles)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Nothing crosses the empty bundle. -/
theorem braidWord_nil (o : Bool) :
    ∀ s : List (TangleEnd κ), braidWord (Coupon := Coupon) o s [] = []
  | [] => rfl
  | a :: s => by simp [braidWord, braidWord_nil o s, passRight]

theorem gen_ne_cup_of_mem_passRight (a : TangleEnd κ) (o : Bool) :
    ∀ (t : List (TangleEnd κ)), ∀ x ∈ passRight (Coupon := Coupon) a o t, ∀ b, x.gen ≠ .cup b
  | [], x, hx, _ => by simp [passRight] at hx
  | c :: t, x, hx, b => by
    simp only [passRight, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · simp
    · exact gen_ne_cup_of_mem_passRight a o t y hy b

theorem gen_ne_cup_of_mem_braidWord (o : Bool) :
    ∀ (s t : List (TangleEnd κ)), ∀ x ∈ braidWord (Coupon := Coupon) o s t, ∀ b, x.gen ≠ .cup b
  | [], _, x, hx, _ => by simp [braidWord] at hx
  | a :: s, t, x, hx, b => by
    simp only [braidWord, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact gen_ne_cup_of_mem_braidWord o s t y hy b
    · exact gen_ne_cup_of_mem_passRight a o t y hy b

variable {β : Type w} [DecidableEq β] (ends : β → List (TangleEnd κ))

theorem gen_ne_cup_of_mem_sortBundles :
    ∀ (L L' : List β) (h : L.Perm L'), ∀ x ∈ (sortBundles (Coupon := Coupon) ends L L' h).slices,
      ∀ b, x.gen ≠ .cup b
  | _, [], _, x, hx, _ => by simp [sortBundles] at hx
  | L, _ :: L', h, x, hx, b => by
    simp only [sortBundles, slices_comp, slices_copy, slices_whiskerRight, slices_whiskerLeft,
      List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact gen_ne_cup_of_mem_braidWord _ _ _ y hy b
    · exact gen_ne_cup_of_mem_sortBundles _ L' _ y hy b

/-- The same rows give the same slices. -/
theorem slices_sortBundles_congr {L₁ L₂ L₁' L₂' : List β} (e : L₁ = L₂) (e' : L₁' = L₂')
    (h₁ : L₁.Perm L₁') (h₂ : L₂.Perm L₂') :
    (sortBundles (Coupon := Coupon) ends L₁ L₁' h₁).slices =
      (sortBundles (Coupon := Coupon) ends L₂ L₂' h₂).slices := by
  subst e e'
  rfl

/-- Sorting does not see the entries with empty bundles. -/
theorem slices_sortBundles_filter (p : β → Bool) (hp : ∀ y, p y = false → ends y = []) :
    ∀ (L L' : List β) (h : L.Perm L') (h' : (L.filter p).Perm (L'.filter p)),
      (sortBundles (Coupon := Coupon) ends L L' h).slices =
        (sortBundles (Coupon := Coupon) ends (L.filter p) (L'.filter p) h').slices
  | L, [], h, h' => by
    obtain rfl := h.eq_nil
    rfl
  | L, x :: L', h, h' => by
    have hflat : ∀ R : List β, (R.filter p).flatMap ends = R.flatMap ends := fun R => by
      induction R with
      | nil => rfl
      | cons y R ih => cases hy : p y <;> simp [hy, ih, hp y]
    have hx : x ∈ L := h.mem_iff.2 List.mem_cons_self
    have hL := ChainMail.eq_take_cons_drop hx
    set A := L.take (L.idxOf x) with hA
    set B := L.drop (L.idxOf x + 1) with hB
    have hxA : x ∉ A := fun hmem => by
      have h₁ : L.idxOf x = A.idxOf x := by
        conv_lhs => rw [hL]
        exact List.idxOf_append_of_mem hmem
      have h₂ := List.idxOf_lt_length_iff.2 hmem
      have h₃ : A.length ≤ L.idxOf x := List.length_take_le _ _
      omega
    have hrest : ((A ++ B).filter p).Perm (L'.filter p) :=
      (ChainMail.perm_take_append_drop h).filter p
    have ih := slices_sortBundles_filter p hp (A ++ B) L' (ChainMail.perm_take_append_drop h) hrest
    cases hpx : p x
    · have e : L.filter p = (A ++ B).filter p := by
        conv_lhs => rw [hL]
        simp [hpx]
      rw [sortBundles]
      simp only [slices_comp, slices_copy, slices_whiskerRight, slices_whiskerLeft, crossBundles,
        hp x hpx, braidWord_nil, List.map_nil, List.nil_append, Slice.whisker, List.append_nil,
        List.map_id']
      rw [ih]
      exact slices_sortBundles_congr ends e.symm (by simp [hpx]) _ _
    · have e : L.filter p = A.filter p ++ x :: B.filter p := by
        conv_lhs => rw [hL]
        simp [hpx]
      have hidx : (L.filter p).idxOf x = (A.filter p).length := by
        rw [e, List.idxOf_append_of_notMem fun hm => hxA (List.mem_of_mem_filter hm),
          List.idxOf_cons_self, Nat.add_zero]
      have ht : (L.filter p).take ((L.filter p).idxOf x) = A.filter p := by
        rw [hidx, e, List.take_left]
      have hd : (L.filter p).drop ((L.filter p).idxOf x + 1) = B.filter p := by
        rw [hidx, e, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]
      have hcons : (x :: L').filter p = x :: L'.filter p := by simp [hpx]
      revert h'
      rw [hcons]
      intro h'
      rw [sortBundles, sortBundles]
      simp only [slices_comp, slices_copy, slices_whiskerRight, slices_whiskerLeft, ht, hd, hflat,
        ← hA, ← hB]
      congr 2
      exact ih.trans (slices_sortBundles_congr ends (by rw [ht, hd, List.filter_append]) rfl _ _)

/-- Sorting does not see the names of the entries. -/
theorem slices_sortBundles_map {γ : Type*} [DecidableEq γ] (f : γ → β)
    (hf : Function.Injective f) :
    ∀ (L L' : List γ) (h : L.Perm L') (h' : (L.map f).Perm (L'.map f)),
      (sortBundles (Coupon := Coupon) ends (L.map f) (L'.map f) h').slices =
        (sortBundles (Coupon := Coupon) (fun y => ends (f y)) L L' h).slices
  | L, [], h, _ => by
    obtain rfl := h.eq_nil
    rfl
  | L, x :: L', h, h' => by
    have hidx : (L.map f).idxOf (f x) = L.idxOf x := by
      clear h h'
      induction L with
      | nil => rfl
      | cons y L ih => by_cases e : y = x <;> simp [e, hf.ne, ih]
    have ih := slices_sortBundles_map f hf (L.take (L.idxOf x) ++ L.drop (L.idxOf x + 1)) L'
      (ChainMail.perm_take_append_drop h) (by
        have := ChainMail.perm_take_append_drop (show (L.map f).Perm (f x :: L'.map f) from h')
        rw [hidx] at this
        simpa [List.map_take, List.map_drop] using this)
    show (sortBundles (Coupon := Coupon) ends (L.map f) (f x :: L'.map f) h').slices = _
    rw [sortBundles, sortBundles]
    simp only [slices_comp, slices_copy, slices_whiskerRight, slices_whiskerLeft, hidx,
      ← List.map_take, ← List.map_drop, List.flatMap_map, ← ih]
    congr 2
    exact slices_sortBundles_congr ends (by rw [hidx, List.map_append, List.map_take, List.map_drop]) rfl _ _

end Canon.ShadowRow

end
