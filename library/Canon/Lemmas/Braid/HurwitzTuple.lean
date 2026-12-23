import Canon.Lemmas.Braid.Dehornoy.PropertyA

/-!
# Telling two braid words apart by their action on a list of group elements

A braid word acts on lists of elements of a group by Hurwitz moves: the letter `(i, true)`
replaces the entries `a, b` in the places `i`, `i + 1` by `a * b * a⁻¹, a`, and the letter
`(i, false)` replaces them by `b, b⁻¹ * a * b`. This is Artin's action on the free group on
`x_0, x_1, …`, seen through the homomorphism that sends `x_k` to the entry in the place `k`.
Hence two words that move some list differently represent different braids, on any number of
strands that carries both words.

* `Braid.hurwitzAt`: the move of one letter.
* `Braid.hurwitzRun`: the action of a word, the first letter first.
* `Braid.BraidGroup.mk_mk_ne_of_hurwitzRun_ne`: the criterion.
-/

namespace Braid

open FreeGroup

variable {G : Type*} [Group G]

/-- The Hurwitz move of the letter `(i, s)` on a list of group elements. -/
def hurwitzAt : ℕ → Bool → List G → List G
  | 0, s, a :: b :: l => bif s then (a * b * a⁻¹) :: a :: l else b :: (b⁻¹ * a * b) :: l
  | i + 1, s, a :: l => a :: hurwitzAt i s l
  | _, _, l => l

/-- The action of a word on a list of group elements, the first letter first. -/
def hurwitzRun (w : List (ℕ × Bool)) (L : List G) : List G :=
  w.foldl (fun L a => hurwitzAt a.1 a.2 L) L

/-- A Hurwitz move does not change the length of a list. -/
theorem length_hurwitzAt : ∀ (i : ℕ) (s : Bool) (L : List G), (hurwitzAt i s L).length = L.length
  | 0, true, _ :: _ :: _ => rfl
  | 0, false, _ :: _ :: _ => rfl
  | 0, _, [] => rfl
  | 0, _, [_] => rfl
  | _ + 1, _, [] => rfl
  | i + 1, s, a :: l => by simp [hurwitzAt, length_hurwitzAt i s l]

/-- The action of a word does not change the length of a list. -/
theorem length_hurwitzRun (w : List (ℕ × Bool)) (L : List G) :
    (hurwitzRun w L).length = L.length := by
  induction w generalizing L with
  | nil => rfl
  | cons a w ih =>
    rw [hurwitzRun, List.foldl_cons, ← hurwitzRun, ih, length_hurwitzAt]

/-- The entries of a list after a Hurwitz move. -/
theorem getD_hurwitzAt : ∀ (i : ℕ) (s : Bool) (L : List G), i + 1 < L.length → ∀ k : ℕ,
    (hurwitzAt i s L).getD k 1 =
      if k = i then
        bif s then L.getD i 1 * L.getD (i + 1) 1 * (L.getD i 1)⁻¹ else L.getD (i + 1) 1
      else if k = i + 1 then
        bif s then L.getD i 1 else (L.getD (i + 1) 1)⁻¹ * L.getD i 1 * L.getD (i + 1) 1
      else L.getD k 1
  | 0, s, a :: b :: l, _, k => by
    cases s <;> match k with
      | 0 => simp [hurwitzAt]
      | 1 => simp [hurwitzAt]
      | k + 2 => simp [hurwitzAt]
  | 0, _, [], h, _ => by simp at h
  | 0, _, [_], h, _ => by simp at h
  | _ + 1, _, [], h, _ => by simp at h
  | i + 1, s, a :: l, h, k => by
    have ih := getD_hurwitzAt i s l (by simpa using h)
    match k with
      | 0 => simp [hurwitzAt]
      | k + 1 =>
        simp only [hurwitzAt, List.getD_cons_succ, ih k, Nat.add_right_cancel_iff]

/-- Artin's action of a letter, read on a list of group elements, is the Hurwitz move. -/
theorem lift_getD_artinLetter (i : ℕ) (s : Bool) (L : List G) (h : i + 1 < L.length)
    (g : FreeGroup ℕ) :
    FreeGroup.lift (fun k => L.getD k 1) (artinLetter (i, s) g) =
      FreeGroup.lift (fun k => (hurwitzAt i s L).getD k 1) g := by
  suffices h' : (FreeGroup.lift fun k => L.getD k 1).comp (artinLetter (i, s)).toMonoidHom =
      FreeGroup.lift fun k => (hurwitzAt i s L).getD k 1 from DFunLike.congr_fun h' g
  refine FreeGroup.ext_hom _ _ fun k => ?_
  rw [FreeGroup.lift_apply_of, getD_hurwitzAt i s L h]
  cases s
  · change FreeGroup.lift _ (FreeGroup.artinInvHom i (i + 1) (FreeGroup.of k)) = _
    rw [FreeGroup.artinInvHom, FreeGroup.lift_apply_of, FreeGroup.artinInvFun]
    split_ifs <;> simp
  · change FreeGroup.lift _ (FreeGroup.artinHom i (i + 1) (FreeGroup.of k)) = _
    rw [FreeGroup.artinHom, FreeGroup.lift_apply_of, FreeGroup.artinFun]
    split_ifs <;> simp

/-- Artin's action of a word, read on a list of group elements, is the Hurwitz action. -/
theorem lift_getD_prod_artinLetter (w : List (ℕ × Bool)) (L : List G)
    (hw : ∀ a ∈ w, a.1 + 1 < L.length) (g : FreeGroup ℕ) :
    FreeGroup.lift (fun k => L.getD k 1) ((w.map artinLetter).prod g) =
      FreeGroup.lift (fun k => (hurwitzRun w L).getD k 1) g := by
  induction w generalizing L with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply, hurwitzRun, List.foldl_cons, ← hurwitzRun,
      lift_getD_artinLetter a.1 a.2 L (hw a List.mem_cons_self),
      ih _ fun b hb => by
        rw [length_hurwitzAt]
        exact hw b (List.mem_cons_of_mem _ hb)]

namespace BraidGroup

/-- Two words that act differently on some list of group elements, all of whose letters move
places of the list, represent different braids. -/
theorem mk_mk_ne_of_hurwitzRun_ne {n : ℕ} (u v : List (Fin (n - 1) × Bool)) (L : List G)
    (hu : ∀ a ∈ u, a.1.val + 1 < L.length) (hv : ∀ a ∈ v, a.1.val + 1 < L.length)
    (h : hurwitzRun (u.map fun a => (a.1.val, a.2)) L ≠
      hurwitzRun (v.map fun a => (a.1.val, a.2)) L) :
    mk n (FreeGroup.mk u) ≠ mk n (FreeGroup.mk v) := by
  intro he
  have h1 := congrArg (artinAction n) he
  rw [artinAction_mk_mk, artinAction_mk_mk] at h1
  refine h (List.ext_getElem (by rw [length_hurwitzRun, length_hurwitzRun]) fun k hk hk' => ?_)
  have h2 := congrArg (fun φ : MulAut (FreeGroup ℕ) =>
    FreeGroup.lift (fun j => L.getD j 1) (φ (FreeGroup.of k))) h1
  rw [lift_getD_prod_artinLetter _ L (List.forall_mem_map.2 hu),
    lift_getD_prod_artinLetter _ L (List.forall_mem_map.2 hv), FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of] at h2
  simpa [List.getD, hk, hk'] using h2

end BraidGroup

end Braid
