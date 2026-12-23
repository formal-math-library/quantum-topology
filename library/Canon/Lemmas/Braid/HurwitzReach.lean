/-
Lists of group elements that a braid word carries into each other.
-/
import Canon.Lemmas.Braid.HurwitzTuple

/-!
# Reachability by Hurwitz moves

Two lists of group elements are related when a word of Hurwitz moves, each inside the list,
carries the first to the second.  This is an equivalence relation compatible with appending lists
on either side; it preserves the product of the list and it moves a cancelling pair freely.

## Main results

* `Braid.HurwitzReach`: the relation.
* `Braid.HurwitzReach.prod_eq`: the product is invariant.
* `Braid.HurwitzReach.pair_comm`: a cancelling pair passes every entry.
-/

namespace Braid

variable {G : Type*} [Group G]

/-- A word of Hurwitz moves inside `L` carries it to `M`. -/
def HurwitzReach (L M : List G) : Prop :=
  ∃ w : List (ℕ × Bool), (∀ a ∈ w, a.1 + 1 < L.length) ∧ hurwitzRun w L = M

/-- A move inside a list does not touch what follows it. -/
theorem hurwitzAt_append_right : ∀ (i : ℕ) (s : Bool) (L R : List G), i + 1 < L.length →
    hurwitzAt i s (L ++ R) = hurwitzAt i s L ++ R
  | 0, s, a :: b :: l, R, _ => by cases s <;> rfl
  | 0, _, [], _, h => by simp at h
  | 0, _, [_], _, h => by simp at h
  | _ + 1, _, [], _, h => by simp at h
  | i + 1, s, a :: l, R, h => by
    simp [hurwitzAt, hurwitzAt_append_right i s l R (by simpa using h)]

/-- A move shifted past a prefix acts on what follows it. -/
theorem hurwitzAt_append_left (i : ℕ) (s : Bool) :
    ∀ P L : List G, hurwitzAt (P.length + i) s (P ++ L) = P ++ hurwitzAt i s L
  | [], L => by simp
  | a :: P, L => by
    rw [show (a :: P).length + i = (P.length + i) + 1 by simp; omega, List.cons_append,
      hurwitzAt, hurwitzAt_append_left i s P L]
    rfl

/-- Opposite moves cancel. -/
theorem hurwitzAt_hurwitzAt : ∀ (i : ℕ) (s : Bool) (L : List G),
    hurwitzAt i (!s) (hurwitzAt i s L) = L
  | 0, s, a :: b :: l => by cases s <;> simp [hurwitzAt, mul_assoc]
  | 0, s, [] => by cases s <;> rfl
  | 0, s, [_] => by cases s <;> rfl
  | _ + 1, _, [] => rfl
  | i + 1, s, a :: l => by simp [hurwitzAt, hurwitzAt_hurwitzAt i s l]

/-- A move does not change the product. -/
theorem prod_hurwitzAt : ∀ (i : ℕ) (s : Bool) (L : List G), (hurwitzAt i s L).prod = L.prod
  | 0, s, a :: b :: l => by cases s <;> simp [hurwitzAt, mul_assoc]
  | 0, s, [] => by cases s <;> rfl
  | 0, s, [_] => by cases s <;> rfl
  | _ + 1, _, [] => rfl
  | i + 1, s, a :: l => by simp [hurwitzAt, prod_hurwitzAt i s l]

/-- A move keeps every property of the entries that conjugation keeps. -/
theorem forall_hurwitzAt {p : G → Prop} (hp : ∀ g x, p x → p (g * x * g⁻¹)) :
    ∀ (i : ℕ) (s : Bool) (L : List G), (∀ x ∈ L, p x) → ∀ x ∈ hurwitzAt i s L, p x
  | 0, s, a :: b :: l, h => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hl : ∀ x ∈ l, p x := fun x hx => h x (by simp [hx])
    have hba := hp b⁻¹ a ha
    rw [inv_inv] at hba
    cases s <;> simp [hurwitzAt, ha, hb, hba, hp a b hb] <;> exact hl
  | 0, s, [], h => h
  | 0, s, [_], h => h
  | _ + 1, _, [], h => h
  | i + 1, s, a :: l, h => by
    simp only [hurwitzAt, List.forall_mem_cons] at h ⊢
    exact ⟨h.1, forall_hurwitzAt hp i s l h.2⟩

namespace HurwitzReach

/-- Every list reaches itself. -/
theorem refl (L : List G) : HurwitzReach L L := ⟨[], by simp, rfl⟩

/-- Reaching lists preserves the length. -/
theorem length_eq {L M : List G} (h : HurwitzReach L M) : M.length = L.length := by
  obtain ⟨w, -, rfl⟩ := h
  exact length_hurwitzRun w L

/-- Reachability is transitive. -/
theorem trans {L M N : List G} (h : HurwitzReach L M) (h' : HurwitzReach M N) :
    HurwitzReach L N := by
  have hl := h.length_eq
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨w, hw, rfl⟩ := h'
  refine ⟨v ++ w, fun a ha => ?_, List.foldl_append⟩
  rcases List.mem_append.1 ha with h1 | h1
  · exact hv a h1
  · exact hl ▸ hw a h1

/-- A single move. -/
theorem single {L : List G} {i : ℕ} (s : Bool) (h : i + 1 < L.length) :
    HurwitzReach L (hurwitzAt i s L) :=
  ⟨[(i, s)], by simpa using h, rfl⟩

/-- Reachability is symmetric. -/
theorem symm {L M : List G} (h : HurwitzReach L M) : HurwitzReach M L := by
  obtain ⟨w, hw, rfl⟩ := h
  induction w generalizing L with
  | nil => exact refl L
  | cons a w ih =>
    refine (ih (L := hurwitzAt a.1 a.2 L) fun b hb => ?_).trans ?_
    · rw [length_hurwitzAt]
      exact hw b (List.mem_cons_of_mem _ hb)
    · have h1 := single (L := hurwitzAt a.1 a.2 L) (i := a.1) (!a.2)
        (by rw [length_hurwitzAt]; exact hw a List.mem_cons_self)
      rwa [hurwitzAt_hurwitzAt] at h1

/-- Reachability is compatible with a suffix. -/
theorem append_right {L M : List G} (h : HurwitzReach L M) (R : List G) :
    HurwitzReach (L ++ R) (M ++ R) := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨w, fun a ha => by have := hw a ha; simp; omega, ?_⟩
  induction w generalizing L with
  | nil => rfl
  | cons a w ih =>
    simp only [hurwitzRun, List.foldl_cons]
    rw [hurwitzAt_append_right _ _ _ _ (hw a List.mem_cons_self)]
    exact ih fun b hb => by rw [length_hurwitzAt]; exact hw b (List.mem_cons_of_mem _ hb)

/-- Reachability is compatible with a prefix. -/
theorem append_left {L M : List G} (h : HurwitzReach L M) (P : List G) :
    HurwitzReach (P ++ L) (P ++ M) := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨w.map fun a => (P.length + a.1, a.2), fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := hw b hb
    simp only [List.length_append]
    omega
  · clear hw
    induction w generalizing L with
    | nil => rfl
    | cons a w ih =>
      simp only [hurwitzRun, List.map_cons, List.foldl_cons]
      rw [hurwitzAt_append_left]
      exact ih

/-- Reaching lists have equal products. -/
theorem prod_eq {L M : List G} (h : HurwitzReach L M) : M.prod = L.prod := by
  obtain ⟨w, -, rfl⟩ := h
  induction w generalizing L with
  | nil => rfl
  | cons a w ih => exact (ih (L := hurwitzAt a.1 a.2 L)).trans (prod_hurwitzAt a.1 a.2 L)

/-- Properties kept by conjugation pass to reached lists. -/
theorem forall_mem {L M : List G} (h : HurwitzReach L M) {p : G → Prop}
    (hp : ∀ g x, p x → p (g * x * g⁻¹)) (hL : ∀ x ∈ L, p x) : ∀ x ∈ M, p x := by
  obtain ⟨w, -, rfl⟩ := h
  induction w generalizing L with
  | nil => exact hL
  | cons a w ih => exact ih (forall_hurwitzAt hp a.1 a.2 L hL)

/-- A cancelling pair passes a following list unchanged. -/
theorem pair_comm (a : G) : ∀ R : List G, HurwitzReach (a :: a⁻¹ :: R) (R ++ [a, a⁻¹])
  | [] => refl _
  | b :: R => by
    have h1 : HurwitzReach [a, a⁻¹, b] [b, a, a⁻¹] :=
      ⟨[(1, true), (0, true)], by simp, by simp [hurwitzRun, hurwitzAt, mul_assoc]⟩
    exact (h1.append_right R).trans ((pair_comm a R).append_left [b])

/-- A cancelling pair in the middle of a list moves to its end. -/
theorem pair_to_end (P : List G) (a : G) (R : List G) :
    HurwitzReach (P ++ a :: a⁻¹ :: R) (P ++ R ++ [a, a⁻¹]) := by
  rw [List.append_assoc]
  exact (pair_comm a R).append_left P

end HurwitzReach

end Braid
