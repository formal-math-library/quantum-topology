/-
Following a pairing through a pair that is cut out of it.
-/
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.Diagram.LastCrossing
import Mathlib.Logic.Function.Basic

/-!
# Following a pairing through a cut

When the pair `a`, `b` is cut out of a pairing `e`, the point `a` is replaced by the former partner
of `b`, and `b` by the former partner of `a`. The map `Diagram.threadPair e a b` makes these two
replacements and carries `e` to `Diagram.detach e a b`. Applied to the two cuts by which a crossing
is added to a pairing it gives the edges of the new code from those of the old one.

## Main results

* `Diagram.detach_threadPair`: `threadPair` carries a pairing to the cut pairing.
* `Diagram.exists_thread_detach_detach_extendEdge`: the thread map of one more crossing.
-/

namespace Diagram

variable {α : Type*} [DecidableEq α] {e : α → α} {a b : α}

/-- The points `a` and `b` go to the former partners of `b` and `a`, all others stay. -/
def threadPair (e : α → α) (a b : α) : α → α :=
  Function.update (Function.update id a (e b)) b (e a)

/-- The value at `a`. -/
theorem threadPair_left (hab : a ≠ b) : threadPair e a b a = e b := by
  simp [threadPair, Function.update_of_ne hab]

/-- The value at `b`. -/
theorem threadPair_right : threadPair e a b b = e a := Function.update_self ..

/-- The other points stay. -/
theorem threadPair_of_ne {x : α} (ha : x ≠ a) (hb : x ≠ b) : threadPair e a b x = x := by
  simp [threadPair, Function.update_of_ne ha, Function.update_of_ne hb]

/-- The map `threadPair` carries a pairing to the pairing with the pair cut out. -/
theorem detach_threadPair (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) (hab : a ≠ b) (x : α) :
    detach e a b (threadPair e a b x) = threadPair e a b (e x) := by
  by_cases hxa : x = a
  · subst hxa
    rw [threadPair_left hab]
    by_cases hx : e x = b
    · rw [hx, threadPair_right, show e b = x by rw [← hx, h2], detach_left h2 h hab, hx]
    · rw [threadPair_of_ne (h x) hx]
      conv_rhs => rw [← detach_detach h2 x b (e x), detach_partner h2 h hab]
  by_cases hxb : x = b
  · subst hxb
    rw [threadPair_right]
    by_cases hx : e x = a
    · rw [hx, show e a = x by rw [← hx, h2], detach_right h hab, threadPair_left hab, hx]
    · rw [threadPair_of_ne hx (h x), detach_partner h2 h hab]
  rw [threadPair_of_ne hxa hxb]
  by_cases hx : e x = a
  · rw [hx, threadPair_left hab, show x = e a by rw [← hx, h2], detach_partner h2 h hab]
  by_cases hx' : e x = b
  · rw [hx', threadPair_right, show x = e b by rw [← hx', h2],
      ← detach_partner h2 h hab, detach_detach h2]
  rw [threadPair_of_ne hx hx', detach_of_pair h2 rfl hxa hx hxb hx']

/-- The images of the two points that are cut out are partners afterwards. -/
theorem detach_threadPair_pair (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) (hab : a ≠ b) :
    detach e a b (threadPair e a b a) = threadPair e a b b := by
  rw [threadPair_left hab, threadPair_right]
  conv_rhs => rw [← detach_detach h2 a b (e a), detach_partner h2 h hab]

/-- The number of arcs that become circles when two disjoint pairs are cut out does not depend on
the order of the two cuts. -/
theorem ite_add_ite_detach (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) {c d : α} (hab : a ≠ b)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ((if e a = b then 1 else 0) + if detach e a b c = d then 1 else 0 : ℕ) =
      (if e c = d then 1 else 0) + if detach e c d a = b then 1 else 0 := by
  have inv : ∀ x y, e x = y → e y = x := fun x y hh => by rw [← hh, h2]
  have key := detach_apply_eq_iff (S := Equiv.swap a b) h2 h (Equiv.swap_apply_self a b)
    (Equiv.swap_apply_left a b) hab hac had hbc hbd
  have key' := detach_apply_eq_iff (S := Equiv.swap c d) h2 h (Equiv.swap_apply_self c d)
    (Equiv.swap_apply_left c d) hcd hac.symm hbc.symm had.symm hbd.symm
  simp only [key, key']
  by_cases h₁ : e a = b <;> by_cases h₂ : e c = d
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · have hiff : ((e a = c ∨ e a = d) ∧ (e b = c ∨ e b = d)) ↔
        ((e c = a ∨ e c = b) ∧ (e d = a ∨ e d = b)) := by
      constructor
      · rintro ⟨u | u, v | v⟩
        · exact absurd ((inv _ _ u).symm.trans (inv _ _ v)) hab
        · exact ⟨Or.inl (inv _ _ u), Or.inr (inv _ _ v)⟩
        · exact ⟨Or.inr (inv _ _ v), Or.inl (inv _ _ u)⟩
        · exact absurd ((inv _ _ u).symm.trans (inv _ _ v)) hab
      · rintro ⟨u | u, v | v⟩
        · exact absurd ((inv _ _ u).symm.trans (inv _ _ v)) hcd
        · exact ⟨Or.inl (inv _ _ u), Or.inr (inv _ _ v)⟩
        · exact ⟨Or.inr (inv _ _ v), Or.inl (inv _ _ u)⟩
        · exact absurd ((inv _ _ u).symm.trans (inv _ _ v)) hcd
    simp only [h₁, h₂, false_or, not_false_eq_true, true_and, if_false, zero_add, ne_eq]
    exact if_congr hiff rfl rfl

/-- Adding a crossing to a pairing and cutting out two ends with two of its darts: there is a map
of the old points into the new ones that carries the old pairing to the new one, keeps all points
but the two ends and takes these to the partners of the two darts in the pairing `κ` of the four
new darts; in the new pairing the two darts are joined to the two ends. -/
theorem exists_thread_detach_detach_extendEdge {n : ℕ} {B : Type*} [DecidableEq B]
    {σ : (Fin n × ZMod 4) ⊕ B → (Fin n × ZMod 4) ⊕ B} (h2 : ∀ x, σ (σ x) = x)
    (h : ∀ x, σ x ≠ x) {κ : ZMod 4 → ZMod 4} (hκ : ∀ i, κ (κ i) = i) (hκ' : ∀ i, κ i ≠ i)
    {b₁ b₂ : B} {i₁ i₂ : ZMod 4} (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂) :
    let D := detach (detach (extendEdge σ κ) (Sum.inr b₁) (Sum.inl (Fin.last n, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last n, i₂))
    ∃ K : (Fin n × ZMod 4) ⊕ B → (Fin (n + 1) × ZMod 4) ⊕ B,
      (∀ x, D (K x) = K (σ x)) ∧
      (∀ c s, K (Sum.inl (c, s)) = Sum.inl (Fin.castSucc c, s)) ∧
      (∀ x, x ≠ b₁ → x ≠ b₂ → K (Sum.inr x) = Sum.inr x) ∧
      K (Sum.inr b₁) = Sum.inl (Fin.last n, κ i₁) ∧
      K (Sum.inr b₂) = Sum.inl (Fin.last n, κ i₂) ∧
      D (Sum.inl (Fin.last n, i₁)) = Sum.inr b₁ ∧
      D (Sum.inl (Fin.last n, i₂)) = Sum.inr b₂ := by
  intro D
  let dart : ZMod 4 → (Fin (n + 1) × ZMod 4) ⊕ B := fun i => Sum.inl (Fin.last n, i)
  let incl : (Fin n × ZMod 4) ⊕ B → (Fin (n + 1) × ZMod 4) ⊕ B :=
    fun x => joinLastCrossing (Sum.inl x)
  set e₀ := extendEdge σ κ
  set e₁ := detach e₀ (Sum.inr b₁) (dart i₁)
  have h20 : ∀ x, e₀ (e₀ x) = x := extendEdge_extendEdge h2 hκ
  have hne0 : ∀ x, e₀ x ≠ x := extendEdge_ne h hκ'
  have h21 : ∀ x, e₁ (e₁ x) = x := detach_detach h20 _ _
  have hne1 : ∀ x, e₁ x ≠ x := detach_ne hne0 _ _
  have hincl : ∀ x, e₀ (incl x) = incl (σ x) := fun x => by
    simp [e₀, incl, extendEdge, splitLastCrossing_joinLastCrossing]
  have hdart : ∀ i, e₀ (dart i) = dart (κ i) := fun i => by
    show joinLastCrossing (Sum.map σ κ (splitLastCrossing (joinLastCrossing (Sum.inr i)))) = _
    rw [splitLastCrossing_joinLastCrossing]
    rfl
  have hd : ∀ i j, i ≠ j → dart i ≠ dart j := fun i j hij hh => by
    simp [dart] at hh
    exact hij hh
  have hbd : ∀ c i, (Sum.inr c : (Fin (n + 1) × ZMod 4) ⊕ B) ≠ dart i := by simp [dart]
  have hdb : ∀ c i, dart i ≠ (Sum.inr c : (Fin (n + 1) × ZMod 4) ⊕ B) := by simp [dart]
  have hbb : (Sum.inr b₂ : (Fin (n + 1) × ZMod 4) ⊕ B) ≠ Sum.inr b₁ := by simp [Ne.symm hb]
  have hκi' : κ i₂ ≠ i₁ := fun hh => hκi (by rw [← hh, hκ])
  have hi₂ : e₁ (dart i₂) = dart (κ i₂) :=
    detach_of_pair h20 (hdart i₂) (hdb _ _) (hdb _ _) (hd _ _ (Ne.symm hi)) (hd _ _ hκi')
  refine ⟨fun x => threadPair e₁ (Sum.inr b₂) (dart i₂)
    (threadPair e₀ (Sum.inr b₁) (dart i₁) (incl x)), fun x => ?_, fun c s => ?_,
    fun x hx₁ hx₂ => ?_, ?_, ?_, ?_, ?_⟩
  · show detach e₁ (Sum.inr b₂) (dart i₂) _ = _
    rw [detach_threadPair h21 hne1 (hbd _ _)]
    refine congrArg (threadPair e₁ _ _) ?_
    rw [← hincl]
    exact detach_threadPair h20 hne0 (hbd _ _) _
  · show threadPair e₁ _ _ (threadPair e₀ _ _ (Sum.inl (c.castSucc, s))) = _
    rw [threadPair_of_ne, threadPair_of_ne] <;>
      simp [dart, Fin.castSucc_ne_last, threadPair_of_ne]
  · show threadPair e₁ _ _ (threadPair e₀ _ _ (Sum.inr x)) = _
    rw [threadPair_of_ne, threadPair_of_ne] <;> simp [dart, hx₁, hx₂, threadPair_of_ne]
  · show threadPair e₁ _ _ (threadPair e₀ _ _ (Sum.inr b₁)) = _
    rw [threadPair_left (hbd _ _), hdart, threadPair_of_ne (hdb _ _) (hd _ _ hκi)]
  · show threadPair e₁ _ _ (threadPair e₀ _ _ (Sum.inr b₂)) = _
    rw [threadPair_of_ne hbb (hbd _ _), threadPair_left (hbd _ _), hi₂]
  · exact detach_of_pair h21 (detach_right hne0 (hbd _ _)) (hdb _ _) hbb.symm
      (hd _ _ hi) (hbd _ _)
  · exact detach_right hne1 (hbd _ _)

end Diagram
