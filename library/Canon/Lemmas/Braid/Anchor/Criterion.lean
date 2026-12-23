import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.Group

/-!
# Anchors detect left divisors of positive elements

A group with generators `s i` is given, together with a relation `A g v k`, read as "the vertex
`v` is an anchor at level `k` of the object `g · X₀`", where every vertex lies over a generator
by `π`. The rules of `Anchor.System` are what exact triangles and adjunction give for twists
along spherical objects. They imply that the highest anchors of a positive element lie over
generators dividing it on the left, so that the action detects equality of two positive
elements: a fraction `a⁻¹ * b` of positive elements that fixes all anchors is `1`.

The argument uses neither cancellation in the positive monoid nor normal forms.
-/

namespace Anchor

variable {G S V : Type*} [Group G]

/-- The alternating word of the given length that begins with the first letter. -/
def alt : S → S → ℕ → List S
  | _, _, 0 => []
  | i, u, n + 1 => i :: alt u i n

/-- The letter at the given place of the alternating word that begins with the first letter. -/
def altLetter : S → S → ℕ → S
  | i, _, 0 => i
  | i, u, n + 1 => altLetter u i n

theorem alt_succ' (i u : S) (n : ℕ) : alt i u (n + 1) = alt i u n ++ [altLetter i u n] := by
  induction n generalizing i u with
  | zero => rfl
  | succ n ih =>
    show i :: alt u i (n + 1) = i :: alt u i n ++ [altLetter u i n]
    rw [ih u i]; rfl

@[simp]
theorem length_alt (i u : S) (n : ℕ) : (alt i u n).length = n := by
  induction n generalizing i u with
  | zero => rfl
  | succ n ih => simp [alt, ih]

theorem altLetter_cases (i u : S) (n : ℕ) :
    altLetter i u n = i ∧ altLetter i u (n + 1) = u ∨
      altLetter i u n = u ∧ altLetter i u (n + 1) = i := by
  induction n generalizing i u with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n ih => exact (ih u i).symm

/-- The value of a positive word in the generators `s`. -/
def posProd (s : S → G) (l : List S) : G := (l.map s).prod

@[simp]
theorem posProd_nil (s : S → G) : posProd s [] = 1 := rfl

@[simp]
theorem posProd_cons (s : S → G) (i : S) (l : List S) :
    posProd s (i :: l) = s i * posProd s l := by simp [posProd]

@[simp]
theorem posProd_append (s : S → G) (l l' : List S) :
    posProd s (l ++ l') = posProd s l * posProd s l' := by simp [posProd]

/-- The rules that the anchors of the objects `g · X₀` obey when each generator acts by twists
along the vertices over it. The number `m i u` is the length of the braid relation of `i` and
`u`; the rule `peel` says that a proper part of that relation moves an anchor over `u` to one
over `i` or `u` at the same level. -/
structure System (s : S → G) (π : V → S) (m : S → S → ℕ) (A : G → V → ℤ → Prop) : Prop where
  surjective : Function.Surjective π
  two_le : ∀ i u, i ≠ u → 2 ≤ m i u
  relation : ∀ i u, i ≠ u → posProd s (alt i u (m i u)) = posProd s (alt u i (m i u))
  base : ∀ v, A 1 v 0
  base_le : ∀ v k, A 1 v k → k ≤ 0
  self : ∀ g v k, A (s (π v) * g) v (k + 1) ↔ A g v k
  other : ∀ g i v k, π v ≠ i → A (s i * g) v k → A g v k ∨ ∃ x, π x = i ∧ A g x k
  persist : ∀ g i v k, π v ≠ i → A g v k →
    A (s i * g) v k ∨ ∃ x, π x = i ∧ A (s i * g) x k
  peel : ∀ g i v j k, i ≠ π v → 2 ≤ j → j < m i (π v) →
    A (posProd s (alt i (π v) j) * g) v k → ∃ x, (π x = i ∨ π x = π v) ∧ A g x k

/-- `v` is a highest anchor of `g`, at level `k`. -/
structure IsTop (A : G → V → ℤ → Prop) (g : G) (v : V) (k : ℤ) : Prop where
  anchor : A g v k
  le : ∀ w l, A g w l → l ≤ k

end Anchor

namespace Anchor.System

variable {G S V : Type*} [Group G] {s : S → G} {π : V → S} {m : S → S → ℕ}
  {A : G → V → ℤ → Prop}

/-- An anchor of a product with a generator gives an anchor of the factor at most one lower. -/
theorem exists_anchor_of_mul (h : System s π m A) {g : G} {i : S} {v : V} {k : ℤ}
    (hA : A (s i * g) v k) : ∃ w l, A g w l ∧ k ≤ l + 1 := by
  by_cases hv : π v = i
  · subst hv
    exact ⟨v, k - 1, (h.self g v (k - 1)).mp (by simpa using hA), by omega⟩
  · rcases h.other g i v k hv hA with hg | ⟨x, -, hg⟩
    · exact ⟨v, k, hg, by omega⟩
    · exact ⟨x, k, hg, by omega⟩

/-- Multiplying by a generator does not lower the highest level. -/
theorem exists_anchor_mul (h : System s π m A) {g : G} (i : S) {v : V} {k : ℤ} (hA : A g v k) :
    ∃ w l, A (s i * g) w l ∧ k ≤ l := by
  by_cases hv : π v = i
  · subst hv
    exact ⟨v, k + 1, (h.self g v k).mpr hA, by omega⟩
  · rcases h.persist g i v k hv hA with hg | ⟨x, -, hg⟩
    · exact ⟨v, k, hg, le_rfl⟩
    · exact ⟨x, k, hg, le_rfl⟩

/-- Multiplying by a positive word does not lower the highest level. -/
theorem exists_anchor_posProd_mul (h : System s π m A) {g : G} (l : List S) {v : V} {k : ℤ}
    (hA : A g v k) : ∃ w j, A (posProd s l * g) w j ∧ k ≤ j := by
  induction l with
  | nil => exact ⟨v, k, by simpa using hA, le_rfl⟩
  | cons i l ih =>
    obtain ⟨w, j, hw, hj⟩ := ih
    obtain ⟨x, j', hx, hj'⟩ := h.exists_anchor_mul i hw
    exact ⟨x, j', by simpa [mul_assoc] using hx, by omega⟩

/-- The levels of a positive word are bounded by its length. -/
theorem anchor_le_length (h : System s π m A) (l : List S) :
    ∀ {v k}, A (posProd s l) v k → k ≤ l.length := by
  induction l with
  | nil => intro v k hA; simpa using h.base_le v k (by simpa using hA)
  | cons i l ih =>
    intro v k hA
    obtain ⟨w, j, hw, hj⟩ := h.exists_anchor_of_mul (by simpa using hA)
    have := ih hw
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- A positive word has a highest anchor as soon as there is a vertex. -/
theorem exists_isTop (h : System s π m A) [Nonempty V] (l : List S) :
    ∃ v k, IsTop A (posProd s l) v k := by
  obtain ⟨w, j, hw, -⟩ := h.exists_anchor_posProd_mul l (h.base (Classical.arbitrary V))
  rw [mul_one] at hw
  obtain ⟨k, ⟨v, hv⟩, hk⟩ := Int.exists_greatest_of_bdd (P := fun k => ∃ v, A (posProd s l) v k)
    ⟨l.length, fun z ⟨_, hz⟩ => h.anchor_le_length l hz⟩ ⟨j, w, hw⟩
  exact ⟨v, k, hv, fun x z hz => hk z ⟨x, hz⟩⟩

/-- A non-empty positive word has positive highest level. -/
theorem one_le_of_isTop (h : System s π m A) {i : S} {l : List S} {v : V} {k : ℤ}
    (ht : IsTop A (posProd s (i :: l)) v k) : 1 ≤ k := by
  obtain ⟨a, l', hl⟩ : ∃ a l', i :: l = l' ++ [a] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil i l)).symm⟩
  rw [hl] at ht
  obtain ⟨x, rfl⟩ := h.surjective a
  obtain ⟨w, j, hw, hj⟩ :=
    h.exists_anchor_posProd_mul l' ((h.self 1 x 0).mpr (h.base x))
  have := ht.le w j (by simpa [mul_assoc] using hw)
  omega

/-- The generator under a highest anchor of a non-empty positive word divides it on the left,
with a quotient one letter shorter. -/
theorem exists_eq_cons_of_isTop (h : System s π m A) :
    ∀ {l : List S} {v : V} {k : ℤ}, l ≠ [] → IsTop A (posProd s l) v k →
      ∃ l', posProd s l = s (π v) * posProd s l' ∧ l'.length + 1 = l.length := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n IH =>
  intro v k hl ht
  subst hn
  obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  by_cases hiv : π v = i
  · exact ⟨l, by rw [hiv, posProd_cons], rfl⟩
  have hk : 1 ≤ k := h.one_le_of_isTop ht
  set u := π v with hu
  have hvA : A (s i * posProd s l) v k := by simpa using ht.anchor
  have hbd : ∀ w j, A (posProd s l) w j → j ≤ k := by
    intro w j hw
    obtain ⟨x, j', hx, hj'⟩ := h.exists_anchor_mul i hw
    exact hj'.trans (ht.le x j' (by simpa using hx))
  -- peel the alternating word off `l`, one letter at a time
  have key : ∀ j, j < m i u → ∃ l', posProd s l = posProd s (alt u i j) * posProd s l' ∧
      j + l'.length = l.length ∧
      ∀ x, π x = altLetter i u j → ¬A (posProd s l') x k := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨l, by simp [alt], by simp, fun x hx hA => ?_⟩
      have := ht.le x (k + 1) (by
        rw [posProd_cons]
        exact (show π x = i from hx) ▸ (h.self _ x k).mpr hA)
      omega
    | succ j ihj =>
      intro hj
      obtain ⟨l', he, hlen, hno⟩ := ihj (by omega)
      have hle : ∀ w a, A (posProd s l') w a → a ≤ k := by
        intro w a hw
        obtain ⟨x, a', hx, ha⟩ := h.exists_anchor_posProd_mul (alt u i j) hw
        exact ha.trans (hbd x a' (he ▸ hx))
      obtain ⟨x, hx, hxA⟩ : ∃ x, (π x = i ∨ π x = u) ∧ A (posProd s l') x k := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [he] at hvA
          simp only [alt, posProd_nil, one_mul] at hvA
          rcases h.other _ i v k (hu ▸ hiv) hvA with hg | ⟨x, hx, hg⟩
          · exact ⟨v, Or.inr rfl, hg⟩
          · exact ⟨x, Or.inl hx, hg⟩
        · refine h.peel _ i v (j + 1) k (fun e => hiv e.symm) (by omega) hj ?_
          simpa [alt, he, mul_assoc] using hvA
      have hnext : π x = altLetter i u (j + 1) := by
        rcases altLetter_cases i u j with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h1] <;>
          rcases hx with hx | hx <;>
          first | exact hx | exact absurd hxA (hno x (hx.trans h0.symm))
      have hne : l' ≠ [] := by
        rintro rfl
        have := h.base_le x k (by simpa using hxA)
        omega
      obtain ⟨l'', he', hlen'⟩ := IH l'.length
        (by simp only [List.length_cons]; omega) rfl hne ⟨hxA, hle⟩
      refine ⟨l'', ?_, by omega, fun y hy hyA => ?_⟩
      · have hlet : altLetter u i j = altLetter i u (j + 1) := rfl
        rw [he, he', alt_succ', posProd_append, hlet, hnext]
        simp [mul_assoc]
      · have := hle y (k + 1) (by
          rw [he', hnext, ← hy]
          exact (h.self _ y k).mpr hyA)
        omega
  have hm2 := h.two_le i u (fun e => hiv e.symm)
  obtain ⟨l', he, hlen, -⟩ := key (m i u - 1) (by omega)
  refine ⟨alt i u (m i u - 1) ++ l', ?_, by simp; omega⟩
  have hrel := h.relation i u (fun e => hiv e.symm)
  obtain ⟨p, hp⟩ : ∃ p, m i u = p + 1 := ⟨m i u - 1, by omega⟩
  rw [hp] at hrel he
  simp only [add_tsub_cancel_right] at he
  simp only [alt, posProd_cons] at hrel
  rw [hp, add_tsub_cancel_right, posProd_cons, he, posProd_append, ← mul_assoc, ← mul_assoc,
    hrel]

/-- A fraction of positive elements that fixes the anchors of every element is trivial. -/
theorem eq_one_of_fraction (h : System s π m A) [Nonempty V] {β : G}
    (hfix : ∀ g, A (g * β) = A g) :
    ∀ a b : List S, β = (posProd s a)⁻¹ * posProd s b → β = 1 := by
  suffices ∀ n, ∀ a b : List S, a.length + b.length = n →
      β = (posProd s a)⁻¹ * posProd s b → β = 1 from fun a b => this _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro a b hn hβ
  subst hn
  have hab : A (posProd s b) = A (posProd s a) := by
    rw [← hfix (posProd s a), hβ, mul_inv_cancel_left]
  obtain ⟨v, k, ht⟩ := h.exists_isTop a
  have ht' : IsTop A (posProd s b) v k :=
    ⟨hab ▸ ht.anchor, fun w l hw => ht.le w l (hab ▸ hw)⟩
  rcases a with _ | ⟨i, a⟩
  · rcases b with _ | ⟨j, b⟩
    · simpa using hβ
    · have := h.one_le_of_isTop ht'
      have := h.base_le v k (by simpa using ht.anchor)
      omega
  · rcases b with _ | ⟨j, b⟩
    · have := h.one_le_of_isTop ht
      have := h.base_le v k (by simpa using ht'.anchor)
      omega
    · obtain ⟨a', ha, hal⟩ := h.exists_eq_cons_of_isTop (List.cons_ne_nil i a) ht
      obtain ⟨b', hb, hbl⟩ := h.exists_eq_cons_of_isTop (List.cons_ne_nil j b) ht'
      refine IH (a'.length + b'.length) (by omega) a' b' rfl ?_
      rw [hβ, ha, hb]
      group

/-- The rules for one vertex over each generator, all braid relations having length at most
three: the rule `peel` reduces to the transport of an anchor along two adjacent twists. -/
theorem of_simplyLaced {adj : S → S → Prop} [DecidableRel adj] {A : G → S → ℤ → Prop}
    (comm : ∀ i u, i ≠ u → ¬adj i u → s i * s u = s u * s i)
    (braid : ∀ i u, i ≠ u → adj i u → s i * s u * s i = s u * s i * s u)
    (base : ∀ v, A 1 v 0) (base_le : ∀ v k, A 1 v k → k ≤ 0)
    (self : ∀ g v k, A (s v * g) v (k + 1) ↔ A g v k)
    (other : ∀ g i v k, v ≠ i → A (s i * g) v k → A g v k ∨ A g i k)
    (persist : ∀ g i v k, v ≠ i → A g v k → A (s i * g) v k ∨ A (s i * g) i k)
    (two : ∀ g i v k, i ≠ v → adj i v → A (s i * s v * g) v k → A g i k) :
    System s id (fun i u => if adj i u then 3 else 2) A where
  surjective i := ⟨i, rfl⟩
  two_le i u _ := by split <;> omega
  relation i u hne := by
    by_cases ha : adj i u
    · simpa [ha, alt, mul_assoc] using braid i u hne ha
    · simpa [ha, alt] using comm i u hne ha
  base := base
  base_le := base_le
  self g v k := self g v k
  other g i v k hv hA :=
    (other g i v k hv hA).imp_right fun hi => ⟨i, rfl, hi⟩
  persist g i v k hv hA :=
    (persist g i v k hv hA).imp_right fun hi => ⟨i, rfl, hi⟩
  peel g i v j k hne h2 hj hA := by
    simp only [id_eq] at hne hj hA ⊢
    have ha : adj i v := by
      by_contra ha
      rw [if_neg ha] at hj
      omega
    rw [if_pos ha] at hj
    obtain rfl : j = 2 := by omega
    exact ⟨i, Or.inl rfl, two g i v k hne ha (by simpa [alt, mul_assoc] using hA)⟩

end Anchor.System
