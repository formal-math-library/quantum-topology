/-
Potentials of multiplicative weights on darts.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.OfFn

/-!
# Potentials on darts

A graph, possibly with loops and multiple edges, is given by darts with a source and a reversal
without fixed points.  A weight that inverts under reversal and has product `1` along every
cyclically reduced closed walk is the ratio of a potential on the nodes at the ends of the darts.

## Main results

* `Combinatorics.exists_dartPotential`: existence of the potential.
-/

namespace Combinatorics

variable {ν δ : Type*} (src : δ → ν) (rev : δ → δ)

/-- The darts of the list follow each other from `x` to `y`. -/
def IsDartWalk : ν → List δ → ν → Prop
  | x, [], y => x = y
  | x, d :: l, y => src d = x ∧ IsDartWalk (src (rev d)) l y

variable {src rev}

theorem isDartWalk_append {x z : ν} {l l' : List δ} :
    IsDartWalk src rev x (l ++ l') z ↔
      ∃ y, IsDartWalk src rev x l y ∧ IsDartWalk src rev y l' z := by
  induction l generalizing x with
  | nil => simp [IsDartWalk]
  | cons d l ih => simp [IsDartWalk, ih, and_assoc]

theorem IsDartWalk.reverse (hrev : Function.Involutive rev) {x y : ν} {l : List δ}
    (h : IsDartWalk src rev x l y) : IsDartWalk src rev y (l.reverse.map rev) x := by
  induction l generalizing x with
  | nil => exact h.symm
  | cons d l ih =>
    rw [List.reverse_cons, List.map_append, isDartWalk_append]
    exact ⟨_, ih h.2, rfl, (congrArg src (hrev d)).trans h.1⟩

theorem IsDartWalk.src_rev_getElem {x y : ν} {l : List δ} (h : IsDartWalk src rev x l y) :
    ∀ i (hi : i < l.length), src (rev l[i]) =
        if h' : i + 1 < l.length then src l[i + 1] else y := by
  induction l generalizing x with
  | nil => intro i hi; simp at hi
  | cons d l ih =>
    intro i hi
    cases i with
    | zero =>
      cases l with
      | nil => simpa [IsDartWalk] using h.2
      | cons e l => simpa [IsDartWalk] using h.2.1.symm
    | succ i =>
      have := ih h.2 i (by simpa using hi)
      simpa using this

variable {G : Type*} [CommGroup G] {μ : δ → G}

/-- A weight with trivial products along cyclically reduced closed walks has trivial products
along all closed walks. -/
theorem prod_dartWalk_eq_one (hrev : Function.Involutive rev) (hfree : ∀ d, rev d ≠ d)
    (hμ : ∀ d, μ (rev d) = (μ d)⁻¹)
    (hred : ∀ (n : ℕ) (d : Fin (n + 1) → δ), (∀ i, src (rev (d i)) = src (d (i + 1))) →
      (∀ i, d (i + 1) ≠ rev (d i)) → ∏ i, μ (d i) = 1)
    {x : ν} {l : List δ} (h : IsDartWalk src rev x l x) : (l.map μ).prod = 1 := by
  induction hN : l.length using Nat.strong_induction_on generalizing x l with
  | _ N ih =>
    by_cases hpair : ∃ l₁ d l₂, l = l₁ ++ d :: rev d :: l₂
    · obtain ⟨l₁, d, l₂, rfl⟩ := hpair
      obtain ⟨y, h1, h2, -, h3⟩ := isDartWalk_append.1 h
      rw [hrev d, h2] at h3
      have := ih (l₁ ++ l₂).length (by rw [← hN, List.length_append, List.length_append,
          List.length_cons, List.length_cons]; omega) (isDartWalk_append.2 ⟨y, h1, h3⟩) rfl
      simpa [hμ d] using this
    by_cases hends : ∃ d m, l = d :: (m ++ [rev d])
    · obtain ⟨d, m, rfl⟩ := hends
      obtain ⟨h1, h2⟩ := h
      obtain ⟨y, h3, h4, h5⟩ := isDartWalk_append.1 h2
      have := ih m.length (by rw [← hN, List.length_cons,
          List.length_append]; omega) (x := src (rev d)) (h4.symm ▸ h3) rfl
      simp [hμ d, this]
    cases l with
    | nil => simp
    | cons d₀ t =>
      have hlen : (d₀ :: t).length = t.length + 1 := rfl
      let d : Fin (t.length + 1) → δ := fun i => (d₀ :: t)[(i : ℕ)]
      have hnext : ∀ i : Fin (t.length + 1), (i : ℕ) < t.length →
          ((i + 1 : Fin (t.length + 1)) : ℕ) = i + 1 := fun i hi =>
        Fin.val_add_one_of_lt (Fin.lt_def.2 (by simpa using hi))
      rw [← hred t.length d ?_ ?_]
      · rw [← List.prod_ofFn, List.ofFn_comp' d μ]
        congr 2
        exact List.ofFn_getElem.symm
      · intro i
        have := h.src_rev_getElem i i.2
        by_cases hi : (i : ℕ) < t.length
        · rw [dif_pos (by omega)] at this
          simpa [d, hnext i hi] using this
        · rw [dif_neg (by omega)] at this
          obtain rfl : i = Fin.last _ := Fin.ext (by simp; omega)
          rw [Fin.last_add_one]
          exact this.trans h.1.symm
      · intro i hi
        by_cases hlt : (i : ℕ) < t.length
        · refine hpair ⟨(d₀ :: t).take i, d i, (d₀ :: t).drop (i + 2), ?_⟩
          have h1 : (i : ℕ) + 1 < (d₀ :: t).length := by omega
          have e : (d₀ :: t)[(i : ℕ) + 1] = rev (d i) := by rw [← hi]; simp [d, hnext i hlt]
          conv_lhs => rw [← List.take_append_drop i (d₀ :: t),
            List.drop_eq_getElem_cons (by omega : (i : ℕ) < (d₀ :: t).length),
            List.drop_eq_getElem_cons h1, e]
        · obtain rfl : i = Fin.last _ := Fin.ext (by simp; omega)
          rw [Fin.last_add_one] at hi
          rcases List.eq_nil_or_concat t with rfl | ⟨m, e, rfl⟩
          · exact (hfree d₀) (by simpa [d] using hi.symm)
          · refine hends ⟨d₀, m, ?_⟩
            simp [d] at hi
            have he : rev d₀ = e := by rw [hi, hrev]
            rw [he, List.concat_eq_append]

/-- **Potentials on darts.** -/
theorem exists_dartPotential (hrev : Function.Involutive rev) (hfree : ∀ d, rev d ≠ d)
    (hμ : ∀ d, μ (rev d) = (μ d)⁻¹)
    (hred : ∀ (n : ℕ) (d : Fin (n + 1) → δ), (∀ i, src (rev (d i)) = src (d (i + 1))) →
      (∀ i, d (i + 1) ≠ rev (d i)) → ∏ i, μ (d i) = 1) :
    ∃ p : ν → G, ∀ d, p (src (rev d)) = p (src d) * μ d := by
  let s : Setoid ν := ⟨fun x y => ∃ l, IsDartWalk src rev x l y,
    fun x => ⟨[], rfl⟩, fun ⟨l, h⟩ => ⟨_, h.reverse hrev⟩,
    fun ⟨l, h⟩ ⟨l', h'⟩ => ⟨_, isDartWalk_append.2 ⟨_, h, h'⟩⟩⟩
  have hout : ∀ y : ν, ∃ l, IsDartWalk src rev (Quotient.mk s y).out l y :=
    fun y => Quotient.mk_out (s := s) y
  choose w hw using hout
  refine ⟨fun y => ((w y).map μ).prod, fun d => ?_⟩
  have hq : (Quotient.mk s (src d)).out = (Quotient.mk s (src (rev d))).out :=
    congrArg Quotient.out (Quotient.sound (s := s) ⟨[d], rfl, rfl⟩)
  have h := prod_dartWalk_eq_one hrev hfree hμ hred (isDartWalk_append.2 ⟨_,
    isDartWalk_append.2 ⟨_, hw (src d),
        (show IsDartWalk src rev (src d) [d] (src (rev d)) from ⟨rfl, rfl⟩)⟩,
    hq ▸ (hw (src (rev d))).reverse hrev⟩)
  have hinv : ∀ l : List δ, (l.reverse.map (μ ∘ rev)).prod = ((l.map μ).prod)⁻¹ := fun l => by
    rw [List.map_reverse, List.prod_reverse, List.prod_inv, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => hμ a)
  rw [List.map_append, List.map_append, List.map_map, List.prod_append, List.prod_append, hinv,
    mul_inv_eq_one] at h
  simpa using h.symm

end Combinatorics
