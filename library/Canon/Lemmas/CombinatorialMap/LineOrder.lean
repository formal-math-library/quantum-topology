import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.Perm.SwapCycles

/-!
# The darts of a map of genus zero on a line

The darts of a finite combinatorial map of genus zero can be put on a line in such a way that the
edges are drawn on one side of the line and the vertices on the other side without crossings.

Route: an edge between two vertices is contracted to a loop, which only changes the turn about the
vertices, and components are joined at a vertex. In the end there is one vertex, the darts stand on
the line in their order about it, and the face potentials show that the edges do not cross. Taking
a vertex apart again keeps the vertices free of crossings.

## Main results

* `CombinatorialMapB.exists_lineOrder`

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Function

namespace CombinatorialMapB

/-- Three numbers in their cyclic order. -/
def InCyclicOrder (i j k : ℕ) : Prop :=
  i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j

variable {D : Type*}

/-- For every dart `d`, what lies on the way from `d` to the next dart `σ d`, upwards and from the
top back to the bottom, is a union of vertices: the vertices are drawn without crossings above the
line on which the dart `d` stands at the place `x d`, and `σ` turns about them anticlockwise. -/
def IsAscending (x : D → ℕ) (σ : Perm D) : Prop :=
  ∀ d e, InCyclicOrder (x d) (x e) (x (σ d)) → InCyclicOrder (x d) (x (σ e)) (x (σ d))

/-- With a dart the way from `d` to `σ d` contains its whole vertex. -/
theorem IsAscending.sameCycle [Finite D] {x : D → ℕ} {σ : Perm D} (h : IsAscending x σ)
    {d e e' : D} (he : InCyclicOrder (x d) (x e) (x (σ d))) (hee : σ.SameCycle e e') :
    InCyclicOrder (x d) (x e') (x (σ d)) := by
  obtain ⟨n, rfl⟩ := hee.exists_nat_pow_eq
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact h d _ (ih ⟨n, by rw [zpow_natCast]⟩)

/-- Two vertices do not cross. -/
theorem IsAscending.not_crossing [Finite D] {x : D → ℕ} (hx : Injective x) {σ : Perm D}
    (h : IsAscending x σ) {a b c d : D} (hab : σ.SameCycle a b) (hcd : σ.SameCycle c d)
    (hac : ¬ σ.SameCycle a c) (h1 : x a < x c) (h2 : x c < x b) : x d ≤ x b := by
  by_contra! h3
  -- the last dart of the first vertex in front of `c`
  obtain ⟨u, ⟨hu, huc⟩, hmax⟩ := (Set.toFinite {u | σ.SameCycle a u ∧ x u < x c}).exists_maximalFor
    x _ ⟨a, Perm.SameCycle.refl _ _, h1⟩
  have h4 : σ u ≠ u := fun h0 => by
    have h5 := congrArg x ((hu.symm.trans hab).eq_of_left h0)
    omega
  have h5 : x (σ u) ≠ x c := fun h0 => hac (hx h0 ▸ Perm.sameCycle_apply_right.2 hu)
  have h6 : ¬ (x u < x (σ u) ∧ x (σ u) < x c) := fun h0 => by
    have := hmax ⟨Perm.sameCycle_apply_right.2 hu, h0.2⟩ h0.1.le
    omega
  have h7 := hx.ne h4
  have h8 : InCyclicOrder (x u) (x c) (x (σ u)) := by
    unfold InCyclicOrder
    omega
  have h9 := h.sameCycle h8 hcd
  have h10 : ¬ InCyclicOrder (x u) (x b) (x (σ u)) := fun h0 => by
    have := h.sameCycle h0 (hab.symm.trans hu)
    unfold InCyclicOrder at this
    omega
  unfold InCyclicOrder at h8 h9 h10
  omega

/-- A vertex can be taken apart into two. -/
theorem IsAscending.mul_swap [Finite D] [DecidableEq D] {x : D → ℕ} (hx : Injective x)
    {σ : Perm D} (h : IsAscending x σ) {a b : D} (hab : σ.SameCycle a b) (hne : a ≠ b) :
    IsAscending x (σ * swap a b) := by
  have key : ∀ a b, σ.SameCycle a b → a ≠ b → ∀ e, InCyclicOrder (x a) (x e) (x (σ b)) →
      InCyclicOrder (x a) (x ((σ * swap a b) e)) (x (σ b)) := by
    intro a b hab hne e he
    have h1 : ∀ d e, d ≠ e → x d ≠ x e := fun d e hde => hx.ne hde
    have h2 : σ a ≠ a := fun h => hne (hab.eq_of_left h)
    have h3 := h1 _ _ h2
    have h4 := h1 _ _ (σ.injective.ne hne)
    have h5 : σ.SameCycle (σ b) a := ((Perm.sameCycle_apply_left).2 hab.symm)
    have h6 := fun d => h.sameCycle (d := d) (e := σ b) (e' := a)
    by_cases hea : e = a
    · subst hea
      unfold InCyclicOrder at he
      omega
    by_cases heb : e = b
    · subst heb
      rw [Perm.mul_apply, swap_apply_right]
      have h7 := fun h => h6 a h h5
      unfold InCyclicOrder at he h7 ⊢
      omega
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hea heb]
      have h7 := fun h => h6 e h h5
      have h8 := h1 _ _ (σ.injective.ne heb)
      unfold InCyclicOrder at he h7 ⊢
      omega
  have ha : (σ * swap a b) a = σ b := Perm.mul_swap_apply_left σ a b
  have hb : (σ * swap a b) b = σ a := Perm.mul_swap_apply_right σ a b
  have hother : ∀ e, e ≠ a → e ≠ b → (σ * swap a b) e = σ e := fun e hea heb =>
    Perm.mul_swap_apply_of_ne_of_ne σ hea heb
  intro d e hde
  by_cases hda : d = a
  · rw [hda, ha] at hde ⊢
    exact key a b hab hne e hde
  by_cases hdb : d = b
  · rw [hdb, hb] at hde ⊢
    rw [swap_comm]
    exact key b a hab.symm hne.symm e hde
  · rw [hother d hda hdb] at hde ⊢
    by_cases hea : e = a
    · rw [hea] at hde ⊢
      rw [ha]
      exact h d b (h.sameCycle hde hab)
    by_cases heb : e = b
    · rw [heb] at hde ⊢
      rw [hb]
      exact h d a (h.sameCycle hde hab.symm)
    · rw [hother e hea heb]
      exact h d e hde

/-- An edge between two vertices is contracted to a loop at the joint vertex. -/
theorem HasFacePotentials.mul_swap_edge [Fintype D] [DecidableEq D] {σ α : Perm D}
    (hα : ∀ d, α (α d) = d) (h : HasFacePotentials σ α) {c d : D} (hc : σ c = d)
    (hd : ¬ σ.SameCycle c (α d)) : HasFacePotentials (σ * swap c (α d)) α := by
  classical
  have hcd : σ.SameCycle c d := ⟨1, by rw [zpow_one, hc]⟩
  have hdα : α d ≠ d := fun h0 => hd (by rwa [h0])
  have h1 : (σ * swap c (α d)) c = σ (α d) := Perm.mul_swap_apply_left _ _ _
  have h2 : (σ * swap c (α d)) (α d) = d := by rw [Perm.mul_swap_apply_right, hc]
  have h3 : ∀ e, e ≠ c → e ≠ α d → (σ * swap c (α d)) e = σ e := fun e he he' =>
    Perm.mul_swap_apply_of_ne_of_ne _ he he'
  intro z hz
  -- the flow through the edge that joins the two vertices is taken away
  set s : ℚ := ∑ e, (if σ.SameCycle c e then 1 else 0) * z e with hs
  let w : D → ℚ := fun e => z e - ((if e = d then s else 0) - if e = α d then s else 0)
  have hw : IsOneCycle σ α w := by
    refine ⟨fun e => ?_, fun u hu => ?_⟩
    · have e1 : α e = d ↔ e = α d := ⟨fun h0 => by rw [← h0, hα], fun h0 => by rw [h0, hα]⟩
      have e2 : α e = α d ↔ e = d := α.injective.eq_iff
      simp only [w, hz.1, e1, e2]
      ring
    · have h4 := hz.2 (fun e => u e + (u (α d) - u d) * if σ.SameCycle c e then 1 else 0)
        fun e => by
          by_cases he : e = c
          · rw [he, h1, hu, if_neg fun h0 => hd (Perm.sameCycle_apply_right.1 h0),
              if_pos (Perm.SameCycle.refl _ _), ← hc, hu]
            ring
          by_cases he' : e = α d
          · rw [he', h2, if_pos hcd, if_neg hd]
            ring
          · simp only [h3 e he he', hu, Perm.sameCycle_apply_right]
      have h5 : ∑ e, (u e + (u (α d) - u d) * if σ.SameCycle c e then 1 else 0) * z e =
          ∑ e, u e * z e + (u (α d) - u d) * s := by
        rw [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      have h6 : ∑ e, u e * w e = ∑ e, u e * z e - (u d * s - u (α d) * s) := by
        simp only [w, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      rw [h6]
      linarith
  obtain ⟨g, hg, hg'⟩ := h w hw
  have hwd : ∀ e, e ≠ d → e ≠ α d → w e = z e := fun e he he' => by
    simp only [w, if_neg he, if_neg he', sub_self, sub_zero]
  have hσ : σ (α d) ≠ d := fun h0 => hd (σ.injective (hc.trans h0.symm) ▸ Perm.SameCycle.refl _ _)
  refine ⟨fun e => if e = d then g (α d) + z d else g e, fun e => ?_, fun e => ?_⟩ <;> beta_reduce
  · by_cases he : α e = α d
    · rw [he, h2, α.injective he]
    · have hed : e ≠ d := fun h0 => he (by rw [h0])
      by_cases he' : α e = c
      · have h4 := hg e
        rw [he', hc] at h4
        rw [he', h1, if_neg hσ, if_neg hed, hg, h4]
      · rw [h3 _ he' he, if_neg fun h0 => he' (σ.injective (h0.trans hc.symm)), if_neg hed, hg]
  · by_cases hed : e = d
    · rw [hed, if_pos rfl, if_neg hdα]
      ring
    by_cases hed' : e = α d
    · rw [hed', hα, if_pos rfl, if_neg hdα, hz.1]
      ring
    · rw [if_neg hed, if_neg fun h0 => hed' (by rw [← h0, hα]), ← hg', hwd e hed hed']

/-- Two components are joined at a vertex, when all edges are loops. -/
theorem HasFacePotentials.mul_swap_component [Fintype D] [DecidableEq D] {σ α : Perm D}
    (h : HasFacePotentials σ α) (hloop : ∀ d, σ.SameCycle d (α d)) {a b : D}
    (hab : ¬ σ.SameCycle a b) : HasFacePotentials (σ * swap a b) α := by
  classical
  have ha : (σ * swap a b) a = σ b := Perm.mul_swap_apply_left σ a b
  have hb : (σ * swap a b) b = σ a := Perm.mul_swap_apply_right σ a b
  have hother : ∀ e, e ≠ a → e ≠ b → (σ * swap a b) e = σ e := fun e hea heb =>
    Perm.mul_swap_apply_of_ne_of_ne σ hea heb
  intro z hz
  obtain ⟨g, hg, hg'⟩ := h z ⟨hz.1, fun u hu => by
    have h1 : ∀ e, u (α e) = u e := fun e =>
      Perm.SameCycle.rel_of_forall_rel_apply (r := fun e e' => u e' = u e)
        ⟨fun _ => rfl, Eq.symm, fun h1 h2 => h2.trans h1⟩ hu (hloop e)
    have h2 : ∑ e, u e * z e = -∑ e, u e * z e := by
      nth_rewrite 1 [← Equiv.sum_comp α]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [h1, hz.1, mul_neg]
    linarith⟩
  refine ⟨fun e => if σ.SameCycle a e then g e + (g (σ b) - g (σ a)) else g e, fun e => ?_,
    fun e => ?_⟩ <;> beta_reduce
  · have h1 : σ.SameCycle a (α e) ↔ σ.SameCycle a e :=
      ⟨fun h => h.trans (hloop e).symm, fun h => h.trans (hloop e)⟩
    by_cases hea : α e = a
    · have h2 := hg e
      rw [hea] at h2
      rw [hea, ha, if_neg fun h => hab (Perm.sameCycle_apply_right.1 h),
        if_pos (h1.1 (hea ▸ Perm.SameCycle.refl _ _)), h2]
      ring
    by_cases heb : α e = b
    · have h2 := hg e
      rw [heb] at h2
      rw [heb, hb, if_pos (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)),
        if_neg fun h => hab (heb ▸ h1.2 h), h2]
      ring
    · simp only [hother _ hea heb, Perm.sameCycle_apply_right, h1, hg]
  · have h1 : σ.SameCycle a (α e) ↔ σ.SameCycle a e :=
      ⟨fun h => h.trans (hloop e).symm, fun h => h.trans (hloop e)⟩
    simp only [h1]
    rw [hg']
    split_ifs <;> ring

/-- The darts at a single vertex in their order about it, beginning with a given one. -/
theorem exists_place [Finite D] {σ : Perm D} (hσ : ∀ d e, σ.SameCycle d e) (d₀ : D) :
    ∃ x : D → ℕ, Injective x ∧ x d₀ = 0 ∧ (∀ d, σ d ≠ d₀ → x (σ d) = x d + 1) ∧
      ∀ d, σ d = d₀ → ∀ e, x e ≤ x d := by
  classical
  have hex := fun d => (hσ d₀ d).exists_nat_pow_eq
  have hx : ∀ d, (σ ^ Nat.find (hex d)) d₀ = d := fun d => Nat.find_spec (hex d)
  have h0 : Nat.find (hex d₀) = 0 := (Nat.find_eq_zero _).2 rfl
  have h1 : ∀ d, σ d ≠ d₀ → Nat.find (hex (σ d)) = Nat.find (hex d) + 1 := by
    intro d hd
    refine le_antisymm (Nat.find_min' _ (by rw [pow_succ', Perm.mul_apply, hx])) ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find (hex (σ d)))
      fun h2 => hd (by rw [← hx (σ d), h2, pow_zero, Perm.one_apply])
    have h2 := hx (σ d)
    rw [hk, Nat.succ_eq_add_one, pow_succ', Perm.mul_apply, σ.injective.eq_iff] at h2
    rw [hk]
    exact Nat.succ_le_succ (Nat.find_min' _ h2)
  have hinj : Injective fun d => Nat.find (hex d) := fun d e hde => by
    rw [← hx d, ← hx e]
    exact congrArg (fun n => (σ ^ n) d₀) hde
  refine ⟨fun d => Nat.find (hex d), hinj, h0, h1, fun d hd e => ?_⟩
  obtain ⟨n, rfl⟩ := hex e
  induction n with
  | zero => exact h0.trans_le (Nat.zero_le _)
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    by_cases h2 : σ ((σ ^ n) d₀) = d₀
    · simp only [h2, h0, Nat.zero_le]
    · simp only [h1 _ h2]
      refine lt_of_le_of_ne ih fun h3 => h2 ?_
      rw [hinj h3, hd]

/-- At a single vertex of a map of genus zero no two loops cross. -/
theorem HasFacePotentials.loops [Fintype D] {σ α : Perm D} (hα : ∀ d, α (α d) = d)
    (h : HasFacePotentials σ α) (hσ : ∀ d e, σ.SameCycle d e) {d₀ : D} {x : D → ℕ}
    (hx : Injective x) (h0 : x d₀ = 0) (h1 : ∀ d, σ d ≠ d₀ → x (σ d) = x d + 1) {a b : D}
    (hab : x a < x b) (hba : x b < x (α a)) : x a < x (α b) ∧ x (α b) < x (α a) := by
  classical
  let z : D → ℚ := fun d => (if d = a then 1 else 0) - if d = α a then 1 else 0
  obtain ⟨g, hg, hg'⟩ := h z ⟨fun d => by
      have e1 : α d = a ↔ d = α a := ⟨fun h0 => by rw [← h0, hα], fun h0 => by rw [h0, hα]⟩
      simp only [z, e1, α.injective.eq_iff]
      ring, fun u hu => by
      have h2 : u a = u (α a) := Perm.SameCycle.rel_of_forall_rel_apply
        (r := fun e e' => u e = u e') ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun e => (hu e).symm)
        (hσ _ _)
      simp only [z, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, h2, sub_self]⟩
  have hstep : ∀ d, g (σ d) = g d - z d := fun d => by
    have h2 := hg (α d)
    rw [hα] at h2
    rw [h2, hg', sub_sub_cancel]
  have key : ∀ n, ∀ d, x d = n →
      g d = g d₀ - (if x a < n then 1 else 0) + if x (α a) < n then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro d hd
      simp [hx (hd.trans h0.symm)]
    | succ n ih =>
      intro d hd
      obtain ⟨d, rfl⟩ := σ.surjective d
      have hd0 : σ d ≠ d₀ := fun h2 => by simp [h2, h0] at hd
      have hdn : x d = n := by
        have := h1 d hd0
        omega
      have e1 : ∀ e, d = e ↔ x e = n := fun e => by rw [← hdn, hx.eq_iff, eq_comm]
      rw [hstep, ih d hdn]
      simp only [z, e1, Nat.lt_succ_iff, le_iff_lt_or_eq]
      have h3 : x a = n → ¬ x a < n := fun h => h.not_lt
      have h4 : x (α a) = n → ¬ x (α a) < n := fun h => h.not_lt
      split_ifs <;> first | (exfalso; omega) | ring
  have hb : z b = 0 := by
    have h2 : b ≠ a := fun h => by simp [h] at hab
    have h3 : b ≠ α a := fun h => by simp [h] at hba
    simp only [z, if_neg h2, if_neg h3, sub_self]
  have h2 := hg' b
  rw [hb, key _ b rfl, key _ (α b) rfl, if_pos hab, if_neg hba.not_gt] at h2
  have h3 : x (α b) ≠ x (α a) := fun h => by simp [α.injective (hx h)] at hab
  split_ifs at h2 with h4 h5 h5
  · linarith
  · exact ⟨h4, by omega⟩
  · linarith
  · linarith

/-- **The darts of a map of genus zero on a line**, with a given dart at the beginning: the edges
are drawn without crossings on one side of the line and the vertices on the other side. -/
theorem exists_lineOrder [Fintype D] {σ α : Perm D} (hα : ∀ d, α (α d) = d)
    (h : HasFacePotentials σ α) (d₀ : D) :
    ∃ x : D → ℕ, Injective x ∧ x d₀ = 0 ∧ IsAscending x σ ∧
      ∀ a b, x a < x b → x b < x (α a) → x a < x (α b) ∧ x (α b) < x (α a) := by
  classical
  generalize hn : (Finset.univ.filter fun p : D × D => ¬ σ.SameCycle p.1 p.2).card = n
  induction n using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
  have step : ∀ a b, ¬ σ.SameCycle a b → HasFacePotentials (σ * swap a b) α →
      ∃ x : D → ℕ, Injective x ∧ x d₀ = 0 ∧ IsAscending x σ ∧
        ∀ a b, x a < x b → x b < x (α a) → x a < x (α b) ∧ x (α b) < x (α a) := by
    intro a b hab hpot
    have h1 := Perm.sameCycle_mul_swap_self_of_not_sameCycle hab
    obtain ⟨x, hx, hx0, hxσ, hxα⟩ := ih _ (by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun p hp => ?_, fun h2 => ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact fun h3 => hp (Perm.SameCycle.mul_swap_of_not_sameCycle hab h3)
      · have h3 := Finset.ext_iff.1 h2 (a, b)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, hab, not_true_eq_false,
          not_false_eq_true, iff_true] at h3) hpot rfl
    refine ⟨x, hx, hx0, ?_, hxα⟩
    have h2 := hxσ.mul_swap hx h1 fun h3 => hab (h3 ▸ Perm.SameCycle.refl _ _)
    rwa [Perm.mul_swap_mul_swap] at h2
  by_cases hloop : ∀ d, σ.SameCycle d (α d)
  · by_cases hσ : ∀ d e, σ.SameCycle d e
    · obtain ⟨x, hx, hx0, h1, h2⟩ := exists_place hσ d₀
      refine ⟨x, hx, hx0, fun d e hde => ?_, fun a b hab hba =>
        h.loops hα hσ hx hx0 h1 hab hba⟩
      exfalso
      unfold InCyclicOrder at hde
      by_cases hd : σ d = d₀
      · have := h2 d hd e
        rw [hd, hx0] at hde
        omega
      · rw [h1 d hd] at hde
        omega
    · push Not at hσ
      obtain ⟨a, b, hab⟩ := hσ
      exact step a b hab (h.mul_swap_component hloop hab)
  · push Not at hloop
    obtain ⟨d, hd⟩ := hloop
    obtain ⟨c, rfl⟩ := σ.surjective d
    have hc : ¬ σ.SameCycle c (α (σ c)) := fun h1 => hd (Perm.sameCycle_apply_left.2 h1)
    exact step c _ hc (h.mul_swap_edge hα rfl hc)

end CombinatorialMapB
