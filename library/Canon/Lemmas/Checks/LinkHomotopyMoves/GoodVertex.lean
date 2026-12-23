/-
Moving one vertex of a family of polygons in general position.
-/
import Canon.Lemmas.LinkHomotopy.Generic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Moving one point of a set in general position

Finitely many points of space are in general position.  One of them moves along a straight line to
a new place.  For almost all new places it lies, at every time, in at most one of the planes
through three other points.

## Main definitions and results

* `Checks.LinkHomotopyMoves.InGeneralPosition`, `Checks.LinkHomotopyMoves.IsNearlyGeneral`
* `Checks.LinkHomotopyMoves.InGeneralPosition.exists_good`
* `Checks.LinkHomotopyMoves.exists_inGeneralPosition`
-/

open Set LinkHomotopy

namespace Checks.LinkHomotopyMoves

/-- Finitely many affine functions, none of them zero, have a common point without zeros in every
open set. -/
theorem exists_forall_ne_zero {κ E : Type*} [Finite κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : κ → E → ℝ} (hc : ∀ k, Continuous (f k))
    (ha : ∀ k x p (ε : ℝ), f k ((1 - ε) • x + ε • p) = (1 - ε) * f k x + ε * f k p)
    (hp : ∀ k, ∃ p, f k p ≠ 0) {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, ∀ k, f k x ≠ 0 := by
  have hdense : Dense (⋂ k, {x | f k x ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun k => isOpen_ne_fun (hc k) continuous_const) fun k x => ?_
    by_cases h : f k x = 0
    · obtain ⟨p, hp⟩ := hp k
      have hcont : Continuous fun ε : ℝ => (1 - ε) • x + ε • p := by fun_prop
      refine Metric.mem_closure_iff.2 fun η hη => ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont 0 η hη
      refine ⟨(1 - δ / 2) • x + (δ / 2) • p, ?_, ?_⟩
      · show f k _ ≠ 0
        rw [ha, h, mul_zero, zero_add]
        exact mul_ne_zero (half_pos hδ).ne' hp
      · have := hball (δ / 2) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
          linarith)
        rw [dist_comm]
        simpa using this
    · exact subset_closure h
  obtain ⟨x, hxO, hx⟩ := hdense.inter_open_nonempty O hO hne
  exact ⟨x, hxO, mem_iInter.1 hx⟩

variable {α : Type*}

/-- No four of the points are coplanar. -/
def InGeneralPosition (w : α → ℂ × ℝ) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → vol (w a) (w b) (w c) (w d) ≠ 0

/-- The points other than `u x` are in general position, and `u x` lies in at most one of the planes
through three of them. -/
structure IsNearlyGeneral (u : α → ℂ × ℝ) (x : α) : Prop where
  others : ∀ a b c d, a ≠ x → b ≠ x → c ≠ x → d ≠ x → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d → vol (u a) (u b) (u c) (u d) ≠ 0
  once : ∀ a b c a' b' c', a ≠ x → b ≠ x → c ≠ x → a' ≠ x → b' ≠ x → c' ≠ x → a ≠ b → a ≠ c →
    b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' → vol (u a) (u b) (u c) (u x) = 0 →
    vol (u a') (u b') (u c') (u x) = 0 → a = a' ∨ a = b' ∨ a = c'

/-- The volume of four points of the curve `(s, s², s³)` is the Vandermonde determinant. -/
theorem vol_moment (p q r s : ℝ) :
    vol (⟨p, p ^ 2⟩, p ^ 3) (⟨q, q ^ 2⟩, q ^ 3) (⟨r, r ^ 2⟩, r ^ 3) (⟨s, s ^ 2⟩, s ^ 3) =
      (q - p) * (r - p) * (s - p) * (r - q) * (s - q) * (s - r) := by
  simp only [vol]
  ring

/-- Points in general position exist near any given points. -/
theorem exists_inGeneralPosition [Finite α] (O : α → Set (ℂ × ℝ)) (hO : ∀ a, IsOpen (O a))
    (hne : ∀ a, (O a).Nonempty) : ∃ w : α → ℂ × ℝ, InGeneralPosition w ∧ ∀ a, w a ∈ O a := by
  classical
  let m : ℕ → ℂ × ℝ := fun k => (⟨k, (k : ℝ) ^ 2⟩, (k : ℝ) ^ 3)
  have hm : Function.Injective m := fun k l h => by
    have : (k : ℝ) = l := congrArg (fun z : ℂ × ℝ => z.1.re) h
    exact_mod_cast this
  have hP : IsGeneric ((Finset.range 4).image m) := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨k₃, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨k₄, -, rfl⟩ := Finset.mem_image.1 hd
    have hne : ∀ {k l : ℕ}, m k ≠ m l → (l : ℝ) - k ≠ 0 := fun {k l} h e =>
      h (congrArg m (by exact_mod_cast (sub_eq_zero.1 e).symm))
    rw [vol_moment]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne hab) (hne hac))
      (hne had)) (hne hbc)) (hne hbd)) (hne hcd)
  obtain ⟨w, Q, hQ, -, hinj, hw⟩ := hP.exists_extend
    (by rw [Finset.card_image_of_injective _ hm, Finset.card_range]) O hO hne
  refine ⟨w, fun a b c d hab hac had hbc hbd hcd => ?_, fun a => (hw a).1⟩
  exact hQ _ (hw a).2.1 _ (hw b).2.1 _ (hw c).2.1 _ (hw d).2.1 (hinj.ne hab) (hinj.ne hac)
    (hinj.ne had) (hinj.ne hbc) (hinj.ne hbd) (hinj.ne hcd)

/-- General position with one point in the last place. -/
theorem inGeneralPosition_of_last {u : α → ℂ × ℝ} {x : α}
    (h : ∀ a b c d, a ≠ x → b ≠ x → c ≠ x → d ≠ x → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → vol (u a) (u b) (u c) (u d) ≠ 0)
    (hx : ∀ a b c, a ≠ x → b ≠ x → c ≠ x → a ≠ b → a ≠ c → b ≠ c →
      vol (u a) (u b) (u c) (u x) ≠ 0) : InGeneralPosition u := by
  intro a b c d hab hac had hbc hbd hcd
  by_cases ha : a = x
  · subst ha
    rw [vol_swap_left, neg_ne_zero, vol_swap_middle, neg_ne_zero, vol_swap_right, neg_ne_zero]
    exact hx b c d hab.symm hac.symm had.symm hbc hbd hcd
  by_cases hb : b = x
  · subst hb
    rw [vol_swap_middle, neg_ne_zero, vol_swap_right, neg_ne_zero]
    exact hx a c d ha hbc.symm hbd.symm hac had hcd
  by_cases hc : c = x
  · subst hc
    rw [vol_swap_right, neg_ne_zero]
    exact hx a b d ha hb hcd.symm hab had hbd
  by_cases hd : d = x
  · subst hd
    exact hx a b c ha hb hc hab hac hbc
  · exact h a b c d ha hb hc hd hab hac had hbc hbd hcd

/-- **A good new place for a vertex.**  In every open set there is a new place for the point `w x`
that keeps the general position and such that on the straight way there the point never lies in two
of the planes through three other points. -/
theorem InGeneralPosition.exists_good [Finite α] [DecidableEq α] {w : α → ℂ × ℝ}
    (hw : InGeneralPosition w) (x : α) {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, InGeneralPosition (Function.update w x y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsNearlyGeneral (Function.update w x ((1 - t) • w x + t • y)) x := by
  -- triples of other points, and pairs of different triples
  let κ := {q : α × α × α // q.1 ≠ x ∧ q.2.1 ≠ x ∧ q.2.2 ≠ x ∧ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧
    q.2.1 ≠ q.2.2}
  let v : κ → ℂ × ℝ → ℝ := fun q => vol (w q.1.1) (w q.1.2.1) (w q.1.2.2)
  let μ := {q : κ × κ // q.1.1.1 ≠ q.2.1.1 ∧ q.1.1.1 ≠ q.2.1.2.1 ∧ q.1.1.1 ≠ q.2.1.2.2}
  have hv0 : ∀ q, v q (w x) ≠ 0 := fun ⟨q, h1, h2, h3, h4, h5, h6⟩ => hw _ _ _ _ h4 h5 h1 h6 h2 h3
  have hvaff : ∀ q y p (ε : ℝ), v q ((1 - ε) • y + ε • p) = (1 - ε) * v q y + ε * v q p :=
    fun q y p ε => vol_combo _ _ _ _ _ (by ring)
  obtain ⟨y, hyO, hy⟩ := exists_forall_ne_zero (κ := κ ⊕ μ)
    (f := Sum.elim v fun q y => v q.1.1 (w x) * v q.1.2 y - v q.1.2 (w x) * v q.1.1 y)
    (by
      have hc : ∀ q, Continuous (v q) := fun q => continuous_vol _ _ _
      rintro (q | q)
      · exact hc q
      · have h1 := hc q.1.1
        have h2 := hc q.1.2
        exact (continuous_const.mul h2).sub (continuous_const.mul h1))
    (by
      rintro (q | q) y p ε
      · exact hvaff q y p ε
      · simp only [Sum.elim_inr, hvaff]
        ring)
    (by
      rintro (q | q)
      · exact ⟨w x, hv0 q⟩
      · obtain ⟨⟨⟨⟨a, b, c⟩, g1, g2, g3, g4, g5, g6⟩, ⟨a', b', c'⟩, -, -, -, h1, h2, h3⟩,
          h4, h5, h6⟩ := q
        refine ⟨w a, ?_⟩
        simp only [Sum.elim_inr, v]
        rw [vol_self_first, mul_zero, sub_zero]
        exact mul_ne_zero (hw _ _ _ _ g4 g5 g1 g6 g2 g3)
          (hw _ _ _ _ h1 h2 h4.symm h3 h5.symm h6.symm)) hO hne
  refine ⟨y, hyO, inGeneralPosition_of_last (x := x) ?_ ?_, fun t ht => ⟨?_, ?_⟩⟩
  · intro a b c d ha hb hc hd
    simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
      Function.update_of_ne hd]
    exact hw a b c d
  · intro a b c ha hb hc hab hac hbc
    simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
      Function.update_self]
    exact hy (Sum.inl ⟨(a, b, c), ha, hb, hc, hab, hac, hbc⟩)
  · intro a b c d ha hb hc hd
    simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
      Function.update_of_ne hd]
    exact hw a b c d
  · intro a b c a' b' c' ha hb hc ha' hb' hc' hab hac hbc hab' hac' hbc'
    simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
      Function.update_of_ne ha', Function.update_of_ne hb', Function.update_of_ne hc',
      Function.update_self]
    intro e1 e2
    by_contra hne
    push Not at hne
    have h1 := hvaff ⟨(a, b, c), ha, hb, hc, hab, hac, hbc⟩ (w x) y t
    have h2 := hvaff ⟨(a', b', c'), ha', hb', hc', hab', hac', hbc'⟩ (w x) y t
    have h3 := hy (Sum.inr ⟨(⟨(a, b, c), ha, hb, hc, hab, hac, hbc⟩,
      ⟨(a', b', c'), ha', hb', hc', hab', hac', hbc'⟩), hne⟩)
    refine h3 ?_
    simp only [Sum.elim_inr, v] at h1 h2 ⊢
    rw [e1] at h1
    rw [e2] at h2
    linear_combination (vol (w a') (w b') (w c') (w x) - vol (w a') (w b') (w c') y) * h1 +
      (vol (w a) (w b) (w c) y - vol (w a) (w b) (w c) (w x)) * h2

end Checks.LinkHomotopyMoves
