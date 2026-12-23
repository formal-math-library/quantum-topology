/-
Minimal self-intersection of closed curves through lifts to the disc.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Developing
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Minimal self-intersection

A closed curve of holonomy `W` meets itself where a lift to the disc meets a translate of itself.
A lift that meets each translate at most once, and only translates that every other lift with the
same holonomy has to meet, projects to a curve with the fewest self-intersections in its homotopy
class; a curve with as few has injective lifts.

## Main definitions

* `BorderedFloer.CurvePosition.selfMeetings`: ordered self-intersections.
* `BorderedFloer.CurvePosition.IsTightLine`: the lifts described above.

## Main results

* `BorderedFloer.CurvePosition.IsTightLine.encard_selfIntersections_le`: minimality.
* `BorderedFloer.CurvePosition.IsTightLine.injective_of_le`: minimal curves have injective lifts.
-/

open Set

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

/-- Elements that agree on one point of the disc are equal. -/
theorem eq_of_act_eq {g h : FreeGroup (Fin 2)} {z : ℝ × ℝ} (hz : z ∈ disc)
    (e : act g z = act h z) : g = h := by
  refine inv_mul_eq_one.1 (eq_one_of_act_eq hz ?_)
  rw [act_mul _ _ hz, ← e, ← act_mul _ _ hz, inv_mul_cancel, act_one]

namespace IsEquivariantCurve

variable {W : FreeGroup (Fin 2)} {L : ℝ → ℝ × ℝ}

/-- Whole shifts act by powers. -/
theorem apply_add_intCast (h : IsEquivariantCurve W L) (t : ℝ) (n : ℤ) :
    L (t + n) = act (W ^ n) (L t) := by
  induction n with
  | zero => simp [act_one]
  | succ k ih =>
    push_cast
    rw [← add_assoc, h.2.2, show t + (k : ℝ) = t + ((k : ℤ) : ℝ) by simp, ih,
      ← act_mul _ _ (h.2.1 t), ← mul_self_zpow]
  | pred k ih =>
    have e := h.2.2 (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [show t + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
      ih] at e
    have e' := congrArg (act W⁻¹) e
    rw [← act_mul _ _ (h.2.1 t), ← act_mul _ _ (h.2.1 _), inv_mul_cancel, act_one] at e'
    rw [← e', ← zpow_neg_one, ← zpow_add, neg_add_eq_sub]

/-- A point of the curve at any time is a translate of one at a time in the first period. -/
theorem apply_eq_fract (h : IsEquivariantCurve W L) (t : ℝ) :
    L t = act (W ^ ⌊t⌋) (L (Int.fract t)) := by
  rw [← h.apply_add_intCast, Int.fract_add_floor]

/-- A translate of a curve is a curve of the conjugate. -/
theorem translate (h : IsEquivariantCurve W L) (g : FreeGroup (Fin 2)) :
    IsEquivariantCurve (g * W * g⁻¹) fun t => act g (L t) := by
  refine ⟨?_, fun t => act_mem_disc g (h.2.1 t), fun t => ?_⟩
  · exact continuous_iff_continuousAt.2 fun t =>
      (exists_hasFDerivAt_act g (h.2.1 t)).1.continuousAt.comp h.1.continuousAt
  · simp only
    rw [h.2.2, ← act_mul _ _ (h.2.1 t), ← act_mul _ _ (h.2.1 t), inv_mul_cancel_right]

end IsEquivariantCurve

/-- The ordered pairs of different parameters in one period at which the curve meets itself. -/
def selfMeetings (γ : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ico 0 1 ∧ x.2 ∈ Ico 0 1 ∧ x.1 ≠ x.2 ∧ ∃ p, γ x.1 = γ x.2 + latticePoint p}

/-- Every self-intersection gives two ordered meetings. -/
theorem encard_selfMeetings (γ : ℝ → ℝ × ℝ) :
    (selfMeetings γ).encard = (selfIntersections γ).encard + (selfIntersections γ).encard := by
  have e : selfMeetings γ = selfIntersections γ ∪ Prod.swap '' selfIntersections γ := by
    ext ⟨a, b⟩
    simp only [selfMeetings, selfIntersections, mem_union, mem_image, mem_Ico, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hne, p, hp⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨ha, h, hb', p, hp⟩
      · refine Or.inr ⟨(b, a), ⟨hb, h, ha', -p, ?_⟩, rfl⟩
        rw [hp, latticePoint_neg, add_neg_cancel_right]
    · rintro (⟨ha, h, hb, hp⟩ | ⟨⟨b', a'⟩, ⟨hb, h, ha, p, hp⟩, e⟩)
      · exact ⟨⟨ha, h.trans hb⟩, ⟨ha.trans h.le, hb⟩, h.ne, hp⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
        refine ⟨⟨hb.trans h.le, ha⟩, ⟨hb, h.trans ha⟩, h.ne', -p, ?_⟩
        rw [hp, latticePoint_neg, add_neg_cancel_right]
  rw [e, encard_union_eq, Prod.swap_injective.injOn.encard_image]
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨y, hy, rfl⟩ := hx'
  exact lt_asymm hx.2.1 hy.2.1

/-- An injective lift of holonomy `W` that meets each translate off the powers of `W` at most once,
and only translates that every other lift of holonomy `W` meets. -/
structure IsTightLine (W : FreeGroup (Fin 2)) (L : ℝ → ℝ × ℝ) : Prop where
  equivariant : IsEquivariantCurve W L
  injective : Function.Injective L
  meet : ∀ g, (∀ n : ℤ, g ≠ W ^ n) → ∀ s t, L s = act g (L t) →
    (∀ s' t', L s' = act g (L t') → s' = s ∧ t' = t) ∧
      ∀ L', IsEquivariantCurve W L' → ∃ s' t', L' s' = act g (L' t')

variable {W : FreeGroup (Fin 2)} {L L' : ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {c : ℤ × ℤ}

/-- The element that joins the two points of a meeting. -/
theorem exists_act_eq (hL' : IsEquivariantCurve W L') (hγ : ∀ t, proj (L' t) = γ t + latticePoint c)
    {x : ℝ × ℝ} (hx : x ∈ selfMeetings γ) : ∃ g, L' x.1 = act g (L' x.2) := by
  obtain ⟨-, -, -, p, hp⟩ := hx
  obtain ⟨g, hg, -⟩ := (proj_eq_proj_add_iff (hL'.2.1 x.1) (hL'.2.1 x.2) p).1
    (by rw [hγ, hγ, hp]; abel)
  exact ⟨g, hg⟩

/-- A meeting of a lift with a translate off the powers gives a meeting of the closed curve. -/
theorem fract_mem_selfMeetings (hL' : IsEquivariantCurve W L')
    (hγ : ∀ t, proj (L' t) = γ t + latticePoint c) {g : FreeGroup (Fin 2)}
    (hg : ∀ n : ℤ, g ≠ W ^ n) {s t : ℝ} (e : L' s = act g (L' t)) :
    (Int.fract s, Int.fract t) ∈ selfMeetings γ ∧
      L' (Int.fract s) = act ((W ^ ⌊s⌋)⁻¹ * g * W ^ ⌊t⌋) (L' (Int.fract t)) := by
  have e' : L' (Int.fract s) = act ((W ^ ⌊s⌋)⁻¹ * g * W ^ ⌊t⌋) (L' (Int.fract t)) := by
    rw [hL'.apply_eq_fract s, hL'.apply_eq_fract t,
      ← act_mul g _ (hL'.2.1 _)] at e
    rw [mul_assoc, act_mul _ _ (hL'.2.1 _), ← e, ← act_mul _ _ (hL'.2.1 _), inv_mul_cancel,
      act_one]
  refine ⟨⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    fun hst => hg (⌊s⌋ - ⌊t⌋) ?_, ?_⟩, e'⟩
  · simp only at hst
    rw [hst] at e'
    have h1 := eq_one_of_act_eq (hL'.2.1 _) e'.symm
    rw [mul_assoc, inv_mul_eq_one] at h1
    rw [zpow_sub, h1, mul_inv_cancel_right]
  · have h1 := (proj_eq_proj_add_iff (hL'.2.1 _) (hL'.2.1 _) _).2 ⟨_, e', rfl⟩
    refine ⟨ab ((W ^ ⌊s⌋)⁻¹ * g * W ^ ⌊t⌋), ?_⟩
    rw [hγ, hγ] at h1
    exact add_right_cancel (h1.trans (add_right_comm _ _ _))

/-- For a class `P` of elements off the powers of `W` whose translates a lift meets at most once,
and only if every other lift meets them too, the self-meetings of this class inject into those of
the other lift. -/
theorem exists_injOn_of_meet (hL : IsEquivariantCurve W L) (hL' : IsEquivariantCurve W L')
    (hγ : ∀ t, proj (L' t) = γ t + latticePoint c) {P : FreeGroup (Fin 2) → Prop}
    (hP : ∀ g, P g → ∀ n : ℤ, g ≠ W ^ n) (hPW : ∀ g (a b : ℤ), P g → P (W ^ a * g * W ^ b))
    (meet : ∀ g, P g → ∀ s t, L s = act g (L t) →
      (∀ s' t', L s' = act g (L t') → s' = s ∧ t' = t) ∧ ∃ s' t', L' s' = act g (L' t')) :
    ∃ ι : ℝ × ℝ → ℝ × ℝ,
      MapsTo ι {x ∈ selfMeetings (fun t => proj (L t)) | ∀ g, L x.1 = act g (L x.2) → P g}
        {y ∈ selfMeetings γ | ∀ g, L' y.1 = act g (L' y.2) → P g} ∧
      InjOn ι {x ∈ selfMeetings (fun t => proj (L t)) | ∀ g, L x.1 = act g (L x.2) → P g} := by
  have hself : ∀ t, proj (L t) = proj (L t) + latticePoint 0 := fun t => by simp [latticePoint]
  have hex : ∀ x ∈ {x ∈ selfMeetings (fun t => proj (L t)) | ∀ g, L x.1 = act g (L x.2) → P g},
      ∃ (g : FreeGroup (Fin 2)) (y : ℝ × ℝ),
        L x.1 = act g (L x.2) ∧ P g ∧ L' y.1 = act g (L' y.2) := by
    rintro x ⟨hx, hxP⟩
    obtain ⟨g, hg⟩ := exists_act_eq hL hself hx
    obtain ⟨s', t', e⟩ := (meet g (hxP g hg) _ _ hg).2
    exact ⟨g, (s', t'), hg, hxP g hg, e⟩
  choose! g y h1 h2 h3 using hex
  refine ⟨fun x => (Int.fract (y x).1, Int.fract (y x).2), fun x hx => ?_, ?_⟩
  · obtain ⟨e0, e1⟩ := fract_mem_selfMeetings hL' hγ (hP _ (h2 x hx)) (h3 x hx)
    refine ⟨e0, fun k hk => ?_⟩
    rw [← eq_of_act_eq (hL'.2.1 _) (e1.symm.trans hk), ← zpow_neg]
    exact hPW _ _ _ (h2 x hx)
  · intro x hx x' hx' e
    obtain ⟨-, e1⟩ := fract_mem_selfMeetings hL' hγ (hP _ (h2 x hx)) (h3 x hx)
    obtain ⟨-, e2⟩ := fract_mem_selfMeetings hL' hγ (hP _ (h2 x' hx')) (h3 x' hx')
    simp only [Prod.mk.injEq] at e
    rw [← e.1, ← e.2] at e2
    have hh := eq_of_act_eq (hL'.2.1 _) (e1.symm.trans e2)
    set a := ⌊(y x').1⌋ - ⌊(y x).1⌋
    set b := ⌊(y x).2⌋ - ⌊(y x').2⌋
    have hg' : g x' = W ^ a * g x * W ^ b := by
      have h4 : g x' = W ^ ⌊(y x').1⌋ * ((W ^ ⌊(y x').1⌋)⁻¹ * g x' * W ^ ⌊(y x').2⌋) *
          (W ^ ⌊(y x').2⌋)⁻¹ := by group
      rw [← hh] at h4
      rw [h4]
      simp only [a, b]
      group
    have h5 : L (x'.1 - a) = act (g x) (L (x'.2 + b)) := by
      have h6 := h1 x' hx'
      rw [hg'] at h6
      rw [sub_eq_add_neg, ← Int.cast_neg, hL.apply_add_intCast,
        hL.apply_add_intCast, ← act_mul _ _ (hL.2.1 _), h6, ← act_mul _ _ (hL.2.1 _)]
      congr 1
      group
    obtain ⟨h7, h8⟩ := (meet _ (h2 x hx) _ _ (h1 x hx)).1 _ _ h5
    obtain ⟨⟨⟨p1, p2⟩, ⟨p3, p4⟩, -⟩, -⟩ := hx
    obtain ⟨⟨⟨q1, q2⟩, ⟨q3, q4⟩, -⟩, -⟩ := hx'
    have ha : a = 0 := Int.abs_lt_one_iff.1 (by
      have : |(a : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact_mod_cast this)
    have hb : b = 0 := Int.abs_lt_one_iff.1 (by
      have : |(b : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact_mod_cast this)
    rw [ha, Int.cast_zero, sub_zero] at h7
    rw [hb, Int.cast_zero, add_zero] at h8
    exact Prod.ext h7.symm h8.symm

/-- A curve with no more self-meetings than another, into whose meetings off the powers of `W`
those of the other inject, has injective lifts. -/
theorem injective_of_injOn (hW : W ≠ 1) {γ₀ : ℝ → ℝ × ℝ} (hfin : (selfIntersections γ₀).Finite)
    (hL' : IsEquivariantCurve W L') (hγ : ∀ t, proj (L' t) = γ t + latticePoint c)
    (hle : (selfIntersections γ).encard ≤ (selfIntersections γ₀).encard)
    {ι : ℝ × ℝ → ℝ × ℝ} (h1 : MapsTo ι (selfMeetings γ₀) (selfMeetings γ))
    (h2 : InjOn ι (selfMeetings γ₀))
    (h3 : ∀ x ∈ selfMeetings γ₀, ∀ n : ℤ, L' (ι x).1 ≠ act (W ^ n) (L' (ι x).2)) :
    Function.Injective L' := by
  have hle' : (selfMeetings γ).encard ≤ (selfMeetings γ₀).encard := by
    rw [encard_selfMeetings, encard_selfMeetings]
    exact add_le_add hle hle
  have hfin' : (selfMeetings γ₀).Finite := by
    rw [← encard_lt_top_iff, encard_selfMeetings]
    exact ENat.add_lt_top.2 ⟨hfin.encard_lt_top, hfin.encard_lt_top⟩
  have himg : ι '' (selfMeetings γ₀) = selfMeetings γ :=
    (hfin'.image ι).eq_of_subset_of_encard_le h1.image_subset
      (by rw [h2.encard_image]; exact hle')
  intro s t e
  rw [hL'.apply_eq_fract s, hL'.apply_eq_fract t] at e
  have e' : L' (Int.fract s) = act (W ^ (⌊t⌋ - ⌊s⌋)) (L' (Int.fract t)) := by
    have := congrArg (act (W ^ (-⌊s⌋))) e
    rwa [← act_mul _ _ (hL'.2.1 _), ← act_mul _ _ (hL'.2.1 _), ← zpow_add, ← zpow_add,
      neg_add_cancel, zpow_zero, act_one, neg_add_eq_sub] at this
  by_cases hne : Int.fract s = Int.fract t
  · rw [hne] at e'
    have h4 := eq_one_of_act_eq (hL'.2.1 _) e'.symm
    have h5 : ⌊t⌋ - ⌊s⌋ = 0 := by
      by_contra h6
      exact hW ((IsMulTorsionFree.zpow_eq_one_iff_left h6).1 h4)
    linarith [Int.fract_add_floor s, Int.fract_add_floor t,
      show (⌊t⌋ : ℝ) = ⌊s⌋ by exact_mod_cast (by omega : ⌊t⌋ = ⌊s⌋)]
  · exfalso
    have hmem : (Int.fract s, Int.fract t) ∈ selfMeetings γ := by
      refine ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
        hne, ab (W ^ (⌊t⌋ - ⌊s⌋)), ?_⟩
      have h4 := (proj_eq_proj_add_iff (hL'.2.1 _) (hL'.2.1 _) _).2 ⟨_, e', rfl⟩
      rw [hγ, hγ] at h4
      exact add_right_cancel (h4.trans (add_right_comm _ _ _))
    rw [← himg] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    exact h3 x hx (⌊t⌋ - ⌊s⌋) (by rw [hxe]; exact e')

namespace IsTightLine

/-- The self-meetings of a tight line inject into those of any curve of the same holonomy; the
elements of the image are off the powers. -/
theorem exists_injOn (hT : IsTightLine W L) (hL' : IsEquivariantCurve W L')
    (hγ : ∀ t, proj (L' t) = γ t + latticePoint c) :
    ∃ ι : ℝ × ℝ → ℝ × ℝ, MapsTo ι (selfMeetings fun t => proj (L t)) (selfMeetings γ) ∧
      InjOn ι (selfMeetings fun t => proj (L t)) ∧
      ∀ x ∈ selfMeetings (fun t => proj (L t)), ∀ n : ℤ,
        L' (ι x).1 ≠ act (W ^ n) (L' (ι x).2) := by
  have hoff : ∀ x ∈ selfMeetings (fun t => proj (L t)), ∀ g, L x.1 = act g (L x.2) →
      ∀ n : ℤ, g ≠ W ^ n := by
    rintro x hx _ hg n rfl
    rw [← hT.equivariant.apply_add_intCast] at hg
    have e : x.1 = x.2 + n := hT.injective hg
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hne, -⟩ := hx
    refine hne ?_
    have hn : n = 0 := by
      have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [e, hn, Int.cast_zero, add_zero]
  obtain ⟨ι, h1, h2⟩ := exists_injOn_of_meet hT.equivariant hL' hγ
    (P := fun g => ∀ n : ℤ, g ≠ W ^ n) (fun _ h => h)
    (fun g a b h n e => h (-a + n - b) (by rw [zpow_sub, zpow_add, ← e]; group))
    (fun g hg s t e => ⟨(hT.meet g hg s t e).1, (hT.meet g hg s t e).2 L' hL'⟩)
  exact ⟨ι, fun x hx => (h1 ⟨hx, hoff x hx⟩).1,
    fun x hx y hy => h2 ⟨hx, hoff x hx⟩ ⟨hy, hoff y hy⟩,
    fun x hx n e => (h1 ⟨hx, hoff x hx⟩).2 _ e n rfl⟩

/-- A tight line has the fewest self-intersections. -/
theorem encard_selfIntersections_le (hT : IsTightLine W L) (hL' : IsEquivariantCurve W L')
    (hγ : ∀ t, proj (L' t) = γ t + latticePoint c) :
    (selfIntersections fun t => proj (L t)).encard ≤ (selfIntersections γ).encard := by
  obtain ⟨ι, h1, h2, -⟩ := hT.exists_injOn hL' hγ
  have h := encard_le_encard_of_injOn h1 h2
  rw [encard_selfMeetings, encard_selfMeetings] at h
  by_contra hlt
  rw [not_le] at hlt
  exact h.not_gt (ENat.add_lt_add hlt hlt)

/-- A curve with no more self-intersections than a tight line has injective lifts. -/
theorem injective_of_le (hT : IsTightLine W L) (hW : W ≠ 1)
    (hfin : (selfIntersections fun t => proj (L t)).Finite) (hL' : IsEquivariantCurve W L')
    (hγ : ∀ t, proj (L' t) = γ t + latticePoint c)
    (hle : (selfIntersections γ).encard ≤ (selfIntersections fun t => proj (L t)).encard) :
    Function.Injective L' := by
  obtain ⟨ι, h1, h2, h3⟩ := hT.exists_injOn hL' hγ
  exact injective_of_injOn hW hfin hL' hγ hle h1 h2 h3

end IsTightLine

end BorderedFloer.CurvePosition
