/-
The domains of the three curves of the surgery triangle in the punctured torus.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Connected.PathConnected

/-!
# The punctured torus of the surgery triangle

In coordinates `(u, v)` modulo one the punctured torus is the union of the bands
`|u| < 1/2 - η` and `|v| < 1/2 - η`, and the three curves are `v = 0`, `u = 0` and `u + v = c`
with `2 η < c`.  A multiplicity function that vanishes on the cell with the basepoint is given by
two integers, on the cells `T₁` and `T₂`.  So the triply periodic domains are the multiples of
`T₁ - T₂`, and the non-negative domains of triangles are exactly `T₁` and `T₂`.

## Main results

* `FloerAnalysis.Surgery.TorusModel.IsDomain.eq_values`: a domain is given by two integers.
* `FloerAnalysis.Surgery.TorusModel.IsDomain.periodic`: without corners the two are opposite, so
  that a non-negative periodic domain vanishes.
* `FloerAnalysis.Surgery.TorusModel.IsDomain.triangle`: with one corner and no negative
  multiplicity the two are `(1, 0)` or `(0, 1)`.
-/

open Set

namespace FloerAnalysis.Surgery.TorusModel

/-- The union of the two bands, periodic in both coordinates. -/
def bands (η : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ m : ℤ, |p.1 - m| < 1 / 2 - η} ∪ {p | ∃ m : ℤ, |p.2 - m| < 1 / 2 - η}

/-- The three curves and their translates. -/
def curves (c : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ m : ℤ, p.1 = m ∨ p.2 = m ∨ p.1 + p.2 = c + m}

/-- The triangle next to the corner at the origin. -/
def firstTriangle (c : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < c}

/-- The other triangle, in the unit square. -/
def secondTriangle (c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 < 1 ∧ p.2 < 1 ∧ 1 + c < p.1 + p.2}

/-- The hexagon of the basepoint, in the unit square. -/
def hexagon (c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ c < p.1 + p.2 ∧ p.1 + p.2 < 1 + c}

/-- A multiplicity function on the bands off the curves: periodic, and constant on connected sets
there. -/
structure IsDomain (η c : ℝ) (F : ℝ × ℝ → ℤ) : Prop where
  periodic_fst : ∀ (p : ℝ × ℝ) (m : ℤ), F (p.1 + m, p.2) = F p
  periodic_snd : ∀ (p : ℝ × ℝ) (m : ℤ), F (p.1, p.2 + m) = F p
  constant : ∀ s : Set (ℝ × ℝ), IsPreconnected s → s ⊆ bands η \ curves c →
    ∀ p ∈ s, ∀ q ∈ s, F p = F q

variable {η c : ℝ}

/-- A point whose coordinates and sum avoid the lines of the curves in the unit square is off the
curves. -/
theorem notMem_curves {p : ℝ × ℝ} (h₁ : p.1 ∈ Ioo 0 1) (h₂ : p.2 ∈ Ioo 0 1) (hc : c ∈ Ioo 0 1)
    (h : p.1 + p.2 ≠ c ∧ p.1 + p.2 ≠ 1 + c) : p ∉ curves c := by
  rintro ⟨m, hm | hm | hm⟩
  · have h1 : (0 : ℤ) < m := by exact_mod_cast hm ▸ h₁.1
    have h2 : (m : ℤ) < 1 := by exact_mod_cast hm ▸ h₁.2
    omega
  · have h1 : (0 : ℤ) < m := by exact_mod_cast hm ▸ h₂.1
    have h2 : (m : ℤ) < 1 := by exact_mod_cast hm ▸ h₂.2
    omega
  · have h1 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [h₁.1, h₂.1, hc.2]
    have h2 : (m : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [h₁.2, h₂.2, hc.1]
    rcases (show m = 0 ∨ m = 1 by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega)
      with rfl | rfl
    · exact h.1 (by simpa using hm)
    · exact h.2 (by rw [hm]; push_cast; ring)

/-- A point of the unit square outside the middle square lies in a band. -/
theorem mem_bands {p : ℝ × ℝ} (h₁ : p.1 ∈ Ioo 0 1) (h₂ : p.2 ∈ Ioo 0 1)
    (h : p.1 < 1 / 2 - η ∨ 1 / 2 + η < p.1 ∨ p.2 < 1 / 2 - η ∨ 1 / 2 + η < p.2) :
    p ∈ bands η := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_pos h₁.1]; exact h⟩
  · exact Or.inl ⟨1, by rw [Int.cast_one, abs_of_neg (by linarith [h₁.2])]; linarith⟩
  · exact Or.inr ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_pos h₂.1]; exact h⟩
  · exact Or.inr ⟨1, by rw [Int.cast_one, abs_of_neg (by linarith [h₂.2])]; linarith⟩

namespace IsDomain

variable {F : ℝ × ℝ → ℤ}

/-- A domain is constant on the first triangle. -/
theorem eq_firstTriangle (h : IsDomain η c F) (hη : 0 < η) (hc : 2 * η < c)
    (hc' : c < 1 / 2 - η) {p q : ℝ × ℝ} (hp : p ∈ firstTriangle c) (hq : q ∈ firstTriangle c) :
    F p = F q := by
  refine h.constant (firstTriangle c) (Convex.isPreconnected ?_) ?_ p hp q hq
  · exact (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
      ((convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter
        (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear c))
  · rintro r ⟨h1, h2, h3⟩
    have u1 : r.1 ∈ Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
    have u2 : r.2 ∈ Ioo (0 : ℝ) 1 := ⟨h2, by linarith⟩
    exact ⟨mem_bands u1 u2 (Or.inl (by linarith)),
      notMem_curves u1 u2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩

/-- A domain is constant on the second triangle. -/
theorem eq_secondTriangle (h : IsDomain η c F) (hη : 0 < η) (hc : 2 * η < c)
    (hc' : c < 1 / 2 - η) {p q : ℝ × ℝ} (hp : p ∈ secondTriangle c)
    (hq : q ∈ secondTriangle c) : F p = F q := by
  refine h.constant (secondTriangle c) (Convex.isPreconnected ?_) ?_ p hp q hq
  · exact (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 1).inter
      ((convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 1).inter
        (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear (1 + c)))
  · rintro r ⟨h1, h2, h3⟩
    have u1 : r.1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, h1⟩
    have u2 : r.2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, h2⟩
    refine ⟨mem_bands u1 u2 ?_,
      notMem_curves u1 u2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
    by_cases h4 : 1 / 2 + η < r.1
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- A domain is constant on the part of the hexagon in the bands. -/
theorem eq_hexagon (h : IsDomain η c F) (hη : 0 < η) (hc : 2 * η < c) (hc' : c < 1 / 2 - η)
    {p q : ℝ × ℝ} (hp : p ∈ hexagon c ∩ bands η) (hq : q ∈ hexagon c ∩ bands η) :
    F p = F q := by
  set A := hexagon c ∩ {r | r.1 < 1 / 2 - η}
  set B := hexagon c ∩ {r | 1 / 2 + η < r.1}
  set C := hexagon c ∩ {r | r.2 < 1 / 2 - η}
  set D := hexagon c ∩ {r | 1 / 2 + η < r.2}
  have hH : Convex ℝ (hexagon c) :=
    ((convex_Ioo 0 1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      (((convex_Ioo 0 1).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
        ((convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear c).inter
          (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear (1 + c))))
  have cA := (hH.inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear (1 / 2 - η))).isPreconnected
  have cB := (hH.inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear (1 / 2 + η))).isPreconnected
  have cC := (hH.inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (1 / 2 - η))).isPreconnected
  have cD := (hH.inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear (1 / 2 + η))).isPreconnected
  have key : IsPreconnected (((A ∪ C) ∪ B) ∪ D) := by
    refine IsPreconnected.union ((1 / 2 - η - (1 / 2 - η - c / 2) / 2, (3 / 2 + c) / 2) : ℝ × ℝ)
      ?_ ?_ (IsPreconnected.union ((3 / 4 + η / 2, (1 / 2 - η) / 2) : ℝ × ℝ) ?_ ?_
        (IsPreconnected.union ((c, c / 2) : ℝ × ℝ) ?_ ?_ cA cC) cB) cD
    · refine Or.inl (Or.inl ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩) <;> simp only [mem_ofPred_eq] <;>
        linarith
    · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith
    · refine Or.inr ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith
    · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith
    · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith
    · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith
  have hsub : ((A ∪ C) ∪ B) ∪ D ⊆ bands η \ curves c := by
    rintro r (((⟨⟨h1, h2, h3, h4⟩, h5⟩ | ⟨⟨h1, h2, h3, h4⟩, h5⟩) | ⟨⟨h1, h2, h3, h4⟩, h5⟩) |
      ⟨⟨h1, h2, h3, h4⟩, h5⟩) <;>
      exact ⟨mem_bands h1 h2 (by simp only [mem_ofPred_eq] at h5; tauto),
        notMem_curves h1 h2 ⟨by linarith, by linarith⟩ ⟨h3.ne', h4.ne⟩⟩
  have mem : ∀ r ∈ hexagon c ∩ bands η, r ∈ ((A ∪ C) ∪ B) ∪ D := by
    rintro r ⟨hr, hr'⟩
    by_contra hn
    simp only [A, B, C, D, mem_union, mem_inter_iff, mem_ofPred_eq, hr, true_and, not_or,
      not_lt] at hn
    obtain ⟨⟨⟨a, a'⟩, b⟩, b'⟩ := hn
    rcases hr' with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rw [abs_lt] at hm
    · rcases le_or_gt m 0 with hm' | hm'
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
        linarith [hm.1]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        linarith [hm.2]
    · rcases le_or_gt m 0 with hm' | hm'
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm'
        linarith [hm.1]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm'
        linarith [hm.2]
  exact h.constant _ key hsub p (mem p hp) q (mem q hq)

/-- The sum of the multiplicities around the corner at the origin is that of the two triangles. -/
theorem corner_origin (h : IsDomain η c F) (hη : 0 < η) (hc : 2 * η < c) (hc' : c < 1 / 2 - η)
    {z : ℝ × ℝ} (hz : z ∈ hexagon c ∩ bands η) (hz0 : F z = 0) {r : ℝ} (hr : 0 < r)
    (hrc : r < c / 2) :
    F (r, r) - F (-r, r) + F (-r, -r) - F (r, -r) = F (r, r) + F (1 - r, 1 - r) := by
  have e2 : F (-r, r) = 0 := by
    rw [← hz0, ← h.periodic_fst (-r, r) 1]
    refine h.eq_hexagon hη hc hc' ⟨?_, mem_bands ?_ ?_ (Or.inr (Or.inr (Or.inl ?_)))⟩ hz
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith
    · constructor <;> push_cast <;> linarith
    · constructor <;> linarith
    · linarith
  have e4 : F (r, -r) = 0 := by
    rw [← hz0, ← h.periodic_snd (r, -r) 1]
    refine h.eq_hexagon hη hc hc' ⟨?_, mem_bands ?_ ?_ (Or.inl ?_)⟩ hz
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith
    · constructor <;> linarith
    · constructor <;> push_cast <;> linarith
    · linarith
  have e3 : F (-r, -r) = F (1 - r, 1 - r) := by
    rw [← h.periodic_fst (-r, -r) 1, ← h.periodic_snd _ 1]
    congr 1
    ext <;> simp [sub_eq_neg_add]
  rw [e2, e4, e3]
  ring

/-- **A domain is given by two integers.**  Off the curves a domain that vanishes at the basepoint
takes, after translation into the unit square, its value on `T₁`, its value on `T₂`, or zero. -/
theorem eq_values (h : IsDomain η c F) (hη : 0 < η) (hc : 2 * η < c) (hc' : c < 1 / 2 - η)
    {z : ℝ × ℝ} (hz : z ∈ hexagon c ∩ bands η) (hz0 : F z = 0) {r : ℝ} (hr : 0 < r)
    (hrc : r < c / 2) {p : ℝ × ℝ} (hp : p ∈ bands η \ curves c) :
    F p = F (r, r) ∨ F p = F (1 - r, 1 - r) ∨ F p = 0 := by
  set s : ℝ × ℝ := (Int.fract p.1, Int.fract p.2)
  have hFs : F s = F p := by
    rw [← h.periodic_fst s ⌊p.1⌋, ← h.periodic_snd _ ⌊p.2⌋]
    simp only [s, Int.fract_add_floor]
  have hne : ∀ x : ℝ, (∀ m : ℤ, x ≠ m) → Int.fract x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨(Int.fract_nonneg x).lt_of_ne fun h0 => hx ⌊x⌋ (by linarith [Int.fract_add_floor x]),
      Int.fract_lt_one x⟩
  have h1 := hne p.1 fun m e => hp.2 ⟨m, Or.inl e⟩
  have h2 := hne p.2 fun m e => hp.2 ⟨m, Or.inr (Or.inl e)⟩
  have hsum : ∀ k : ℤ, s.1 + s.2 ≠ c + k := fun k e => hp.2 ⟨k + ⌊p.1⌋ + ⌊p.2⌋, Or.inr (Or.inr
    (by push_cast; simp only [s] at e; linarith [Int.fract_add_floor p.1, Int.fract_add_floor p.2]))⟩
  have hsb : s ∈ bands η := by
    rcases hp.1 with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨m - ⌊p.1⌋, by push_cast; simp only [s, Int.fract]; rwa [sub_sub_sub_cancel_right]⟩
    · exact Or.inr ⟨m - ⌊p.2⌋, by push_cast; simp only [s, Int.fract]; rwa [sub_sub_sub_cancel_right]⟩
  rcases lt_or_gt_of_ne (show s.1 + s.2 ≠ c by simpa using hsum 0) with hlt | hgt
  · left
    rw [← hFs]
    exact h.eq_firstTriangle hη hc hc' ⟨h1.1, h2.1, hlt⟩ ⟨hr, hr, by dsimp only; linarith⟩
  · rcases lt_or_gt_of_ne (show s.1 + s.2 ≠ 1 + c by simpa [add_comm] using hsum 1) with hlt' | hgt'
    · right; right
      rw [← hFs, ← hz0]
      exact h.eq_hexagon hη hc hc' ⟨⟨h1, h2, hgt, hlt'⟩, hsb⟩ hz
    · right; left
      rw [← hFs]
      exact h.eq_secondTriangle hη hc hc' ⟨h1.2, h2.2, hgt'⟩
        ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith⟩

/-- **Periodic domains.**  Without a corner at the origin the two values are opposite, so a
non-negative periodic domain vanishes on the bands. -/
theorem periodic (h : IsDomain η c F) (hη : 0 < η) (hc : 2 * η < c) (hc' : c < 1 / 2 - η)
    {z : ℝ × ℝ} (hz : z ∈ hexagon c ∩ bands η) (hz0 : F z = 0) {r : ℝ} (hr : 0 < r)
    (hrc : r < c / 2)
    (hcorner : F (r, r) - F (-r, r) + F (-r, -r) - F (r, -r) = 0) :
    F (1 - r, 1 - r) = -F (r, r) ∧
      ((0 ≤ F (r, r) ∧ 0 ≤ F (1 - r, 1 - r)) → ∀ p ∈ bands η \ curves c, F p = 0) := by
  rw [h.corner_origin hη hc hc' hz hz0 hr hrc] at hcorner
  refine ⟨by omega, fun ⟨a, b⟩ p hp => ?_⟩
  rcases h.eq_values hη hc hc' hz hz0 hr hrc hp with e | e | e <;> omega

/-- **The two triangles.**  A non-negative domain with one corner at the origin is one on one of
the two triangles and zero on the other. -/
theorem triangle (h : IsDomain η c F) (hη : 0 < η) (hc : 2 * η < c) (hc' : c < 1 / 2 - η)
    {z : ℝ × ℝ} (hz : z ∈ hexagon c ∩ bands η) (hz0 : F z = 0) {r : ℝ} (hr : 0 < r)
    (hrc : r < c / 2)
    (hcorner : F (r, r) - F (-r, r) + F (-r, -r) - F (r, -r) = 1)
    (hnonneg : 0 ≤ F (r, r) ∧ 0 ≤ F (1 - r, 1 - r)) :
    (F (r, r) = 1 ∧ F (1 - r, 1 - r) = 0) ∨ (F (r, r) = 0 ∧ F (1 - r, 1 - r) = 1) := by
  rw [h.corner_origin hη hc hc' hz hz0 hr hrc] at hcorner
  omega

end IsDomain

end FloerAnalysis.Surgery.TorusModel
