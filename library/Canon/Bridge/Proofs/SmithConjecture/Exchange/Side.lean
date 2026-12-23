/-
The two sides of a straight arc in its triangle.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Separation

/-!
# Sides of arcs

The line of a straight arc is the zero set of an affine function on its triangle. Its sign is a
label mod 2 of the points off the arc, which changes along a segment exactly where the segment
meets the arc. So two arcs cross exactly when one separates the ends of the other, and along each
edge the label changes exactly at the ends of the arc.

## Main definitions

* `SmithConjecture.Exchange.arcSide`, `SmithConjecture.Exchange.sideBit`: the two sides of an arc.

## Main results

* `SmithConjecture.Exchange.sideBit_location`: the sides along an edge.
* `SmithConjecture.Exchange.exists_onArc_of_arcSide_eq_zero`: the line inside is the arc.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

/-- A sign mod 2. -/
def signBit (a : ℝ) : ZMod 2 := if 0 < a then 1 else 0

/-- An affine function without zero inside keeps the sign of its start. -/
theorem signBit_affine_const {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ c ∈ Set.Ioo (0 : ℝ) 1, (1 - c) * A + c * B ≠ 0) :
    signBit ((1 - a) * A + a * B) = signBit A := by
  have hAB : (0 < A ∧ 0 < B) ∨ (A < 0 ∧ B < 0) := by
    rcases hA.lt_or_gt with h₁ | h₁ <;> rcases hB.lt_or_gt with h₂ | h₂
    · exact Or.inr ⟨h₁, h₂⟩
    · refine absurd ?_ (h (-A / (B - A)) ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩)
      have : B - A ≠ 0 := by linarith
      field_simp
      ring
    · refine absurd ?_ (h (A / (A - B)) ⟨div_pos h₁ (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩)
      have : A - B ≠ 0 := by linarith
      field_simp
      ring
    · exact Or.inl ⟨h₁, h₂⟩
  unfold signBit
  rcases hAB with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [if_pos h₁, if_pos]
    rcases ha.1.lt_or_eq with h0 | h0
    · nlinarith [mul_pos h0 h₂, mul_nonneg (sub_nonneg.2 ha.2) h₁.le]
    · simp [← h0, h₁]
  · rw [if_neg h₁.not_gt, if_neg]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.1 h₂.le,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha.2) h₁.le]

/-- An affine function changes its sign at its zero. -/
theorem signBit_affine_step {A B a c : ℝ} (hA : A ≠ 0) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (h : (1 - c) * A + c * B = 0) (hne : a ≠ c) :
    signBit ((1 - a) * A + a * B) = signBit A + if c < a then 1 else 0 := by
  have e : (1 - a) * A + a * B = A * (c - a) / c := by
    rw [eq_div_iff hc.1.ne']
    linear_combination a * h
  rw [e]
  unfold signBit
  rcases hA.lt_or_gt with hA | hA <;> rcases hne.lt_or_gt with hl | hl
  · rw [if_neg (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hA.le
      (by linarith)) hc.1.le)), if_neg hA.not_gt, if_neg hl.not_gt, add_zero]
  · rw [if_pos (div_pos (mul_pos_of_neg_of_neg hA (by linarith)) hc.1), if_neg hA.not_gt,
      if_pos hl, zero_add]
  · rw [if_pos (div_pos (mul_pos hA (by linarith)) hc.1), if_pos hA, if_neg hl.not_gt, add_zero]
  · rw [if_neg (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)) hc.1.le)), if_pos hA, if_pos hl]
    rfl

/-- An affine function has a zero inside exactly when its ends differ in sign. -/
theorem exists_zero_iff {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (∃ c ∈ Set.Ioo (0 : ℝ) 1, (1 - c) * A + c * B = 0) ↔ signBit A ≠ signBit B := by
  refine ⟨fun ⟨c, hc, h⟩ e => ?_, fun e => by_contra fun h => ?_⟩
  · have := signBit_affine_step (a := 1) hA hc h hc.2.ne'
    simp [hc.2, ← e] at this
  · simp only [not_exists, not_and] at h
    exact e (by simpa using (signBit_affine_const hA hB (a := 1) ⟨zero_le_one, le_rfl⟩ h).symm)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- The level of a point above the side `e` of the triangle `F`. -/
def level (F e : Finset V) (q : V → ℝ) : ℝ := ∑ v ∈ F \ e, q v

/-- The plane abscissa of a point seen from the side `e` of the triangle `F`. -/
def along (F e : Finset V) (q : V → ℝ) : ℝ :=
  (if h : e.Nonempty then q (e.max' h) else 0) + level F e q / 2

/-- The affine function of the line of the arc at `x`, seen from the edge of `x`. -/
def arcSide (P : K.Pattern) (u : Finset V × ℤ → ℝ) (F : Finset V) (x : Finset V × ℤ)
    (q : V → ℝ) : ℝ :=
  let Z := location (P.partner F x).1 (u (P.partner F x))
  (along F x.1 q - u x) * level F x.1 Z - level F x.1 q * (along F x.1 Z - u x)

/-- The side of the arc at `x` on which a point lies. -/
def sideBit (P : K.Pattern) (u : Finset V × ℤ → ℝ) (F : Finset V) (x : Finset V × ℤ)
    (q : V → ℝ) : ZMod 2 :=
  signBit (arcSide P u F x q)

variable {P : K.Pattern} {u : Finset V × ℤ → ℝ} {F : Finset V} {x z : Finset V × ℤ}

/-- The chart of a triangle from one side. -/
theorem chart {lo hi r : V} (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) (q : V → ℝ) :
    level {lo, hi, r} {lo, hi} q = q r ∧ along {lo, hi, r} {lo, hi} q = abscissa hi r q := by
  have hd : ({lo, hi, r} : Finset V) \ {lo, hi} = {r} := by
    ext v
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    aesop
  have hl : level {lo, hi, r} {lo, hi} q = q r := by rw [level, hd, sum_singleton]
  refine ⟨hl, ?_⟩
  have hmax : ({lo, hi} : Finset V).max' (insert_nonempty _ _) = hi :=
    le_antisymm (Finset.max'_le _ _ _ (by simp [h₁.le])) (Finset.le_max' _ _ (by simp))
  rw [along, hl, dif_pos (insert_nonempty _ _), hmax, abscissa]

/-- The affine function depends only on the coordinates in the triangle. -/
theorem arcSide_congr (hx : P.IsIncidence F x) {q q' : V → ℝ} (h : ∀ v ∈ F, q v = q' v) :
    arcSide P u F x q = arcSide P u F x q' := by
  obtain ⟨lo, hi, r, h₁, h₂, h₃, hxe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  simp only [arcSide, hxe, chart h₁ h₂ h₃, abscissa]
  rw [h hi (by simp), h r (by simp)]

/-- The function is affine. -/
theorem arcSide_combine (hx : P.IsIncidence F x) {q X Y : V → ℝ} {a : ℝ}
    (h : ∀ v ∈ F, q v = (1 - a) * X v + a * Y v) :
    arcSide P u F x q = (1 - a) * arcSide P u F x X + a * arcSide P u F x Y := by
  obtain ⟨lo, hi, r, h₁, h₂, h₃, hxe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  simp only [arcSide, hxe, chart h₁ h₂ h₃, abscissa]
  rw [h hi (by simp), h r (by simp)]
  ring

/-- The arc lies on its line. -/
theorem arcSide_onArc (hx : P.IsIncidence F x) (a : ℝ) :
    arcSide P u F x (onArc P u F x a) = 0 := by
  rw [arcSide_combine hx (q := onArc P u F x a) (fun v _ => rfl)]
  obtain ⟨lo, hi, r, h₁, h₂, h₃, hxe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  obtain ⟨e₁, e₂, -⟩ := base_coords h₁ h₂ h₃ (u x)
  simp only [arcSide, hxe, chart h₁ h₂ h₃, e₁, e₂]
  ring

/-- The coordinates of a place are positive on its edge. -/
theorem location_pos {e : Finset V} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {v : V} (hv : v ∈ e) :
    0 < location e t v := by
  rw [location, if_pos hv]
  split_ifs <;> linarith [ht.1, ht.2]

/-- Coordinates of places are not negative. -/
theorem location_nonneg {e : Finset V} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (v : V) :
    0 ≤ location e t v := by
  by_cases hv : v ∈ e
  · exact (location_pos ht hv).le
  · exact (location_of_notMem t hv).ge

/-- The inside of an arc is inside the triangle. -/
theorem onArc_pos (hR : P.IsReduced) (hu : IsPlacing P u) (hx : P.IsIncidence F x) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) {v : V} (hv : v ∈ F) : 0 < onArc P u F x a v := by
  have hp := hx.partner
  have i₀ : u x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.pos x hx.2.1, hu.lt_one x hx.2.1⟩
  have i₁ : u (P.partner F x) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hu.pos _ hp.2.1, hu.lt_one _ hp.2.1⟩
  have hor : v ∈ x.1 ∨ v ∈ (P.partner F x).1 := by
    by_contra h
    rw [not_or] at h
    have hF := card_of_mem_triangles hx.1
    have sub : ∀ {e : Finset V}, e ⊆ F → e.card = 2 → v ∉ e → e = F.erase v := fun he h2 hn =>
      Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨he, hn⟩)
        (by rw [Finset.card_erase_of_mem hv, hF, h2])
    exact hR.partner_fst_ne hx ((sub hp.2.2 (P.card_fst hp.2.1) h.2).trans
      (sub hx.2.2 (P.card_fst hx.2.1) h.1).symm)
  have n₀ := mul_nonneg (sub_nonneg.2 ha.2.le) (location_nonneg i₀ (e := x.1) v)
  have n₁ := mul_nonneg ha.1.le (location_nonneg i₁ (e := (P.partner F x).1) v)
  unfold onArc
  rcases hor with h | h
  · linarith [mul_pos (sub_pos.2 ha.2) (location_pos i₀ h)]
  · linarith [mul_pos ha.1 (location_pos i₁ h)]

/-- The affine function vanishes on an edge only at the ends of the arc. -/
theorem arcSide_location_ne_zero (hR : P.IsReduced) (hu : IsPlacing P u) (hx : P.IsIncidence F x)
    {e : Finset V} (he : e ⊆ F) (he2 : e.card = 2) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (h₀ : ¬ (e = x.1 ∧ τ = u x))
    (h₁ : ¬ (e = (P.partner F x).1 ∧ τ = u (P.partner F x))) :
    arcSide P u F x (location e τ) ≠ 0 := by
  obtain ⟨lo, hi, r, k₁, k₂, k₃, hxe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  have hp := hx.partner
  have hne : (P.partner {lo, hi, r} x).1 ≠ {lo, hi} := hxe ▸ hR.partner_fst_ne hx
  have sz := isSidePoint_location k₁.ne k₂ k₃ hp.2.2 (P.card_fst hp.2.1) hne (hu.pos _ hp.2.1)
    (hu.lt_one _ hp.2.1)
  intro h
  simp only [arcSide, hxe, chart k₁ k₂ k₃] at h
  by_cases hbase : e = {lo, hi}
  · subst hbase
    obtain ⟨e₁, e₂, -⟩ := base_coords k₁ k₂ k₃ τ
    rw [e₁, e₂, zero_mul, sub_zero] at h
    rcases mul_eq_zero.1 h with h' | h'
    · exact h₀ ⟨hxe.symm, by linarith⟩
    · exact sz.pos.ne' h'
  · have sw := isSidePoint_location k₁.ne k₂ k₃ he he2 hbase hτ.1 hτ.2
    obtain ⟨e₁, e₂⟩ := eq_of_slope_eq (hu.pos x hx.2.1) (hu.lt_one x hx.2.1) sw sz
      (by rw [slope, slope, div_eq_div_iff sw.pos.ne' sz.pos.ne']; linarith)
    exact h₁ (eq_of_farHeight_eq k₁ k₂ k₃ he he2 hbase hp.2.2 (P.card_fst hp.2.1) hne hτ.1 hτ.2
      (hu.pos _ hp.2.1) (hu.lt_one _ hp.2.1) (by rw [farHeight, farHeight, e₁, e₂]))

/-- The affine function does not vanish at a vertex. -/
theorem arcSide_vertex_ne_zero (hR : P.IsReduced) (hu : IsPlacing P u) (hx : P.IsIncidence F x)
    {v : V} (hv : v ∈ F) : arcSide P u F x (Pi.single v 1) ≠ 0 := by
  obtain ⟨lo, hi, r, k₁, k₂, k₃, hxe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  have hp := hx.partner
  have hne : (P.partner {lo, hi, r} x).1 ≠ {lo, hi} := hxe ▸ hR.partner_fst_ne hx
  have sz := isSidePoint_location k₁.ne k₂ k₃ hp.2.2 (P.card_fst hp.2.1) hne (hu.pos _ hp.2.1)
    (hu.lt_one _ hp.2.1)
  have t₀ := hu.pos x hx.2.1
  have t₁ := hu.lt_one x hx.2.1
  intro h
  simp only [arcSide, hxe, chart k₁ k₂ k₃, abscissa] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · simp only [Pi.single_eq_of_ne k₁.ne', Pi.single_eq_of_ne k₂] at h
    nlinarith [sz.pos]
  · simp only [Pi.single_eq_of_ne k₃, Pi.single_eq_same] at h
    nlinarith [sz.pos]
  · simp only [Pi.single_eq_of_ne k₃.symm, Pi.single_eq_same] at h
    rcases sz.side with e | e
    · have := slope_left_lt t₀ sz e
      rw [slope, div_lt_iff₀ sz.pos] at this
      simp only [abscissa] at e this
      linarith
    · have := lt_slope_right t₁ sz e
      rw [slope, lt_div_iff₀ sz.pos] at this
      simp only [abscissa] at e this
      linarith

/-- A place is a combination of the ends of its edge. -/
theorem location_eq_combine {lo hi : V} (h : lo < hi) (τ : ℝ) (v : V) :
    location {lo, hi} τ v =
      (1 - τ) * (Pi.single lo 1 : V → ℝ) v + τ * (Pi.single hi 1 : V → ℝ) v := by
  by_cases h₁ : v = lo
  · subst h₁
    simp [location_lower h, h.ne]
  by_cases h₂ : v = hi
  · subst h₂
    simp [location_upper h, h.ne']
  simp [location_of_notMem τ (show v ∉ ({lo, hi} : Finset V) by simp [h₁, h₂]), h₁, h₂]

open Classical in
/-- **Sides along an edge**: they change exactly at the ends of the arc. -/
theorem sideBit_location (hR : P.IsReduced) (hu : IsPlacing P u) (hx : P.IsIncidence F x)
    {lo hi : V} (h : lo < hi) (he : {lo, hi} ⊆ F) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : ¬ (({lo, hi} : Finset V) = x.1 ∧ τ = u x))
    (h₁ : ¬ (({lo, hi} : Finset V) = (P.partner F x).1 ∧ τ = u (P.partner F x))) :
    sideBit P u F x (location {lo, hi} τ) = sideBit P u F x (Pi.single lo 1) +
      (if ({lo, hi} : Finset V) = x.1 ∧ u x < τ then 1 else 0) +
      (if ({lo, hi} : Finset V) = (P.partner F x).1 ∧ u (P.partner F x) < τ then 1 else 0) := by
  have hlo : lo ∈ F := he (by simp)
  have hhi : hi ∈ F := he (by simp)
  have aff : ∀ a, arcSide P u F x (location {lo, hi} a) =
      (1 - a) * arcSide P u F x (Pi.single lo 1) + a * arcSide P u F x (Pi.single hi 1) :=
    fun a => arcSide_combine hx fun v _ => location_eq_combine h a v
  have hA := arcSide_vertex_ne_zero hR hu hx hlo
  have hB := arcSide_vertex_ne_zero hR hu hx hhi
  have ends : ∀ {w}, P.IsIncidence F w → P.partner F w = P.partner F x ∨ P.partner F w = x →
      w.1 = {lo, hi} → arcSide P u F x (location {lo, hi} (u w)) = 0 := by
    intro w hw hwx e
    rcases hwx with hwx | hwx
    · obtain rfl := hw.partner_inj hx hwx
      have := arcSide_onArc (u := u) hw 0
      rwa [arcSide_congr hw (q' := location {lo, hi} (u w)) fun v _ => by simp [onArc, e]] at this
    · obtain rfl : w = P.partner F x := by rw [← hwx, hw.partner_partner]
      have := arcSide_onArc (u := u) hx 1
      rwa [arcSide_congr hx (q' := location {lo, hi} (u (P.partner F x))) fun v _ => by
        simp [onArc, e]] at this
  have hne := hR.partner_fst_ne hx
  unfold sideBit
  rw [aff]
  by_cases c₀ : ({lo, hi} : Finset V) = x.1
  · have c₁ : ({lo, hi} : Finset V) ≠ (P.partner F x).1 := fun e => hne (e.symm.trans c₀)
    simp only [c₁, false_and, if_false, add_zero]
    rw [signBit_affine_step hA ⟨hu.pos x hx.2.1, hu.lt_one x hx.2.1⟩
        ((aff (u x)).symm.trans (ends hx (Or.inl rfl) c₀.symm)) fun e => h₀ ⟨c₀, e⟩]
    simp [c₀]
  simp only [c₀, false_and, if_false, add_zero]
  by_cases c₁ : ({lo, hi} : Finset V) = (P.partner F x).1
  · rw [signBit_affine_step hA ⟨hu.pos _ hx.partner.2.1, hu.lt_one _ hx.partner.2.1⟩
      ((aff _).symm.trans (ends hx.partner (Or.inr hx.partner_partner) c₁.symm))
      fun e => h₁ ⟨c₁, e⟩]
    simp [c₁]
  · simp only [c₁, false_and, if_false, add_zero]
    exact signBit_affine_const hA hB hτ fun c hc => aff c ▸ arcSide_location_ne_zero hR hu hx he
      (Finset.card_pair h.ne) hc (fun e => c₀ e.1) fun e => c₁ e.1

/-- A point inside the triangle on the line of an arc lies on the arc. -/
theorem exists_onArc_of_arcSide_eq_zero (hR : P.IsReduced) (hu : IsPlacing P u)
    (hx : P.IsIncidence F x) {q : V → ℝ} (hpos : ∀ v ∈ F, 0 < q v) (hsum : ∑ v ∈ F, q v = 1)
    (h : arcSide P u F x q = 0) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ F, q v = onArc P u F x a v := by
  obtain ⟨lo, hi, r, k₁, k₂, k₃, hxe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  have hp := hx.partner
  have hne : (P.partner {lo, hi, r} x).1 ≠ {lo, hi} := hxe ▸ hR.partner_fst_ne hx
  have sz := isSidePoint_location k₁.ne k₂ k₃ hp.2.2 (P.card_fst hp.2.1) hne (hu.pos _ hp.2.1)
    (hu.lt_one _ hp.2.1)
  have zs := location_sum k₁.ne k₂ k₃ hp.2.2 (P.card_fst hp.2.1) (u (P.partner {lo, hi, r} x))
  set Z := location (P.partner {lo, hi, r} x).1 (u (P.partner {lo, hi, r} x)) with hZ
  simp only [arcSide, hxe, chart k₁ k₂ k₃, abscissa, ← hZ] at h
  rw [Finset.sum_insert (by simp [k₁.ne, k₂.symm]), Finset.sum_pair k₃.symm] at hsum
  obtain ⟨e₁, e₂, e₃⟩ := base_coords k₁ k₂ k₃ (u x)
  simp only [abscissa] at e₁
  set a := q r / Z r
  have har : a * Z r = q r := div_mul_cancel₀ _ sz.pos.ne'
  have ha0 : 0 < a := div_pos (hpos r (by simp)) sz.pos
  have hh : q hi = (1 - a) * location {lo, hi} (u x) hi + a * Z hi := by
    refine mul_right_cancel₀ sz.pos.ne' ?_
    rw [e₂, zero_div, add_zero] at e₁
    rw [e₁]
    linear_combination h + (u x - Z hi) * har
  have hr : q r = (1 - a) * location {lo, hi} (u x) r + a * Z r := by
    rw [e₂, mul_zero, zero_add, har]
  have hl : q lo = (1 - a) * location {lo, hi} (u x) lo + a * Z lo := by
    linear_combination hsum - hh - hr - (1 - a) * e₃ - a * zs
  have hall : ∀ v ∈ ({lo, hi, r} : Finset V), q v = onArc P u {lo, hi, r} x a v := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    unfold onArc
    rw [hxe, ← hZ]
    rcases hv with rfl | rfl | rfl
    exacts [hl, hh, hr]
  refine ⟨a, ⟨ha0, not_le.1 fun hge => ?_⟩, hall⟩
  -- some coordinate vanishes at the far end but not at the base
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ x.1, v ∉ (P.partner {lo, hi, r} x).1 := not_subset.1 fun hsub =>
    hne (hxe ▸ (Finset.eq_of_subset_of_card_le hsub
      (by rw [P.card_fst hp.2.1, P.card_fst hx.2.1])).symm)
  have := hall v (hx.2.2 hv)
  rw [onArc, location_of_notMem _ hv', mul_zero, add_zero] at this
  have hX := location_pos (t := u x) ⟨hu.pos x hx.2.1, hu.lt_one x hx.2.1⟩ hv
  nlinarith [hpos v (hx.2.2 hv)]

/-- The coordinates of a point of an arc add up to one. -/
theorem sum_onArc (hx : P.IsIncidence F x) (a : ℝ) : ∑ v ∈ F, onArc P u F x a v = 1 := by
  obtain ⟨lo, hi, r, k₁, k₂, k₃, -, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  rw [Finset.sum_insert (by simp [k₁.ne, k₂.symm]), Finset.sum_pair k₃.symm]
  unfold onArc
  have e₀ := location_sum k₁.ne k₂ k₃ hx.2.2 (P.card_fst hx.2.1) (u x)
  have e₁ := location_sum k₁.ne k₂ k₃ hx.partner.2.2 (P.card_fst hx.partner.2.1)
    (u (P.partner {lo, hi, r} x))
  linear_combination (1 - a) * e₀ + a * e₁

end SmithConjecture.Exchange
