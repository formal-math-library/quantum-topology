/-
Paths that turn around a marked point.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Paths

/-!
# Paths that turn around a marked point

Close to a marked point of the plane a path is given by the angles at its ends, as real numbers.

## Main definition and results

* `DefectTQFT.RTDefect.IsAbout j θ θ' γ`: the path `γ` turns around the point `j` from the angle `θ`
  to the angle `θ'`.
* `DefectTQFT.RTDefect.IsAbout.eq`: there is one such path between two points.
* `DefectTQFT.RTDefect.IsAbout.isTurned`: the path to a wall at a puncture.
-/

open CategoryTheory Set
open scoped OnePoint unitInterval

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- Pairs of a radius between `0` and `1` and an angle. -/
def polarStrip : Set (ℝ × ℝ) :=
  Ioo 0 1 ×ˢ univ

theorem convex_polarStrip : Convex ℝ polarStrip :=
  (convex_Ioo _ _).prod convex_univ

instance : ContractibleSpace polarStrip :=
  convex_polarStrip.contractibleSpace ⟨(1 / 2, 0), ⟨by norm_num, by norm_num⟩, mem_univ _⟩

theorem polar_ne (j : Fin N) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (θ : ℝ) (i : Fin N) :
    ((j + ρ * Complex.exp (θ * Complex.I) : ℂ) : OnePoint ℂ) ≠ ((i : ℂ) : OnePoint ℂ) := by
  intro h
  have h1 : (ρ : ℂ) * Complex.exp (θ * Complex.I) = ((i : ℤ) - (j : ℤ) : ℤ) := by
    push_cast
    linear_combination OnePoint.coe_injective h
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ.1.le, Complex.norm_intCast] at h2
  have h3 : (0 : ℝ) < |((i : ℤ) - (j : ℤ) : ℤ)| := by exact_mod_cast h2 ▸ hρ.1
  have h4 : ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) < 1 := by
    push_cast at h2 ⊢
    exact h2 ▸ hρ.2
  have h5 : |(i : ℤ) - (j : ℤ)| < 1 := by exact_mod_cast h4
  have h6 : (0 : ℤ) < |(i : ℤ) - (j : ℤ)| := by
    push_cast at h3
    exact_mod_cast h3
  omega

/-- The point at a given distance from the marked point `j` in a given direction. -/
def polar (j : Fin N) : C(polarStrip, Unmarked N) where
  toFun x := ⟨((j + x.1.1 * Complex.exp (x.1.2 * Complex.I) : ℂ) : OnePoint ℂ),
    polar_ne j x.2.1 x.1.2⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by fun_prop)).subtype_mk _

/-- The path `γ` turns around the marked point `j` from the angle `θ` to the angle `θ'`. -/
def IsAbout (j : Fin N) (θ θ' : ℝ) {a b : Unmarked N} (γ : Path.Homotopic.Quotient a b) : Prop :=
  ∃ p : Path a b, .mk p = γ ∧ ∃ x : C(I, polarStrip), (x 0).1.2 = θ ∧ (x 1).1.2 = θ' ∧
    ∀ t, p t = polar j (x t)

variable {j : Fin N} {θ θ' θ'' : ℝ} {a b e : Unmarked N}

/-- The distance and the angle give the point. -/
theorem polar_injective {x y : polarStrip} (h : polar j x = polar j y) (h' : x.1.2 = y.1.2) :
    x = y := by
  have h1 := OnePoint.coe_injective (congrArg Subtype.val h)
  rw [h', add_right_inj] at h1
  have h2 := mul_right_cancel₀ (Complex.exp_ne_zero _) h1
  exact Subtype.ext (Prod.ext (Complex.ofReal_injective h2) h')

/-- Between two points there is one path with given angles at the ends. -/
theorem IsAbout.eq {γ γ' : Path.Homotopic.Quotient a b} (h : IsAbout j θ θ' γ)
    (h' : IsAbout j θ θ' γ') : γ = γ' := by
  obtain ⟨p, rfl, x, hx0, hx1, hx⟩ := h
  obtain ⟨p', rfl, x', hx0', hx1', hx'⟩ := h'
  have e0 : x' 0 = x 0 := polar_injective (j := j) (by rw [← hx', ← hx, p'.source, p.source])
    (hx0'.trans hx0.symm)
  have e1 : x' 1 = x 1 := polar_injective (j := j) (by rw [← hx', ← hx, p'.target, p.target])
    (hx1'.trans hx1.symm)
  obtain rfl : a = polar j (x 0) := by rw [← hx, p.source]
  obtain rfl : b = polar j (x 1) := by rw [← hx, p.target]
  let q : Path (x 0) (x 1) := ⟨x, rfl, rfl⟩
  let q' : Path (x 0) (x 1) := ⟨x', e0, e1⟩
  have hq : p = q.map (polar j).continuous := Path.ext (funext hx)
  have hq' : p' = q'.map (polar j).continuous := Path.ext (funext hx')
  rw [hq, hq']
  exact Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic q q').map (polar j))

/-- There is such a path. -/
theorem exists_isAbout (x y : polarStrip) (ha : a = polar j x) (hb : b = polar j y) :
    ∃ γ : Path.Homotopic.Quotient a b, IsAbout j x.1.2 y.1.2 γ := by
  subst ha hb
  obtain ⟨q⟩ := PathConnectedSpace.joined x y
  exact ⟨_, q.map (polar j).continuous, rfl, q, by simp, by simp, fun _ => rfl⟩

/-- Such paths can be joined. -/
theorem IsAbout.trans {γ : Path.Homotopic.Quotient a b} {γ' : Path.Homotopic.Quotient b e}
    (h : IsAbout j θ θ' γ) (h' : IsAbout j θ' θ'' γ') : IsAbout j θ θ'' (γ.trans γ') := by
  obtain ⟨p, rfl, x, hx0, hx1, hx⟩ := h
  obtain ⟨p', rfl, x', hx0', hx1', hx'⟩ := h'
  have e0 : x' 0 = x 1 := polar_injective (j := j) (by rw [← hx', ← hx, p'.source, p.target])
    (hx0'.trans hx1.symm)
  let q : Path (x 0) (x 1) := ⟨x, rfl, rfl⟩
  let q' : Path (x 1) (x' 1) := ⟨x', e0, rfl⟩
  refine ⟨p.trans p', Path.Homotopic.Quotient.mk_trans p p', (q.trans q').toContinuousMap,
    ?_, ?_, fun t => ?_⟩
  · exact (congrArg (fun y => (y : polarStrip).1.2) (q.trans q').source).trans hx0
  · exact (congrArg (fun y => (y : polarStrip).1.2) (q.trans q').target).trans hx1'
  · change _ = polar j ((q.trans q') t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hx _, hx' _]

/-- The inverse path. -/
theorem IsAbout.symm {γ : Path.Homotopic.Quotient a b} (h : IsAbout j θ θ' γ) :
    IsAbout j θ' θ γ.symm := by
  obtain ⟨p, rfl, x, hx0, hx1, hx⟩ := h
  refine ⟨p.symm, Path.Homotopic.Quotient.mk_symm p, x.comp ⟨unitInterval.symm,
    unitInterval.continuous_symm⟩, by simpa using hx1, by simpa using hx0, fun t => hx _⟩

/-- Full turns do not change the points. -/
theorem polar_add {x y : polarStrip} (n : ℤ) (h : y.1.1 = x.1.1)
    (h' : y.1.2 = x.1.2 + n * (2 * Real.pi)) : polar j y = polar j x := by
  refine Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) ?_)
  rw [h, h']
  push_cast
  rw [show ((x.1.2 : ℂ) + n * (2 * Real.pi)) * Complex.I =
    x.1.2 * Complex.I + n * (2 * Real.pi * Complex.I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Angles may be changed by full turns at both ends. -/
theorem IsAbout.add {γ : Path.Homotopic.Quotient a b} (h : IsAbout j θ θ' γ) (n : ℤ) :
    IsAbout j (θ + n * (2 * Real.pi)) (θ' + n * (2 * Real.pi)) γ := by
  obtain ⟨p, rfl, x, rfl, rfl, hx⟩ := h
  have hc : Continuous fun t => ((x t).1.1, (x t).1.2 + n * (2 * Real.pi)) := by fun_prop
  let y : C(I, polarStrip) := ⟨_, hc.subtype_mk fun t => ⟨(x t).2.1, mem_univ _⟩⟩
  exact ⟨p, rfl, y, rfl, rfl, fun t =>
    (hx t).trans (polar_add (x := x t) (y := y t) n rfl rfl).symm⟩

/-- The straight path in polar coordinates. -/
theorem exists_segment (x y : polarStrip) : ∃ p : Path x y, ∀ t,
    (p t).1.1 ∈ uIcc x.1.1 y.1.1 ∧ (p t).1.2 ∈ uIcc x.1.2 y.1.2 := by
  have hm (t : I) : Path.segment x.1 y.1 t ∈ polarStrip := by
    refine convex_polarStrip.segment_subset x.2 y.2 ?_
    rw [← Path.range_segment]
    exact mem_range_self t
  refine ⟨⟨⟨fun t => ⟨Path.segment x.1 y.1 t, hm t⟩,
    (Path.segment x.1 y.1).continuous.subtype_mk hm⟩,
      Subtype.ext (Path.segment x.1 y.1).source, Subtype.ext (Path.segment x.1 y.1).target⟩,
    fun t => ?_⟩
  have h₁ : (Path.segment x.1 y.1 t).1 = Path.segment x.1.1 y.1.1 t := by
    simp [AffineMap.lineMap_apply]
  have h₂ : (Path.segment x.1 y.1 t).2 = Path.segment x.1.2 y.1.2 t := by
    simp [AffineMap.lineMap_apply]
  change (Path.segment x.1 y.1 t).1 ∈ _ ∧ (Path.segment x.1 y.1 t).2 ∈ _
  rw [h₁, h₂, ← segment_eq_uIcc, ← segment_eq_uIcc, ← Path.range_segment, ← Path.range_segment]
  exact ⟨mem_range_self t, mem_range_self t⟩

/-- A path between two angles stays between them. -/
theorem IsAbout.exists_segment {γ : Path.Homotopic.Quotient a b} (h : IsAbout j θ θ' γ) :
    ∃ p : Path a b, .mk p = γ ∧ ∀ t, ∃ x : polarStrip, p t = polar j x ∧ x.1.2 ∈ uIcc θ θ' := by
  obtain ⟨p, hp, x, rfl, rfl, hx⟩ := id h
  obtain ⟨y, hy⟩ := DefectTQFT.RTDefect.exists_segment (x 0) (x 1)
  obtain rfl : a = polar j (x 0) := by rw [← hx, p.source]
  obtain rfl : b = polar j (x 1) := by rw [← hx, p.target]
  exact ⟨y.map (polar j).continuous, IsAbout.eq ⟨_, rfl, y, by simp, by simp, fun t => rfl⟩ h,
    fun t => ⟨y t, rfl, (hy t).2⟩⟩

/-- A path that does not meet the ray on the right of the marked point crosses the real line at most
on its left. -/
theorem IsAbout.isThrough_left {γ : Path.Homotopic.Quotient a b} (h : IsAbout j θ θ' γ)
    (hθ : θ ∈ Ioo 0 (2 * Real.pi)) (hθ' : θ' ∈ Ioo 0 (2 * Real.pi)) : IsThrough j γ := by
  obtain ⟨p, rfl, hp⟩ := h.exists_segment
  refine ⟨p, rfl, fun t => ?_⟩
  obtain ⟨x, hx, hxt⟩ := hp t
  have hm := (ordConnected_Ioo.uIcc_subset hθ hθ') hxt
  refine ⟨_, congrArg Subtype.val hx, fun him => ?_⟩
  have hs : Real.sin x.1.2 = 0 := by
    simpa [Complex.exp_ofReal_mul_I_im, x.2.1.1.ne'] using him
  have hπ : x.1.2 = Real.pi := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Real.sin_pos_of_pos_of_lt_pi hm.1 h).ne' hs
    · have := Real.sin_pos_of_pos_of_lt_pi (x := x.1.2 - Real.pi) (by linarith) (by linarith [hm.2])
      rw [Real.sin_sub_pi] at this
      linarith
  have hre : ((j : ℂ) + x.1.1 * Complex.exp (x.1.2 * Complex.I)).re = j - x.1.1 := by
    simp [hπ, sub_eq_add_neg]
  rw [hre]
  constructor <;> linarith [x.2.1.1, x.2.1.2]

/-- A path that does not meet the ray on the left of the marked point crosses the real line at most
on its right. -/
theorem IsAbout.isThrough_right {γ : Path.Homotopic.Quotient a b} (h : IsAbout j θ θ' γ)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) (hθ' : θ' ∈ Ioo (-Real.pi) Real.pi) :
    IsThrough (j + 1) γ := by
  obtain ⟨p, rfl, hp⟩ := h.exists_segment
  refine ⟨p, rfl, fun t => ?_⟩
  obtain ⟨x, hx, hxt⟩ := hp t
  have hm := (ordConnected_Ioo.uIcc_subset hθ hθ') hxt
  refine ⟨_, congrArg Subtype.val hx, fun him => ?_⟩
  have hs : Real.sin x.1.2 = 0 := by
    simpa [Complex.exp_ofReal_mul_I_im, x.2.1.1.ne'] using him
  have h0 : x.1.2 = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hm.1 hm.2).1 hs
  have hre : ((j : ℂ) + x.1.1 * Complex.exp (x.1.2 * Complex.I)).re = j + x.1.1 := by
    simp [h0]
  rw [hre]
  push_cast
  constructor <;> linarith [x.2.1.1, x.2.1.2]

open Path.Homotopic.Quotient in
/-- One full turn is the loop around the marked point. -/
theorem IsAbout.wordPath_of {γ₀ : Path.Homotopic.Quotient (above N) a} (h₀ : IsOff γ₀)
    {γ : Path.Homotopic.Quotient a a}
    (h : IsAbout j (Real.pi / 2) (Real.pi / 2 + 2 * Real.pi) γ) :
    γ₀.trans γ = (wordPath N (FreeGroup.of j)).trans γ₀ := by
  have hπ := Real.pi_pos
  obtain ⟨p, -, x, hx0, hx1, hx⟩ := id h
  let y : polarStrip := ⟨((x 0).1.1, 3 * Real.pi / 2), (x 0).2.1, mem_univ _⟩
  obtain ⟨γ₁, h₁⟩ := exists_isAbout (j := j) (b := polar j y) (x 0) y (by rw [← hx, p.source]) rfl
  obtain ⟨γ₂, h₂⟩ := exists_isAbout (j := j) (a := polar j y) y (x 1) rfl (by rw [← hx, p.target])
  rw [hx0] at h₁
  rw [hx1] at h₂
  obtain ⟨δ, hδ⟩ := exists_isOff (a := below N) (b := polar j y) (z := -Complex.I) rfl rfl (by
    have : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    simp [y, this, (x 0).2.1.1, -Complex.ofReal_mul, -Complex.ofReal_div])
  have e₁ : γ₀.trans γ₁ = (mk (crossing N j)).trans δ :=
    ((h₀.isThrough j).trans (h₁.isThrough_left ⟨by linarith, by linarith⟩
      ⟨by simp only [y]; linarith, by simp only [y]; linarith⟩)).eq
        ((isThrough_crossing j).trans (hδ.isThrough j))
  have h₂' := h₂.add (-1)
  have e₂ : ((mk (crossing N (j + 1))).trans δ).trans γ₂ = γ₀ :=
    (((isThrough_crossing _).trans (hδ.isThrough _)).trans (h₂'.isThrough_right
      ⟨by simp only [y]; push_cast; linarith, by simp only [y]; push_cast; linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩)).eq (h₀.isThrough _)
  rw [h.eq (h₁.trans h₂), ← trans_assoc, e₁, DefectTQFT.RTDefect.wordPath_of]
  conv_rhs => rw [← e₂]
  simp only [trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.symm _), symm_trans, refl_trans]

/-- There are paths with any number of full turns. -/
theorem IsAbout.exists_add {γ : Path.Homotopic.Quotient a b} (h : IsAbout j θ θ' γ) (n : ℤ) :
    ∃ γ' : Path.Homotopic.Quotient a b, IsAbout j θ (θ' + n * (2 * Real.pi)) γ' := by
  obtain ⟨p, -, x, rfl, rfl, hx⟩ := h
  let y : polarStrip := ⟨((x 1).1.1, (x 1).1.2 + n * (2 * Real.pi)), (x 1).2.1, mem_univ _⟩
  exact exists_isAbout (x 0) y (by rw [← hx, p.source])
    (by rw [polar_add (x := x 1) (y := y) n rfl rfl, ← hx, p.target])

open Path.Homotopic.Quotient in
/-- Full turns are powers of the loop around the marked point. -/
theorem IsAbout.wordPath_zpow {γ₀ : Path.Homotopic.Quotient (above N) a} (h₀ : IsOff γ₀)
    {γ γ' : Path.Homotopic.Quotient a b} (n : ℤ)
    (h : IsAbout j (Real.pi / 2) (θ + n * (2 * Real.pi)) γ) (h' : IsAbout j (Real.pi / 2) θ γ') :
    γ₀.trans γ = (wordPath N (FreeGroup.of j ^ n)).trans (γ₀.trans γ') := by
  have key (n : ℕ) : ∀ {θ : ℝ} {γ γ' : Path.Homotopic.Quotient a b},
      IsAbout j (Real.pi / 2) (θ + n * (2 * Real.pi)) γ → IsAbout j (Real.pi / 2) θ γ' →
        γ₀.trans γ = (wordPath N (FreeGroup.of j ^ n)).trans (γ₀.trans γ') := by
    induction n with
    | zero =>
      intro θ γ γ' h h'
      rw [pow_zero, wordPath_one, refl_trans, h'.eq (by simpa using h)]
    | succ n ih =>
      intro θ γ γ' h h'
      obtain ⟨δ, hδ⟩ := (h'.trans h'.symm).exists_add 1
      obtain ⟨γ'', h''⟩ := h'.exists_add n
      have e : γ = δ.trans γ'' := h.eq (hδ.trans (by
        have := h''.add 1
        rwa [show θ + (n : ℤ) * (2 * Real.pi) + (1 : ℤ) * (2 * Real.pi) =
          θ + (n + 1 : ℕ) * (2 * Real.pi) by push_cast; ring] at this))
      rw [e, ← trans_assoc, IsAbout.wordPath_of h₀ (by simpa using hδ), trans_assoc,
        ih (by simpa using h'') h', pow_succ', wordPath_mul, trans_assoc]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using key m (by simpa using h) h'
  · have := key m (θ := θ + (-m : ℤ) * (2 * Real.pi)) (γ := γ') (γ' := γ)
      (by push_cast; simpa using h') h
    rw [this, ← trans_assoc, ← wordPath_mul, zpow_neg, zpow_natCast, inv_mul_cancel, wordPath_one,
      refl_trans]

universe v

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {q : Puncture d.marks} {m : ℤ} {a b : Unmarked (size d.marks)}

/-- The path to a wall at a puncture turns there: counterclockwise from the right at the upper
punctures and clockwise from the left at the lower ones. -/
theorem IsAbout.isTurned {γ₀ : Path.Homotopic.Quotient (above _) a} (h₀ : IsOff γ₀) {s : ℝ}
    (hs : s ∈ Ioo 0 (2 * Real.pi)) {γ : Path.Homotopic.Quotient a b}
    (h : IsAbout (place q) (Real.pi / 2) (if q.1 then
      s + (m / (d.around q.1 q.2).length : ℤ) * (2 * Real.pi) else
        Real.pi - (s + (m / (d.around q.1 q.2).length : ℤ) * (2 * Real.pi))) γ) :
    IsTurned q m (γ₀.trans γ) := by
  have hπ := Real.pi_pos
  obtain ⟨_ | _, i⟩ := q
  · set c : ℤ := m / (d.around false i).length
    obtain ⟨γ', h'⟩ := h.exists_add c
    have e : (if false then s + c * (2 * Real.pi) else Real.pi - (s + c * (2 * Real.pi))) +
      c * (2 * Real.pi) = Real.pi - s := by
        simp only [Bool.false_eq_true, if_false]
        ring
    rw [e] at h'
    refine ⟨γ₀.trans γ', (h₀.isThrough _).trans (h'.isThrough_right ⟨by linarith, by linarith⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩), ?_⟩
    refine IsAbout.wordPath_zpow h₀ (-c) ?_ h'
    convert h using 1
    simp only [Bool.false_eq_true, if_false]
    push_cast
    ring
  · set c : ℤ := m / (d.around true i).length
    obtain ⟨γ', h'⟩ := h.exists_add (-c)
    have e : (if true then s + c * (2 * Real.pi) else Real.pi - (s + c * (2 * Real.pi))) +
      (-c : ℤ) * (2 * Real.pi) = s := by simp
    rw [e] at h'
    exact ⟨γ₀.trans γ', (h₀.isThrough _).trans (h'.isThrough_left ⟨by linarith, by linarith⟩ hs),
      IsAbout.wordPath_zpow h₀ c h h'⟩

end DefectTQFT.RTDefect

end
