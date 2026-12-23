/-
The boundary circles of the pair of pants and the relation between them.
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.Pants
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# The boundary circles of the pair of pants

The real axis cuts the pair of pants into two contractible halves, so two paths in one half with the
same ends are homotopic. Cutting each boundary circle at the axis shows that the large circle is
homotopic to the product of the two small ones, each joined to the base point by an arc.

## Main definitions and results

* `ComplementaryLemmas.PantsLoops.circleLoop`: the boundary circles as loops.
* `ComplementaryLemmas.PantsLoops.arcLeft`, `ComplementaryLemmas.PantsLoops.arcRight`: arcs from the large circle
  to the small ones.
* `ComplementaryLemmas.PantsLoops.circleLoop_homotopic`: the relation.
-/

open Set unitInterval Surface.PantsModel Canon.Models.Annulus

noncomputable section

namespace ComplementaryLemmas.PantsLoops

open CircleDomain

/-- The pair of pants in coordinates. -/
theorem mem_pants_iff {z : ℂ} : z ∈ pants.carrier ↔ z.re ^ 2 + z.im ^ 2 ≤ 4 ∧
    1 / 4 ≤ (z.re + 1) ^ 2 + z.im ^ 2 ∧ 1 / 4 ≤ (z.re - 1) ^ 2 + z.im ^ 2 := by
  have h (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  change (∀ k, _) ↔ _
  simp only [Surface.CircleDomain.defining, Fin.forall_fin_succ, h]
  simp [pants]
  norm_num

/-- The upper half of the pair of pants for `ε = 1`, and the lower half for `ε = -1`. -/
def half (ε : ℤˣ) : Set Pants := {z | 0 ≤ ((ε : ℤ) : ℝ) * (z : ℂ).im}

theorem unit_mul_unit (ε : ℤˣ) (y : ℝ) : ((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * y) = y := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem sq_unit (ε : ℤˣ) (y : ℝ) : (((ε : ℤ) : ℝ) * y) ^ 2 = y ^ 2 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The point of the large circle in a half with a given real part. -/
def arcPoint (ε : ℤˣ) (r : Icc (-2 : ℝ) 2) : half ε :=
  ⟨⟨⟨r, ((ε : ℤ) : ℝ) * √(4 - r ^ 2)⟩, mem_pants_iff.2 (by
    have h := Real.sq_sqrt (show 0 ≤ 4 - (r : ℝ) ^ 2 by nlinarith [r.2.1, r.2.2])
    simp only [sq_unit, h]
    exact ⟨by linarith, by linarith [r.2.1], by linarith [r.2.2]⟩)⟩,
    (Real.sqrt_nonneg _).trans_eq (unit_mul_unit ε _).symm⟩

/-- A point of a half is moved away from the real axis to the height `y`, but not beyond the large
circle. -/
def push (ε : ℤˣ) (y : ℝ) (z : half ε) : half ε :=
  ⟨⟨⟨z.1.1.re, ((ε : ℤ) : ℝ) * max (((ε : ℤ) : ℝ) * z.1.1.im) (min y √(4 - z.1.1.re ^ 2))⟩,
    mem_pants_iff.2 (by
      obtain ⟨h1, h2, h3⟩ := mem_pants_iff.1 z.1.2
      have h4 := pow_le_pow_left₀ z.2 (le_max_left _ (min y √(4 - z.1.1.re ^ 2))) 2
      have h5 := pow_le_pow_left₀ (z.2.trans (le_max_left _ (min y √(4 - z.1.1.re ^ 2))))
        (max_le (Real.le_sqrt_of_sq_le (by rw [sq_unit]; linarith)) (min_le_right _ _)) 2
      rw [Real.sq_sqrt (by nlinarith [sq_nonneg z.1.1.im])] at h5
      rw [sq_unit] at h4
      simp only [sq_unit]
      exact ⟨by linarith, by linarith, by linarith⟩)⟩,
    (le_max_of_le_left z.2).trans_eq (unit_mul_unit ε _).symm⟩

/-- The halves of the pair of pants are contractible: a half is pushed to its arc of the large
circle. -/
instance (ε : ℤˣ) : ContractibleSpace (half ε) := by
  have hc {Y : Type} [TopologicalSpace Y] {r y : Y → ℝ} (hr : Continuous r) (hy : Continuous y) :
      Continuous fun p => (⟨r p, ((ε : ℤ) : ℝ) * y p⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (hr.prodMk (continuous_const.mul hy))
  have : ContractibleSpace (Icc (-2 : ℝ) 2) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by norm_num⟩
  have hr (z : half ε) : z.1.1.re ∈ Icc (-2 : ℝ) 2 := abs_le_of_sq_le_sq' (by
    linarith [(mem_pants_iff.1 z.1.2).1, sq_nonneg z.1.1.im]) zero_le_two
  refine ContinuousMap.HomotopyEquiv.contractibleSpace (Y := Icc (-2 : ℝ) 2)
    { toFun := ⟨fun z => ⟨z.1.1.re, hr z⟩, by fun_prop⟩
      invFun := ⟨arcPoint ε, by
        refine Continuous.subtype_mk (Continuous.subtype_mk (hc ?_ ?_) _) _ <;> fun_prop⟩
      left_inv := ContinuousMap.Homotopic.symm ⟨{
        toFun := fun p => push ε (2 * p.1) p.2
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk (hc ?_ ?_) _) _ <;> fun_prop
        map_zero_left := fun z => ?_
        map_one_left := fun z => ?_ }⟩
      right_inv := .refl _ }
  · refine Subtype.ext (Subtype.ext (Complex.ext rfl ?_))
    change ((ε : ℤ) : ℝ) * max (((ε : ℤ) : ℝ) * z.1.1.im) (min (2 * 0) _) = z.1.1.im
    rw [mul_zero, min_eq_left (Real.sqrt_nonneg _), max_eq_left z.2, unit_mul_unit]
  · refine Subtype.ext (Subtype.ext (Complex.ext rfl (congrArg (_ * ·) ?_)))
    change max (((ε : ℤ) : ℝ) * z.1.1.im) (min (2 * 1) √(4 - z.1.1.re ^ 2)) = √(4 - z.1.1.re ^ 2)
    rw [min_eq_right (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [sq_nonneg z.1.1.re]⟩),
      max_eq_right (Real.le_sqrt_of_sq_le (by
        rw [sq_unit]
        linarith [(mem_pants_iff.1 z.1.2).1]))]

/-- Two paths in a simply connected part of a space with the same ends are homotopic. -/
theorem homotopic_of_mem {X : Type*} [TopologicalSpace X] {A : Set X} [SimplyConnectedSpace A]
    {a b : X} (p q : Path a b) (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  let lift (r : Path a b) (hr : ∀ t, r t ∈ A) :
      Path (⟨a, r.source ▸ hr 0⟩ : A) ⟨b, r.target ▸ hr 1⟩ :=
    ⟨⟨fun t => ⟨r t, hr t⟩, by fun_prop⟩, Subtype.ext r.source, Subtype.ext r.target⟩
  exact Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic (lift p hp)
    (lift q hq)).map ⟨Subtype.val, continuous_subtype_val⟩)

/-- A path is homotopic to its first half followed by its second half. -/
theorem exists_halves {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) (s : I) :
    ∃ (q : Path a (p s)) (r : Path (p s) b),
      Path.Homotopic.Quotient.mk p = (Path.Homotopic.Quotient.mk q).trans (.mk r) ∧
        (∀ t, ∃ u ≤ s, q t = p u) ∧ ∀ t, ∃ u ≥ s, r t = p u := by
  refine ⟨(p.subpath 0 s).cast p.source.symm rfl, (p.subpath s 1).cast rfl p.target.symm, ?_,
    fun t => ?_, fun t => ?_⟩
  · rw [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 ?_
    have h := (Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath p 0 s 1⟩ p.source.symm
      p.target.symm).symm
    rw [Path.subpath_zero_one] at h
    exact h
  · have h : p.subpath 0 s t ∈ p '' Icc 0 s := by
      rw [← Path.range_subpath_of_le p 0 s nonneg']
      exact mem_range_self t
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu.2, h.symm⟩
  · have h : p.subpath s 1 t ∈ p '' Icc s 1 := by
      rw [← Path.range_subpath_of_le p s 1 le_one']
      exact mem_range_self t
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu.1, h.symm⟩

/-- Two points of the pair of pants on the real axis can be joined along it if no hole lies between
them. -/
theorem exists_axisPath {a b : Pants} (ha : (a : ℂ).im = 0) (hb : (b : ℂ).im = 0)
    (h : ∀ t ∈ uIcc (a : ℂ).re (b : ℂ).re, (t : ℂ) ∈ pants.carrier) :
    ∃ p : Path a b, ∀ ε t, p t ∈ half ε := by
  refine ⟨⟨⟨fun t => ⟨((AffineMap.lineMap (a : ℂ).re (b : ℂ).re (t : ℝ) : ℝ) : ℂ), h _ ?_⟩, ?_⟩, ?_,
    ?_⟩, fun ε t => ?_⟩
  · rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    exact mem_image_of_mem _ t.2
  · fun_prop
  · refine Subtype.ext (Complex.ext ?_ ?_) <;> simp [ha]
  · refine Subtype.ext (Complex.ext ?_ ?_) <;> simp [hb]
  · change 0 ≤ ((ε : ℤ) : ℝ) * ((_ : ℝ) : ℂ).im
    rw [Complex.ofReal_im, mul_zero]

theorem re_boundaryCircle (k : Fin 3) (t : ℝ) : (boundaryCircle pants k (t : Circ) : ℂ).re =
    (pants.centre k).re + pants.radius k * Real.cos (2 * Real.pi * t) := by
  refine (congrArg Complex.re (circlePoint_coe pants k t)).trans ?_
  rw [show 2 * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem im_boundaryCircle (k : Fin 3) (t : ℝ) : (boundaryCircle pants k (t : Circ) : ℂ).im =
    (pants.centre k).im + pants.radius k * Real.sin (2 * Real.pi * t) := by
  refine (congrArg Complex.im (circlePoint_coe pants k t)).trans ?_
  rw [show 2 * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem coe_boundaryCircle_zero (k : Fin 3) : (boundaryCircle pants k ((0 : ℝ) : Circ) : ℂ) =
    ⟨(pants.centre k).re + pants.radius k, 0⟩ := by
  refine Complex.ext ?_ ?_
  · rw [re_boundaryCircle, mul_zero, Real.cos_zero, mul_one]
  · rw [im_boundaryCircle, mul_zero, Real.sin_zero]
    fin_cases k <;> simp [pants]

/-- A boundary circle of the pair of pants as a loop, run through counterclockwise. -/
def circleLoop (k : Fin 3) :
    Path (boundaryCircle pants k ((0 : ℝ) : Circ)) (boundaryCircle pants k ((0 : ℝ) : Circ)) where
  toFun t := boundaryCircle pants k ((t : ℝ) : Circ)
  continuous_toFun := (contMDiff_boundaryCircle pants k).continuous.comp
    ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)
  source' := by rw [Set.Icc.coe_zero]
  target' := by rw [Set.Icc.coe_one, AddCircle.coe_period, AddCircle.coe_zero]

theorem sin_two_pi_nonneg {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) : 0 ≤ Real.sin (2 * Real.pi * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem sin_two_pi_nonpos {t : ℝ} (h : 1 / 2 ≤ t) (h1 : t ≤ 1) :
    Real.sin (2 * Real.pi * t) ≤ 0 := by
  have h2 := sin_two_pi_nonneg (sub_nonneg.2 h1) (by linarith)
  rw [mul_sub, mul_one, Real.sin_two_pi_sub] at h2
  exact neg_nonneg.1 h2

/-- The boundary circles are centred on the real axis. -/
theorem im_circleLoop (k : Fin 3) (t : I) :
    (circleLoop k t : ℂ).im = pants.radius k * Real.sin (2 * Real.pi * t) := by
  refine (im_boundaryCircle k t).trans ?_
  fin_cases k <;> simp [pants]

theorem circleLoop_mem_half_one (k : Fin 3) {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    circleLoop k t ∈ half 1 := by
  change 0 ≤ (((1 : ℤˣ) : ℤ) : ℝ) * (circleLoop k t : ℂ).im
  rw [im_circleLoop, Units.val_one, Int.cast_one, one_mul]
  exact mul_nonneg (pants.radius_pos k).le (sin_two_pi_nonneg t.2.1 ht)

theorem circleLoop_mem_half_neg (k : Fin 3) {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    circleLoop k t ∈ half (-1) := by
  change 0 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * (circleLoop k t : ℂ).im
  rw [im_circleLoop, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
  exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (pants.radius_pos k).le
    (sin_two_pi_nonpos ht t.2.2))

/-- The upper arc from the large circle over the right hole to the left one. -/
def arcLeft : Path (boundaryCircle pants 0 ((0 : ℝ) : Circ))
    (boundaryCircle pants 1 ((0 : ℝ) : Circ)) where
  toFun s := ⟨⟨3 / 4 + 5 / 4 * Real.cos (Real.pi * s), 5 / 4 * Real.sin (Real.pi * s)⟩, by
    have h := Real.sin_sq_add_cos_sq (Real.pi * s)
    have h1 := Real.cos_le_one (Real.pi * s)
    have h2 := Real.neg_one_le_cos (Real.pi * s)
    refine mem_pants_iff.2 ⟨?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop))
  source' := by
    refine Subtype.ext (Eq.trans ?_ (coe_boundaryCircle_zero 0).symm)
    simp [pants]
    norm_num
  target' := by
    refine Subtype.ext (Eq.trans ?_ (coe_boundaryCircle_zero 1).symm)
    simp [pants]
    norm_num

/-- The straight arc from the large circle to the right hole. -/
def arcRight : Path (boundaryCircle pants 0 ((0 : ℝ) : Circ))
    (boundaryCircle pants 2 ((0 : ℝ) : Circ)) where
  toFun s := ⟨⟨2 - s / 2, 0⟩, by
    have h := s.2
    refine mem_pants_iff.2 ⟨?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith [h.1, h.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop))
  source' := by
    refine Subtype.ext (Eq.trans ?_ (coe_boundaryCircle_zero 0).symm)
    simp [pants]
  target' := by
    refine Subtype.ext (Eq.trans ?_ (coe_boundaryCircle_zero 2).symm)
    simp [pants]
    norm_num

theorem trans_mem {X : Type*} [TopologicalSpace X] {A : Set X} {a b c : X} {p : Path a b}
    {q : Path b c} (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A) (t : I) : p.trans q t ∈ A := by
  have h : range (p.trans q) ⊆ A := by
    rw [Path.trans_range]
    exact union_subset (range_subset_iff.2 hp) (range_subset_iff.2 hq)
  exact h (mem_range_self t)

theorem arcLeft_mem_half (t : I) : arcLeft t ∈ half 1 := by
  change 0 ≤ (((1 : ℤˣ) : ℤ) : ℝ) * (5 / 4 * Real.sin (Real.pi * t))
  rw [Units.val_one, Int.cast_one, one_mul]
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2))

theorem arcRight_mem_half (ε : ℤˣ) (t : I) : arcRight t ∈ half ε :=
  show 0 ≤ ((ε : ℤ) : ℝ) * 0 from (mul_zero _).ge

/-- The middle of the unit interval. -/
def mid : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem re_circleLoop_mid (k : Fin 3) :
    (circleLoop k mid : ℂ).re = (pants.centre k).re - pants.radius k := by
  refine (re_boundaryCircle k _).trans ?_
  rw [show 2 * Real.pi * ((mid : I) : ℝ) = Real.pi by change 2 * Real.pi * (1 / 2) = _; ring,
    Real.cos_pi, mul_neg_one, sub_eq_add_neg]

theorem im_circleLoop_mid (k : Fin 3) : (circleLoop k mid : ℂ).im = 0 := by
  rw [im_circleLoop, show 2 * Real.pi * ((mid : I) : ℝ) = Real.pi by
    change 2 * Real.pi * (1 / 2) = _; ring, Real.sin_pi, mul_zero]

/-- Cut each of three loops in two, and join the pieces in two ways. -/
theorem trans_eq_of_halves {X : Type*} [TopologicalSpace X] {p q r p' q' r' : X}
    {t₁ : Path.Homotopic.Quotient p p'} {t₂ : Path.Homotopic.Quotient p' p}
    {y₁ : Path.Homotopic.Quotient q q'} {y₂ : Path.Homotopic.Quotient q' q}
    {z₁ : Path.Homotopic.Quotient r r'} {z₂ : Path.Homotopic.Quotient r' r}
    {k : Path.Homotopic.Quotient p q} {l : Path.Homotopic.Quotient p r}
    {a : Path.Homotopic.Quotient p' q'} {m : Path.Homotopic.Quotient q r'}
    (h1 : t₁.trans a = k.trans y₁) (h2 : k.trans m = l.trans z₁)
    (h3 : t₂.trans l = a.trans (y₂.trans (m.trans z₂))) :
    t₁.trans t₂ = (k.trans ((y₁.trans y₂).trans k.symm)).trans
      (l.trans ((z₁.trans z₂).trans l.symm)) := by
  open Path.Homotopic.Quotient in
  have hm : m = k.symm.trans (l.trans z₁) := by
    rw [← h2, ← trans_assoc, symm_trans, refl_trans]
  calc t₁.trans t₂ = t₁.trans ((t₂.trans l).trans l.symm) := by
        rw [trans_assoc, trans_symm, trans_refl]
    _ = (t₁.trans a).trans ((y₂.trans (m.trans z₂)).trans l.symm) := by
        rw [h3]
        simp only [trans_assoc]
    _ = _ := by
        rw [h1, hm]
        simp only [trans_assoc]

/-- The large circle is homotopic to the product of the small ones, each joined to the base point
by its arc. -/
theorem circleLoop_homotopic : (circleLoop 0).Homotopic
    ((arcLeft.trans ((circleLoop 1).trans arcLeft.symm)).trans
      (arcRight.trans ((circleLoop 2).trans arcRight.symm))) := by
  obtain ⟨t₁, t₂, ht, ht₁, ht₂⟩ := exists_halves (circleLoop 0) mid
  obtain ⟨y₁, y₂, hy, hy₁, hy₂⟩ := exists_halves (circleLoop 1) mid
  obtain ⟨z₁, z₂, hz, hz₁, hz₂⟩ := exists_halves (circleLoop 2) mid
  have up (k : Fin 3) {b : Pants} {p : Path (boundaryCircle pants k ((0 : ℝ) : Circ)) b}
      (hp : ∀ t, ∃ u ≤ mid, p t = circleLoop k u) (t : I) : p t ∈ half 1 := by
    obtain ⟨u, hu, h⟩ := hp t
    exact h ▸ circleLoop_mem_half_one k hu
  have down (k : Fin 3) {b : Pants} {p : Path b (boundaryCircle pants k ((0 : ℝ) : Circ))}
      (hp : ∀ t, ∃ u ≥ mid, p t = circleLoop k u) (t : I) : p t ∈ half (-1) := by
    obtain ⟨u, hu, h⟩ := hp t
    exact h ▸ circleLoop_mem_half_neg k hu
  obtain ⟨a, ha⟩ := exists_axisPath (im_circleLoop_mid 0) (im_circleLoop_mid 1) (by
    rw [re_circleLoop_mid, re_circleLoop_mid]
    intro t ht
    rw [uIcc_of_le (by simp [pants]; norm_num)] at ht
    have h1 : -2 ≤ t := by simpa [pants] using ht.1
    have h2 : t ≤ -3 / 2 := ht.2.trans_eq (by simp [pants]; norm_num)
    refine mem_pants_iff.2 ⟨?_, ?_, ?_⟩ <;> rw [Complex.ofReal_re, Complex.ofReal_im] <;> nlinarith)
  obtain ⟨m, hm⟩ := exists_axisPath (a := boundaryCircle pants 1 ((0 : ℝ) : Circ)) (by
    rw [im_boundaryCircle]
    simp [pants]) (im_circleLoop_mid 2) (by
    rw [re_circleLoop_mid, re_boundaryCircle]
    intro t ht
    have h : t ∈ Icc (-1 / 2) (1 / 2) := by
      rw [← uIcc_of_le (by norm_num)]
      convert ht using 2 <;> simp [pants] <;> norm_num
    refine mem_pants_iff.2 ⟨?_, ?_, ?_⟩ <;> rw [Complex.ofReal_re, Complex.ofReal_im] <;>
      nlinarith [h.1, h.2])
  have h1 := homotopic_of_mem (t₁.trans a) (arcLeft.trans y₁) (trans_mem (up 0 ht₁) (ha 1))
    (trans_mem arcLeft_mem_half (up 1 hy₁))
  have h2 := homotopic_of_mem (arcLeft.trans m) (arcRight.trans z₁)
    (trans_mem arcLeft_mem_half (hm 1)) (trans_mem (arcRight_mem_half 1) (up 2 hz₁))
  have h3 := homotopic_of_mem (t₂.trans arcRight) (a.trans (y₂.trans (m.trans z₂)))
    (trans_mem (down 0 ht₂) (arcRight_mem_half (-1)))
    (trans_mem (ha (-1)) (trans_mem (down 1 hy₂) (trans_mem (hm (-1)) (down 2 hz₂))))
  refine Path.Homotopic.Quotient.eq.1 ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h1 h2 h3 ⊢
  rw [ht, hy, hz]
  exact trans_eq_of_halves h1 h2 h3

end ComplementaryLemmas.PantsLoops
