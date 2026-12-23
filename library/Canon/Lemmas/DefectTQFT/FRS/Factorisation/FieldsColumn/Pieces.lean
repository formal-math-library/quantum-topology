/-
The two pieces of the column of two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Target
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DrawnPiece

/-!
# The two pieces of the column of two fields

Up to the height `4 / 9` the column is the valley, above it the window of the sketch of two fields
from `-3` to `7`.

## Main results

* `DefectTQFT.FRS.isPiece_valleyDrawing`: the lower piece.
* `DefectTQFT.FRS.isPiece_fieldsSketch`: the upper piece.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open DefectTQFT.FrobeniusNetwork (IsPiece scaleHeight isPiece_of_points)
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

namespace FieldsColumn

/-- Stretching a curve stretches its velocity. -/
theorem hasDerivAt_scaleHeight {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : ℝ} (a b : ℝ)
    (h : HasDerivAt γ v s) :
    HasDerivAt (fun t => scaleHeight a b (γ t)) (slabDeriv a b v) s := by
  rw [show (fun t => scaleHeight a b (γ t)) = fun t =>
      slabDeriv a b (γ t) + (0, 0, -a / (b - a)) from funext fun t =>
    Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (by
      simp only [slabDeriv_apply, scaleHeight, Prod.mk_add_mk]
      ring))]
  exact ((slabDeriv a b).hasFDerivAt.comp_hasDerivAt s h).add_const _

/-- A low point, stretched, is a point of the valley. -/
theorem scale_low (F : Feet) (k : Fin 4) {s : ℝ} (h : height (track k) s ≤ -2) :
    scaleHeight 0 (4 / 9) (point F (track k) s) =
      (1 / 2, valleyAcross F k (rate k * s) / 40, valleyHeight k (rate k * s) / 40) := by
  obtain ⟨e1, e2⟩ := pos_track F k h
  simp only [scaleHeight, point, e1, ← e2, ← height_track, Prod.mk.injEq, true_and]
  constructor <;> ring

/-- A high point, stretched, is a point of the sketch. -/
theorem scale_high (F : Feet) {r : FieldsRibbon} {s : ℝ} (h : turn F r s = 0) :
    scaleHeight (4 / 9) 1 (point F r s) =
      (r.depth (height r s), r.place F (height r s), (height r s - -3) / (7 - -3)) := by
  simp only [scaleHeight, point, pos, h, sub_zero, Prod.mk.injEq, true_and]
  ring

/-- Near a high time the turn is over. -/
theorem eventually_turn_eq_zero (F : Feet) (r : FieldsRibbon) {s : ℝ} (hs : 0 ≤ s)
    (h : -3 ≤ height r s) : ∀ᶠ t in 𝓝 s, turn F r t = 0 := by
  by_cases hr : r = (true, .left)
  · subst hr
    filter_upwards [eventually_ge_nhds
      (show (7 / 15 : ℝ) < s by linarith [(turn_eq_zero F hs h).1])] with t ht
    show (F.u' - F.u) * (1 - smoothStep (1 / 12) (7 / 12) (5 / 4 * t)) = 0
    rw [smoothStep_of_ge (by norm_num) (by linarith)]
    ring
  · exact Eventually.of_forall (turn_of_ne F hr)

/-- At a high time the height rises. -/
theorem deriv_height_pos (F : Feet) (r : FieldsRibbon) {s : ℝ} (hs : 0 ≤ s)
    (h : -3 ≤ height r s) : 0 < deriv (height r) s := by
  rw [deriv_height]
  split_ifs with hr
  · subst hr
    linarith [(turn_eq_zero F hs h).1]
  · exact sub_pos.2 (span_lt r)

/-- A ribbon takes every height of the sketch. -/
theorem exists_high (r : FieldsRibbon) {y : ℝ}
    (hy : y ∈ Icc (max (-3) r.levels.1) (min 7 r.levels.2)) :
    ∃ s ∈ Icc (0 : ℝ) 1, height r s = y := by
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨a1, a2⟩ := max_le_iff.1 h1
  obtain ⟨b1, b2⟩ := le_min_iff.1 h2
  by_cases hr : r = (true, .left)
  · subst hr
    obtain ⟨s, ⟨s1, s2⟩, e⟩ := intermediate_value_Icc (show (4 / 5 : ℝ) ≤ 1 by norm_num)
      (contDiff_height (true, .left)).continuous.continuousOn
      (show y ∈ Icc (height (true, .left) (4 / 5)) (height (true, .left) 1) by
        norm_num [height, quadHeight, FieldsRibbon.levels] at b2 ⊢
        constructor <;> linarith)
    exact ⟨s, ⟨le_trans (by norm_num) s1, s2⟩, e⟩
  · have hw := sub_pos.2 (span_lt r)
    have : (span r).1 ≤ y ∧ y ≤ (span r).2 := by
      obtain ⟨b, r⟩ := r
      cases b <;> cases r <;>
        simp only [span, FieldsRibbon.levels, CapRibbon.levels] at a2 b2 ⊢ <;>
        constructor <;> linarith
    refine ⟨(y - (span r).1) / ((span r).2 - (span r).1), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) hw.le
    · exact (div_le_one hw).2 (by linarith)
    · rw [height_of_ne hr, mul_div_cancel₀ _ hw.ne']
      ring

end FieldsColumn

open FieldsColumn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {U V U' V' : C} (F : Feet) (h : (U'ᘁ : C) ⟶ U) (f : (U ⊗ A) ⊗ V ⟶ A)
  (g : (U' ⊗ A) ⊗ V' ⟶ A)

/-- The height of the square of a coupon of the column. -/
theorem FieldsColumn.square_height (c : Option FieldsCoupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((square F c q).2.2 ≤ 4 / 9 → c = none) ∧ (4 / 9 ≤ (square F c q).2.2 → c ≠ none) := by
  obtain ⟨-, h1, h2⟩ := square_bounds F c hq
  simp only [square]
  refine ⟨fun hle => ?_, fun hge e => ?_⟩
  · rcases c with _ | ⟨b, c⟩
    · rfl
    · simp only [rect] at h1 hle
      linarith [(rect_bot_gt c).1]
  · subst e
    simp only [rect] at h2 hge
    linarith

/-- Every number of a window is that of a ribbon or of a rectangle. -/
theorem GraphSketch.exists_numbers (S : GraphSketch C) {a b : ℝ} (hW : S.IsWindow a b) :
    (∀ r : Fin (S.diagram hW).graph.ribbons, ∃ r', S.ribbonNo a b r' = r) ∧
      ∀ c : Fin (S.diagram hW).graph.coupons, ∃ c', S.couponNo a b c' = c :=
  ⟨(S.ribbonNo a b).surjective, (S.couponNo a b).surjective⟩

/-- The point of a ribbon of a window, by its number. -/
theorem GraphSketch.strand_ribbonNo (S : GraphSketch C) {a b : ℝ} (hW : S.IsWindow a b)
    (r : S.SpanRibbon a b) :
    ((S.diagram hW).strand (S.ribbonNo a b r) =
        fun t => S.cubePoint a b r.1 (S.timeHeight a b r.1 t)) ∧
      (S.diagram hW).colouring.ribbon (S.ribbonNo a b r) = S.colour r.1 := by
  refine ⟨funext fun t => ?_, ?_⟩
  · show S.cubePoint a b _ (S.timeHeight a b _ t) = _
    rw [Equiv.symm_apply_apply]
  · show S.colour _ = _
    rw [Equiv.symm_apply_apply]

/-- **The lower piece of the column is the valley.** -/
theorem isPiece_valleyDrawing :
    IsPiece (valleyDrawing V V' F h) (fieldsColumn A F h f g) 0 (4 / 9) := by
  have G := valleyDrawing_isGridDrawing (V := V) (V' := V') F h
  refine isPiece_of_points (by norm_num) (fun _ => rfl) ?_ ?_ ?_ ?_
  · show ∀ k : Fin 4, _
    intro k t ht
    have hr1 : 1 ≤ rate k := by fin_cases k <;> norm_num [rate]
    have hs : t / rate k ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 (rate_pos k).le,
      (div_le_one (rate_pos k)).2 (ht.2.trans hr1)⟩
    have ht' : rate k * (t / rate k) = t := mul_div_cancel₀ t (rate_pos k).ne'
    have hle : height (track k) (t / rate k) ≤ -3 :=
      (height_track_le_iff k hs).2 (by rw [ht']; exact ht.2)
    have hge : 0 ≤ valleyHeight k t := by
      obtain ⟨o1, o2, o3⟩ := valley_straight t
      obtain ⟨⟨a1, -⟩, -, -, -⟩ := valley_turn_bounds F ht
      obtain ⟨t0, -⟩ := ht
      fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    have hnear : (fun s => scaleHeight 0 (4 / 9) (point F (track k) s)) =ᶠ[𝓝 (t / rate k)]
        fun s => (valleyDrawing V V' F h).strand k (rate k * s) := by
      have hev : ∀ᶠ s in 𝓝 (t / rate k), height (track k) s < -2 :=
        (contDiff_height _).continuous.continuousAt.eventually_lt continuousAt_const
          (by linarith)
      exact hev.mono fun s hlt => (scale_low F k hlt.le).trans (G.strand_eq k _).symm
    refine ⟨ribbonAt.symm (track k), t / rate k, hs, ?_, ?_, ?_, ?_, (rate k)⁻¹,
      inv_pos.2 (rate_pos k), ?_⟩
    · show (point F (ribbonAt (ribbonAt.symm (track k))) (t / rate k)).2.2 ∈ _
      rw [Equiv.apply_symm_apply]
      have e := height_track k (t / rate k)
      rw [ht'] at e
      simp only [point]
      constructor <;> linarith
    · show _ = scaleHeight 0 (4 / 9) (point F (ribbonAt (ribbonAt.symm (track k))) (t / rate k))
      rw [Equiv.apply_symm_apply]
      exact (congrArg _ ht'.symm).trans hnear.self_of_nhds.symm
    · fin_cases k <;> rfl
    · exact (by simp [slabDeriv_apply] :
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = slabDeriv 0 (4 / 9) (1, 0, 0))
    · show outward true • deriv ((valleyDrawing V V' F h).strand k) t =
        ((rate k)⁻¹ * outward true) •
          slabDeriv 0 (4 / 9) (deriv (point F (ribbonAt (ribbonAt.symm (track k)))) (t / rate k))
      rw [Equiv.apply_symm_apply]
      have e1 := hasDerivAt_scaleHeight 0 (4 / 9)
        (((contDiff_point F (track k)).differentiable (by simp) (t / rate k)).hasDerivAt)
      have hT : HasDerivAt ((valleyDrawing V V' F h).strand k)
          (deriv ((valleyDrawing V V' F h).strand k) t) (rate k * (t / rate k)) := by
        rw [ht']
        exact ((((valleyDrawing V V' F h).strand_contDiff k).differentiable (by simp)) t).hasDerivAt
      have e2 := hT.scomp (t / rate k)
        (((hasDerivAt_id' (t / rate k)).const_mul (rate k)).congr_deriv (mul_one _))
      rw [e1.unique (e2.congr_of_eventuallyEq hnear), smul_smul]
      congr 1
      field_simp [(rate_pos k).ne']
  · intro r' s hs hmem
    obtain ⟨-, hle⟩ := hmem
    change (height (ribbonAt r') s + 11) / 18 ≤ 4 / 9 at hle
    obtain ⟨k, hk, ht, -, -, -⟩ := exists_low F hs (show height (ribbonAt r') s ≤ -3 by linarith)
    refine ⟨k, rate k * s, ht, ?_⟩
    show _ = scaleHeight 0 (4 / 9) (point F (ribbonAt r') s)
    rw [← hk]
    exact (G.strand_eq k _).trans (scale_low F k (by rw [hk]; linarith)).symm
  · show ∀ c : Fin 1, _
    intro c
    fin_cases c
    refine ⟨(10 : Fin 11), ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, ?_⟩,
      fun q _ => ?_, rfl⟩
    · show (square F none (0, 0)).2.2 ∈ _
      norm_num [square, rect]
    · show _ = scaleHeight 0 (4 / 9) (square F none q)
      refine (G.plaque_eq _ q).trans ?_
      simp only [scaleHeight, square, rect, valleyBox, Prod.mk.injEq, true_and]
      constructor <;> ring
  · intro c' q hq hmem
    have hc := (square_height F (couponAt c') hq).1 hmem.2
    obtain rfl : c' = (10 : Fin 11) := couponAt.injective (hc.trans rfl)
    refine ⟨(0 : Fin 1), fun q _ => ?_, rfl⟩
    show _ = scaleHeight 0 (4 / 9) (square F none q)
    refine (G.plaque_eq _ q).trans ?_
    simp only [scaleHeight, square, rect, valleyBox, Prod.mk.injEq, true_and]
    constructor <;> ring

omit [RightRigidCategory C] in
/-- The window of the sketch above the valley. -/
theorem isWindow_fieldsColumn : (fieldsSketch A F f g).IsWindow (-3) 7 :=
  isWindow_fieldsSketch A F f g (by simp [fieldsLevels]) (by simp [fieldsLevels]) (by norm_num)

/-- The morphisms of the coupons of the sketch. -/
theorem arrow_fieldsColumn (b : FieldsCoupon) :
    Arrow.mk (fieldsMorph A f g b) =
      Arrow.mk ((fieldsColumnColouring A h f g).coupon (couponAt.symm (some b))) := by
  obtain ⟨s, c⟩ := b
  cases s <;> cases c <;> rfl

/-- **The upper piece of the column is the window of the sketch.** -/
theorem isPiece_fieldsSketch :
    IsPiece ((fieldsSketch A F f g).diagram (isWindow_fieldsColumn A F f g))
      (fieldsColumn A F h f g) (4 / 9) 1 := by
  set S := fieldsSketch A F f g
  have hW := isWindow_fieldsColumn A F f g
  have hcol : ∀ (c : S.SpanCoupon (-3) 7) (c' : Fin 11), couponAt c' = some c.1 →
      Arrow.mk ((S.diagram hW).colouring.coupon (S.couponNo (-3) 7 c)) =
        Arrow.mk ((fieldsColumnColouring A h f g).coupon c') := fun c c' hc' => by
    obtain rfl := (couponAt.symm_apply_apply c').symm.trans (congrArg _ hc')
    refine Eq.trans ?_ (arrow_fieldsColumn A h f g c.1)
    show Arrow.mk (eqToHom _ ≫ S.morph ((S.couponNo (-3) 7).symm (S.couponNo (-3) 7 c)).1 ≫
      eqToHom _) = _
    refine (Assembly.arrow_mk_eqToHom _ _ _).trans ?_
    rw [Equiv.symm_apply_apply]
    rfl
  have hplaque : ∀ (c : S.SpanCoupon (-3) 7) (c' : Fin 11) (q : ℝ × ℝ), couponAt c' = some c.1 →
      (S.diagram hW).plaque (S.couponNo (-3) 7 c) q =
        scaleHeight (4 / 9) 1 ((fieldsColumn A F h f g).plaque c' q) := fun c c' q hc' => by
    refine Eq.trans ?_ (congrArg (fun o => scaleHeight (4 / 9) 1 (square F o q)) hc'.symm)
    show S.cubeSquare (-3) 7 ((S.couponNo (-3) 7).symm (S.couponNo (-3) 7 c)).1 q = _
    rw [Equiv.symm_apply_apply]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (c.1.2.rect.2.1 + (c.1.2.rect.2.2 - c.1.2.rect.2.1) * q.2 - -3) / (7 - -3) =
      ((c.1.2.rect.2.1 + (c.1.2.rect.2.2 - c.1.2.rect.2.1) * q.2 + 11) / 18 - 4 / 9) / (1 - 4 / 9)
    ring
  refine isPiece_of_points (by norm_num) (fun _ => rfl) (fun r t ht => ?_) ?_ (fun c => ?_) ?_
  · obtain ⟨⟨fr, hfr⟩, rfl⟩ := (S.exists_numbers hW).1 r
    obtain ⟨r', rfl⟩ : ∃ r', ribbonAt r' = fr := ⟨_, ribbonAt.apply_symm_apply fr⟩
    obtain ⟨hT, hC⟩ := S.strand_ribbonNo hW ⟨ribbonAt r', hfr⟩
    set fr := ribbonAt r'
    have hy : S.timeHeight (-3) 7 fr t ∈ Icc (max (-3) fr.levels.1) (min 7 fr.levels.2) :=
      S.timeHeight_mem (by norm_num) ⟨fr, hfr⟩ ht
    obtain ⟨s, hs, es⟩ := exists_high fr hy
    have hge : -3 ≤ height fr s := es ▸ (le_max_left _ _).trans hy.1
    have hnear : (fun s => scaleHeight (4 / 9) 1 (point F fr s)) =ᶠ[𝓝 s]
        fun s => S.cubePoint (-3) 7 fr (height fr s) :=
      (eventually_turn_eq_zero F fr hs.1 hge).mono fun s e => scale_high F e
    have hpos := deriv_height_pos F fr hs.1 hge
    have hL : 0 < min 7 fr.levels.2 - max (-3) fr.levels.1 :=
      sub_pos.2 (S.span_lt (by norm_num) hfr)
    refine ⟨r', s, hs, ?_, ?_, hC, ?_,
      (min 7 fr.levels.2 - max (-3) fr.levels.1) / deriv (height fr) s, div_pos hL hpos, ?_⟩
    · show (point F fr s).2.2 ∈ _
      simp only [point, es]
      constructor <;> linarith [hy.2.trans (min_le_left _ _), (le_max_left _ _).trans hy.1]
    · exact (congrFun hT t).trans ((congrArg _ es.symm).trans hnear.self_of_nhds.symm)
    · exact (by simp [slabDeriv_apply] :
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = slabDeriv (4 / 9) 1 (1, 0, 0))
    · refine (congrArg (fun γ => outward true • deriv γ t) hT).trans ?_
      show outward true • deriv (fun t => S.cubePoint (-3) 7 fr (S.timeHeight (-3) 7 fr t)) t =
        (_ * outward true) • slabDeriv (4 / 9) 1 (deriv (point F fr) s)
      have e1 := hasDerivAt_scaleHeight (4 / 9) 1
        (((contDiff_point F fr).differentiable (by simp) s).hasDerivAt)
      have e2 := (S.hasDerivAt_cubePoint (-3) 7 fr (height fr s)).scomp s
        (((contDiff_height fr).differentiable (by simp) s).hasDerivAt)
      refine (congrArg (outward true • ·) (S.deriv_strand fr t)).trans (Eq.trans ?_
        (congrArg (_ • ·) (e1.unique (e2.congr_of_eventuallyEq hnear)).symm))
      refine (smul_smul _ _ _).trans (Eq.trans ?_ (smul_smul _ _ _).symm)
      refine congr (congrArg _ ?_) (congrArg _ es.symm)
      show outward true * (min 7 fr.levels.2 - max (-3) fr.levels.1) =
        (min 7 fr.levels.2 - max (-3) fr.levels.1) / deriv (height fr) s * outward true *
          deriv (height fr) s
      field_simp [hpos.ne']
  · intro r' s hs hmem
    obtain ⟨hge, -⟩ := hmem
    change 4 / 9 ≤ (height (ribbonAt r') s + 11) / 18 at hge
    generalize hfr : ribbonAt r' = fr at hge
    have hy : -3 ≤ height fr s := by linarith
    obtain ⟨-, l1, l2⟩ := of_high F hs hy
    have h7 : height fr s ≤ 7 := by
      obtain ⟨b, r⟩ := fr
      cases r <;> first
        | (norm_num [FieldsRibbon.levels, CapRibbon.levels] at l2; linarith)
        | (rw [height_of_ne (by simp)]; norm_num [span]; linarith [hs.2])
    have hm : fr.levels.1 < 7 ∧ -3 < fr.levels.2 := by
      obtain ⟨b, r⟩ := fr
      cases r <;> norm_num [FieldsRibbon.levels, CapRibbon.levels]
    have hL := sub_pos.2 (S.span_lt (show (-3 : ℝ) < 7 by norm_num) (r := fr) hm)
    refine ⟨S.ribbonNo (-3) 7 ⟨fr, hm⟩,
      (height fr s - max (-3) fr.levels.1) / (min 7 fr.levels.2 - max (-3) fr.levels.1),
      ⟨div_nonneg (sub_nonneg.2 (max_le hy l1)) hL.le,
        (div_le_one hL).2 (sub_le_sub_right (le_min h7 l2) _)⟩, ?_⟩
    have e : S.timeHeight (-3) 7 fr ((height fr s - max (-3) fr.levels.1) /
        (min 7 fr.levels.2 - max (-3) fr.levels.1)) = height fr s :=
      (congrArg _ (mul_div_cancel₀ _ hL.ne')).trans (add_sub_cancel _ _)
    refine (congrFun (S.strand_ribbonNo hW ⟨fr, hm⟩).1 _).trans ((congrArg _ e).trans ?_)
    subst hfr
    exact (scale_high F (eventually_turn_eq_zero F _ hs.1 hy).self_of_nhds).symm
  · obtain ⟨c, rfl⟩ := (S.exists_numbers hW).2 c
    obtain ⟨c', hc'⟩ : ∃ c', couponAt c' = some c.1 := ⟨_, couponAt.apply_symm_apply _⟩
    refine ⟨c', ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, ?_⟩,
      fun q _ => hplaque c c' q hc', hcol c c' hc'⟩
    show (square F (couponAt c') (0, 0)).2.2 ∈ _
    obtain ⟨⟨b, k⟩, hk⟩ := c
    obtain ⟨-, -, -, -, h2, h3⟩ := rect_bounds F (couponAt c')
    rw [hc'] at h2 h3
    simp only [square, hc', rect] at h2 h3 ⊢
    constructor <;> linarith [(rect_bot_gt k).1]
  · intro c' q hq hmem
    have hc := (square_height F (couponAt c') hq).2 hmem.1
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hc
    have hm : -3 < b.2.rect.2.1 ∧ b.2.rect.2.2 < 7 :=
      ⟨by linarith [(rect_bot_gt b.2).1], (rect_bounds F (some b)).2.2.2.2.2⟩
    exact ⟨S.couponNo (-3) 7 ⟨b, hm⟩, fun q _ => hplaque ⟨b, hm⟩ c' q hb, hcol ⟨b, hm⟩ c' hb⟩

end DefectTQFT.FRS

end
