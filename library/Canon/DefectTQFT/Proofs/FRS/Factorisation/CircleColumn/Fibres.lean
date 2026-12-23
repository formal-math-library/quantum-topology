/-
The folded map closes the caps of the cut and is onto.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Map
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFold.Smooth
import Canon.Lemmas.DefectTQFT.FRS.FoldedData

/-!
# The fibres of the folded map

The map of the filling of a cut sheet to the surgery along the circle is onto and identifies
exactly the points of the end which the handle over the circle identifies.  On the rest of the end
it is the map of the handle followed by the end of the surgery.

## Main results

* `DefectTQFT.FRS.CircleColumn.surjective_foldGlue`.
* `DefectTQFT.FRS.CircleColumn.foldGlue_eq_iff`: the fibres.
* `DefectTQFT.FRS.CircleColumn.foldGlue_outEnd`: the end.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open CircleFold

theorem side_not (b : Bool) : side (!b) = -side b := by cases b <;> simp [side]

theorem not_eq_of_ne {b b' : Bool} (h : b ≠ b') : b' = !b := by
  cases b <;> cases b' <;> simp at h ⊢

/-- The two turns of a level meet exactly at the ends. -/
theorem axisTurn_eq_iff {b b' : Bool} {u u' : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hu' : u' ∈ Icc (-1 : ℝ) 1) :
    axisTurn b u = axisTurn b' u' ↔ u = u' ∧ (b = b' ∨ |u| = 1) := by
  have harg : ∀ {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 →
      Real.pi * v / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun hv =>
    ⟨by nlinarith [Real.pi_pos, hv.1], by nlinarith [Real.pi_pos, hv.2]⟩
  constructor
  · intro h
    have h' : (axisTurn b u : ℂ) = axisTurn b' u' := congrArg _ h
    rw [coe_axisTurn, coe_axisTurn] at h'
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add] at hre him
    have hsin := Real.injOn_sin (harg hu) (harg hu') him
    obtain rfl : u = u' := by
      have := Real.pi_pos
      field_simp at hsin
      exact hsin
    refine ⟨rfl, or_iff_not_imp_left.2 fun hbb => ?_⟩
    by_contra hu1
    have hlt : |u| < 1 := lt_of_le_of_ne (abs_le.2 hu) hu1
    have hcos : 0 < Real.cos (Real.pi * u / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos, (abs_lt.1 hlt).1], by nlinarith [Real.pi_pos, (abs_lt.1 hlt).2]⟩
    obtain rfl := not_eq_of_ne hbb
    rw [side_not] at hre
    cases b <;> simp [side] at hre <;> linarith
  · rintro ⟨rfl, rfl | h⟩
    · rfl
    · refine Circle.ext ?_
      rcases (abs_eq (zero_le_one (α := ℝ))).1 h with rfl | rfl <;>
        simp [coe_axisTurn, neg_div, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem flipZ_mem_hemisphere {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) :
    flipZ p ∈ hemisphere (!b) := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨?_, ?_⟩
  · show p.1 ^ 2 + p.2.1 ^ 2 + (-p.2.2) ^ 2 = 1
    rw [neg_sq]
    exact h1
  · cases b <;> simp [flipZ] at h2 ⊢ <;> linarith

theorem hemisphere_eq (b : Bool) (p : ℝ × ℝ × ℝ) :
    p ∈ hemisphere b ↔ p ∈ roundSphere ∧ 0 ≤ side b * p.2.2 :=
  Iff.rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}
  {b : Bool} {p : ℝ × ℝ × ℝ} {z z' : W'.carrier}
  (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
  (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
  (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
  (he' : D'.IsConnectingManifold W' eY)

include hf in
theorem mem_sphereCap_of_hemisphere (hp : p ∈ hemisphere b) : p ∈ sphereCap r b :=
  ⟨hp.1, lt_of_lt_of_le (neg_neg_of_pos hf.width.1) hp.2⟩

/-- The height of the cut sheet over a cap is positive. -/
theorem sqrt_height_cap_pos (hp : p ∈ sphereCap r b) : 0 < √(D'.height (Y.cap b p)) :=
  Real.sqrt_pos.2 (D'.height_pos (Y.cap_positive b p hp).1)

theorem levelOf_cap (hp : p ∈ sphereCap r b) {u : ℝ}
    (h : eY z = (Y.cap b p, u * √(D'.height (Y.cap b p)))) :
    levelOf Y D' (eY z) = u := by
  rw [h]
  exact mul_div_cancel_right₀ _ (sqrt_height_cap_pos hp).ne'

theorem eq_levelOf (hp : p ∈ sphereCap r b) (h : (eY z).1 = Y.cap b p) :
    eY z = (Y.cap b p, levelOf Y D' (eY z) * √(D'.height (Y.cap b p))) := by
  refine Prod.ext h ?_
  show _ = _ / √(D'.height (eY z).1) * _
  rw [h, div_mul_cancel₀ _ (sqrt_height_cap_pos hp).ne']

section Cases

include hf he hτ

/-- A point of a column off the axis goes to a point off the new core. -/
theorem exists_carry_of_ne_pole {u : ℝ} (hp : p ∈ sphereCap r b) (hne : p ≠ pole b)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ w ∉ Canon.coreCircle τ, eX w = regionPoint f D.height (bandFold r b (p, u)) ∧
      columnMap D eX S f r b (p, u) = S.carry w := by
  obtain ⟨hmem, hU, -, hoff⟩ := bandFold_mem hf.width.1 hf.width.2.le hp hne hu
  obtain ⟨w, hw⟩ := exists_eq_of_mem_region he
    (regionPoint_mem (f := f) (q := (bandFold r b (p, u)).1) hU)
  refine ⟨w, fun hc => ?_, hw, ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_coreCircle_iff he hτ hf hmem hw).1 hc
    exact hoff.elim (fun h => h h1) fun h => h h2
  · rw [columnMap, if_neg hne, ← hw, liftCarry_apply he]

include hh he'

/-- A point of the rest off the band goes to a point off the new core over the same point. -/
theorem exists_carry_of_rest {x : X.carrier} (hx : x ∉ f '' equatorialAnnulus (r / 8))
    (h : (eY z).1 = Y.rest x) :
    ∃ w ∉ Canon.coreCircle τ, eX w = (x, (eY z).2) ∧ foldGlue Y D D' eX S eY z = S.carry w := by
  have hr : 0 < r / 8 := by linarith [hf.width.1]
  have hxe : x ∉ f '' equator := fun hm =>
    hx (image_mono (equator_subset_equatorialAnnulus hr) hm)
  obtain ⟨w, hw⟩ := exists_eq_of_mem_region he (a := (x, (eY z).2)) (by
    show (eY z).2 ^ 2 ≤ D.height x
    rw [← hh x hxe, ← h]
    exact (he'.range_eq ▸ mem_range_self z :
      eY z ∈ {a : Y.sheet.carrier × ℝ | a.2 ^ 2 ≤ D'.height a.1}))
  refine ⟨w, ?_, hw, ?_⟩
  · rintro ⟨c, rfl⟩
    rw [← regionPoint_tubePoint hτ] at hw
    exact hx ⟨_, equator_subset_equatorialAnnulus hr (tubePoint_zero_mem_equator r c),
      congrArg Prod.fst hw⟩
  · rw [foldGlue_of_rest hf hh hx h, ← hw, liftCarry_apply he]

/-- **The map is onto.** -/
theorem surjective_foldGlue : Surjective (foldGlue Y D D' eX S eY) := by
  obtain ⟨hr, hr1⟩ := hf.width
  intro m
  have hcol : ∀ {b : Bool} {p : ℝ × ℝ × ℝ} {u : ℝ}, p ∈ sphereCap r b → u ∈ Icc (-1 : ℝ) 1 →
      ∃ z, foldGlue Y D D' eX S eY z = columnMap D eX S f r b (p, u) := fun {b p u} hp hu => by
    obtain ⟨z, hz⟩ : (Y.cap b p, u * √(D'.height (Y.cap b p))) ∈ range eY := by
      rw [he'.range_eq]
      show (u * √(D'.height (Y.cap b p))) ^ 2 ≤ D'.height (Y.cap b p)
      rw [mul_pow, Real.sq_sqrt (D'.isBoundaryDefining.nonneg _)]
      exact mul_le_of_le_one_left (D'.isBoundaryDefining.nonneg _)
        ((sq_le_one_iff_abs_le_one u).2 (abs_le.2 hu))
    exact ⟨z, by rw [foldGlue_of_cap hp (by rw [hz]), levelOf_cap hp hz]⟩
  by_cases hm : m ∈ Canon.coreCircle S.newTube
  · obtain ⟨c, rfl⟩ := hm
    obtain ⟨b, u, hu, hbu⟩ : ∃ b u, u ∈ Icc (-1 : ℝ) 1 ∧ axisTurn b u = c := by
      by_cases hc : 0 ≤ (c : ℂ).re
      · have h := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hc)
        refine ⟨false, 2 * (c : ℂ).arg / Real.pi,
          ⟨(le_div_iff₀ Real.pi_pos).2 (by linarith), (div_le_one Real.pi_pos).2 (by linarith)⟩, ?_⟩
        simp [axisTurn, mul_div_cancel₀ _ Real.pi_ne_zero]
      · set d := Circle.exp Real.pi / c with hd
        have hd' : 0 ≤ (d : ℂ).re := by
          have hre := lt_of_not_ge hc
          rw [hd, Circle.coe_div, Circle.coe_exp, Complex.exp_pi_mul_I, Complex.div_re]
          simp [Circle.normSq_coe]
          linarith
        have h := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hd')
        refine ⟨true, 2 * (d : ℂ).arg / Real.pi,
          ⟨(le_div_iff₀ Real.pi_pos).2 (by linarith), (div_le_one Real.pi_pos).2 (by linarith)⟩, ?_⟩
        have he2 : Real.pi * (2 * (d : ℂ).arg / Real.pi) / 2 = (d : ℂ).arg := by
          field_simp
        rw [axisTurn, if_pos rfl, he2, Circle.exp_sub, Circle.exp_arg, hd, div_div_cancel]
    have hp : pole b ∈ sphereCap r b := by
      refine ⟨?_, ?_⟩ <;> cases b <;> simp [pole, roundSphere, side] <;> linarith
    obtain ⟨z, hz⟩ := hcol hp hu
    exact ⟨z, by rw [hz, columnMap, if_pos rfl, hbu]⟩
  · obtain ⟨w, hw, rfl⟩ := (S.image_carry.symm ▸ hm : m ∈ S.carry '' (Canon.coreCircle τ)ᶜ)
    have hreg : (eX w).2 ^ 2 ≤ D.height (eX w).1 :=
      (he.range_eq ▸ mem_range_self w : eX w ∈ {a : X.carrier × ℝ | a.2 ^ 2 ≤ D.height a.1})
    by_cases hx : (eX w).1 ∈ f '' equatorialAnnulus r
    · obtain ⟨q, hq, hqx⟩ := hx
      have hpos := Real.sqrt_pos.2 (D.height_pos (hf.interior ⟨q, hq, rfl⟩))
      set U := (eX w).2 / √(D.height (f q))
      have hU : U ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hpos, div_le_one hpos, hqx]
        exact Real.abs_le_sqrt hreg
      have hweq : eX w = regionPoint f D.height (q, U) :=
        Prod.ext hqx.symm (div_mul_cancel₀ _ hpos.ne').symm
      obtain ⟨b, p, hp, hne, u, hu, hfold⟩ := exists_bandFold_eq hr hr1.le hq hU (by
        by_contra h
        push Not at h
        exact hw ((mem_coreCircle_iff he hτ hf hq hweq).2 h))
      obtain ⟨z, hz⟩ := hcol hp hu
      exact ⟨z, by rw [hz, columnMap, if_neg hne, hfold, ← hweq, liftCarry_apply he]⟩
    · have hx8 : (eX w).1 ∉ f '' equatorialAnnulus (r / 8) := fun h =>
        hx (image_mono (equatorialAnnulus_mono (by linarith)) h)
      have hxe : (eX w).1 ∉ f '' equator := fun h =>
        hx (image_mono (equator_subset_equatorialAnnulus hr) h)
      obtain ⟨z, hz⟩ : (Y.rest (eX w).1, (eX w).2) ∈ range eY := by
        rw [he'.range_eq]
        show (eX w).2 ^ 2 ≤ D'.height (Y.rest (eX w).1)
        rw [hh _ hxe]
        exact hreg
      refine ⟨z, ?_⟩
      rw [foldGlue_of_rest hf hh hx8 (by rw [hz]), hz, liftCarry_apply he]

/-- Two points with one image are one, or opposite points of two caps at one end. -/
theorem eq_or_of_foldGlue_eq (h : foldGlue Y D D' eX S eY z = foldGlue Y D D' eX S eY z') :
    z = z' ∨ ∃ b p u, p ∈ hemisphere b ∧ |u| = 1 ∧
      eY z = (Y.cap b p, u * √(D'.height (Y.cap b p))) ∧
      eY z' = (Y.cap (!b) (flipZ p), u * √(D'.height (Y.cap (!b) (flipZ p)))) := by
  obtain ⟨hr, hr1⟩ := hf.width
  have hform : ∀ z, (∃ b p, p ∈ sphereCap r b ∧ (eY z).1 = Y.cap b p) ∨
      ∃ x, x ∉ f '' equatorialAnnulus r ∧ (eY z).1 = Y.rest x := fun z => by
    by_cases hex : ∃ a : Bool × (ℝ × ℝ × ℝ), a.2 ∈ sphereCap r a.1 ∧ Y.cap a.1 a.2 = (eY z).1
    · exact Or.inl ⟨_, _, hex.choose_spec.1, hex.choose_spec.2.symm⟩
    · obtain ⟨x, hx, -, hxy⟩ := exists_rest_of_notMem_cap hex
      exact Or.inr ⟨x, hx, hxy.symm⟩
  -- a column and the rest are apart
  have hsep : ∀ {z z' : W'.carrier} {b : Bool} {p : ℝ × ℝ × ℝ} {x : X.carrier},
      p ∈ sphereCap r b → (eY z).1 = Y.cap b p → x ∉ f '' equatorialAnnulus r →
      (eY z').1 = Y.rest x → foldGlue Y D D' eX S eY z ≠ foldGlue Y D D' eX S eY z' := by
    intro z z' b p x hp hz hx hz' hzz
    obtain ⟨w', hw', hw'x, e'⟩ := exists_carry_of_rest hf he hτ hh he'
      (fun h => hx (image_mono (equatorialAnnulus_mono (by linarith)) h)) hz' (S := S)
    rw [e', foldGlue_of_cap hp hz] at hzz
    by_cases hne : p = pole b
    · rw [columnMap, if_pos hne] at hzz
      have : S.carry w' ∈ S.carry '' (Canon.coreCircle τ)ᶜ := mem_image_of_mem _ hw'
      rw [S.image_carry, ← hzz] at this
      exact this ⟨_, rfl⟩
    · obtain ⟨w, hw, hwx, e⟩ := exists_carry_of_ne_pole hf he hτ hp hne
        (levelOf_mem he' z) (S := S)
      obtain rfl := S.injOn_carry hw hw' (e.symm.trans hzz)
      exact hx ⟨_, (bandFold_mem hr hr1.le hp hne (levelOf_mem he' z)).1,
        congrArg Prod.fst (hwx.symm.trans hw'x)⟩
  rcases hform z with ⟨b, p, hp, hz⟩ | ⟨x, hx, hz⟩ <;>
    rcases hform z' with ⟨b', p', hp', hz'⟩ | ⟨x', hx', hz'⟩
  · have hu := levelOf_mem he' z
    have hu' := levelOf_mem he' z'
    have heq := eq_levelOf hp hz
    have heq' := eq_levelOf hp' hz'
    rw [foldGlue_of_cap hp hz, foldGlue_of_cap hp' hz'] at h
    set u := levelOf Y D' (eY z)
    set u' := levelOf Y D' (eY z')
    have hpole : p = pole b ↔ p' = pole b' := by
      constructor <;> intro h0 <;> by_contra h1
      · obtain ⟨w, hw, -, e⟩ := exists_carry_of_ne_pole hf he hτ hp' h1 hu' (S := S)
        rw [columnMap, if_pos h0, e] at h
        have : S.carry w ∈ S.carry '' (Canon.coreCircle τ)ᶜ := mem_image_of_mem _ hw
        rw [S.image_carry, ← h] at this
        exact this ⟨_, rfl⟩
      · obtain ⟨w, hw, -, e⟩ := exists_carry_of_ne_pole hf he hτ hp h1 hu (S := S)
        rw [e, columnMap, if_pos h0] at h
        have : S.carry w ∈ S.carry '' (Canon.coreCircle τ)ᶜ := mem_image_of_mem _ hw
        rw [S.image_carry, h] at this
        exact this ⟨_, rfl⟩
    have key : u = u' ∧ ((b = b' ∧ p = p') ∨
        (b ≠ b' ∧ p' = flipZ p ∧ |u| = 1 ∧ 0 ≤ side b * p.2.2)) := by
      by_cases hne : p = pole b
      · have hne' := hpole.1 hne
        rw [columnMap, if_pos hne, columnMap, if_pos hne'] at h
        obtain ⟨h1, h2⟩ := (axisTurn_eq_iff hu hu').1
          (congrArg Prod.fst (S.isOpenEmbedding_newTube.injective h))
        refine ⟨h1, ?_⟩
        by_cases hbb : b = b'
        · subst hbb
          exact Or.inl ⟨rfl, hne.trans hne'.symm⟩
        · refine Or.inr ⟨hbb, ?_, h2.resolve_left hbb, ?_⟩ <;> subst hne hne' <;>
            obtain rfl := not_eq_of_ne hbb
          · cases b <;> simp [pole, flipZ]
          · cases b <;> simp [pole, side]
      · obtain ⟨w, hw, hwx, e⟩ := exists_carry_of_ne_pole hf he hτ hp hne hu (S := S)
        obtain ⟨w', hw', hwx', e'⟩ :=
          exists_carry_of_ne_pole hf he hτ hp' (mt hpole.2 hne) hu' (S := S)
        rw [e, e'] at h
        obtain rfl := S.injOn_carry hw hw' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hwx.symm.trans hwx')
        have hm := (bandFold_mem hr hr1.le hp hne hu).1
        have hm' := (bandFold_mem hr hr1.le hp' (mt hpole.2 hne) hu').1
        have hq := hf.injOn hm hm' h1
        refine (bandFold_eq_iff hr hr1.le hp hne hp' (mt hpole.2 hne) hu hu').1 (Prod.ext hq ?_)
        refine mul_right_cancel₀
          (Real.sqrt_pos.2 (D.height_pos (hf.interior ⟨_, hm, rfl⟩))).ne' ?_
        simpa only [regionPoint, hq] using h2
    obtain ⟨huu, ⟨rfl, rfl⟩ | ⟨hbb, rfl, h1, hside⟩⟩ := key
    · exact Or.inl (he'.injective (heq.trans ((congrArg (fun v => (Y.cap b p,
        v * √(D'.height (Y.cap b p)))) huu).trans heq'.symm)))
    · obtain rfl := not_eq_of_ne hbb
      exact Or.inr ⟨b, p, u, ⟨hp.1, hside⟩, h1, heq, huu ▸ heq'⟩
  · exact absurd h (hsep hp hz hx' hz')
  · exact absurd h.symm (hsep hp' hz' hx hz)
  · obtain ⟨w, hw, hwx, e⟩ := exists_carry_of_rest hf he hτ hh he' (S := S)
      (fun h => hx (image_mono (equatorialAnnulus_mono (by linarith)) h)) hz
    obtain ⟨w', hw', hwx', e'⟩ := exists_carry_of_rest hf he hτ hh he' (S := S)
      (fun h => hx' (image_mono (equatorialAnnulus_mono (by linarith)) h)) hz'
    rw [e, e'] at h
    obtain rfl := S.injOn_carry hw hw' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hwx.symm.trans hwx')
    exact Or.inl (he'.injective (Prod.ext (hz.trans ((congrArg Y.rest h1).trans hz'.symm)) h2))

omit hh he' he hτ in
/-- Opposite points of two caps at one end have one image. -/
theorem foldGlue_eq_of_opposite {u : ℝ} (hp : p ∈ hemisphere b) (hu : |u| = 1)
    (h : eY z = (Y.cap b p, u * √(D'.height (Y.cap b p))))
    (h' : eY z' = (Y.cap (!b) (flipZ p), u * √(D'.height (Y.cap (!b) (flipZ p))))) :
    foldGlue Y D D' eX S eY z = foldGlue Y D D' eX S eY z' := by
  have hc := mem_sphereCap_of_hemisphere hf hp
  have hc' := mem_sphereCap_of_hemisphere hf (flipZ_mem_hemisphere hp)
  have huI : u ∈ Icc (-1 : ℝ) 1 := abs_le.1 hu.le
  rw [foldGlue_of_cap hc (by rw [h]), foldGlue_of_cap hc' (by rw [h']), levelOf_cap hc h,
    levelOf_cap hc' h']
  by_cases hne : p = pole b
  · subst hne
    have hfl : flipZ (pole b) = pole (!b) := by cases b <;> simp [pole, flipZ]
    rw [columnMap, if_pos rfl, columnMap, if_pos hfl,
      (axisTurn_eq_iff (b := b) (b' := !b) huI huI).2 ⟨rfl, Or.inr hu⟩]
  · have hne' : flipZ p ≠ pole (!b) := fun e => hne (by
      have h2 := congrArg flipZ e
      cases b <;> simpa [pole, flipZ] using h2)
    rw [columnMap, if_neg hne, columnMap, if_neg hne',
      (bandFold_eq_iff hf.width.1 hf.width.2.le hc hne hc' hne' huI huI).2
        ⟨rfl, Or.inr ⟨by cases b <;> simp, rfl, hu, hp.2⟩⟩]

end Cases

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
  {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

include he' in
/-- Opposite points of two caps at one end are identified by the handle. -/
theorem exists_identified (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue) {u : ℝ}
    (hp : p ∈ hemisphere b) (hu : |u| = 1)
    (h : eY z = (Y.cap b p, u * √(D'.height (Y.cap b p))))
    (h' : eY z' = (Y.cap (!b) (flipZ p), u * √(D'.height (Y.cap (!b) (flipZ p))))) :
    ∃ s s', P.Identified s s' ∧ W'.outEnd s = z ∧ W'.outEnd s' = z' := by
  obtain ⟨h2, hcap, -⟩ := hH
  have key : ∀ {p : ℝ × ℝ × ℝ} {z z' : W'.carrier}, p ∈ hemisphere true →
      eY z = (Y.cap true p, u * √(D'.height (Y.cap true p))) →
      eY z' = (Y.cap false (flipZ p), u * √(D'.height (Y.cap false (flipZ p)))) →
      ∃ n, ∃ q ∈ hemisphere true, W'.outEnd (P.cap n true q) = z ∧
        W'.outEnd (P.cap n false (flipZ q)) = z' := by
    intro p z z' hp h h'
    have hp' : flipZ p ∈ hemisphere false := flipZ_mem_hemisphere hp
    rcases (abs_eq (zero_le_one (α := ℝ))).1 hu with rfl | rfl
    · exact ⟨_, p, hp, he'.injective ((he'.outEnd _).trans ((hcap true p hp).1.trans
        (by rw [h, one_mul]))), he'.injective ((he'.outEnd _).trans ((hcap false _ hp').1.trans
        (by rw [h', one_mul])))⟩
    · set q : ℝ × ℝ × ℝ := (p.1, -p.2.1, p.2.2) with hq
      have hqm : q ∈ hemisphere true := ⟨by
        show p.1 ^ 2 + (-p.2.1) ^ 2 + p.2.2 ^ 2 = 1
        rw [neg_sq]
        exact hp.1, hp.2⟩
      refine ⟨_, q, hqm, he'.injective ((he'.outEnd _).trans ((hcap true q hqm).2.trans ?_)),
        he'.injective ((he'.outEnd _).trans
          ((hcap false _ (flipZ_mem_hemisphere hqm)).2.trans ?_))⟩
      · rw [h]
        simp [hq]
      · rw [h']
        simp [hq, flipZ]
  cases b
  · have hf2 : flipZ (flipZ p) = p := by simp [flipZ]
    obtain ⟨n, q, hq, e1, e2⟩ := key (flipZ_mem_hemisphere hp) (z := z') (z' := z) h'
      (by rw [hf2]; exact h)
    exact ⟨_, _, ⟨n, q, hq, Or.inr ⟨rfl, rfl⟩⟩, e2, e1⟩
  · obtain ⟨n, q, hq, e1, e2⟩ := key hp h h'
    exact ⟨_, _, ⟨n, q, hq, Or.inl ⟨rfl, rfl⟩⟩, e1, e2⟩

include hf he hτ hh he' in
/-- **The map identifies exactly the points that the handle identifies.** -/
theorem foldGlue_eq_iff (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue) :
    foldGlue Y D D' eX S eY z = foldGlue Y D D' eX S eY z' ↔
      z = z' ∨ ∃ s s', P.Identified s s' ∧ W'.outEnd s = z ∧ W'.outEnd s' = z' := by
  constructor
  · intro h
    rcases eq_or_of_foldGlue_eq hf he hτ hh he' h with h | ⟨b, p, u, hp, hu, e, e'⟩
    · exact Or.inl h
    · exact Or.inr (exists_identified he' hH hp hu e e')
  · rintro (rfl | ⟨s, s', ⟨n, p, hp, hss⟩, rfl, rfl⟩)
    · rfl
    obtain ⟨h2, hcap, -⟩ := hH
    have key : foldGlue Y D D' eX S eY (W'.outEnd (P.cap n true p)) =
        foldGlue Y D D' eX S eY (W'.outEnd (P.cap n false (flipZ p))) := by
      have hp' := flipZ_mem_hemisphere hp
      obtain ⟨n, rfl⟩ : ∃ n' : Fin 2, Fin.cast h2.symm n' = n := ⟨Fin.cast h2 n, by simp⟩
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · refine foldGlue_eq_of_opposite hf hp (u := 1) abs_one ?_ ?_
        · rw [he'.outEnd, (hcap true p hp).1, one_mul]
        · rw [he'.outEnd, (hcap false _ hp').1, one_mul, Bool.not_true]
      · refine foldGlue_eq_of_opposite hf (b := true) (p := (p.1, -p.2.1, p.2.2))
          ⟨?_, hp.2⟩ (u := -1) (by simp) ?_ ?_
        · show p.1 ^ 2 + (-p.2.1) ^ 2 + p.2.2 ^ 2 = 1
          rw [neg_sq]
          exact hp.1
        · rw [he'.outEnd, (hcap true p hp).2, neg_one_mul]
        · rw [he'.outEnd, (hcap false _ hp').2, neg_one_mul]
          rfl
    rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [key, key.symm]

omit [RightRigidCategory C] in
/-- The end of a surgery is the carried end. -/
theorem outEnd_eq_carry (t : D.surface.surface.carrier) :
    S.manifold.outEnd t = S.carry (W.outEnd t) := by
  have h0 : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
    Manifold.halfLine_ext (by simp [Manifold.halfLineMk, Manifold.halfLineCoord]; rfl)
  show S.manifold.outCollar (Manifold.halfLineMk 0, t) =
    S.carry (W.outCollar (Manifold.halfLineMk 0, t))
  rw [S.outCollar_eq]
  show S.carry (W.outCollar (Canon.Manifold.shrinkCoord S.shrink (Manifold.halfLineMk 0), t)) = _
  rw [h0, Canon.Manifold.shrinkCoord_zero S.shrink_pos]

include hh in
/-- Over the rest the map of the handle keeps the point and the sheet. -/
theorem incl_glue_of_rest (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {s : D'.surface.surface.carrier} {x : X.carrier} (hs : s ∉ P.openCaps)
    (hx : x ∉ f '' equator) (hsx : (D'.incl s).1 = Y.rest x) :
    D.incl (glue s) = (x, (D'.incl s).2) := by
  obtain ⟨-, -, -, -, -, hgl⟩ := hH
  obtain ⟨g1, g2⟩ := hgl s hs x hx hsx
  refine Prod.ext g1 ?_
  have hsq : ∀ {Z : WorldSheet k A} (E : Double Z) (t : E.surface.surface.carrier),
      (E.incl t).2 ^ 2 = E.height (E.incl t).1 := fun E t =>
    (E.range_incl ▸ mem_range_self t : E.incl t ∈ {a : _ × ℝ | a.2 ^ 2 = E.height a.1})
  have hsqeq : (D.incl (glue s)).2 ^ 2 = (D'.incl s).2 ^ 2 := by
    rw [hsq, hsq, g1, hsx, hh x hx]
  rw [← sign_mul_abs (D.incl (glue s)).2, ← sign_mul_abs (D'.incl s).2,
    (sq_eq_sq_iff_abs_eq_abs _ _).1 hsqeq, g2]

include hf he hτ hh he' in
/-- **On the rest of the end the map is the map of the handle.** -/
theorem foldGlue_outEnd (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {s : D'.surface.surface.carrier} (hs : s ∉ P.openCaps) :
    foldGlue Y D D' eX S eY (W'.outEnd s) = S.manifold.outEnd (glue s) := by
  obtain ⟨hr, hr1⟩ := hf.width
  have hH' := hH
  obtain ⟨h2, hcap, -, -, hgc, -⟩ := hH
  -- over the rest, off the circle
  have hR : ∀ {s : D'.surface.surface.carrier} {x : X.carrier}, s ∉ P.openCaps →
      x ∉ f '' equator → (D'.incl s).1 = Y.rest x →
      foldGlue Y D D' eX S eY (W'.outEnd s) = S.manifold.outEnd (glue s) := by
    intro s x hs hx hsx
    have hsq : ∀ {Z : WorldSheet k A} (E : Double Z) (t : E.surface.surface.carrier),
        (E.incl t).2 ^ 2 = E.height (E.incl t).1 := fun E t =>
      (E.range_incl ▸ mem_range_self t : E.incl t ∈ {a : _ × ℝ | a.2 ^ 2 = E.height a.1})
    rw [outEnd_eq_carry, ← liftCarry_apply he, he.outEnd, incl_glue_of_rest hh hH' hs hx hsx]
    by_cases hx8 : x ∈ f '' equatorialAnnulus (r / 8)
    · obtain ⟨p, hp, rfl⟩ := hx8
      have hz : p.2.2 ≠ 0 := fun e => hx ⟨p, ⟨hp.1, e⟩, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, side b * p.2.2 < 0 := by
        rcases hz.lt_or_gt with h | h
        exacts [⟨true, by simpa [side] using h⟩, ⟨false, by simpa [side] using h⟩]
      have hpc : p ∈ sphereCap r b := ⟨hp.1, by
        have := (abs_lt.1 ((abs_side_mul' b p.2.2).trans_lt hp.2)).1
        linarith⟩
      have hcapeq : (eY (W'.outEnd s)).1 = Y.cap b p := by
        rw [he'.outEnd, hsx, (Y.overlap _ hx b p hpc).2 ⟨hb, rfl⟩]
      have hne : p ≠ pole b := fun e => by
        subst e
        cases b <;> simp [pole, side] at hb <;> linarith
      have hlev : |levelOf Y D' (eY (W'.outEnd s))| = 1 := by
        rw [levelOf, hcapeq, abs_div, abs_of_pos (sqrt_height_cap_pos hpc), he'.outEnd,
          ← Real.sqrt_sq_eq_abs, hsq, ← hcapeq, he'.outEnd]
        exact div_self (by rw [← he'.outEnd s, hcapeq]; exact (sqrt_height_cap_pos hpc).ne')
      rw [foldGlue_of_cap hpc hcapeq, columnMap, if_neg hne,
        bandFold_of_abs_eq_one hr hr1.le hpc hb.le hlev, regionPoint, levelOf, he'.outEnd, hsx,
        hh _ hx]
      congr 2
      exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (D.height_pos
        (hf.interior ⟨p, equatorialAnnulus_mono (by linarith) hp, rfl⟩))).ne'
    · rw [foldGlue_of_rest hf hh hx8 (by rw [he'.outEnd, hsx]), he'.outEnd]
  rcases Y.cover (D'.incl s).1 with ⟨x, hx, hsx⟩ | ⟨b, p, hp, hsp⟩
  · exact hR hs hx hsx.symm
  by_cases hneg : side b * p.2.2 < 0
  · have hann : p ∈ equatorialAnnulus r := ⟨hp.1, by
      rw [← abs_side_mul' b]
      exact abs_lt.2 ⟨hp.2, hneg.trans hr⟩⟩
    have hx : f p ∉ f '' equator := fun ⟨q, hq, e⟩ => by
      obtain rfl := hf.injOn (equator_subset_equatorialAnnulus hr hq) hann e
      simp [hq.2] at hneg
    exact hR hs hx (hsp.symm.trans ((Y.overlap _ hx b p hp).2 ⟨hneg, rfl⟩).symm)
  -- a rim: the limit from the rest
  have hph : p ∈ hemisphere b := ⟨hp.1, not_lt.1 hneg⟩
  obtain ⟨β, hβ⟩ : ∃ β, 0 < side β * (D'.incl s).2 := by
    have hne : (D'.incl s).2 ≠ 0 := fun h0 => by
      have h1 := (D'.range_incl ▸ mem_range_self s :
        D'.incl s ∈ {a : Y.sheet.carrier × ℝ | a.2 ^ 2 = D'.height a.1})
      rw [mem_ofPred_eq, h0, ← hsp] at h1
      have := D'.height_pos (Y.cap_positive b p hp).1
      norm_num at h1
      linarith
    rcases hne.lt_or_gt with h | h
    exacts [⟨false, by simpa [side] using h⟩, ⟨true, by simpa [side] using h⟩]
  have hs' : D'.sheetLift β (Y.cap b p) = s := by rw [hsp]; exact (D'.eq_sheetLift hβ).symm
  have hz : p.2.2 = 0 := by
    by_contra hz
    refine hs ?_
    simp only [ArcPairs.openCaps, mem_iUnion, mem_image, mem_ofPred_eq]
    have hm : (p.1, -p.2.1, p.2.2) ∈ hemisphere b := ⟨by
      show p.1 ^ 2 + (-p.2.1) ^ 2 + p.2.2 ^ 2 = 1
      rw [neg_sq]
      exact hph.1, hph.2⟩
    cases β
    · exact ⟨_, b, _, ⟨hm, hz⟩, D'.injective_incl ((hcap b _ hm).2.trans (by
        rw [← hs', D'.incl_sheetLift]
        simp [side]))⟩
    · exact ⟨_, b, p, ⟨hph, hz⟩, D'.injective_incl ((hcap b p hph).1.trans (by
        rw [← hs', D'.incl_sheetLift]
        simp [side]))⟩
  set γ : ℝ → ℝ × ℝ × ℝ := fun t => slideTo p (-side b * t) with hγ
  have hγ0 : γ 0 = p := by
    rw [hγ]
    show slideTo p (-side b * 0) = p
    rw [mul_zero, ← hz]
    exact slideTo_self (by rw [hz]; norm_num)
  have hγc : ContinuousAt γ 0 :=
    ((contDiffAt_slideTo (q := (p, -side b * 0)) (by simp [hz]) (by simp)).continuousAt).comp
      (f := fun t : ℝ => (p, -side b * t)) (by fun_prop)
  obtain ⟨O, hO, hsub, hOs⟩ := Y.cap_smooth b
  set c : ℝ → D'.surface.surface.carrier := fun t => D'.sheetLift β (Y.cap b (γ t))
  have hcc : Tendsto c (𝓝[>] 0) (𝓝 s) := by
    have h1 : ContinuousAt (fun t => Y.cap b (γ t)) 0 :=
      (hOs.continuousOn.continuousAt (hO.mem_nhds (hsub (hγ0.symm ▸ hp)))).comp hγc
    have h2 : ContinuousAt c 0 := (D'.continuous_sheetLift β).continuousAt.comp h1
    have e : c 0 = s := by simp only [c, hγ0, hs']
    exact e ▸ h2.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∉ P.openCaps ∧
      foldGlue Y D D' eX S eY (W'.outEnd (c t)) = S.manifold.outEnd (glue (c t)) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have hside : side b * (γ t).2.2 = -t := by
      show side b * (-side b * t) = -t
      rw [neg_mul, mul_neg, ← mul_assoc, side_mul_side, one_mul]
    have ht2 : (-side b * t) ^ 2 ≤ 1 := by
      rw [mul_pow, neg_sq, sq (side b), side_mul_side, one_mul]
      nlinarith [ht.1, ht.2]
    have hmem : γ t ∈ sphereCap r b :=
      ⟨slideTo_mem hp.1 (by simp [hz]) ht2, by rw [hside]; linarith [ht.2]⟩
    have hx : f (γ t) ∉ f '' equator := fun ⟨q, hq, e⟩ => by
      have hann : γ t ∈ equatorialAnnulus r := ⟨hmem.1, by
        rw [← abs_side_mul' b, hside, abs_neg, abs_of_pos ht.1]
        exact ht.2⟩
      obtain rfl := hf.injOn (equator_subset_equatorialAnnulus hr hq) hann e
      rw [hq.2] at hside
      simp at hside
      linarith [ht.1]
    have hrest : (D'.incl (c t)).1 = Y.rest (f (γ t)) := by
      rw [show c t = D'.sheetLift β (Y.cap b (γ t)) from rfl, D'.incl_sheetLift]
      exact ((Y.overlap _ hx b _ hmem).2 ⟨by rw [hside]; linarith [ht.1], rfl⟩).symm
    have hoff : c t ∉ P.openCaps := by
      intro hmemO
      simp only [ArcPairs.openCaps, mem_iUnion, mem_image, mem_ofPred_eq] at hmemO
      obtain ⟨n, b', q, ⟨hq, -⟩, hqs⟩ := hmemO
      obtain ⟨n, rfl⟩ : ∃ n' : Fin 2, Fin.cast h2.symm n' = n := ⟨Fin.cast h2 n, by simp⟩
      have hqm : (q.1, -q.2.1, q.2.2) ∈ hemisphere b' := ⟨by
        show q.1 ^ 2 + (-q.2.1) ^ 2 + q.2.2 ^ 2 = 1
        rw [neg_sq]
        exact hq.1, hq.2⟩
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · rw [← hqs, (hcap b' q hq).1] at hrest
        exact absurd ((Y.overlap _ hx b' q (mem_sphereCap_of_hemisphere hf hq)).1 hrest.symm).1
          (not_lt.2 hq.2)
      · rw [← hqs, (hcap b' q hq).2] at hrest
        exact absurd ((Y.overlap _ hx b' _ (mem_sphereCap_of_hemisphere hf hqm)).1 hrest.symm).1
          (not_lt.2 hq.2)
    exact ⟨hoff, hR hoff hx hrest⟩
  refine tendsto_nhds_unique
    ((((continuous_foldGlue hf he hτ hh he').comp W'.outEnd.continuous).tendsto s).comp hcc) ?_
  refine (((S.manifold.outEnd.continuous.tendsto _).comp (hgc s hs)).comp
    (tendsto_nhdsWithin_iff.2 ⟨hcc, hev.mono fun t h => h.1⟩)).congr' ?_
  exact hev.mono fun t h => h.2.symm

end DefectTQFT.FRS.CircleColumn

end
