/-
The model handlebody squeezed onto the holed rectangle along the reference chart.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.QuadStretch
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.RimSquash
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.SlotOpening
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.SlotSqueeze
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.SlamBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Rounded

/-!
# Squeezing the model handlebody

The chart of the reference region at height zero, after a squash at the rims and followed by the
opening of the slits, a stretch and a squeeze onto the box of the slots, is read in space with the
time upright.  It carries the model handlebody over the inside of the holed rectangle, keeping
the upright segments, and its open thickening onto a set containing that rectangle.

## Main definitions

* `FieldTheoryResults.Orbifold.IsModelSqueeze g K L Θ`: a map that is such a composite over the level `L`.

## Main results

* `FieldTheoryResults.Orbifold.exists_modelSqueeze`: the map.
-/

open Set Function Filter Topology
open scoped ContDiff
open Canon.HandlebodyProfile (rounded edge factor)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (frame norm_frame)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {K : ℝ × ℝ × ℝ → ℂ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {h₀ : 1 + g ≤ g + 2}

/-- The straight point of a point of the disc, squashed at the rims, moved back by one. -/
def squashedPoint (K : ℝ × ℝ × ℝ → ℂ) (M : ℝ → ℂ → ℂ) (τ : ℝ) (u : ℂ) : ℂ :=
  K ((M τ u).re, (M τ u).im, 0) - 1

/-- **A squeeze along the chart `K` over the level `L`**: there are families of squashes and of
squeezes from the identity such that over that level the map is the last squeeze after the opened
squashed straight point, upright in time. -/
def IsModelSqueeze (g : ℕ) (K : ℝ × ℝ × ℝ → ℂ) (L : ℝ)
    (Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ M G : ℝ → ℂ → ℂ, IsPlaneFamily M ∧ (∀ u, M 0 u = u) ∧
    (∀ τ u, 0 < planeProfile g (u.re, u.im) → 0 < planeProfile g ((M τ u).re, (M τ u).im)) ∧
    IsPlaneFamily G ∧ (∀ z, G 0 z = z) ∧
    (∀ τ z, ∀ k < g, ‖z - (k : ℂ)‖ ≤ 1 / 20 → G τ z = z) ∧
    (∀ u : ℂ, L ≤ planeProfile g (u.re, u.im) →
      (∀ τ, ∃ y ∈ slotBox g, G τ (openSlots g (squashedPoint K M 1 u)) ∈
        segment ℝ (openSlots g (squashedPoint K M 1 u)) y) ∧
      G 1 (openSlots g (squashedPoint K M 1 u)) ∈ slotBox g ∧
        ∀ k < g, 1 / 4 < ‖G 1 (openSlots g (squashedPoint K M 1 u)) - (k : ℂ)‖) ∧
    ∀ q, L ≤ rounded g q →
      Θ q = plate (fun u => G 1 (openSlots g (squashedPoint K M 1 u))) q

/-- The disc over a level. -/
theorem isCompact_discLevel (g : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    IsCompact {u : ℂ | L ≤ planeProfile g (u.re, u.im)} := by
  refine ((isCompact_closedRounded (g := g)).image (f := fun p : ℝ × ℝ × ℝ =>
    Complex.equivRealProdCLM.symm (p.1, p.2.1)) (by fun_prop)).of_isClosed_subset ?_ fun u hu => ?_
  · exact isClosed_le continuous_const
      ((Canon.HandlebodyProfile.contDiff_profile g).continuous.comp (by fun_prop))
  · refine ⟨(u.re, u.im, 0), ?_, Complex.ext (by simp) (by simp)⟩
    show (0 : ℝ) ^ 2 ≤ planeProfile g (u.re, u.im)
    rw [zero_pow two_ne_zero]
    exact hL.trans hu

/-- The straight point of a point of the disc is inside the reference domain. -/
theorem chart_mem_referenceDomain (hK : IsRegionChart h₀ δ K) {u : ℂ}
    (hu : 0 < planeProfile g (u.re, u.im)) : K (u.re, u.im, 0) - 1 ∈ referenceDomain g := by
  have hp : ((u.re, u.im, 0) : ℝ × ℝ × ℝ) ∈ openRounded g := by
    show (0 : ℝ) ^ 2 < planeProfile g (u.re, u.im)
    rwa [zero_pow two_ne_zero]
  obtain ⟨x, q, e, hlt⟩ := (hK.image_inside ▸ mem_image_of_mem _ hp :
    (K (u.re, u.im, 0), (0 : ℝ)) ∈ {z : ℂ × ℝ | _})
  have := (hK.profile_pos_iff x q).1 ((sq_nonneg _).trans_lt hlt)
  rw [e] at this
  rwa [regionInside_reference] at this

/-- Every point of the reference domain is the straight point of a point of the disc. -/
theorem exists_chart_eq (hK : IsRegionChart h₀ δ K) {z : ℂ} (hz : z ∈ referenceDomain g) :
    ∃ u : ℂ, 0 < planeProfile g (u.re, u.im) ∧ K (u.re, u.im, 0) - 1 = z := by
  have hin : z + 1 ∈ regionInside h₀ := by
    show z + 1 ∈ regionInside (reference_le g)
    rw [regionInside_reference, mem_ofPred_eq, add_sub_cancel_right]
    exact hz
  rw [hK.inside_eq_image] at hin
  obtain ⟨x, q, e, hpos⟩ := hin
  obtain ⟨⟨a, b, c⟩, hp, he⟩ : ((z + 1, (0 : ℝ)) : ℂ × ℝ) ∈
      (fun p => (K p, p.2.2)) '' openRounded g := by
    rw [hK.image_inside]
    exact ⟨x, q, e, by simpa using hpos⟩
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj he
  refine ⟨⟨a, b⟩, (sq_nonneg (0 : ℝ)).trans_lt hp, ?_⟩
  simp only
  rw [e₁, add_sub_cancel_right]

/-- The points of the reference domain are off the slits. -/
theorem referenceDomain_subset_offSlits : referenceDomain g ⊆ offSlits g :=
  fun _ hz => hz.2

/-- The inner box of the slots is inside the reference quadrilateral. -/
theorem slotInner_gauge {z : ℂ} (hz : z ∈ slotInner g) :
    |quadAcross g z| + |quadUp g z| < 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  obtain ⟨hA, hA'⟩ := quadSide_re_im g
  have hA0 := quadSide_re_pos g
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hend : slotEnd g ≤ g - 1 / 2 ∨ slotEnd g = -3 / 10 := by
    rcases max_choice ((g : ℝ) - 1 / 2) (-3 / 10) with e | e
    exacts [Or.inl e.le, Or.inr e]
  have hx : |z.re - regionMiddle g| ≤ (quadSide g).re - 1 / 20 := by
    rw [abs_le, regionMiddle, hA]
    rcases hend with e | e <;> constructor <;> linarith
  have ha : |quadAcross g z| * (quadSide g).re ≤ (quadSide g).re - 1 / 20 := by
    rw [quadAcross, abs_div, abs_of_pos hA0, div_mul_cancel₀ _ hA0.ne']
    exact hx
  have ha1 : |quadAcross g z| ≤ 1 := by
    rw [← mul_le_mul_iff_of_pos_right hA0]
    linarith
  have hu : |quadUp g z| * quadHeight g ≤ 1 := by
    rw [quadUp, abs_div, abs_of_pos (quadHeight_pos g), div_mul_cancel₀ _ (quadHeight_pos g).ne']
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, hA', abs_neg, abs_of_pos (show (0 : ℝ) < 10 / 10001 by norm_num)]
    have hi : |z.im| ≤ 9 / 20 := abs_le.2 ⟨by linarith, h4⟩
    linarith [mul_le_mul_of_nonneg_right ha1 (show (0 : ℝ) ≤ 10 / 10001 by norm_num)]
  have hu' : |quadUp g z| * (quadSide g).re < 1 / 20 := by
    rw [quadHeight_eq] at hu
    rw [hA]
    nlinarith [abs_nonneg (quadUp g z)]
  rw [← mul_lt_mul_iff_of_pos_right hA0]
  linarith

/-- The points of the slits are in the inner box. -/
theorem mem_slotInner_of_slit {z : ℂ} {k : Fin g} (h0 : (frame (slots g k) z).im = 0)
    (hle : |(frame (slots g k) z).re| ≤ 1 / 20) : z ∈ slotInner g := by
  refine mem_slotInner_of_near k.isLt ?_
  rw [show ((k : ℕ) : ℂ) = slots g k from rfl, ← norm_frame]
  conv_lhs => rw [← Complex.re_add_im (frame (slots g k) z), h0]
  simp
  linarith

/-- The thickened rectangle of the inner box without boxes about the slots is away from them. -/
theorem two_fifths_le_of_box {z : ℂ} {k : ℕ} (hz : 81 / 200 < |z.im| ∨ 81 / 200 < |z.re - k|) :
    2 / 5 ≤ ‖z - (k : ℂ)‖ := by
  rcases hz with h | h
  · exact le_trans (by simp; linarith) (Complex.abs_im_le_norm _)
  · exact le_trans (by simp; linarith) (Complex.abs_re_le_norm _)

/-- **Squeezing the model handlebody.** -/
theorem exists_modelSqueeze (hK : IsRegionChart h₀ δ K) (hδ : IsRegionPattern g δ) {L : ℝ}
    (hL : 0 < L) (hLe : L < edge) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ∞ Θ {q | 0 < rounded g q} ∧ InjOn Θ {q | 0 < rounded g q} ∧
        (∀ q, 0 < rounded g q → 0 < (fderiv ℝ Θ q).det) ∧
      (∀ s q, scaleNormal s (Θ q) = Θ !₂[q 0, q 1, s * q 2]) ∧
      (∀ q, L ≤ rounded g q →
        Θ q 0 ∈ Ioo (-1 / 2 : ℝ) (((max g 1 : ℕ) : ℝ) - 1 / 2) ∧
          Θ q 2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
          ∀ i : Fin (max g 1), 1 / 16 < (Θ q 0 - (i : ℕ)) ^ 2 + (Θ q 2) ^ 2) ∧
      holedRect (max g 1) ⊆ Θ '' {q | 0 < rounded g q} ∧
      (∃ δ X₀ X₁ Y₀ Y₁ r₁ r₂ : ℝ, 0 < δ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₂ < 1 / 2 ∧
        -1 ≤ X₀ ∧ X₀ < X₁ ∧ X₁ ≤ g ∧ -1 ≤ Y₀ ∧ Y₀ < -r₁ ∧ r₁ < Y₁ ∧ Y₁ ≤ 1 ∧
        (∀ j : Fin g, X₀ < (j : ℕ) - r₂ ∧ (j : ℕ) + r₂ < X₁) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), x 1 ∈ Ioo (-δ) δ → x 0 ∈ Ioo X₀ X₁ → x 2 ∈ Ioo Y₀ Y₁ →
          (∀ j : Fin g, r₁ < |x 2| ∨ r₂ < |x 0 - (j : ℕ)|) →
          x ∈ Θ '' {q | L < rounded g q}) ∧
      IsModelSqueeze g K L Θ := by
  set P : Set ℂ := {u | 0 < planeProfile g (u.re, u.im)}
  have hPo : IsOpen P := isOpen_lt continuous_const
    ((Canon.HandlebodyProfile.contDiff_profile g).continuous.comp (by fun_prop))
  have hin : ∀ u ∈ P, ((u.re, u.im, 0) : ℝ × ℝ × ℝ) ∈ openRounded g := fun u hu => by
    show (0 : ℝ) ^ 2 < planeProfile g (u.re, u.im)
    rw [zero_pow two_ne_zero]
    exact hu
  -- the part of the disc over the inner box, away from the slots
  set Z : Set ℂ := slotInner g ∩ {z | ∀ k < g, 2 / 5 ≤ ‖z - (k : ℂ)‖}
  have hbox : IsCompact (slotInner g) := isCompact_Icc.reProdIm isCompact_Icc
  have hZ : IsClosed Z := hbox.isClosed.inter (by
    simp only [ofPred_forall]
    exact isClosed_biInter fun k _ => isClosed_le continuous_const (by fun_prop))
  have hZP : ∀ u : ℂ, 0 ≤ planeProfile g (u.re, u.im) → K (u.re, u.im, 0) - 1 ∈ Z → u ∈ P := by
    intro u hu hz
    refine lt_of_le_of_ne hu fun e => ?_
    obtain ⟨x, hx⟩ := mem_iUnion.1
      (show (u.re, u.im) ∈ ⋃ x, range (δ x) by rw [hδ.cover]; exact hu)
    obtain ⟨q, hq⟩ := hx
    have hb := hK.boundary x q 0 (by rw [hq, ← e]; simp)
    rw [hq] at hb
    have hnot : regionPoint h₀ x q ∉ regionInside h₀ := fun h => by
      have := (hK.profile_pos_iff x q).2 h
      rw [hq, ← e] at this
      exact lt_irrefl _ this
    refine hnot ?_
    show regionPoint h₀ x q ∈ regionInside (reference_le g)
    rw [regionInside_reference, ← hb]
    exact ⟨slotInner_gauge hz.1,
      mem_offSlits_of_far fun k hk => lt_of_lt_of_le (by norm_num) (hz.2 k hk)⟩
  set R : Set ℂ := {u | 0 ≤ planeProfile g (u.re, u.im) ∧ K (u.re, u.im, 0) - 1 ∈ Z}
  have hR : IsCompact R := by
    have hd := isCompact_discLevel g le_rfl
    refine hd.of_isClosed_subset ?_ fun u hu => hu.1
    have hc : ContinuousOn (fun u : ℂ => K (u.re, u.im, 0) - 1)
        {u : ℂ | 0 ≤ planeProfile g (u.re, u.im)} :=
      (hK.continuousOn.comp (f := fun u : ℂ => ((u.re, u.im, 0) : ℝ × ℝ × ℝ))
        (by fun_prop) fun u hu => by
          show (0 : ℝ) ^ 2 ≤ planeProfile g (u.re, u.im)
          rwa [zero_pow two_ne_zero]).sub continuousOn_const
    exact hc.preimage_isClosed_of_isClosed hd.isClosed hZ
  obtain ⟨e, he, heR⟩ : ∃ e > 0, ∀ u ∈ R, ∀ k, e ≤ factor g k (rimPoint u) := by
    have h : ∀ k, ∃ a > 0, ∀ u ∈ R, a ≤ factor g k (rimPoint u) := fun k => by
      obtain ⟨a, ha, ha'⟩ := hR.exists_forall_le' (f := fun u => factor g k (rimPoint u))
        (a := (0 : ℝ)) ((Canon.HandlebodyProfile.contDiff_factor g k).continuous.comp
          (by unfold rimPoint; fun_prop)).continuousOn
        fun u hu => Canon.HandlebodyProfile.profile_pos_iff.1 (hZP u hu.1 hu.2) k
      exact ⟨a, ha, fun u hu => ha' u hu⟩
    choose a ha ha' using h
    exact ⟨Finset.univ.inf' Finset.univ_nonempty a, (Finset.lt_inf'_iff _).2 fun k _ => ha k,
      fun u hu k => (Finset.inf'_le _ (Finset.mem_univ k)).trans (ha' k u hu)⟩
  obtain ⟨M, hM, hM0, hMP, hMon, η, hη, hMe⟩ := exists_rimSquash g he hLe
  set z₁ : ℂ → ℂ := squashedPoint K M 1
  have hz₁ : ∀ u ∈ P, z₁ u ∈ referenceDomain g := fun u hu =>
    chart_mem_referenceDomain hK (hMP 1 u hu)
  have hzs : ∀ u ∈ P, ContDiffAt ℝ ∞ z₁ u := fun u hu => by
    have hK' := hK.contDiffOn.contDiffAt ((isOpen_openRounded g).mem_nhds (hin _ (hMP 1 u hu)))
    exact (hK'.comp u (((Complex.reCLM.contDiff.comp (hM.contDiff_apply 1)).prodMk
      ((Complex.imCLM.contDiff.comp (hM.contDiff_apply 1)).prodMk contDiff_const)).contDiffAt)).sub
        contDiffAt_const
  set C : Set ℂ := {u | L ≤ planeProfile g (u.re, u.im)}
  have hCP : C ⊆ P := fun u hu => lt_of_lt_of_le hL hu
  -- the stretch fixes the level and the inner box
  have hquad : ContinuousOn (fun u => |quadAcross g (z₁ u)| + |quadUp g (z₁ u)|) C := fun u hu =>
    ((continuous_quad g).continuousAt.comp (hzs u (hCP hu)).continuousAt).continuousWithinAt
  obtain ⟨θ, hθ1, hθC, hθI⟩ : ∃ θ < 1, (∀ u ∈ C, |quadAcross g (z₁ u)| + |quadUp g (z₁ u)| ≤ θ) ∧
      ∀ z ∈ slotInner g, |quadAcross g z| + |quadUp g z| ≤ θ := by
    obtain ⟨a, ha, ha'⟩ := (isCompact_discLevel g hL.le).exists_forall_le'
      hquad.neg (a := -1) fun u hu => neg_lt_neg (hz₁ u (hCP hu)).1
    obtain ⟨b, hb, hb'⟩ := hbox.exists_forall_le'
      (continuous_quad g).neg.continuousOn (a := -1) fun z hz => neg_lt_neg (slotInner_gauge hz)
    refine ⟨max (-a) (-b), max_lt (by linarith) (by linarith), fun u hu => ?_, fun z hz => ?_⟩
    · exact le_max_of_le_left (le_neg.1 (ha' u hu))
    · exact le_max_of_le_right (le_neg.1 (hb' z hz))
  -- the squeeze
  have hT : IsCompact ((openSlots g ∘ z₁) '' C) :=
    (isCompact_discLevel g hL.le).image_of_continuousOn
    fun u hu => ((openSlots_spec
      (referenceDomain_subset_offSlits (hz₁ u (hCP hu)))).1.continuousAt.comp
      (hzs u (hCP hu)).continuousAt).continuousWithinAt
  obtain ⟨G, hG, hG0, hGfix, hGseg, hGone, hGin, B, hGon⟩ := exists_slotSqueeze g hT
    (by
      rintro _ ⟨u, hu, rfl⟩ k hk
      exact (openSlots_spec (referenceDomain_subset_offSlits (hz₁ u (hCP hu)))).2.2.2 k hk)
  obtain ⟨S, hS, hSinj, hSdet, hSid, hSon⟩ := exists_quadStretch g hθ1 (|B| + 1)
  have hSoff : ∀ x ∈ offSlits g, S x ∈ offSlits g := by
    intro x hx k h0
    by_contra hle
    push Not at hle
    have hfix : S (S x) = S x := hSid _ (hθI _ (mem_slotInner_of_slit h0 hle))
    rw [hSinj hfix] at h0 hle
    exact hle.not_gt (hx k h0)
  set W : ℂ → ℂ := fun u => G 1 (openSlots g (S (z₁ u)))
  have hW : ∀ u ∈ P, ContDiffAt ℝ ∞ W u ∧ 0 < (fderiv ℝ W u).det := by
    intro u hu
    obtain ⟨hp, hpd, -⟩ := openSlots_spec (hSoff _ (referenceDomain_subset_offSlits (hz₁ u hu)))
    have hc : ContDiffAt ℝ ∞ (openSlots g ∘ S ∘ z₁) u :=
      hp.comp u (hS.contDiffAt.comp u (hzs u hu))
    refine ⟨(hG.contDiff_apply 1).contDiffAt.comp u hc, ?_⟩
    have hd := ((((hG.contDiff_apply 1).differentiable (by simp) _).hasFDerivAt.comp u
      ((hp.differentiableAt (by simp)).hasFDerivAt.comp u
        ((hS.differentiable (by simp) _).hasFDerivAt.comp u
          ((hzs u hu).differentiableAt (by simp)).hasFDerivAt))))
    rw [show fderiv ℝ W u = _ from hd.fderiv]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos (hG.det_pos 1 _) (mul_pos hpd (mul_pos (hSdet _) ?_))
    have hKd := ((hK.contDiffOn.contDiffAt ((isOpen_openRounded g).mem_nhds
      (hin _ (hMP 1 u hu)))).differentiableAt (by simp)).hasFDerivAt
    set ι' : ℂ →L[ℝ] ℝ × ℝ × ℝ := Complex.reCLM.prod (Complex.imCLM.prod 0)
    have hι : HasFDerivAt (fun v : ℂ => ((v.re, v.im, 0) : ℝ × ℝ × ℝ)) ι' (M 1 u) :=
      ι'.hasFDerivAt
    have hz := (((hKd.comp (M 1 u) hι).comp u
      ((hM.contDiff_apply 1).differentiable (by simp) u).hasFDerivAt)).sub_const (1 : ℂ)
    show 0 < (fderiv ℝ z₁ u).det
    rw [show fderiv ℝ z₁ u = _ from hz.fderiv]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos ?_ (hM.det_pos 1 u)
    have hx := hK.cross_pos _ (hin _ (hMP 1 u hu))
    show 0 < ((fderiv ℝ K _).comp ι').det
    rw [DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq]
    simp [ι'] at hx ⊢
    linarith
  set Θ := plate W
  have hUo : IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < rounded g q} :=
    isOpen_lt continuous_const (Canon.HandlebodyProfile.contDiff_rounded g).continuous
  have hPq : ∀ q : EuclideanSpace ℝ (Fin 3), 0 < rounded g q → (⟨q 0, q 1⟩ : ℂ) ∈ P :=
      fun q hq => by
    show 0 < planeProfile g (q 0, q 1)
    have := Canon.HandlebodyProfile.profile_pos_of_rounded_pos hq
    rwa [planeProfile, Canon.HandlebodyProfile.profile_congr (q' := q) (by simp [Skein.ofCoords3])
      (by simp [Skein.ofCoords3])]
  have hCq : ∀ q : EuclideanSpace ℝ (Fin 3), L ≤ rounded g q → (⟨q 0, q 1⟩ : ℂ) ∈ C :=
      fun q hq => by
    show L ≤ planeProfile g (q 0, q 1)
    rw [planeProfile, Canon.HandlebodyProfile.profile_congr (q' := q) (by simp [Skein.ofCoords3])
      (by simp [Skein.ofCoords3])]
    simp only [rounded] at hq
    linarith [sq_nonneg (q 2)]
  have hWC : ∀ u ∈ C, W u = G 1 (openSlots g (z₁ u)) := fun u hu => by
    simp only [W, hSid _ (hθC u hu)]
  have hWinj : InjOn W P := by
    intro u hu v hv h
    have h1 := injOn_openSlots (hSoff _ (referenceDomain_subset_offSlits (hz₁ u hu)))
      (hSoff _ (referenceDomain_subset_offSlits (hz₁ v hv))) (hG.injective 1 h)
    have h2 := hSinj h1
    simp only [z₁, squashedPoint, sub_left_inj] at h2
    have h3 := hK.injOn (hin _ (hMP 1 u hu)) (hin _ (hMP 1 v hv)) (Prod.ext h2 rfl)
    simp only [Prod.mk.injEq, and_true] at h3
    exact hM.injective 1 (Complex.ext h3.1 h3.2)
  refine ⟨Θ, fun q hq => ((contDiffAt_plate (hW _ (hPq q hq)).1)).contDiffWithinAt,
    fun q hq q' hq' h => ?_, fun q hq => ?_, scaleNormal_plate W, fun q hq => ?_,
    fun y hy => ?_, ?_, M, G, hM, hM0, hMP, hG, hG0, hGfix, fun u hu => ⟨fun τ =>
      hGseg _ (mem_image_of_mem _ hu) τ, hGone _ (mem_image_of_mem _ hu)⟩, fun q hq => ?_⟩
  · have h' := fun j : Fin 3 => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h
    have h0 := h' 0; have h1 := h' 1; have h2 := h' 2
    simp [Θ, plate] at h0 h1 h2
    have := hWinj (hPq q hq) (hPq q' hq') (Complex.ext h0 h2)
    simp only [Complex.mk.injEq] at this
    ext j
    fin_cases j <;> simp <;> [exact this.1; exact this.2; exact h1]
  · rw [det_fderiv_plate (hW _ (hPq q hq)).1]
    exact (hW _ (hPq q hq)).2
  · obtain ⟨hb, hf⟩ := hGone _ (mem_image_of_mem _ (hCq q hq))
    simp only [comp_apply, ← hWC _ (hCq q hq)] at hb hf
    obtain ⟨he1, he2, he3, -⟩ := slotEnd_bounds g
    obtain ⟨⟨a, b⟩, c, d⟩ := hb
    refine ⟨⟨a, lt_of_lt_of_le b he3⟩, ⟨c, d⟩, fun i => ?_⟩
    rcases lt_or_ge (i : ℕ) g with hi | hi
    · have := pow_lt_pow_left₀ (hf i hi) (by norm_num) two_ne_zero
      rw [Complex.sq_norm] at this
      simp [Θ, plate, Complex.normSq_apply] at this ⊢
      linarith
    · have h0 : (i : ℕ) = 0 ∧ g = 0 := by have := i.isLt; omega
      simp [Θ, plate, h0.1] at b ⊢
      have he : slotEnd g = -3 / 10 := by simp [slotEnd, h0.2]; norm_num
      rw [he] at b
      nlinarith [sq_nonneg (W ⟨q 0, q 1⟩).im]
  · obtain ⟨hy1, ⟨hy0, hy0'⟩, ⟨hy2, hy2'⟩, hh⟩ := hy
    have hm : ((max g 1 : ℕ) : ℝ) ≤ g + 1 := by
      exact_mod_cast max_le (Nat.le_succ g) (Nat.le_add_left 1 g)
    obtain ⟨z', hz'B, hz'⟩ := hGon ⟨y 0, y 2⟩ (abs_le.2
      ⟨by simp; linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)],
      by simp; linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩)
    have hfar : ∀ k < g, 1 / 20 < ‖z' - (k : ℂ)‖ := fun k hk => by
      by_contra hle
      push Not at hle
      have := hGfix 1 z' k hk hle
      rw [hz'] at this
      rw [← this] at hle
      have h16 := hh ⟨k, lt_of_lt_of_le hk (le_max_left g 1)⟩
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [Complex.sq_norm] at this
      simp [Complex.normSq_apply] at this h16
      nlinarith
    obtain ⟨hoff, hpush⟩ := closeSlots_spec hfar
    obtain ⟨x, hxq, hx⟩ := hSon (closeSlots g z') (by
      rcases closeSlots_eq_or (g := g) z' with e | ⟨k, -, h1, h2⟩
      · rw [e]; linarith [le_abs_self B]
      · have := norm_sub_le_norm_sub_add_norm_sub (closeSlots g z') (k : ℂ) z'
        rw [norm_sub_rev (k : ℂ) z'] at this
        linarith [norm_le_norm_add_norm_sub' (closeSlots g z') z', le_abs_self B])
    have hxoff : x ∈ offSlits g := by
      intro k h0
      by_contra hle
      push Not at hle
      have hfix : S x = x := hSid _ (hθI _ (mem_slotInner_of_slit h0 hle))
      rw [hfix] at hx
      exact hle.not_gt ((hx ▸ hoff) k h0)
    obtain ⟨v, hv, hKv⟩ := exists_chart_eq hK (show x ∈ referenceDomain g from ⟨hxq, hxoff⟩)
    obtain ⟨u, hu, hMu⟩ := hMon v hv
    refine ⟨!₂[u.re, u.im, 0], ?_, ?_⟩
    · show 0 < rounded g _
      simp only [rounded]
      rw [Canon.HandlebodyProfile.profile_congr (q' := rimPoint u)
        (by simp [rimPoint, Skein.ofCoords3])
        (by simp [rimPoint, Skein.ofCoords3])]
      simpa [planeProfile_eq_rimPoint] using hu
    · have : W u = ⟨y 0, y 2⟩ := by
        simp only [W, z₁, squashedPoint, hMu, hKv, hx, hpush, hz']
      ext j
      fin_cases j <;> simp [Θ, plate, this, hy1]
  · have hend := (slotEnd_bounds g)
    refine ⟨Real.sqrt η, -1 / 2 + 9 / 100, slotEnd g - 9 / 100, -9 / 20, 9 / 20, 81 / 200,
      81 / 200, Real.sqrt_pos.2 hη, by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith [hend.2.1], by linarith [hend.2.2.2], by norm_num, by norm_num, by norm_num,
      by norm_num, fun j => ?_, fun x h1 h0 h2 hj => ?_⟩
    · have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      have hj1 : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
      constructor <;> linarith [hend.1]
    set z : ℂ := ⟨x 0, x 2⟩
    have hzI : z ∈ slotInner g := ⟨⟨h0.1.le, h0.2.le⟩, h2.1.le, h2.2.le⟩
    have hzfar : ∀ k < g, 2 / 5 ≤ ‖z - (k : ℂ)‖ := fun k hk => two_fifths_le_of_box (hj ⟨k, hk⟩)
    have hzd : z ∈ referenceDomain g := ⟨slotInner_gauge hzI,
      mem_offSlits_of_far fun k hk => lt_of_lt_of_le (by norm_num) (hzfar k hk)⟩
    obtain ⟨v, hv, hKv⟩ := exists_chart_eq hK hzd
    obtain ⟨u, hu, hMu⟩ := hMe v fun k => heR v ⟨hv.le, by rw [hKv]; exact ⟨hzI, hzfar⟩⟩ k
    refine ⟨!₂[u.re, u.im, -(x 1)], ?_, ?_⟩
    · show L < rounded g _
      simp only [rounded]
      rw [Canon.HandlebodyProfile.profile_congr (q' := rimPoint u)
        (by simp [rimPoint, Skein.ofCoords3])
        (by simp [rimPoint, Skein.ofCoords3])]
      have := Real.sq_lt.2 ⟨h1.1, h1.2⟩
      simp [planeProfile_eq_rimPoint] at hu ⊢
      linarith
    · have : W u = z := by
        simp only [W, z₁, squashedPoint, hMu, hKv, hSid _ (hθI z hzI),
          (openSlots_of_far fun k hk => le_trans (by norm_num) (hzfar k hk)).1,
          hGin 1 z hzI hzfar]
      ext j
      fin_cases j <;> simp [Θ, plate, this, z]
  · simp only [Θ, plate, ← hWC _ (hCq q hq), z₁]

end FieldTheoryResults.Orbifold

end
