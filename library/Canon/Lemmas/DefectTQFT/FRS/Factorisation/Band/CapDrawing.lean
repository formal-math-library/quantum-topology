/-
Drawing in the half-discs of a cut sheet, and the modules along their half circles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapPolarMap
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart

/-!
# Drawing in the half-discs

The coordinates of a half-disc are a drawing map, of negative sign as the disc is oriented
clockwise.  Along its half circle the modules are those of the two ends of the chord.

## Main definitions

* `DefectTQFT.FRS.capPlane ε b`: the half-disc in the plane.
* `DefectTQFT.FRS.IntervalCut.capDraw Y b`: its map into the cut sheet.

## Main results

* `DefectTQFT.FRS.IntervalCut.isDrawingMap_capDraw`,
  `DefectTQFT.FRS.IntervalCut.capDraw_positive`: it is a drawing map of sign `-1`.
* `DefectTQFT.FRS.IntervalCut.segmentLabel_capPolarMap`: the modules along the half circle.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- The half-disc of side `b` in the plane. -/
def capPlane (ε : ℝ) (b : Bool) : Set Plane :=
  (fun z : Plane => (z 0, z 1)) ⁻¹' discCap ε b

theorem convex_capPlane (ε : ℝ) (b : Bool) : Convex ℝ (capPlane ε b) := by
  let L : Plane →ₗ[ℝ] ℝ × ℝ := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).prod
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)).toLinearMap
  have h1 : Convex ℝ unitDisc := fun x hx y hy a c ha hc hac => by
    show (a * x.1 + c * y.1) ^ 2 + (a * x.2 + c * y.2) ^ 2 ≤ 1
    obtain rfl : c = 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (show x.1 ^ 2 + x.2 ^ 2 ≤ 1 from hx) ha,
      mul_le_mul_of_nonneg_left (show y.1 ^ 2 + y.2 ^ 2 ≤ 1 from hy) hc,
      mul_nonneg (mul_nonneg ha hc) (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2)))]
  exact (h1.inter ((convex_Ioi (-ε)).linear_preimage
    (side b • LinearMap.snd ℝ ℝ ℝ))).linear_preimage L

theorem capPlane_mem_nhds {ε : ℝ} {b : Bool} {z : Plane} (h : z 0 ^ 2 + z 1 ^ 2 < 1)
    (hs : -ε < side b * z 1) : capPlane ε b ∈ 𝓝 z := by
  refine mem_of_superset (x := {w : Plane | w 0 ^ 2 + w 1 ^ 2 < 1} ∩ {w | -ε < side b * w 1})
    (inter_mem ?_ ?_) fun w hw => ⟨(le_of_lt hw.1 : w 0 ^ 2 + w 1 ^ 2 ≤ 1), hw.2⟩
  · exact (isOpen_lt (by fun_prop : Continuous fun w : Plane => w 0 ^ 2 + w 1 ^ 2)
      continuous_const).mem_nhds h
  · exact (isOpen_lt continuous_const
      (by fun_prop : Continuous fun w : Plane => side b * w 1)).mem_nhds hs

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- The half-disc of side `b` drawn in the sheet. -/
def capDraw (b : Bool) (z : Plane) : Y.sheet.carrier :=
  Y.cap b (z 0, z 1)

/-- The differential of the drawing is that of the half-disc. -/
theorem drawDeriv_capDraw (hε : 0 < ε) (b : Bool) {z : Plane} (hz : z ∈ capPlane ε b) (a : Plane) :
    (drawDeriv (Y.capDraw b) (capPlane ε b) z a : Plane) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (discCap ε b) (z 0, z 1) (a 0, a 1) := by
  set T : Plane →L[ℝ] ℝ × ℝ := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).prod
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)
  have hne : (interior (capPlane ε b)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (capPlane_mem_nhds (by simp) (by simpa using hε))⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, Plane) (capPlane ε b) z :=
    (uniqueDiffOn_convex (convex_capPlane ε b) hne z hz).uniqueMDiffWithinAt
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) (fun w : Plane => (w 0, w 1))
      (capPlane ε b) z T :=
    (T.hasFDerivAt (x := z)).hasMFDerivAt.hasMFDerivWithinAt
  have h2 := ((Y.cap_smooth b _ hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp z h1
    fun w hw => hw
  show mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capDraw b) (capPlane ε b) z a = _
  rw [show mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) (Y.capDraw b) (capPlane ε b) z = _ from
    h2.mfderivWithin hu]
  rfl

/-- The sign of the drawing is negative. -/
theorem capDraw_positive (hε : 0 < ε) (b : Bool) :
    ∀ z ∈ capPlane ε b, ∀ a a' : Plane, 0 < -1 * area a a' →
      IsPositivePair Y.sheet.orientation (Y.capDraw b z)
        (drawDeriv (Y.capDraw b) (capPlane ε b) z a)
        (drawDeriv (Y.capDraw b) (capPlane ε b) z a') := fun z hz a a' h => by
  have e := (Y.cap_positive b _ hz).2 (a 0, a 1) (a' 0, a' 1) (by
    simp only [area] at h
    linarith)
  rw [Y.drawDeriv_capDraw hε b hz, Y.drawDeriv_capDraw hε b hz]
  exact e

/-- **A half-disc is a drawing map.** -/
theorem isDrawingMap_capDraw (hε : 0 < ε) (b : Bool) :
    IsDrawingMap (Y.capDraw b) (capPlane ε b) where
  convex := convex_capPlane ε b
  nonempty_interior :=
    ⟨0, mem_interior_iff_mem_nhds.2 (capPlane_mem_nhds (by simp) (by simpa using hε))⟩
  smooth := (Y.cap_smooth b).comp
    (show ContDiff ℝ ∞ fun w : Plane => (w 0, w 1) by fun_prop).contMDiff.contMDiffOn
    fun _ hw => hw
  injOn z hz z' hz' h := by
    obtain ⟨h0, h1⟩ := Prod.mk.inj (Y.cap_injective b b _ _ hz hz' h).2
    ext i
    fin_cases i <;> assumption
  injective_deriv z hz := by
    refine (injective_iff_map_eq_zero _).2 fun (a : Plane) ha => by_contra fun hne => ?_
    have harea : 0 < -1 * area !₂[-a 1, a 0] a := by
      have hpos : 0 < a 0 ^ 2 + a 1 ^ 2 := by
        by_contra h
        refine hne ?_
        show a = (0 : Plane)
        ext i
        fin_cases i <;> simp <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      simp [area]
      nlinarith
    exact (Y.capDraw_positive hε b z hz _ _ harea).right_ne_zero ha

/-- Open sets of the plane inside the circle are drawn onto open sets. -/
theorem isOpen_image_capDraw (b : Bool) {O : Set Plane} (hO : IsOpen O)
    (hin : ∀ z ∈ O, z ∈ capPlane ε b) : IsOpen (Y.capDraw b '' O) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hd : ((z 0, z 1) : ℝ × ℝ) ∈ discCap ε b := hin z hz
  obtain ⟨Φ, hΦ, heq⟩ := Y.isLocalDiffeomorphAt_cap b hd
  set T : FlatDisc.Carrier → Plane :=
    fun x => !₂[(FlatDisc.flatCoord x).1, (FlatDisc.flatCoord x).2]
  have hTc : Continuous T := by
    have := FlatDisc.contMDiff_flatCoord.continuous
    unfold T
    fun_prop
  refine ⟨Φ.toOpenPartialHomeomorph '' (Φ.source ∩ T ⁻¹' O), ?_,
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter (hO.preimage hTc)) inter_subset_left,
    ⟨FlatDisc.flatPt (z 0, z 1), ⟨hΦ, ?_⟩, ?_⟩⟩
  · rintro _ ⟨x, ⟨hx, hxO⟩, rfl⟩
    exact ⟨T x, hxO, (heq hx)⟩
  · show T _ ∈ O
    convert hz using 1
    ext i
    fin_cases i <;> simp [T, FlatDisc.flatCoord_flatPt hd.1]
  · show Φ _ = _
    refine (heq hΦ).symm.trans ?_
    simp [capDraw, FlatDisc.flatCoord_flatPt hd.1]

/-- Points of a drawn half-disc inside the circle are inside the sheet. -/
theorem capDraw_interior (b : Bool) {z : Plane} (hz : z ∈ capPlane ε b)
    (h : z 0 ^ 2 + z 1 ^ 2 < 1) : Y.capDraw b z ∈ (𝓡∂ 2).interior Y.sheet.carrier := by
  rw [← ModelWithCorners.compl_boundary]
  exact fun hb => h.ne ((Y.cap_positive b _ hz).1.1 hb)

/-- **The modules along the half circle**: that of the right end of the chord before the pole,
that of the left end beyond it. -/
theorem segmentLabel_capPolarMap (hf : IsIntervalCollar X f ε M N) (b : Bool) {φ : ℝ}
    (hφ : φ ∈ Icc 0 π) (y : ↥((𝓡∂ 2).boundary Y.sheet.carrier \ range Y.sheet.bdryPt))
    (hy : y.1 = Y.capPolarMap b (0, φ)) :
    (φ < π / 2 → Y.sheet.segmentLabel y = N) ∧ (π / 2 < φ → Y.sheet.segmentLabel y = M) := by
  obtain ⟨hε, hε1⟩ := hf.width
  have hπ := Real.two_le_pi
  set γ : ℝ → Y.sheet.carrier := fun t => Y.capPolarMap b (0, t) with hγ
  set g : ℝ → ℝ × ℝ := fun t => capPolar b 1 t with hg
  have hgc : Continuous g := by unfold g capPolar; fun_prop
  have hcirc : ∀ t, (g t).1 ^ 2 + (g t).2 ^ 2 = 1 := fun t => by
    have hs : side b * side b = 1 := by cases b <;> simp [side]
    simp only [hg, capPolar, one_mul]
    linear_combination Real.sin_sq_add_cos_sq t + Real.sin t ^ 2 * hs
  have hsin : ∀ t, side b * (g t).2 = Real.sin t := fun t =>
    (side_mul_capPolar_snd b 1 t).trans (one_mul _)
  have key : ∀ (e : ℝ) (L : Mod C A), (e = 0 ∨ e = π) →
      (∀ x, x.1 = f (g e) → X.segmentLabel x = L) →
      ((φ < π / 2 ↔ e = 0) ∧ φ ≠ π / 2) → Y.sheet.segmentLabel y = L := by
    intro e L he hL hside
    -- near the end there are no insertions
    have hgstrip : ∀ᶠ t in 𝓝 e, g t ∈ discStrip ε := by
      have hc : Continuous fun t => |(g t).2| := continuous_abs.comp (continuous_snd.comp hgc)
      have h0 : |(g e).2| < ε := by rcases he with rfl | rfl <;> simp [hg, capPolar, hε]
      filter_upwards [(hc.tendsto e).eventually_lt_const h0] with t ht
      exact ⟨(hcirc t).le, ht⟩
    have hge : g e ∈ chord := by
      refine ⟨(hcirc e).le, ?_⟩
      rcases he with rfl | rfl <;> simp [hg, capPolar]
    have hfc : ∀ t, g t ∈ discStrip ε → f (g t) ∈ (𝓡∂ 2).boundary X.carrier := fun t ht =>
      (hf.boundary _ ht).2 (hcirc t)
    have hoff : ∀ᶠ t in 𝓝 e, g t ∈ discStrip ε ∧ f (g t) ∉ range X.bdryPt := by
      have hcont : ContinuousAt (f ∘ g) e := by
        refine ((hf.contMDiffOn.continuousOn.comp hgc.continuousOn
          (s := {t | g t ∈ discStrip ε}) fun t ht => ht).continuousAt ?_)
        exact hgstrip
      refine hgstrip.and (hcont.eventually_mem
        ((finite_range X.bdryPt).isClosed.isOpen_compl.mem_nhds ?_))
      rintro ⟨q, hq⟩
      exact hf.bdry_notMem q ⟨_, hge, hq.symm⟩
    obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1 hoff
    set η := min (η₀ / 2) (ε / 2) with hηdef
    have hη0 : 0 < η := lt_min (half_pos hη₀) (half_pos hε)
    have hηε : η < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have hnear : ∀ t, |t - e| ≤ η → g t ∈ discStrip ε ∧ f (g t) ∉ range X.bdryPt := fun t ht =>
      hη (by rw [Real.dist_eq]; linarith [min_le_left (η₀ / 2) (ε / 2)])
    set I : Set ℝ := if e = 0 then Ico (-η) (π / 2) else Ioc (π / 2) (π + η) with hI
    have hstrip : ∀ t ∈ I, ((0 : ℝ), t) ∈ capStrip ε ∧ Real.cos t ≠ 0 ∧
        (Real.sin t < 0 → |t - e| ≤ η) := fun t ht => by
      rcases he with rfl | rfl
      · rw [hI, if_pos rfl] at ht
        refine ⟨⟨⟨le_rfl, one_pos⟩, by linarith [ht.1], by linarith [ht.2]⟩,
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne', fun hs => ?_⟩
        rw [sub_zero, abs_le]
        refine ⟨ht.1, not_lt.1 fun h => not_le.2 hs ?_⟩
        exact Real.sin_nonneg_of_nonneg_of_le_pi (hη0.le.trans h.le) (by linarith [ht.2])
      · rw [hI, if_neg Real.pi_ne_zero] at ht
        refine ⟨⟨⟨le_rfl, one_pos⟩, by linarith [ht.1], by linarith [ht.2]⟩,
          (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])).ne, fun hs => ?_⟩
        rw [abs_le]
        refine ⟨not_lt.1 fun h => not_le.2 hs ?_, by linarith [ht.2]⟩
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith)
    have hγI : ∀ t ∈ I, γ t ∈ (𝓡∂ 2).boundary Y.sheet.carrier \ range Y.sheet.bdryPt := by
      intro t ht
      obtain ⟨hts, hcos, hsn⟩ := hstrip t ht
      have hγt : γ t = Y.cap b (g t) := by simp [hγ, hg, capPolarMap]
      refine ⟨(Y.capPolarMap_mem_boundary_iff hε b hts).2 rfl, ?_⟩
      rintro ⟨q, hq⟩
      have hgd : g t ∈ discCap ε b := by
        have := capPolar_mem_discCap hε b hts
        rwa [sub_zero] at this
      obtain ⟨q, rfl⟩ := Y.bdryEquiv.surjective q
      rcases q with q | q
      · rw [(Y.bdry_old q).1, hγt] at hq
        obtain ⟨hneg, hqf⟩ := (Y.overlap _ (hf.bdry_notMem q) b _ hgd).1 hq
        rw [hsin] at hneg
        exact (hnear t (hsn hneg)).2 ⟨q, hqf⟩
      · rw [(Y.bdry_new q).1, hγt] at hq
        have hq' : ((0 : ℝ), side q) ∈ discCap ε q := by
          refine ⟨show (0 : ℝ) ^ 2 + side q ^ 2 ≤ 1 by cases q <;> norm_num [side], ?_⟩
          show -ε < side q * side q
          cases q <;> simp [side] <;> linarith
        obtain ⟨-, he'⟩ := Y.cap_injective q b _ _ hq' hgd hq
        exact hcos (by simpa [hg, capPolar] using (congrArg Prod.fst he').symm)
    have hIo : I.OrdConnected := by rw [hI]; split_ifs <;> infer_instance
    have : PreconnectedSpace I :=
      isPreconnected_iff_preconnectedSpace.1 hIo.isPreconnected
    have hγc : Continuous fun t : I => γ t.1 :=
      ((Y.contMDiffOn_capPolarMap hε b).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun t => (hstrip t.1 t.2).1)
    -- a place beyond the end
    set t₁ := if e = 0 then -η else π + η with ht₁
    have h₁ : t₁ ∈ I ∧ |t₁ - e| ≤ η ∧ Real.sin t₁ < 0 := by
      rcases he with rfl | rfl
      · rw [hI, ht₁, if_pos rfl, if_pos rfl]
        refine ⟨⟨le_rfl, by linarith⟩, by simp [abs_of_pos hη0],
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩
      · rw [hI, ht₁, if_neg Real.pi_ne_zero, if_neg Real.pi_ne_zero]
        refine ⟨⟨by linarith, le_rfl⟩, by simp [abs_of_pos hη0], ?_⟩
        rw [show π + η = η + π by ring, Real.sin_add_pi, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith)
    have hφI : φ ∈ I := by
      rcases he with rfl | rfl
      · rw [hI, if_pos rfl]
        exact ⟨by linarith [hφ.1], (hside.1.2 rfl)⟩
      · rw [hI, if_neg Real.pi_ne_zero]
        refine ⟨lt_of_le_of_ne (not_lt.1 fun h => Real.pi_ne_zero (hside.1.1 h)) hside.2.symm,
          by linarith [hφ.2]⟩
    have hXI : ∀ t, |t - e| ≤ η →
        f (g t) ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := fun t ht =>
      ⟨hfc t (hnear t ht).1, (hnear t ht).2⟩
    have hX : X.segmentLabel ⟨_, hXI t₁ h₁.2.1⟩ = L := by
      have : PreconnectedSpace {t : ℝ | |t - e| ≤ η} :=
        isPreconnected_iff_preconnectedSpace.1 (by
          have hball : {t : ℝ | |t - e| ≤ η} = Metric.closedBall e η := by
            ext t; simp [Real.dist_eq]
          rw [hball]
          exact (convex_closedBall e η).isPreconnected)
      refine Eq.trans ?_ (hL ⟨_, hXI e (by simp [hη0.le])⟩ rfl)
      exact (X.isLocallyConstant_segmentLabel.comp_continuous
        (f := fun t : {t : ℝ | |t - e| ≤ η} => (⟨_, hXI t.1 t.2⟩ :
          ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)))
        ((hf.contMDiffOn.continuousOn.comp_continuous (hgc.comp continuous_subtype_val)
          fun t => (hnear t.1 t.2).1).subtype_mk _)).apply_eq_of_preconnectedSpace
        ⟨t₁, h₁.2.1⟩ ⟨e, by simp [hη0.le]⟩
    have hnotc : f (g t₁) ∉ f '' chord := by
      rintro ⟨p, hp, hpe⟩
      have := hf.injOn ⟨hp.1, by rw [hp.2]; simpa using hε⟩ (hnear t₁ h₁.2.1).1 hpe
      have h2 : (g t₁).2 = 0 := by rw [← this]; exact hp.2
      rw [← hsin, h2, mul_zero] at h₁
      exact lt_irrefl _ h₁.2.2
    have hrest : Y.rest (f (g t₁)) = γ t₁ := by
      have hgd : g t₁ ∈ discCap ε b := by
        have := capPolar_mem_discCap hε b (hstrip t₁ h₁.1).1
        rwa [sub_zero] at this
      refine ((Y.overlap _ hnotc b _ hgd).2 ⟨?_, rfl⟩).trans ?_
      · rw [hsin]; exact h₁.2.2
      · simp [hγ, hg, capPolarMap]
    have hYφ : Y.sheet.segmentLabel y = Y.sheet.segmentLabel ⟨_, hγI t₁ h₁.1⟩ := by
      rw [show y = ⟨γ φ, hγI φ hφI⟩ from Subtype.ext hy]
      exact (Y.sheet.isLocallyConstant_segmentLabel.comp_continuous
        (f := fun t : I => (⟨γ t.1, hγI t.1 t.2⟩ :
          ↥((𝓡∂ 2).boundary Y.sheet.carrier \ range Y.sheet.bdryPt)))
        (hγc.subtype_mk _)).apply_eq_of_preconnectedSpace ⟨φ, hφI⟩ ⟨t₁, h₁.1⟩
    rw [hYφ, Y.segment_old ⟨_, hXI t₁ h₁.2.1⟩ ⟨_, hγI t₁ h₁.1⟩ hnotc hrest, hX]
  refine ⟨fun h => key 0 N (Or.inl rfl) (fun x hx => hf.right_label x ?_)
    ⟨iff_of_true h rfl, h.ne⟩, fun h => key π M (Or.inr rfl) (fun x hx => hf.left_label x ?_)
    ⟨iff_of_false h.not_gt Real.pi_ne_zero, h.ne'⟩⟩
  · simpa [hg, capPolar] using hx
  · simpa [hg, capPolar] using hx

end IntervalCut

end DefectTQFT.FRS

end
