/-
Two world sheets cut along the same interval are isomorphic.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalCutDiffeo

/-!
# Uniqueness of sheets cut along an interval

Two sheets cut along the same interval, with the same fields, are identified by the map that
respects the rest and the half-discs; it is an isomorphism of world sheets.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_iso`: the isomorphism.
-/

open CategoryTheory Set Function
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- Two positive vectors of the boundary at a point are positive multiples of each other. -/
theorem exists_pos_smul_of_isBoundaryPositive {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) 1 P]
    {o : Manifold.Orientation (𝓡∂ 2) P} {z : P} {v v' : TangentSpace (𝓡∂ 2) z}
    (h : IsBoundaryPositive o z v) (h' : IsBoundaryPositive o z v') :
    ∃ c > (0 : ℝ), tangentCoord v = c • tangentCoord v' := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive o z
  obtain ⟨h0, h1⟩ := (hσ v).1 h
  obtain ⟨h0', h1'⟩ := (hσ v').1 h'
  have hv' : tangentCoord v' 1 ≠ 0 := fun e => by simp [e] at h1'
  refine ⟨tangentCoord v 1 / tangentCoord v' 1, ?_, PiLp.ext fun i => ?_⟩
  · rw [← mul_div_mul_left (tangentCoord v 1) (tangentCoord v' 1)
      (show σ ≠ 0 from fun e => by simp [e] at h1)]
    exact div_pos h1 h1'
  · fin_cases i
    · simp [h0, h0']
    · simp [hv']

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

/-- On the circle of a half-disc, away from the new insertion, the modules are those of `X`. -/
theorem segmentLabel_cap_eq (hf : IsIntervalCollar X f ε M N)
    (Y Y' : IntervalCut X f ε M N U U' ψ ψ') {b : Bool} {p : ℝ × ℝ} (hp : p ∈ discCap ε b)
    (hside : 0 ≤ side b * p.2) {y : ↥((𝓡∂ 2).boundary Y.sheet.carrier \ range Y.sheet.bdryPt)}
    {y' : ↥((𝓡∂ 2).boundary Y'.sheet.carrier \ range Y'.sheet.bdryPt)}
    (hy : (y : Y.sheet.carrier) = Y.cap b p) (hy' : (y' : Y'.sheet.carrier) = Y'.cap b p) :
    Y'.sheet.segmentLabel y' = Y.sheet.segmentLabel y := by
  have hε := hf.width.1
  have hb2 : side b * side b = 1 := by cases b <;> norm_num [side]
  -- the point is off the line through the new insertion
  have hcirc : p.1 ^ 2 + p.2 ^ 2 = 1 := ((Y.cap_positive b p hp).1).1 (hy ▸ y.2.1)
  have hp1 : p.1 ≠ 0 := fun e => by
    have h2 : side b * p.2 = 1 := by
      have : (side b * p.2) ^ 2 = 1 := by
        rw [mul_pow, sq (side b), hb2, one_mul]
        nlinarith
      nlinarith
    refine y.2.2 ⟨Y.bdryEquiv (Sum.inr b), (Y.bdry_new b).1.trans ?_⟩
    rw [hy, show p = (0, side b) from Prod.ext e (by
      calc p.2 = side b * side b * p.2 := by rw [hb2, one_mul]
        _ = side b := by rw [mul_assoc, h2, mul_one])]
  obtain ⟨c, hc2, hcp⟩ : ∃ c : ℝ, c ^ 2 = 1 ∧ c * Real.sqrt (1 - p.2 ^ 2) = p.1 := by
    refine ⟨p.1 / |p.1|, by rw [div_pow, sq_abs, div_self (pow_ne_zero _ hp1)], ?_⟩
    rw [show 1 - p.2 ^ 2 = p.1 ^ 2 by linarith, Real.sqrt_sq_eq_abs,
      div_mul_cancel₀ _ (abs_ne_zero.2 hp1)]
  let γ : ℝ → ℝ × ℝ := fun s => (c * Real.sqrt (1 - s ^ 2), s)
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 ∈ chord := by
    refine ⟨?_, rfl⟩
    show (c * Real.sqrt (1 - 0 ^ 2)) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    simp [hc2]
  have hγcirc : ∀ s : ℝ, s ^ 2 < 1 → (γ s).1 ^ 2 + (γ s).2 ^ 2 = 1 := fun s hs => by
    show (c * Real.sqrt (1 - s ^ 2)) ^ 2 + s ^ 2 = 1
    rw [mul_pow, hc2, Real.sq_sqrt (by linarith)]
    ring
  have hγstrip : ∀ s : ℝ, |s| < ε → γ s ∈ discStrip ε := fun s hs => by
    have h1 : s ^ 2 < 1 := by
      have := hf.width.2
      nlinarith [abs_nonneg s, sq_abs s]
    exact ⟨(hγcirc s h1).le, hs⟩
  -- near the chord there is no insertion
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < ε ∧ f (γ s) ∉ range X.bdryPt := by
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < ε :=
      (continuous_abs.tendsto 0).eventually_lt_const (by simpa using hε)
    have hcont : ContinuousAt (f ∘ γ) 0 := by
      refine ((hf.contMDiffOn.continuousOn.comp (hγc.continuousOn (s := {s | |s| < ε}))
        hγstrip).continuousAt ?_)
      exact hnear
    refine hnear.and (hcont.eventually_mem (s := (range X.bdryPt)ᶜ) ?_)
    exact (finite_range X.bdryPt).isClosed.isOpen_compl.mem_nhds fun ⟨q, hq⟩ =>
      hf.bdry_notMem q ⟨_, hγ0, hq.symm⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  let δ' := min δ ε
  have hδ'pos : 0 < δ' := lt_min hδ hε
  let S : Set ℝ := Ioo (-1) 1 ∩ {s | -δ' < side b * s}
  have : PreconnectedSpace S := Subtype.preconnectedSpace (((convex_Ioo _ _).inter
    (convex_halfSpace_gt (LinearMap.isLinear (LinearMap.mulLeft ℝ (side b))) _)).isPreconnected)
  have hγcap : ∀ s ∈ S, γ s ∈ discCap ε b := fun s hs =>
    ⟨(hγcirc s (by nlinarith [hs.1.1, hs.1.2])).le, lt_of_le_of_lt
      (neg_le_neg (min_le_right δ ε)) hs.2⟩
  have hpt : ∀ (Z : IntervalCut X f ε M N U U' ψ ψ') (s : S),
      Z.cap b (γ s) ∈ (𝓡∂ 2).boundary Z.sheet.carrier \ range Z.sheet.bdryPt := by
    rintro Z ⟨s, hs⟩
    refine ⟨((Z.cap_positive b _ (hγcap s hs)).1).2 (hγcirc s (by nlinarith [hs.1.1, hs.1.2])),
      ?_⟩
    rintro ⟨q, hq⟩
    obtain ⟨q, rfl⟩ := Z.bdryEquiv.surjective q
    rcases q with q | q
    · rw [(Z.bdry_old q).1] at hq
      obtain ⟨hneg, hqf⟩ := (Z.overlap _ (hf.bdry_notMem q) b _ (hγcap s hs)).1 hq
      refine (hδ' (show dist s 0 < δ from ?_)).2 ⟨q, hqf⟩
      have h1 : -δ' < side b * s := hs.2
      have h2 : side b * s < 0 := hneg
      rw [dist_zero_right, Real.norm_eq_abs]
      calc |s| = |side b * s| := by cases b <;> simp [side]
        _ = -(side b * s) := abs_of_neg h2
        _ < δ' := by linarith
        _ ≤ δ := min_le_left _ _
    · rw [(Z.bdry_new q).1] at hq
      have hmem : ((0 : ℝ), side q) ∈ discCap ε q := by
        refine ⟨show (0 : ℝ) ^ 2 + side q ^ 2 ≤ 1 by cases q <;> norm_num [side], ?_⟩
        show -ε < side q * side q
        cases q <;> simp [side] <;> linarith
      have h1 : (0 : ℝ) = c * Real.sqrt (1 - s ^ 2) := congrArg Prod.fst
        (Z.cap_injective _ _ _ _ hmem (hγcap s hs) hq).2
      have h2 : 0 < Real.sqrt (1 - s ^ 2) :=
        Real.sqrt_pos.2 (by nlinarith [hs.1.1, hs.1.2])
      rcases mul_eq_zero.1 h1.symm with h | h
      · simp [h] at hc2
      · exact h2.ne' h
  have hlc : ∀ Z : IntervalCut X f ε M N U U' ψ ψ',
      IsLocallyConstant fun s : S => Z.sheet.segmentLabel ⟨_, hpt Z s⟩ := fun Z =>
    Z.sheet.isLocallyConstant_segmentLabel.comp_continuous <| Continuous.subtype_mk
      (((Z.cap_smooth b).continuousOn.comp (hγc.continuousOn (s := S)) hγcap).domRestrict) _
  let s₁ : S := ⟨-side b * (δ' / 2), ⟨by
    have := min_le_right δ ε
    have := hf.width.2
    cases b <;> simp [side] <;> constructor <;> linarith, by
    show -δ' < side b * (-side b * (δ' / 2))
    rw [← mul_assoc, mul_neg, hb2]
    linarith⟩⟩
  have hs₁neg : side b * (s₁ : ℝ) < 0 := by
    show side b * (-side b * (δ' / 2)) < 0
    rw [← mul_assoc, mul_neg, hb2]
    linarith
  have hs₁δ : |(s₁ : ℝ)| < δ' := by
    show |-side b * (δ' / 2)| < δ'
    rw [abs_mul, abs_neg, abs_of_pos (half_pos hδ'pos)]
    cases b <;> simp [side] <;> linarith
  have hstrip₁ := hγstrip _ (hs₁δ.trans_le (min_le_right _ _))
  have hnot : f (γ s₁) ∉ f '' chord := by
    rintro ⟨q, hq, e⟩
    have h := hf.injOn ⟨hq.1, by rw [hq.2, abs_zero]; exact hε⟩ hstrip₁ e
    have h2 : q.2 = (s₁ : ℝ) := congrArg Prod.snd h
    rw [hq.2] at h2
    simp [← h2] at hs₁neg
  have hx₁ : f (γ s₁) ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt :=
    ⟨(hf.boundary _ hstrip₁).2 (hγcirc _ (by nlinarith [s₁.2.1.1, s₁.2.1.2])),
      (hδ' (by rw [dist_zero_right, Real.norm_eq_abs]; exact hs₁δ.trans_le (min_le_left _ _))).2⟩
  have hold : ∀ Z : IntervalCut X f ε M N U U' ψ ψ',
      Z.sheet.segmentLabel ⟨_, hpt Z s₁⟩ = X.segmentLabel ⟨_, hx₁⟩ := fun Z =>
    Z.segment_old ⟨_, hx₁⟩ ⟨_, hpt Z s₁⟩ hnot
      ((Z.overlap _ hnot b _ (hγcap _ s₁.2)).2 ⟨hs₁neg, rfl⟩)
  have hpS : p.2 ∈ S := by
    refine ⟨⟨?_, ?_⟩, show -δ' < side b * p.2 by linarith⟩ <;>
      nlinarith [sq_pos_of_ne_zero hp1]
  have hγp : γ p.2 = p := Prod.ext hcp rfl
  have hY : y = ⟨_, hpt Y ⟨p.2, hpS⟩⟩ := Subtype.ext (hy.trans (congrArg (Y.cap b) hγp.symm))
  have hY' : y' = ⟨_, hpt Y' ⟨p.2, hpS⟩⟩ := Subtype.ext (hy'.trans (congrArg (Y'.cap b) hγp.symm))
  rw [hY, hY']
  exact (((hlc Y').apply_eq_of_preconnectedSpace _ s₁).trans (hold Y')).trans
    (((hlc Y).apply_eq_of_preconnectedSpace _ s₁).trans (hold Y)).symm

/-- **Sheets cut along an interval are unique.** -/
theorem exists_iso (hf : IsIntervalCollar X f ε M N) (Y Y' : IntervalCut X f ε M N U U' ψ ψ') :
    ∃ g : WorldSheet.Iso Y.sheet Y'.sheet,
      (∀ x ∉ f '' chord, g.toDiffeomorph (Y.rest x) = Y'.rest x) ∧
        ∀ b, ∀ p ∈ discCap ε b, g.toDiffeomorph (Y.cap b p) = Y'.cap b p := by
  classical
  obtain ⟨G, hpres, hrest, hcap⟩ := exists_diffeomorph hf Y Y'
  -- near the points of the rest it is the map of the pieces
  have hnr : ∀ x ∉ f '' chord, G ∘ Y.rest =ᶠ[𝓝 x] Y'.rest := fun x hx =>
    Filter.mem_of_superset (hf.isClosed_interval.isOpen_compl.mem_nhds hx) hrest
  have hd : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) G y := fun y =>
    (G.contMDiff y).mdifferentiableAt (by simp)
  have hend : ∀ b, ((0 : ℝ), side b) ∈ discCap ε b := fun b => by
    obtain ⟨hε, -⟩ := hf.width
    refine ⟨show (0 : ℝ) ^ 2 + side b ^ 2 ≤ 1 by cases b <;> norm_num [side], ?_⟩
    show -ε < side b * side b
    cases b <;> simp [side] <;> linarith
  -- the insertions
  have hold : ∀ b, X.bdryPt b ∉ f '' chord := hf.bdry_notMem
  have hold' : ∀ b, X.bulkPt b ∉ f '' chord := hf.bulk_notMem
  refine ⟨{ toDiffeomorph := G
            preserves := hpres
            bulkEquiv := Y.bulkEquiv.symm.trans Y'.bulkEquiv
            map_bulkPt := ?_
            map_bulkVec := ?_
            bulkLeft_eq := ?_
            bulkRight_eq := ?_
            bulkField_eq := ?_
            bdryEquiv := Y.bdryEquiv.symm.trans Y'.bdryEquiv
            map_bdryPt := ?_
            map_bdryVec := ?_
            bdryColour_eq := ?_
            bdrySource_eq := ?_
            bdryTarget_eq := ?_
            bdryField_eq := ?_
            segmentLabel_eq := ?_ }, hrest, hcap⟩
  all_goals first
    | (intro c; obtain ⟨c, rfl⟩ := Y.bulkEquiv.surjective c;
       generalize h : (Y.bulkEquiv.symm.trans Y'.bulkEquiv) (Y.bulkEquiv c) = d;
       rw [Equiv.trans_apply, Equiv.symm_apply_apply] at h; subst h)
    | (intro c; obtain ⟨c, rfl⟩ := Y.bdryEquiv.surjective c;
       generalize h : (Y.bdryEquiv.symm.trans Y'.bdryEquiv) (Y.bdryEquiv c) = d;
       rw [Equiv.trans_apply, Equiv.symm_apply_apply] at h; subst h)
    | skip
  · rw [(Y.bulk_old c).1, (Y'.bulk_old c).1]
    exact hrest _ (hold' c)
  · exact exists_pos_smul_germ (Y.bulk_old c).1 (Y.bulk_old c).2.1 (Y'.bulk_old c).2.1
      (mfderiv_comp_eq_of_eventuallyEq rfl ((Y.rest_smooth _ (hold' c)).1.mdifferentiableAt
        (by simp)) (hd _) (hnr _ (hold' c)) _)
  · exact (Y'.bulk_old c).2.2.1.trans (Y.bulk_old c).2.2.1.symm
  · exact (Y'.bulk_old c).2.2.2.1.trans (Y.bulk_old c).2.2.2.1.symm
  · exact (Y'.bulk_old c).2.2.2.2.trans (Y.bulk_old c).2.2.2.2.symm
  · rcases c with b | b
    · rw [(Y.bdry_old b).1, (Y'.bdry_old b).1]
      exact hrest _ (hold b)
    · rw [(Y.bdry_new b).1, (Y'.bdry_new b).1]
      exact hcap b _ (hend b)
  · rcases c with b | b
    · exact exists_pos_smul_germ (Y.bdry_old b).1 (Y.bdry_old b).2.1 (Y'.bdry_old b).2.1
        (mfderiv_comp_eq_of_eventuallyEq rfl ((Y.rest_smooth _ (hold b)).1.mdifferentiableAt
          (by simp)) (hd _) (hnr _ (hold b)) _)
    · have h1 := (isBoundaryPositive_mfderiv_iff (G.isLocalDiffeomorph _) (hpres _)
        (Y.sheet.bdryPt_boundary _)).2 (Y.bdry_new b).2
      have key : ∀ {z z' : Y'.sheet.carrier} (v : TangentSpace (𝓡∂ 2) z)
          (v' : TangentSpace (𝓡∂ 2) z'), z = z' →
          IsBoundaryPositive Y'.sheet.orientation z v →
          IsBoundaryPositive Y'.sheet.orientation z' v' →
            ∃ c > (0 : ℝ), tangentCoord v = c • tangentCoord v' := by
        rintro z _ v v' rfl hv hv'
        exact exists_pos_smul_of_isBoundaryPositive hv hv'
      refine key _ _ ?_ h1 (Y'.bdry_new b).2
      show G _ = _
      rw [(Y.bdry_new b).1, (Y'.bdry_new b).1]
      exact hcap b _ (hend b)
  · rcases c with b | b
    · exact (Y'.bdry_old b).2.2.1.trans (Y.bdry_old b).2.2.1.symm
    · cases b
      exacts [Y'.lower_field.1.trans Y.lower_field.1.symm,
        Y'.upper_field.1.trans Y.upper_field.1.symm]
  · rcases c with b | b
    · exact (Y'.bdry_old b).2.2.2.1.trans (Y.bdry_old b).2.2.2.1.symm
    · cases b
      exacts [Y'.lower_field.2.1.trans Y.lower_field.2.1.symm,
        Y'.upper_field.2.1.trans Y.upper_field.2.1.symm]
  · rcases c with b | b
    · exact (Y'.bdry_old b).2.2.2.2.1.trans (Y.bdry_old b).2.2.2.2.1.symm
    · cases b
      exacts [Y'.lower_field.2.2.1.trans Y.lower_field.2.2.1.symm,
        Y'.upper_field.2.2.1.trans Y.upper_field.2.2.1.symm]
  · rcases c with b | b
    · exact (Y'.bdry_old b).2.2.2.2.2.trans (Y.bdry_old b).2.2.2.2.2.symm
    · cases b
      exacts [Y'.lower_field.2.2.2.trans Y.lower_field.2.2.2.symm,
        Y'.upper_field.2.2.2.trans Y.upper_field.2.2.2.symm]
  · rintro ⟨y, hyb, hyi⟩ ⟨z, hz⟩ (e : G y = z)
    subst e
    have hcase : ∀ x ∉ f '' chord, Y.rest x = y →
        Y'.sheet.segmentLabel ⟨G y, hz⟩ = Y.sheet.segmentLabel ⟨y, hyb, hyi⟩ := by
      rintro x hx rfl
      have hxb := ((Y.rest_smooth x hx).2.2).1 hyb
      have hxi : x ∉ range X.bdryPt := by
        rintro ⟨c, rfl⟩
        exact hyi ⟨Y.bdryEquiv (Sum.inl c), (Y.bdry_old c).1⟩
      exact (Y'.segment_old ⟨x, hxb, hxi⟩ ⟨G (Y.rest x), hz⟩ hx (hrest x hx).symm).trans
        (Y.segment_old ⟨x, hxb, hxi⟩ _ hx rfl).symm
    rcases Y.cover y with ⟨x, hx, hxy⟩ | ⟨b, p, hp, hpy⟩
    · exact hcase x hx hxy
    by_cases hside : 0 ≤ side b * p.2
    · exact segmentLabel_cap_eq hf Y Y' hp hside hpy.symm (hpy ▸ hcap b p hp)
    · have hstrip : p ∈ discStrip ε := by
        refine ⟨hp.1, ?_⟩
        have h1 := hp.2
        cases b <;> simp [side, abs_lt] at h1 hside ⊢ <;> constructor <;> linarith [hf.width.1]
      have hnot : f p ∉ f '' chord := by
        rintro ⟨q', hq, e⟩
        have h := hf.injOn ⟨hq.1, by rw [hq.2, abs_zero]; exact hf.width.1⟩ hstrip e
        exact hside (by rw [← h, hq.2, mul_zero])
      exact hcase _ hnot (((Y.overlap _ hnot b p hp).2 ⟨lt_of_not_ge hside, rfl⟩).trans hpy)

end IntervalCut

end DefectTQFT.FRS

end
