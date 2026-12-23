/-
Domains of a sum cut along the neck.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.TwicePunctured
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# Cutting a sum along its neck

A domain of a sum which contains the neck, its incoming end in the summand and its outgoing end in
the first bordism, is cut along the neck into a domain of the summand and one of the bordism.  So
the puncture of a sum is the twice punctured summand followed by the puncture of the bordism, and
the twice punctured sum of two closed bordisms is the composite of the two twice punctured ones.

## Main results

* `BordismB.IsSumData.exists_cut_neck`: the cut.
* `BordismB.IsSumData.exists_puncture_comp`: the puncture of a sum.
* `BordismB.IsSumData.exists_twicePunctured_comp`: the twice punctured sum of closed bordisms.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {A B : ClosedOrientedManifold 3}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' : BordismB A B} {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier}
  {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier} {j₁ : W.carrier → W'.carrier}
  {j₂ : S.carrier → W'.carrier}

/-- The neck of a sum has a level: negative exactly on the summand outside its unit ball. -/
theorem IsSumData.exists_neckLevel (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂) :
    ∃ g : W'.carrier → ℝ,
      IsTubeLevel (L := ClosedOrientedManifold.sphere 3) W'.orientation
        (fun p => j₁ (i₁ (Manifold.radial p))) g ∧
      {z | g z ≤ 0} = j₂ '' (i₂ '' ball 0 1)ᶜ ∧ {z | 0 ≤ g z} = j₁ '' (i₁ '' ball 0 1)ᶜ ∧
      (∀ y, y ∉ i₂ '' closedBall 0 4 → g (j₂ y) < -(1 / 2)) ∧
      ∀ x, x ∉ i₁ '' closedBall 0 4 → 1 / 2 < g (j₁ x) := by
  classical
  have : Nonempty W.carrier := ⟨i₁ 0⟩
  have hT := isTubeLevel_tubeLevel (o := W.orientation)
    (isRadialCollar_radial (m := 3) (by norm_num))
    h.left h.left_inj h.preserves
  let t : W.carrier → ℝ := fun x => max (-(3 / 4)) (tubeLevel i₁ (fun v => ‖v‖) x)
  let g : W'.carrier → ℝ := fun z =>
    if z ∈ j₁ '' {i₁ 0}ᶜ then t (invFunOn j₁ {i₁ 0}ᶜ z) else -(3 / 4)
  have hg₁ : ∀ x, x ≠ i₁ 0 → g (j₁ x) = t x := fun x hx => by
    have hm : j₁ x ∈ j₁ '' {i₁ 0}ᶜ := ⟨x, hx, rfl⟩
    simp only [g, if_pos hm]
    rw [h.inj_left (invFunOn_mem hm) hx (invFunOn_eq hm)]
  have ht : ∀ v, t (i₁ v) = max (-(3 / 4)) (min (‖v‖ - 1) 1) := fun v => by
    simp only [t, tubeLevel_apply h.left_inj]
  have ht1 : ∀ x, x ∉ range i₁ → t x = 1 := fun x hx => by
    simp only [t]
    rw [tubeLevel_eq_one h.left_inj fun ⟨v, _, e⟩ => hx ⟨v, e⟩]
    norm_num
  have hinv : ∀ w : EuclideanSpace ℝ (Fin 4), w ≠ 0 → EuclideanGeometry.inversion 0 1 w ≠ 0 :=
    fun w hw e => hw ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
  have hne₁ : ∀ v, v ≠ 0 → i₁ v ≠ i₁ 0 := fun v hv e => hv (h.left_inj e)
  have hneck : ∀ w, w ≠ 0 →
      j₂ (i₂ w) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 w)) := fun w hw => by
    rw [h.glue _ (hinv w hw), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have hg₂ : ∀ w, w ≠ 0 → g (j₂ (i₂ w)) = max (-(3 / 4)) (min (1 / ‖w‖ - 1) 1) := fun w hw => by
    rw [hneck w hw, hg₁ _ (hne₁ _ (hinv w hw)), ht, norm_inversion_zero]
  have hg₀ : ∀ y, y ∉ range i₂ → g (j₂ y) = -(3 / 4) := fun y hy => by
    refine if_neg fun ⟨x, hx, e⟩ => hy ?_
    obtain ⟨v, -, -, rfl⟩ := h.exists_of_eq hx (fun e' => hy ⟨0, e'.symm⟩) e
    exact mem_range_self _
  have hout₂ : ∀ y, y ∉ i₂ '' closedBall 0 4 → g (j₂ y) = -(3 / 4) := fun y hy => by
    by_cases hr : y ∈ range i₂
    · obtain ⟨w, rfl⟩ := hr
      have hw : 4 < ‖w‖ := lt_of_not_ge fun e => hy ⟨w, mem_closedBall_zero_iff.2 e, rfl⟩
      rw [hg₂ w (norm_pos_iff.1 (by linarith))]
      have h1 : 1 / ‖w‖ < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hw
      exact max_eq_left ((min_le_left _ _).trans (by linarith))
    · exact hg₀ y hr
  have hcase : ∀ z, (∃ x, x ≠ i₁ 0 ∧ j₁ x = z) ∨ ∃ y, y ∉ range i₂ ∧ j₂ y = z := fun z => by
    rcases h.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · by_cases hr : y ∈ range i₂
      · obtain ⟨w, rfl⟩ := hr
        have hw : w ≠ 0 := fun e => hy (congrArg i₂ e)
        exact Or.inl ⟨_, hne₁ _ (hinv w hw), (hneck w hw).symm⟩
      · exact Or.inr ⟨y, hr, rfl⟩
  have hmap : ∀ {C D : ClosedOrientedManifold 3} {U : BordismB C D} {f : U.carrier → W'.carrier}
      {x : U.carrier}, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x →
        Filter.map f (𝓝 x) = 𝓝 (f x) := by
    rintro C D U f x ⟨Φ, hΦ, he⟩
    rw [he hΦ, Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ))]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases hcase z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have hc : ContinuousAt t x :=
        (continuous_const.max hT.continuous).continuousAt
      rw [ContinuousAt, ← hmap (h.smooth₁ ⟨x, hx⟩), tendsto_map'_iff, hg₁ x hx]
      refine hc.congr' ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with u hu
      exact (hg₁ u hu).symm
    · have hy0 : y ≠ i₂ 0 := fun e => hy ⟨0, e.symm⟩
      have hcl : IsClosed (i₂ '' closedBall 0 4) :=
        ((isCompact_closedBall 0 4).image h.right.contMDiff.continuous).isClosed
      rw [ContinuousAt, ← hmap (h.smooth₂ ⟨y, hy0⟩), tendsto_map'_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun hm => hy (image_subset_range _ _ hm)] with u hu
      exact (hg₀ y hy).trans (hout₂ u hu).symm
  have hrad : ∀ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, |p.1| < 1 / 2 →
      ‖Manifold.radial p‖ = 1 + p.1 := fun p hp =>
    Manifold.norm_radial (by linarith [(abs_lt.1 hp).1])
  have hlt : ∀ p : ℝ × (ClosedOrientedManifold.sphere 3).carrier, |p.1| < 1 / 2 →
      Manifold.radial p ≠ 0 := fun p hp =>
    norm_pos_iff.1 (lt_of_lt_of_eq (by linarith [(abs_lt.1 hp).1]) (hrad p hp).symm)
  refine ⟨g,
    { continuous := hcont
      smooth := fun p hp => IsLocalDiffeomorphAt.comp _ _ (hT.smooth p hp)
        (h.smooth₁ ⟨_, hne₁ _ (hlt p hp)⟩)
      injOn := fun p hp q hq e =>
        hT.injOn hp hq (h.inj_left (hne₁ _ (hlt p hp)) (hne₁ _ (hlt q hq)) e)
      preserves := fun p hp => Manifold.Orientation.PreservesAt.comp
        (h.preserves₁ _ (hne₁ _ (hlt p hp))) (hT.preserves p hp)
        ((h.smooth₁ ⟨_, hne₁ _ (hlt p hp)⟩).contMDiffAt.mdifferentiableAt (by simp))
        ((hT.smooth p hp).contMDiffAt.mdifferentiableAt (by simp))
      eq := fun p hp => by
        refine (hg₁ _ (hne₁ _ (hlt p hp))).trans ((ht _).trans ?_)
        refine (congrArg (fun r : ℝ => max (-(3 / 4)) (min (r - 1) 1)) (hrad p hp)).trans ?_
        rw [add_sub_cancel_left, min_eq_left (by linarith [(abs_lt.1 hp).2]),
          max_eq_right (by linarith [(abs_lt.1 hp).1])]
      cover := fun z hz => ?_ }, ?_, ?_, fun y hy => by rw [hout₂ y hy]; norm_num, fun x hx => ?_⟩
  · rcases hcase z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hg₁ x hx] at hz
      have hz' : |tubeLevel i₁ (fun v => ‖v‖) x| < 1 / 2 := by
        simp only [t] at hz
        rcases le_total (-(3 / 4 : ℝ)) (tubeLevel i₁ (fun v => ‖v‖) x) with h' | h'
        · rwa [max_eq_right h'] at hz
        · rw [max_eq_left h'] at hz
          norm_num at hz
      obtain ⟨p, hp, e⟩ := hT.cover x hz'
      exact ⟨p, hp, congrArg j₁ e⟩
    · rw [hg₀ y hy] at hz
      norm_num at hz
  · ext z
    constructor
    · intro (hz : g z ≤ 0)
      rcases hcase z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [hg₁ x hx] at hz
        by_cases hr : x ∈ range i₁
        · obtain ⟨v, rfl⟩ := hr
          have hv : v ≠ 0 := fun e => hx (congrArg i₁ e)
          refine ⟨i₂ (EuclideanGeometry.inversion 0 1 v), ?_, (h.glue v hv).symm⟩
          rintro ⟨w, hw, e⟩
          rw [h.right_inj e, mem_ball_zero_iff, norm_inversion_zero,
            div_lt_one (norm_pos_iff.2 hv)] at hw
          rw [ht] at hz
          have := lt_of_lt_of_le (lt_min (sub_pos.2 hw) one_pos)
            (le_max_right (-(3 / 4) : ℝ) (min (‖v‖ - 1) 1))
          linarith
        · rw [ht1 x hr] at hz
          norm_num at hz
      · exact ⟨y, fun hm => hy (image_subset_range _ _ hm), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      show g (j₂ y) ≤ 0
      by_cases hr : y ∈ range i₂
      · obtain ⟨w, rfl⟩ := hr
        have hw : 1 ≤ ‖w‖ := le_of_not_gt fun e => hy ⟨w, mem_ball_zero_iff.2 e, rfl⟩
        rw [hg₂ w (norm_pos_iff.1 (by linarith))]
        have : 1 / ‖w‖ ≤ 1 := (div_le_one (by linarith)).2 hw
        exact max_le (by norm_num) ((min_le_left _ _).trans (by linarith))
      · rw [hg₀ y hr]
        norm_num
  · ext z
    constructor
    · intro (hz : 0 ≤ g z)
      rcases hcase z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [hg₁ x hx] at hz
        refine ⟨x, ?_, rfl⟩
        rintro ⟨v, hv, rfl⟩
        rw [mem_ball_zero_iff] at hv
        rw [ht] at hz
        have := max_lt (show -(3 / 4 : ℝ) < 0 by norm_num)
          (lt_of_le_of_lt (min_le_left _ _) (sub_neg.2 hv) : min (‖v‖ - 1) 1 < 0)
        linarith
      · rw [hg₀ y hy] at hz
        norm_num at hz
    · rintro ⟨x, hx, rfl⟩
      show 0 ≤ g (j₁ x)
      rw [hg₁ x fun e => hx ⟨0, mem_ball_self one_pos, e.symm⟩]
      by_cases hr : x ∈ range i₁
      · obtain ⟨v, rfl⟩ := hr
        have hv : 1 ≤ ‖v‖ := le_of_not_gt fun e => hx ⟨v, mem_ball_zero_iff.2 e, rfl⟩
        rw [ht]
        exact le_max_of_le_right (le_min (by linarith) zero_le_one)
      · rw [ht1 x hr]
        norm_num
  · have hx0 : x ≠ i₁ 0 := fun e => hx ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
    rw [hg₁ x hx0]
    by_cases hr : x ∈ range i₁
    · obtain ⟨v, rfl⟩ := hr
      have hv : 4 < ‖v‖ := lt_of_not_ge fun e => hx ⟨v, mem_closedBall_zero_iff.2 e, rfl⟩
      rw [ht]
      exact lt_max_of_lt_right (lt_min (by linarith) (by norm_num))
    · rw [ht1 x hr]
      norm_num

/-- **A domain of a sum is cut along the neck.** -/
theorem IsSumData.exists_cut_neck (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂)
    {M' N' : ClosedOrientedManifold 3} {U : BordismB M' N'} {ι : U.carrier → W'.carrier}
    (hU : IsDomain W'.orientation U ι)
    (hband : ∀ v : EuclideanSpace ℝ (Fin 4), 1 / 4 < ‖v‖ → ‖v‖ < 4 →
      range ι ∈ 𝓝 (j₁ (i₁ v)))
    (hin : ∀ x, ∃ y, y ∉ i₂ '' closedBall 0 4 ∧ j₂ y = ι (U.inEnd x))
    (hout : ∀ b, ∃ x, x ∉ i₁ '' closedBall 0 4 ∧ j₁ x = ι (U.outEnd b)) :
    ∃ (U₁ : BordismB M' (ClosedOrientedManifold.sphere 3))
      (U₂ : BordismB (ClosedOrientedManifold.sphere 3) N') (κ₁ : U₁.carrier → S.carrier)
      (κ₂ : U₂.carrier → W.carrier),
      (Hom.mk U₁).comp (Hom.mk U₂) = Hom.mk U ∧ IsDomain S.orientation U₁ κ₁ ∧
      IsDomain W.orientation U₂ κ₂ ∧ range κ₁ = (i₂ '' ball 0 1)ᶜ ∩ j₂ ⁻¹' range ι ∧
      range κ₂ = (i₁ '' ball 0 1)ᶜ ∩ j₁ ⁻¹' range ι ∧
      (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        κ₁ (U₁.outEnd z) = i₂ (z : EuclideanSpace ℝ (Fin 4))) ∧
      (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        κ₂ (U₂.inEnd z) = i₁ (z : EuclideanSpace ℝ (Fin 4))) ∧
      (∀ x, j₂ (κ₁ (U₁.inEnd x)) = ι (U.inEnd x)) ∧
      ∀ b, j₁ (κ₂ (U₂.outEnd b)) = ι (U.outEnd b) := by
  obtain ⟨g, hg, hgle, hlge, hgin, hgout⟩ := h.exists_neckLevel
  obtain ⟨U₁, U₂, ι₁, ι₂, hc, h₁, h₂, hr₁, hr₂, he₁, he₂, hi₁, ho₂⟩ :=
    hU.exists_cut_tubeLevel hg
      (fun p hp => by
        have e := Manifold.norm_radial (p := p) (by linarith [(abs_lt.1 hp).1])
        exact hband _ (by linarith [(abs_lt.1 hp).1]) (by linarith [(abs_lt.1 hp).2]))
      (fun x => by obtain ⟨y, hy, e⟩ := hin x; exact e ▸ hgin y hy)
      (fun b => by obtain ⟨x, hx, e⟩ := hout b; exact e ▸ hgout x hx)
  rw [hgle] at hr₁
  rw [hlge] at hr₂
  have : Nonempty S.carrier := ⟨i₂ 0⟩
  have : Nonempty W.carrier := ⟨i₁ 0⟩
  have hs₁ : (i₂ '' ball 0 1)ᶜ ⊆ ({i₂ 0}ᶜ : Set S.carrier) := fun y hy e =>
    hy ⟨0, mem_ball_self one_pos, e.symm⟩
  have hs₂ : (i₁ '' ball 0 1)ᶜ ⊆ ({i₁ 0}ᶜ : Set W.carrier) := fun x hx e =>
    hx ⟨0, mem_ball_self one_pos, e.symm⟩
  have hm₁ : ∀ w, ι₁ w ∈ j₂ '' {i₂ 0}ᶜ := fun w => image_mono hs₁ (hr₁.subset ⟨w, rfl⟩).2
  have hm₂ : ∀ w, ι₂ w ∈ j₁ '' {i₁ 0}ᶜ := fun w => image_mono hs₂ (hr₂.subset ⟨w, rfl⟩).2
  refine ⟨U₁, U₂, invFunOn j₂ {i₂ 0}ᶜ ∘ ι₁, invFunOn j₁ {i₁ 0}ᶜ ∘ ι₂, hc,
    h₁.pull isOpen_compl_singleton h.injOn₂ (fun y hy => ⟨h.smooth₂ ⟨y, hy⟩, h.preserves₂ y hy⟩)
      (range_subset_iff.2 hm₁),
    h₂.pull isOpen_compl_singleton h.injOn₁ (fun x hx => ⟨h.smooth₁ ⟨x, hx⟩, h.preserves₁ x hx⟩)
      (range_subset_iff.2 hm₂), ?_, ?_, fun z => ?_, fun z => ?_,
    fun x => (invFunOn_eq (hm₁ _)).trans (hi₁ x), fun b => (invFunOn_eq (hm₂ _)).trans (ho₂ b)⟩
  · ext y
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨hw, y, hy, e⟩ := hr₁.subset (mem_range_self w)
      have e' : invFunOn j₂ {i₂ 0}ᶜ (ι₁ w) = y :=
        h.injOn₂ (invFunOn_mem (hm₁ w)) (hs₁ hy) ((invFunOn_eq (hm₁ w)).trans e.symm)
      rw [comp_apply, e']
      exact ⟨hy, show j₂ y ∈ range ι from e ▸ hw⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨w, hw⟩ := hr₁.symm.subset ⟨hy', y, hy, rfl⟩
      exact ⟨w, h.injOn₂ (invFunOn_mem (hm₁ w)) (hs₁ hy) ((invFunOn_eq (hm₁ w)).trans hw)⟩
  · ext x
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨hw, x, hx, e⟩ := hr₂.subset (mem_range_self w)
      have e' : invFunOn j₁ {i₁ 0}ᶜ (ι₂ w) = x :=
        h.injOn₁ (invFunOn_mem (hm₂ w)) (hs₂ hx) ((invFunOn_eq (hm₂ w)).trans e.symm)
      rw [comp_apply, e']
      exact ⟨hx, show j₁ x ∈ range ι from e ▸ hw⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨w, hw⟩ := hr₂.symm.subset ⟨hx', x, hx, rfl⟩
      exact ⟨w, h.injOn₁ (invFunOn_mem (hm₂ w)) (hs₂ hx) ((invFunOn_eq (hm₂ w)).trans hw)⟩
  · have hz : (z : EuclideanSpace ℝ (Fin 4)) ≠ 0 := ne_zero_of_mem_unit_sphere z
    refine h.injOn₂ (invFunOn_mem (hm₁ _)) (fun e => hz (h.right_inj e))
      ((invFunOn_eq (hm₁ _)).trans ((he₁ z).trans ?_))
    show j₁ (i₁ (Manifold.radial (0, z))) = _
    rw [show Manifold.radial (0, z) = (z : EuclideanSpace ℝ (Fin 4)) by simp [Manifold.radial],
      h.glue _ hz, EuclideanGeometry.inversion_of_mem_sphere z.2]
  · have hz : (z : EuclideanSpace ℝ (Fin 4)) ≠ 0 := ne_zero_of_mem_unit_sphere z
    refine h.injOn₁ (invFunOn_mem (hm₂ _)) (fun e => hz (h.left_inj e))
      ((invFunOn_eq (hm₂ _)).trans ((he₂ z).trans ?_))
    simp [Manifold.radial]

/-- A ball of space of either orientation lies far from the origin. -/
theorem exists_farBall :
    ∃ s s' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ s ∧
      Injective s ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) s ∧
      (∀ v, 4 < ‖s v‖) ∧
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ s' ∧
      Injective s' ∧
      (Manifold.Orientation.euclidean 4).Reverses (Manifold.Orientation.euclidean 4) s' ∧
      ∀ v, 4 < ‖s' v‖ := by
  have hU : IsOpen {v : EuclideanSpace ℝ (Fin 4) | 4 < ‖v‖} :=
    isOpen_lt continuous_const continuous_norm
  obtain ⟨s, hsd, hsi, hso, hsU⟩ := exists_ball_subset (n := 3) hU
    ⟨EuclideanSpace.single 0 5, by simp [mem_ofPred_eq]; norm_num⟩
  let r := (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
  have hr : ∀ v, (Manifold.Orientation.euclidean 4).PreservesAt
      (-Manifold.Orientation.euclidean 4) r v := fun v => by
    refine Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_
    rw [show fderiv ℝ r v = r.toContinuousLinearEquiv.toContinuousLinearMap from
      r.toContinuousLinearEquiv.fderiv]
    show LinearMap.det r.toLinearEquiv.toLinearMap < 0
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  refine ⟨s, r ∘ s, hsd, hsi, hso, fun v => hsU (mem_range_self v),
    fun v => IsLocalDiffeomorphAt.comp _ _ (hsd v)
      (r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _), r.injective.comp hsi,
    fun v => Manifold.Orientation.PreservesAt.comp (hr _)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hso v)
      (r.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt)
      ((hsd v).contMDiffAt.mdifferentiableAt (by simp)), fun v => ?_⟩
  rw [comp_apply, LinearIsometryEquiv.norm_map]
  exact hsU (mem_range_self v)

/-- A point of a summand far from the centre of the neck is apart from the one of the other
summand far from it. -/
theorem IsSumData.far_disjoint (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂) {y : S.carrier}
    {x : W.carrier} (hy : y ∉ i₂ '' closedBall 0 1) (hx : x ∉ i₁ '' closedBall 0 1) :
    j₂ y ≠ j₁ x := fun e => by
  obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq
    (fun e' => hx ⟨0, mem_closedBall_self zero_le_one, e'.symm⟩)
    (fun e' => hy ⟨0, mem_closedBall_self zero_le_one, e'.symm⟩) e.symm
  have h1 : 1 < ‖v‖ := lt_of_not_ge fun h' => hx ⟨v, mem_closedBall_zero_iff.2 h', rfl⟩
  refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
  rw [norm_inversion_zero, div_le_one (by linarith)]
  linarith

/-- Balls far from the centre of the summand: a positive one in the summand, read in the sum, and
a negative one. -/
theorem IsSumData.exists_farBall_right (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂) :
    ∃ k : EuclideanSpace ℝ (Fin 4) → S.carrier, S.IsBall k ∧ W'.IsBall (j₂ ∘ k) ∧
      ∀ v, k v ∈ range i₂ ∧ k v ∉ i₂ '' closedBall 0 4 := by
  obtain ⟨-, s, -, -, -, -, hd, hi, ho, hn⟩ := exists_farBall
  have hne : ∀ v, i₂ (s v) ≠ i₂ 0 := fun v e => by
    have := hn v
    rw [h.right_inj e, norm_zero] at this
    linarith
  have hk : S.IsBall (i₂ ∘ s) :=
    ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hd v) (h.right _), h.right_inj.comp hi,
      fun v => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_neg_left_iff.2 (h.reverses _))
        (ho v) ((h.right _).contMDiffAt.mdifferentiableAt (by simp))
        ((hd v).contMDiffAt.mdifferentiableAt (by simp))⟩
  refine ⟨i₂ ∘ s, hk, ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hk.1 v) (h.smooth₂ ⟨_, hne v⟩),
      fun v w e => hk.2.1 (h.injOn₂ (hne v) (hne w) e),
      fun v => Manifold.Orientation.PreservesAt.comp (h.preserves₂ _ (hne v)) (hk.2.2 v)
        ((h.smooth₂ ⟨_, hne v⟩).contMDiffAt.mdifferentiableAt (by simp))
        ((hk.1 v).contMDiffAt.mdifferentiableAt (by simp))⟩,
    fun v => ⟨mem_range_self _, fun ⟨w, hw, e⟩ => ?_⟩⟩
  rw [h.right_inj e] at hw
  exact not_le.2 (hn v) (mem_closedBall_zero_iff.1 hw)

/-- A level read backwards, the orientation of the ambient manifold reversed. -/
theorem IsTubeLevel.flip {m : ℕ} {L : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
    {β : ℝ × L.carrier → X} {g : X → ℝ} (h : IsTubeLevel (-o) β g) :
    IsTubeLevel o (β ∘ Prod.map Neg.neg id) (-g) where
  continuous := h.continuous.neg
  smooth p hp := IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.prodMap
      ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph p.1)
      ((Diffeomorph.refl (𝓡 m) L.carrier ∞).isLocalDiffeomorph p.2))
    (h.smooth (-p.1, p.2) (by simpa using hp))
  injOn p hp q hq e := by
    have := Prod.ext_iff.1 (h.injOn (x₁ := (-p.1, p.2)) (x₂ := (-q.1, q.2))
      (by simpa using hp) (by simpa using hq) e)
    exact Prod.ext (neg_injective this.1) this.2
  preserves p hp := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Neg.neg : ℝ → ℝ) p.1 :=
      (differentiableAt_id.neg).mdifferentiableAt
    have h2 : (Manifold.lineOrientation.prod L.orientation).PreservesAt
        (-(Manifold.lineOrientation.prod L.orientation)) (Prod.map Neg.neg id) p := by
      rw [← Manifold.Orientation.neg_prod]
      refine Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_)
        (L.orientation.preservesAt_id _) h1 mdifferentiableAt_id
      rw [show fderiv ℝ (Neg.neg : ℝ → ℝ) p.1 = -ContinuousLinearMap.id ℝ ℝ from
        ((hasFDerivAt_id p.1).neg).fderiv, ContinuousLinearMap.det, LinearMap.det_ring]
      simp
    have h3 := Manifold.Orientation.PreservesAt.comp
      (f := (Prod.map Neg.neg id : ℝ × L.carrier → ℝ × L.carrier)) (x := p)
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preserves (-p.1, p.2) (by simpa using hp)))
      h2 ((h.smooth (-p.1, p.2) (by simpa using hp)).contMDiffAt.mdifferentiableAt (by simp))
      (MDifferentiableAt.prodMap (I := 𝓘(ℝ, ℝ)) (f := (Neg.neg : ℝ → ℝ)) (g := id) h1
        (mdifferentiableAt_id (x := p.2)))
    rwa [show -(-o) = o from Manifold.Orientation.ext fun x => _root_.neg_neg (o.toFun x)] at h3
  eq p hp := by
    show -g (β (-p.1, p.2)) = p.1
    rw [h.eq _ (by simpa using hp), neg_neg]
  cover x hx := by
    obtain ⟨p, hp, e⟩ := h.cover x (by simpa using hx)
    exact ⟨(-p.1, p.2), by simpa using hp, by simpa using e⟩

/-- A closed bordism has a version without two given balls of opposite orientations. -/
theorem exists_isTwicePunctured
    {X : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {i i' : EuclideanSpace ℝ (Fin 4) → X.carrier} (hi : X.IsBall i)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i') (hinj : Injective i')
    (ho : (Manifold.Orientation.euclidean 4).Reverses X.orientation i')
    (hdis : Disjoint (i '' closedBall 0 1) (range i')) :
    ∃ (K : BordismB (ClosedOrientedManifold.sphere 3) (ClosedOrientedManifold.sphere 3))
      (ι : K.carrier → X.carrier), IsTwicePunctured X K ∧ IsDomain X.orientation K ι ∧
      range ι = (i '' ball 0 1 ∪ i' '' ball 0 1)ᶜ ∧
      (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ι (K.inEnd z) = i (z : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ι (K.outEnd z) = i' (z : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨V, hV⟩ := exists_isPuncture (by norm_num) hi
  obtain ⟨-, j, hj, hjr, hjin, -⟩ := hV
  have hcl : IsClosed (i '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hi.1.contMDiff.continuous).isClosed
  have hT := (isTubeLevel_tubeLevel (o := -X.orientation) (isRadialCollar_radial (m := 3)
    (by norm_num)) hd hinj ho).flip
  have hrad : ∀ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      range j ∈ 𝓝 (i' (Manifold.radial p)) := fun p => by
    rw [hjr]
    exact mem_of_superset (hcl.isOpen_compl.mem_nhds (disjoint_right.1 hdis (mem_range_self _)))
      (compl_subset_compl.2 (image_mono ball_subset_closedBall))
  obtain ⟨K, -, κ, -, -, hK, -, hr, -, he, -, hin, -⟩ := hj.exists_cut_tubeLevel hT
    (fun p _ => hrad (-p.1, p.2))
    (fun z => by
      show -tubeLevel i' _ (j (V.inEnd z)) < _
      rw [tubeLevel_eq_one hinj]
      · norm_num
      · rintro ⟨v, -, e⟩
        exact disjoint_left.1 hdis
          ⟨(show Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 from z).1,
            sphere_subset_closedBall (Subtype.prop _), rfl⟩ ⟨v, e.trans (hjin z)⟩)
    (fun b => isEmptyElim b)
  have hr' : range κ = (i '' ball 0 1 ∪ i' '' ball 0 1)ᶜ := by
    rw [hr, hjr, compl_union]
    refine congrArg _ ?_
    have hb : ball (0 : EuclideanSpace ℝ (Fin 4)) 1 = {v | ‖v‖ < 1} := by
      ext v
      simp
    rw [hb, ← setOf_le_tubeLevel hinj]
    ext x
    simp
  have hin' : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      κ (K.inEnd z) = i (z : EuclideanSpace ℝ (Fin 4)) := fun z => (hin z).trans (hjin z)
  have hout' : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      κ (K.outEnd z) = i' (z : EuclideanSpace ℝ (Fin 4)) := fun z => by
    refine (he z).trans ?_
    show i' (Manifold.radial (-(0 : ℝ), z)) = _
    simp [Manifold.radial]
  exact ⟨K, κ, ⟨i, i', κ, hi, hd, hinj, ho, hdis, hK, hr', hin', hout'⟩, hK, hr', hin', hout'⟩

/-- **The puncture of a sum is the twice punctured summand followed by a puncture of the
bordism.** -/
theorem IsSumData.exists_puncture_comp {N : ClosedOrientedManifold 3}
    {W W' : BordismB (ClosedOrientedManifold.empty 3) N}
    {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier}
    {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}
    (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂) [ConnectedSpace W.carrier]
    [ConnectedSpace W'.carrier] {i : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {i' : EuclideanSpace ℝ (Fin 4) → W'.carrier}
    {V V' : BordismB (ClosedOrientedManifold.sphere 3) N} (hV : W.IsPuncture i V)
    (hV' : W'.IsPuncture i' V') :
    ∃ K, IsTwicePunctured S K ∧ (Hom.mk K).comp (Hom.mk V) = Hom.mk V' := by
  obtain ⟨k, hk, hjk, hkr⟩ := h.exists_farBall_right
  obtain ⟨V₀, hV₀⟩ := exists_isPuncture (by norm_num) hjk
  rw [Hom.mk_eq_mk (hV'.equiv hV₀)]
  obtain ⟨-, j, hj, hjr, hjin, hjout⟩ := hV₀
  have hne : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → i₁ v ≠ i₁ 0 := fun v hv e =>
    hv (h.left_inj e)
  have hk0 : ∀ u, k u ≠ i₂ 0 := fun u e =>
    (hkr u).2 ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hkv : ∀ u v, 1 / 4 ≤ ‖v‖ → j₂ (k u) ≠ j₁ (i₁ v) := fun u v hv e => by
    have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨v', -, h1, h2⟩ := h.exists_of_eq (hne v hv0) (hk0 u) e.symm
    obtain rfl := h.left_inj h1
    refine (hkr u).2 ⟨_, mem_closedBall_zero_iff.2 ?_, h2.symm⟩
    rw [norm_inversion_zero, div_le_iff₀ (by linarith)]
    linarith
  have hcl : IsClosed ((j₂ ∘ k) '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hjk.1.contMDiff.continuous).isClosed
  obtain ⟨U₁, U₂, κ₁, κ₂, hc, h₁, h₂, hr₁, hr₂, ho₁, hi₂, hi₁, ho₂⟩ := h.exists_cut_neck hj
    (fun v hv _ => by
      rw [hjr]
      exact mem_of_superset (hcl.isOpen_compl.mem_nhds fun ⟨u, _, e⟩ => hkv u v hv.le e)
        (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
    (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      ⟨k (z : EuclideanSpace ℝ (Fin 4)), (hkr _).2, (hjin z).symm⟩)
    (fun b => ⟨W.outEnd b,
      fun ⟨v, _, e⟩ => h.isBall.notMem_boundary v (e ▸ outEnd_mem_boundary W b),
      (h.map_outEnd b).trans (hjout b).symm⟩)
  obtain ⟨σ, hσd, hσi, hσo, hσn, hσid⟩ := Manifold.exists_ballShrink (n := 3)
  have hσb : σ '' ball 0 1 = ball 0 1 :=
    (image_congr fun v hv => hσid v (mem_ball_zero_iff.1 hv).le).trans (image_id _)
  have hK : IsTwicePunctured S U₁ := by
    refine ⟨k, i₂ ∘ σ, κ₁, hk, fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (h.right _),
      h.right_inj.comp hσi, fun v => Manifold.Orientation.PreservesAt.comp (h.reverses _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo v)
        ((h.right _).contMDiffAt.mdifferentiableAt (by simp))
        ((hσd v).contMDiffAt.mdifferentiableAt (by simp)),
      disjoint_left.2 ?_, h₁, ?_, fun z => ?_, fun z => (ho₁ z).trans ?_⟩
    · rintro _ ⟨u, -, rfl⟩ ⟨v, e⟩
      exact (hkr u).2 ⟨σ v, mem_closedBall_zero_iff.2 ((hσn v).le.trans (by norm_num)), e⟩
    · rw [hr₁, hjr, image_comp i₂ σ, hσb, compl_union, inter_comm]
      ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_preimage, image_comp]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun ⟨u, hu, e⟩ => h1 ⟨k u, ⟨u, hu, rfl⟩, congrArg j₂ e⟩, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
        exact h1 ⟨u, hu, h.injOn₂ (hk0 u)
          (fun e' : y = i₂ 0 => h2 ⟨0, mem_ball_self one_pos, e'.symm⟩) e⟩
    · refine h.injOn₂ (fun e => ?_) (hk0 _) ((hi₁ z).trans (hjin z))
      exact (hr₁.subset (mem_range_self _)).1 ⟨0, mem_ball_self one_pos, e.symm⟩
    · rw [comp_apply, hσid _ (norm_eq_of_mem_sphere z).le]
  have hP : W.IsPuncture i₁ U₂ := by
    refine ⟨h.isBall, κ₂, h₂, ?_, hi₂, fun b => h.injOn₁ ?_ (fun e => ?_)
      ((ho₂ b).trans ((hjout b).trans (h.map_outEnd b).symm))⟩
    · rw [hr₂, hjr, inter_eq_left]
      rintro x hx ⟨u, -, e⟩
      have hx0 : x ≠ i₁ 0 := fun e' => hx ⟨0, mem_ball_self one_pos, e'.symm⟩
      obtain ⟨v, -, rfl, -⟩ := h.exists_of_eq hx0 (hk0 u) e.symm
      exact hkv u v ((by norm_num : (1 / 4 : ℝ) ≤ 1).trans
        (le_of_not_gt fun hv => hx ⟨v, mem_ball_zero_iff.2 hv, rfl⟩)) e
    · exact fun e => (hr₂.subset (mem_range_self _)).1 ⟨0, mem_ball_self one_pos, e.symm⟩
    · exact h.isBall.notMem_boundary 0 (e ▸ outEnd_mem_boundary W b)
  exact ⟨U₁, hK, by rw [← hc, Hom.mk_eq_mk (hV.equiv hP)]⟩

/-- **A sum of two closed bordisms without two balls is the composite of the two summands without
two balls.** -/
theorem IsSumData.exists_twicePunctured_comp
    {W W' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier}
    {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}
    (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂) [ConnectedSpace W'.carrier]
    {K : BordismB (ClosedOrientedManifold.sphere 3) (ClosedOrientedManifold.sphere 3)}
    (hK : IsTwicePunctured W' K) :
    ∃ K₂ K₁, IsTwicePunctured S K₂ ∧ IsTwicePunctured W K₁ ∧
      (Hom.mk K₂).comp (Hom.mk K₁) = Hom.mk K := by
  obtain ⟨k, hk, hjk, hkr⟩ := h.exists_farBall_right
  obtain ⟨-, s, -, -, -, -, hsd, hsi, hso, hsn⟩ := exists_farBall
  obtain ⟨σ, hσd, hσi, hσo, hσn, hσid⟩ := Manifold.exists_ballShrink (n := 3)
  have hσb : σ '' ball 0 1 = ball 0 1 :=
    (image_congr fun v hv => hσid v (mem_ball_zero_iff.1 hv).le).trans (image_id _)
  have hk0 : ∀ u, k u ≠ i₂ 0 := fun u e =>
    (hkr u).2 ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hs4 : ∀ u, i₁ (s u) ∉ i₁ '' closedBall 0 4 := fun u ⟨v, hv, e⟩ => by
    rw [h.left_inj e] at hv
    exact not_le.2 (hsn u) (mem_closedBall_zero_iff.1 hv)
  have hs0 : ∀ u, i₁ (s u) ≠ i₁ 0 := fun u e =>
    hs4 u ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hld : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ (i₁ ∘ s) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (hsd v) (h.left _)
  have hlo : (Manifold.Orientation.euclidean 4).Reverses W.orientation (i₁ ∘ s) := fun v =>
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h.preserves _)) (hso v)
      ((h.left _).contMDiffAt.mdifferentiableAt (by simp))
      ((hsd v).contMDiffAt.mdifferentiableAt (by simp))
  let c' : EuclideanSpace ℝ (Fin 4) → W'.carrier := j₁ ∘ i₁ ∘ s
  have hc'i : Injective c' := fun u v e =>
    hsi (h.left_inj (h.injOn₁ (hs0 u) (hs0 v) e))
  obtain ⟨K', ι, hK', hι, hιr, hιi, hιo⟩ := exists_isTwicePunctured (i' := c') hjk
    (fun v => IsLocalDiffeomorphAt.comp _ _ (hld v) (h.smooth₁ ⟨_, hs0 v⟩)) hc'i
    (fun v => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preserves₁ _ (hs0 v))) (hlo v)
      ((h.smooth₁ ⟨_, hs0 v⟩).contMDiffAt.mdifferentiableAt (by simp))
      ((hld v).contMDiffAt.mdifferentiableAt (by simp)))
    (disjoint_left.2 fun x ⟨u, _, e⟩ ⟨v, e'⟩ =>
      h.far_disjoint (fun hm => (hkr u).2 (image_mono (closedBall_subset_closedBall
        (by norm_num)) hm)) (fun hm => hs4 v (image_mono (closedBall_subset_closedBall
        (by norm_num)) hm)) (e.trans e'.symm))
  rw [Hom.mk_eq_mk (hK.equiv hK')]
  have hband : ∀ u v, 1 / 4 ≤ ‖v‖ → j₂ (k u) ≠ j₁ (i₁ v) := fun u v hv e => by
    have hv0 : i₁ v ≠ i₁ 0 := fun e' => by
      rw [h.left_inj e', norm_zero] at hv
      norm_num at hv
    obtain ⟨v', -, h1, h2⟩ := h.exists_of_eq hv0 (hk0 u) e.symm
    obtain rfl := h.left_inj h1
    refine (hkr u).2 ⟨_, mem_closedBall_zero_iff.2 ?_, h2.symm⟩
    rw [norm_inversion_zero, div_le_iff₀ (by linarith)]
    linarith
  have hcl : IsClosed ((j₂ ∘ k) '' closedBall 0 1 ∪ c' '' closedBall 0 1) :=
    (((isCompact_closedBall 0 1).image hjk.1.contMDiff.continuous).union
      ((isCompact_closedBall 0 1).image ((IsLocalDiffeomorph.contMDiff
        (fun v => IsLocalDiffeomorphAt.comp _ _ (hld v) (h.smooth₁ ⟨_, hs0 v⟩) :
          IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ c')).continuous))).isClosed
  obtain ⟨U₁, U₂, κ₁, κ₂, hc, h₁, h₂, hr₁, hr₂, ho₁, hi₂, hi₁, ho₂⟩ := h.exists_cut_neck hι
    (fun v hv hv' => by
      rw [hιr]
      refine mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) (compl_subset_compl.2
        (union_subset_union (image_mono ball_subset_closedBall)
          (image_mono ball_subset_closedBall)))
      rintro (⟨u, -, e⟩ | ⟨u, -, e⟩)
      · exact hband u v hv.le e
      · have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
        refine hs4 u ⟨v, mem_closedBall_zero_iff.2 hv'.le, h.injOn₁ (fun e' => hv0 (h.left_inj e'))
          (hs0 u) e.symm⟩)
    (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      ⟨k (z : EuclideanSpace ℝ (Fin 4)), (hkr _).2, (hιi z).symm⟩)
    (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      ⟨i₁ (s (z : EuclideanSpace ℝ (Fin 4))), hs4 _, (hιo z).symm⟩)
  refine ⟨U₁, U₂, ⟨k, i₂ ∘ σ, κ₁, hk,
      fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (h.right _), h.right_inj.comp hσi,
      fun v => Manifold.Orientation.PreservesAt.comp (h.reverses _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo v)
        ((h.right _).contMDiffAt.mdifferentiableAt (by simp))
        ((hσd v).contMDiffAt.mdifferentiableAt (by simp)),
      disjoint_left.2 ?_, h₁, ?_, fun z => ?_, fun z => (ho₁ z).trans ?_⟩,
    ⟨i₁ ∘ σ, i₁ ∘ s, κ₂, ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (h.left _),
      h.left_inj.comp hσi, fun v => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h.preserves _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo v)
        ((h.left _).contMDiffAt.mdifferentiableAt (by simp))
        ((hσd v).contMDiffAt.mdifferentiableAt (by simp))⟩,
      hld, h.left_inj.comp hsi, hlo, disjoint_left.2 ?_, h₂, ?_, fun z => (hi₂ z).trans ?_,
      fun z => ?_⟩, hc⟩
  · rintro _ ⟨u, -, rfl⟩ ⟨v, e⟩
    exact (hkr u).2 ⟨σ v, mem_closedBall_zero_iff.2 ((hσn v).le.trans (by norm_num)), e⟩
  · rw [hr₁, hιr, image_comp i₂ σ, hσb]
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_union, not_or]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨fun ⟨u, hu, e⟩ => h2 ⟨u, hu, congrArg j₂ e⟩, h1⟩
    · rintro ⟨h1, h2⟩
      have hy : y ≠ i₂ 0 := fun e' => h2 ⟨0, mem_ball_self one_pos, e'.symm⟩
      refine ⟨h2, fun ⟨u, hu, e⟩ => h1 ⟨u, hu, h.injOn₂ (hk0 u) hy e⟩, fun ⟨u, _, e⟩ => ?_⟩
      obtain ⟨v, hv, hxv, rfl⟩ := h.exists_of_eq (hs0 u) hy e
      refine h2 ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      have hn := hsn u
      rw [h.left_inj hxv] at hn
      rw [norm_inversion_zero, div_lt_one (by linarith)]
      linarith
  · refine h.injOn₂ (fun e => ?_) (hk0 _) ((hi₁ z).trans (hιi z))
    exact (hr₁.subset (mem_range_self _)).1 ⟨0, mem_ball_self one_pos, e.symm⟩
  · rw [comp_apply, hσid _ (norm_eq_of_mem_sphere z).le]
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, e⟩
    exact hs4 v ⟨σ u, mem_closedBall_zero_iff.2 ((hσn u).le.trans (by norm_num)), e.symm⟩
  · rw [hr₂, hιr, image_comp i₁ σ, hσb]
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_union, not_or]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, fun ⟨u, hu, e⟩ => h2 ⟨u, hu, congrArg j₁ e⟩⟩
    · rintro ⟨h1, h2⟩
      have hx : x ≠ i₁ 0 := fun e' => h1 ⟨0, mem_ball_self one_pos, e'.symm⟩
      refine ⟨h1, ?_, fun ⟨u, hu, e⟩ => h2 ⟨u, hu, h.injOn₁ (hs0 u) hx e⟩⟩
      rintro ⟨u, -, e⟩
      obtain ⟨v, -, rfl, -⟩ := h.exists_of_eq hx (hk0 u) e.symm
      exact hband u v ((by norm_num : (1 / 4 : ℝ) ≤ 1).trans
        (le_of_not_gt fun hv => h1 ⟨v, mem_ball_zero_iff.2 hv, rfl⟩)) e
  · rw [comp_apply, hσid _ (norm_eq_of_mem_sphere z).le]
  · refine h.injOn₁ (fun e => ?_) (hs0 _) ((ho₂ z).trans (hιo z))
    exact (hr₂.subset (mem_range_self _)).1 ⟨0, mem_ball_self one_pos, e.symm⟩

/-- A sum of two connected bordisms is connected. -/
theorem IsInteriorSum.connectedSpace [ConnectedSpace W.carrier] [ConnectedSpace S.carrier]
    (hs : IsInteriorSum S W W') : ConnectedSpace W'.carrier := by
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := hs.exists_euclidean
  have hp : ∀ {C C' : ClosedOrientedManifold 3} {U : BordismB C C'} [ConnectedSpace U.carrier]
      (i : EuclideanSpace ℝ (Fin 4) → U.carrier),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i →
        IsPreconnected ({i 0}ᶜ : Set U.carrier) := by
    intro C C' U _ i hi
    obtain ⟨O, hO, h0, -, hO'⟩ := Manifold.exists_isOpen_isPreconnected_diff_singleton
      (I := 𝓡∂ 4) rank_euclidean_four
      (((hi 0).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) univ_mem
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_univ.diff_singleton_of_isOpen hO (subset_univ _) h0 hO'
  have : Nonempty W'.carrier := ⟨j₁ (i₁ 0)⟩
  refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := inferInstance }
  rw [← hd.cover]
  obtain ⟨e, he⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  refine IsPreconnected.union' ⟨j₁ (i₁ e), hd.inter.symm.subset ⟨_, ⟨e, he, rfl⟩, rfl⟩⟩
    ((hp i₁ hd.left).image j₁ fun x hx => ?_) ((hp i₂ hd.right).image j₂ fun x hx => ?_)
  · exact (hd.smooth₁ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  · exact (hd.smooth₂ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt

end BordismB
