/-
A slab with one critical point is a cylinder with a handle.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Feet
import Mathlib.Topology.UnitInterval

/-!
# The cylinder and the handle of a slab with one critical point

The bottom face of a slab with a Morse chart carries a continuous height: at the foot of a point
of the contact set it is the height of the exit of that point, elsewhere it is the top.  The flow
lines from the bottom face up to this height form an embedded cylinder, the exits of the points of
the region form an embedded product of two closed balls, the two fill the slab and meet in the
product of the sphere with the ball only.

## Main results

* `BordismPresentation.Handle.IsHandleDatum.exists_height`: the height.
* `BordismPresentation.Handle.IsHandleDatum.exists_cylinder_handle`: the two pieces.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Metric

noncomputable section

namespace BordismPresentation.Handle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [CompactSpace F] [T2Space F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]
  {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : W → ℝ} {X : (x : W) → TangentSpace I x} {p : W} {a b : ℝ}
  {e₀ : EuclideanHalfSpace 1 × F → W} {e₁ : EuclideanHalfSpace 1 × G → W}
  {χ : OpenPartialHomeomorph W (U × V)} {ρ η : ℝ}

namespace IsHandleDatum

omit [T2Space W] [CompactSpace F] [T2Space F] [FiniteDimensional ℝ U]
  [FiniteDimensional ℝ V] in
/-- The bottom face lies continuously in the slab. -/
theorem continuous_bottom (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) :
    Continuous fun y => e₀ (halfLineMk 0, y) := by
  obtain ⟨ε, hε, -, hval, -⟩ := D.isSlab.bottom
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h0 : (halfLineMk (0 : ℝ)).1 0 < ε :=
    (halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))).trans_lt hε
  exact (hval (halfLineMk 0, y) h0).1.contMDiffAt.continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

omit [T2Space F] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
/-- The feet depend continuously on the points of the region. -/
theorem continuous_foot (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {K : Type*}
    [TopologicalSpace K] {z : K → U × V} (hz : Continuous z) (hzR : ∀ k, z k ∈ region η)
    {y : K → F} (hy : ∀ k, IsFoot I f X p a e₀ χ (z k) (y k)) : Continuous y := by
  refine (D.continuous_bottom.isClosedEmbedding fun _ _ e => D.bottom_injective e).isInducing
    |>.continuous_iff.2 (continuous_iff_continuousAt.2 fun k => ?_)
  have hc : Continuous (quad : U × V → ℝ) := by unfold quad; fun_prop
  refine D.isSlab.continuousAt_start (y := fun k => χ.symm (z k))
    (τ := fun k => f p + quad (z k) - a) ?_ ?_ hy
  · exact (χ.continuousAt_symm (D.isMorseChart.slab_subset_target D.slab_le
      (region_subset_slab D.pos (hzR k)))).comp hz.continuousAt
  · exact ((continuous_const.add (hc.comp hz)).sub continuous_const).continuousAt

omit [CompactSpace F] [T2Space F] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
/-- Near the foot of a point of the contact set below the level `η` all points are such feet. -/
theorem eventually_exists_foot (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z : U × V}
    (hz : z ∈ contact η) (hq : quad z < η) {y₀ : F} (hy₀ : IsFoot I f X p a e₀ χ z y₀) :
    ∀ᶠ y in 𝓝 y₀, ∃ z' ∈ contact η, quad z' < η ∧ IsFoot I f X p a e₀ χ z' y := by
  have hη := D.pos
  have hzr := contact_subset_region hz
  have hlow := neg_le_quad_of_mem_region hzr
  -- a point of the line just above the contact set
  set δ := min ((η - quad z) / 2) (η / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ₁ : δ ≤ (η - quad z) / 2 := min_le_left _ _
  have hδ₂ : δ ≤ η / 2 := min_le_right _ _
  have hl : IsLive z δ := by
    refine ⟨fun h => absurd h (fst_ne_zero_of_mem_contact hη hz), fun h2 => ?_⟩
    have : quad z = -η := by rw [quad, h2, hz.1]; simp
    linarith
  have hz0 : z ≠ 0 := fun e => fst_ne_zero_of_mem_contact hη hz (by rw [e]; rfl)
  have hline := D.flowLine_curve (region_subset_wide hη hzr) hδ.le (isLive_zero hz0) hl
    (by linarith) (by linarith)
  rw [stdCurve_zero, sub_zero] at hline
  have hfull : FlowLine I X p (f p + quad z - a + δ) (e₀ (halfLineMk 0, y₀))
      (χ.symm (stdCurve z δ)) := FlowLine.trans hy₀ hline
  have hmem : stdCurve z δ ∈ χ.target :=
    D.isMorseChart.slab_subset_target D.slab_le
      (region_subset_slab hη (stdCurve_mem_region hη hzr hl hδ.le (by linarith)))
  set O : Set W := χ.source ∩ χ ⁻¹' {z : U × V | ‖z.1‖ ^ 2 < η ∧ quad z < η} with hOdef
  have hO : IsOpen O := by
    have hc1 : Continuous fun z : U × V => ‖z.1‖ ^ 2 := by fun_prop
    have hc2 : Continuous (quad : U × V → ℝ) := by unfold quad; fun_prop
    exact χ.continuousOn.isOpen_inter_preimage χ.open_source
      ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const))
  have hx₁ : χ.symm (stdCurve z δ) ∈ O := by
    refine ⟨χ.map_target hmem, ?_⟩
    rw [mem_preimage, χ.right_inv hmem]
    refine ⟨norm_sq_fst_stdCurve_lt hη hl ?_, by rw [quad_stdCurve hl]; linarith⟩
    rw [contactLevel_of_mem_contact hη hz]
    linarith
  -- the lines of the same duration from nearby points of the bottom face
  obtain ⟨ε, hε, -, hval, -, hfl⟩ := D.isSlab.bottom
  set T := f p + quad z - a + δ with hT
  have hTpos : 0 < T := by linarith [D.lt_low]
  set e := min (ε / 2) (T / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have heε : e < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have heT : e < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hbot : ∀ y, FlowLine I X p e (e₀ (halfLineMk 0, y)) (e₀ (halfLineMk e, y)) := fun y =>
    (hfl 0 e y le_rfl he0.le heε).congr_time (sub_zero e)
  have hmk : (halfLineMk e).1 0 < ε :=
    (halfLineCoord_mk_of_nonneg he0.le).trans_lt heε
  obtain ⟨w, hw, hwx⟩ := hfull.exists_split (σ := e) ⟨he0.le, heT.le⟩
  rw [D.isSlab.unique_right hw (hbot y₀)] at hwx
  have hstart : a < f (e₀ (halfLineMk e, y₀)) := by
    rw [D.isSlab.apply_eq (hbot y₀), D.apply_bottom]; linarith
  have hend : f (χ.symm (stdCurve z δ)) < b := by
    rw [D.isMorseChart.apply_symm _ hmem, quad_stdCurve hl]
    linarith [D.high_lt]
  obtain ⟨Θ, N, δ', hΘ, -, -, hNo, hy₀N, hδ', hflow⟩ := D.isSlab.exists_flow hwx hstart hend
  have hend' : Θ (T - e) (e₀ (halfLineMk e, y₀)) = χ.symm (stdCurve z δ) :=
    D.isSlab.unique_right (hflow _ hy₀N (T - e) (by linarith) (by linarith)) hwx
  have hce : ContinuousAt (fun y => e₀ (halfLineMk e, y)) y₀ :=
    (hval (halfLineMk e, y₀) hmk).1.contMDiffAt.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hcθ : ContinuousAt (fun y => Θ (T - e) (e₀ (halfLineMk e, y))) y₀ :=
    hΘ.continuous.continuousAt.comp (continuousAt_const.prodMk hce)
  filter_upwards [hce.eventually (hNo.mem_nhds hy₀N),
    hcθ.eventually (hO.mem_nhds (show Θ (T - e) (e₀ (halfLineMk e, y₀)) ∈ O by
      rw [hend']; exact hx₁))] with y hyN hyO
  obtain ⟨hys, hy1, hy2⟩ : _ ∧ _ ∧ _ := hyO
  have hτ := (hbot y).trans (hflow _ hyN (T - e) (by linarith) (by linarith))
  rw [← χ.left_inv hys] at hτ
  have hne : χ (Θ (T - e) (e₀ (halfLineMk e, y))) ≠ 0 := fun h => hτ.ne_right (by
    rw [h, D.isMorseChart.symm_zero])
  obtain ⟨z', hz', hle, hfoot, -⟩ := D.exists_contact_of_flowLine ⟨hy1.le, hy2.le⟩ hne hτ
  exact ⟨z', hz', hle.trans_lt hy2, hfoot⟩

/-- **The height.**  A continuous function on the bottom face which at the foot of a point of the
contact set is the height of the exit of that point, and is the top elsewhere. -/
theorem exists_height (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) :
    ∃ θ : F → ℝ, Continuous θ ∧ (∀ y, a < θ y ∧ θ y ≤ b) ∧
      (∀ z ∈ contact η, ∀ y, IsFoot I f X p a e₀ χ z y →
        θ y = f p + stretch η (b - f p) (quad z)) ∧
      ∀ y, (∀ z ∈ contact η, ¬ IsFoot I f X p a e₀ χ z y) → θ y = b := by
  classical
  have hd := D.size_le
  let φ : ↥(contact η : Set (U × V)) → F := fun k =>
    (D.existsUnique_foot (region_subset_wide D.pos (contact_subset_region k.2))
      (neg_le_quad_of_mem_region (contact_subset_region k.2))
      (fst_ne_zero_of_mem_contact D.pos k.2)).exists.choose
  have hφ : ∀ k, IsFoot I f X p a e₀ χ k.1 (φ k) := fun k =>
    (D.existsUnique_foot (region_subset_wide D.pos (contact_subset_region k.2))
      (neg_le_quad_of_mem_region (contact_subset_region k.2))
      (fst_ne_zero_of_mem_contact D.pos k.2)).exists.choose_spec
  let θ : F → ℝ := fun y => if h : ∃ k, φ k = y then f p + stretch η (b - f p) (quad h.choose.1)
    else b
  have hθ : ∀ k, θ (φ k) = f p + stretch η (b - f p) (quad k.1) := fun k => by
    have h : ∃ k', φ k' = φ k := ⟨k, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    have hy : IsFoot I f X p a e₀ χ h.choose.1 (φ k) := by
      have := hφ h.choose
      rwa [h.choose_spec] at this
    have e := D.eq_of_isFoot h.choose.2 k.2 hy (hφ k)
    rw [e]
  have hθb : ∀ y, y ∉ range φ → θ y = b := fun y hy => dif_neg hy
  have huniq : ∀ z (hz : z ∈ contact η) y, IsFoot I f X p a e₀ χ z y → φ ⟨z, hz⟩ = y :=
    fun z hz y hy => D.eq_of_flowLine (hφ ⟨z, hz⟩) hy
  refine ⟨θ, ?_, fun y => ?_, fun z hz y hy => by rw [← huniq z hz y hy, hθ],
    fun y hy => hθb y fun ⟨k, hk⟩ => hy k.1 k.2 (hk ▸ hφ k)⟩
  swap
  · by_cases hy : y ∈ range φ
    · obtain ⟨k, rfl⟩ := hy
      have hr := contact_subset_region k.2
      have h1 := le_stretch η (b - f p) (quad k.1)
      have h2 := ((strictMono_stretch D.pos hd).monotone hr.2).trans_eq (stretch_self D.pos hd)
      rw [hθ]
      constructor <;> linarith [D.lt_low, neg_le_quad_of_mem_region hr]
    · rw [hθb y hy]
      exact ⟨D.isSlab.lt, le_rfl⟩
  -- continuity
  have : CompactSpace ↥(contact η : Set (U × V)) :=
    isCompact_iff_compactSpace.1 (isCompact_contact D.pos)
  have hc : Continuous φ :=
    D.continuous_foot continuous_subtype_val (fun k => contact_subset_region k.2) hφ
  have hq : Continuous fun k : ↥(contact η : Set (U × V)) =>
      f p + stretch η (b - f p) (quad k.1) := by
    have hc2 : Continuous (quad : U × V → ℝ) := by unfold quad; fun_prop
    exact continuous_const.add ((continuous_stretch η _).comp (hc2.comp continuous_subtype_val))
  have hon : ContinuousOn θ (range φ) := by
    refine continuousOn_iff_isClosed.2 fun t ht =>
      ⟨φ '' {k | f p + stretch η (b - f p) (quad k.1) ∈ t},
      hc.isClosedMap _ (ht.preimage hq), ?_⟩
    ext y
    constructor
    · rintro ⟨hy, k, rfl⟩
      exact ⟨⟨k, by rwa [mem_preimage, hθ] at hy, rfl⟩, k, rfl⟩
    · rintro ⟨⟨k, hk, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hθ], k, rfl⟩
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  by_cases hy₀ : y₀ ∈ range φ
  · obtain ⟨k, rfl⟩ := hy₀
    rcases (contact_subset_region k.2).2.lt_or_eq with hlt | heq
    · exact hon.continuousAt (mem_of_superset (D.eventually_exists_foot k.2 hlt (hφ k))
        fun y ⟨z', hz', _, hy⟩ => ⟨⟨z', hz'⟩, huniq z' hz' y hy⟩)
    · have hb : θ (φ k) = b := by rw [hθ, heq, stretch_self D.pos hd]; ring
      rw [← continuousWithinAt_univ, ← union_compl_self (range φ)]
      refine (hon _ ⟨k, rfl⟩).union ?_
      exact (continuousWithinAt_const (b := b)).congr (fun y hy => hθb y hy) hb
  · exact ContinuousAt.congr continuousAt_const (mem_of_superset
      ((hc.isClosedMap.isClosed_range).isOpen_compl.mem_nhds hy₀) fun y hy => (hθb y hy).symm)

/-- **The cylinder and the handle.**  The lines from the bottom face up to the height form an
embedded cylinder, the exits of the region an embedded product of balls; they fill the slab and
meet in the product of the sphere with the ball, each point of which is on the top of the
cylinder over its foot; each point of the handle is the exit of its point of the region. -/
theorem exists_cylinder_handle (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) :
    ∃ (c : F × unitInterval → W) (h : closedBall (0 : U) 1 × closedBall (0 : V) 1 → W),
      Continuous c ∧ Function.Injective c ∧ (∀ y, c (y, 0) = e₀ (halfLineMk 0, y)) ∧
      Continuous h ∧ Function.Injective h ∧ range c ∪ range h = univ ∧
      (∀ q, h q ∈ range c → ‖(q.1 : U)‖ = 1) ∧
      (∀ q y, ‖(q.1 : U)‖ = 1 →
        IsFoot I f X p a e₀ χ (regionParam η ((q.1 : U), (q.2 : V))) y → h q = c (y, 1)) ∧
      ∀ q, IsExit I f X p b χ η (regionParam η ((q.1 : U), (q.2 : V))) (h q) := by
  obtain ⟨θ, hθc, hθI, hθfoot, hθtop⟩ := D.exists_height
  have hd := D.size_le
  have hη := D.pos
  -- the line of each point of the bottom face up to its height
  have hL : ∀ y, ∃ x, FlowLine I X p (θ y - a) (e₀ (halfLineMk 0, y)) x := fun y => by
    by_cases hy : ∃ z ∈ contact η, IsFoot I f X p a e₀ χ z y
    · obtain ⟨z, hz, hfoot⟩ := hy
      have hz0 : z ≠ 0 := fun e => fst_ne_zero_of_mem_contact hη hz (by rw [e]; rfl)
      obtain ⟨x, ⟨h0, -⟩ | ⟨-, hx⟩⟩ := D.exists_exit (contact_subset_region hz)
      · exact absurd h0 hz0
      · exact ⟨x, (FlowLine.trans hfoot hx).congr_time (by rw [hθfoot z hz y hfoot]; ring)⟩
    · obtain ⟨x, hx⟩ | ⟨z, hz, hfoot⟩ := D.exists_foot_or_top y
      · exact ⟨x, hx.congr_time (by rw [hθtop y fun z hz h => hy ⟨z, hz, h⟩])⟩
      · exact absurd ⟨z, hz, hfoot⟩ hy
  have hC : ∀ q : F × unitInterval,
      ∃ x, FlowLine I X p ((q.2 : ℝ) * (θ q.1 - a)) (e₀ (halfLineMk 0, q.1)) x := fun q => by
    obtain ⟨x, hx⟩ := hL q.1
    have h0 : 0 ≤ θ q.1 - a := hx.nonneg
    obtain ⟨w, hw, -⟩ := hx.exists_split (σ := (q.2 : ℝ) * (θ q.1 - a))
      ⟨mul_nonneg q.2.2.1 h0, mul_le_of_le_one_left h0 q.2.2.2⟩
    exact ⟨w, hw⟩
  choose c hc using hC
  have hcval : ∀ q, f (c q) = a + (q.2 : ℝ) * (θ q.1 - a) := fun q => by
    rw [D.isSlab.apply_eq (hc q), D.apply_bottom]
  -- the exits
  let ι : closedBall (0 : U) 1 × closedBall (0 : V) 1 → U × V := fun q =>
    regionParam η ((q.1 : U), (q.2 : V))
  have hι : ∀ q, ι q ∈ region η ∧ (‖(q.1 : U)‖ = 1 → ι q ∈ contact η) := fun q =>
    regionParam_mem hη (mem_closedBall_zero_iff.1 q.1.2) (mem_closedBall_zero_iff.1 q.2.2)
  have hιi : Function.Injective ι := fun q r e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst (injective_regionParam hη e)))
      (Subtype.ext (congrArg Prod.snd (injective_regionParam hη e)))
  have hιc : Continuous ι := (continuous_regionParam η).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  choose h hh using fun q => D.exists_exit (hι q).1
  have htar : ∀ q, ι q ∈ χ.target := fun q =>
    D.isMorseChart.slab_subset_target D.slab_le (region_subset_slab hη (hι q).1)
  refine ⟨c, h, ?_, ?_, fun y => ?_, ?_, ?_, ?_, ?_, ?_, hh⟩
  · refine continuous_iff_continuousAt.2 fun q => D.isSlab.continuousAt_end
      (g := fun q : F × unitInterval => e₀ (halfLineMk 0, q.1))
      (τ := fun q : F × unitInterval => (q.2 : ℝ) * (θ q.1 - a))
      (D.continuous_bottom.comp continuous_fst).continuousAt ?_ hc
    exact (((continuous_subtype_val.comp continuous_snd).mul
      ((hθc.comp continuous_fst).sub continuous_const))).continuousAt
  · intro q r e
    have e1 : q.1 = r.1 := D.eq_of_flowLine (hc q) (e ▸ hc r)
    have e2 := congrArg f e
    rw [hcval, hcval, e1] at e2
    exact Prod.ext e1 (Subtype.ext (mul_right_cancel₀ (sub_pos.2 (hθI r.1).1).ne' (by linarith)))
  · refine D.isSlab.unique_right (hc (y, 0)) ((FlowLine.refl ?_).congr_time (by simp))
    exact (hc (y, 0)).ne_left
  · refine continuous_iff_continuousAt.2 fun q₀ => ?_
    have hcq : Continuous (quad : U × V → ℝ) := by unfold quad; fun_prop
    by_cases h0 : ι q₀ = 0
    · have hev : ∀ᶠ q in 𝓝 q₀, h q = χ.symm (ι q) := by
        filter_upwards [(hcq.comp hιc).continuousAt.eventually (isOpen_Iio.mem_nhds
          (show quad (ι q₀) < η / 2 by simp [h0, quad]; linarith))] with q hq
        refine (D.exit_unique (hι q).1 (hι q).1 (hh q) ?_).1 rfl
        by_cases hq0 : ι q = 0
        · exact Or.inl ⟨hq0, by rw [hq0, D.isMorseChart.symm_zero]⟩
        · refine Or.inr ⟨hq0, (FlowLine.refl ?_).congr_time ?_⟩
          · exact D.isMorseChart.symm_ne (htar q) hq0
          · rw [stretch_of_le hη hd (show quad (ι q) ≤ η / 2 from le_of_lt hq), sub_self]
      exact ((χ.continuousAt_symm (htar q₀)).comp hιc.continuousAt).congr
        (hev.mono fun q hq => hq.symm)
    · have hopen : IsOpen {q | ι q ≠ 0} := isOpen_ne.preimage hιc
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds h0)
      refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun k => ?_)
      refine D.isSlab.continuousAt_end (g := fun k : {q | ι q ≠ 0} => χ.symm (ι k.1))
        (τ := fun k : {q | ι q ≠ 0} => stretch η (b - f p) (quad (ι k.1)) - quad (ι k.1)) ?_ ?_
        fun k => ((hh k.1).resolve_left fun e => k.2 e.1).2
      · exact ContinuousAt.comp (g := χ.symm) (f := fun k : {q | ι q ≠ 0} => ι k.1)
          (χ.continuousAt_symm (htar k.1)) (hιc.comp continuous_subtype_val).continuousAt
      · exact ((((continuous_stretch η _).comp hcq).sub hcq).comp
          (hιc.comp continuous_subtype_val)).continuousAt
  · exact fun q r e => hιi ((D.exit_unique (hι q).1 (hι r).1 (hh q) (hh r)).2 e)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨z, hz, hzx⟩ | ⟨y, τ, hy, hle⟩ := D.exists_foot_or_exit x
    · obtain ⟨q, h1, h2, rfl, -⟩ := exists_regionParam_eq hη hz
      exact Or.inr ⟨(⟨q.1, by simpa using h1⟩, ⟨q.2, by simpa using h2⟩),
        (D.exit_unique (hι _).1 hz (hh _) hzx).1 rfl⟩
    · have hτ := D.isSlab.apply_eq hy
      rw [D.apply_bottom] at hτ
      have hfx : f x ≤ θ y := by
        by_cases hex : ∃ z ∈ contact η, IsFoot I f X p a e₀ χ z y
        · obtain ⟨z, hz, hfoot⟩ := hex
          rw [hθfoot z hz y hfoot]
          exact hle z hz hfoot
        · rw [hθtop y fun z hz h => hex ⟨z, hz, h⟩]
          exact (D.isSlab.mem_Icc x).2
      have hpos : 0 < θ y - a := sub_pos.2 (hθI y).1
      let s : unitInterval := ⟨τ / (θ y - a), div_nonneg hy.nonneg hpos.le,
        (div_le_one hpos).2 (by linarith)⟩
      exact Or.inl ⟨(y, s), D.isSlab.unique_right (hc (y, s))
        (hy.congr_time (div_mul_cancel₀ τ hpos.ne').symm)⟩
  · rintro q ⟨⟨y, s⟩, e⟩
    have hline := hc (y, s)
    rw [e] at hline
    obtain ⟨-, hp⟩ | ⟨h0, hex⟩ := hh q
    · exact absurd hp hline.ne_right
    have hfx := D.isSlab.apply_eq hline
    rw [D.apply_bottom, D.apply_exit (hι q).1 (hh q)] at hfx
    have hlow := neg_le_quad_of_mem_region (hι q).1
    obtain ⟨w, hw, hwx⟩ := hline.exists_split (σ := f p + quad (ι q) - a)
      ⟨by linarith [D.lt_low], by linarith [hex.nonneg]⟩
    rw [D.isSlab.unique_left (hwx.congr_time (by linarith)) hex] at hw
    obtain ⟨z₀, hz₀, hle, hfoot, hl⟩ := D.exists_contact_of_flowLine (hι q).1 h0 hw
    have hs : (s : ℝ) * (θ y - a) ≤ θ y - a :=
      mul_le_of_le_one_left (sub_nonneg.2 (hθI y).1.le) s.2.2
    have hθy := hθfoot z₀ hz₀ y hfoot
    have hq : quad (ι q) = quad z₀ := le_antisymm
      ((strictMono_stretch hη hd).le_iff_le.1 (by linarith)) hle
    have heq : z₀ = ι q := χ.symm.injOn
      (D.isMorseChart.slab_subset_target D.slab_le
        (region_subset_slab hη (contact_subset_region hz₀))) (htar q)
      (D.isSlab.unique_right (FlowLine.refl hl.ne_left) (hl.congr_time (by rw [hq, sub_self])))
    have h1 : ‖(ι q).1‖ ^ 2 = η := heq ▸ hz₀.1
    rw [(norm_sq_regionParam hη _).1] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (mul_left_cancel₀ hη.ne' (by linarith))
  · intro q y h1 hy
    have hmem := (hι q).2 h1
    obtain ⟨h0, -⟩ | ⟨-, hex⟩ := hh q
    · exact absurd (show (ι q).1 = 0 by rw [h0]; rfl) (fst_ne_zero_of_mem_contact hη hmem)
    · refine D.isSlab.unique_right ((FlowLine.trans hy hex).congr_time ?_) (hc (y, 1))
      rw [hθfoot _ hmem y hy]
      simp only [Set.Icc.coe_one, one_mul, ι]
      ring

end IsHandleDatum

end BordismPresentation.Handle
