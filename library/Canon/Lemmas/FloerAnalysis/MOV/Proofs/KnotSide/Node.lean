/-
A knot splitting set of an adapted Morse function is a side relative to the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNode
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.Adapted
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.Cancel

/-!
# Knot splitting sets are knot sides

Away from the level of a splitting by a tangent field the function gets Morse charts with the knot
as an axis at its ends and the field becomes gradient-like and stays tangent. Its branches are
pushed to the extrema off the knot and the level; then the extra sources and sinks are cancelled
keeping both. The middle surface of the flow so found is moved onto the level along the field.
Conversely the function of a node which carries a knot has its low side as a knot splitting set.

## Main results

* `FloerAnalysis.MOV.isKnotSide_of_isKnotSplittingSet`;
* `FloerAnalysis.MOV.IsKnotSide.exists_isKnotSplittingSet`.
-/

noncomputable section

open Set Filter Function Real Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier} {f : M.carrier → ℝ}
  {X : M.carrier → EuclideanSpace ℝ (Fin 3)}

/-- A field whose orbits through the knot stay in it is tangent to it. -/
theorem isTangentField_of_flow_mem (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {φ : ℝ → M.carrier → M.carrier} (hφ : IsFlowOf φ X)
    (hmem : ∀ t z, φ t (K z) ∈ range K) : IsTangentField K X := fun z => by
  obtain ⟨e, he⟩ := exists_isAxisChart hK z
  refine (mem_range_differential_iff_perp hK he.mem_atlas he.mem_range_iff he.mem_source _).2 ?_
  have hx : φ 0 (K z) ∈ e.source := by rw [hφ.map_zero]; exact he.mem_source
  have h1 := perpMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hφ.hasDerivAt_chart he.mem_atlas hx)
  have h2 : (perpMap ∘ fun t => e (φ t (K z))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => (0 : EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [(hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
      |>.preimage_mem_nhds (e.open_source.mem_nhds hx)] with t ht
    simpa using (he.mem_range_iff _ ht).1 (hmem t z)
  have h3 := h1.unique ((hasDerivAt_const (0 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 3))).congr_of_eventuallyEq h2)
  simpa [chartVelocity, hφ.map_zero, e.left_inv he.mem_source] using h3

/-- An adapted function with Morse charts with the knot as an axis at its ends has a gradient-like
field tangent to the knot. -/
theorem exists_gradientLike_tangent (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    (hf : IsKnotHeight K f) (hm : IsMorseFunction (𝓡 3) f)
    {ψ₀ ψ₁ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hψ₀ : IsMorseChart f (K 1) 0 ψ₀) (hψ₁ : IsMorseChart f (K (-1)) 3 ψ₁)
    (hax₀ : ∀ x ∈ ψ₀.source, x ∈ range K ↔ perp (ψ₀ x) = 0)
    (hax₁ : ∀ x ∈ ψ₁.source, x ∈ range K ↔ perp (ψ₁ x) = 0)
    (hcharts : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i φ, IsMorseChart (n := 3) f p i φ) :
    ∃ X, IsGradientLike f X ∧ IsTangentField K X := by
  set T : (x : M.carrier) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | ∀ z, K z = x → v ∈ range (differential (𝓡 1) (𝓡 3) K z)}
  obtain ⟨Y, hY, hTY⟩ := hf.exists_tangent hK
  have hclosed := (isCompact_range hK.isEmbedding.continuous).isClosed
  have hT : ∀ x, Convex ℝ (T x) := fun x u hu v hv a b _ _ _ z hz => by
    obtain ⟨p, hp⟩ := hu z hz
    obtain ⟨q, hq⟩ := hv z hz
    refine ⟨a • p + b • q, ?_⟩
    rw [map_add, map_smul, map_smul, hp, hq]
    rfl
  have hend : ∀ {p i} {ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))},
      IsMorseChart f p i ψ → (∀ x ∈ ψ.source, x ∈ range K ↔ perp (ψ x) = 0) →
      ∀ x ∈ ψ.source, ∀ v, differential (𝓡 3) (𝓡 3) ψ x v =
        WithLp.toLp 2 (fun l => morseSign i l * ψ x l) → v ∈ T x := by
    intro p i ψ hψ hax x hx v hv z hz
    subst hz
    refine (mem_range_differential_iff_perp hK hψ.1 hax hx _).2 ?_
    obtain ⟨h1, h2⟩ := (perp_eq_zero_iff _).1 ((hax _ hx).1 ⟨z, rfl⟩)
    rw [hv, perp_eq_zero_iff]
    simp [h1, h2]
  refine (exists_isGradientLike_mem_of_forall_isMorseChart hm T hT (fun p hp => ?_)
    fun x₀ hx₀ => ?_).imp fun X hX => ⟨hX.1, fun z => hX.2 (K z) z rfl⟩
  · by_cases hpK : p ∈ range K
    · obtain ⟨z, rfl⟩ := hpK
      rcases hf.eq_or_eq_of_isCriticalPoint hK.isImmersion.contMDiff hp with rfl | rfl
      exacts [⟨0, ψ₀, hψ₀, hend hψ₀ hax₀⟩, ⟨3, ψ₁, hψ₁, hend hψ₁ hax₁⟩]
    · obtain ⟨i, φ, hφ⟩ := hcharts p hp
      refine ⟨i, _, hφ.restr hclosed.isOpen_compl hpK fun _ _ => rfl, fun x hx v _ z hz => ?_⟩
      rw [φ.restr_source' _ hclosed.isOpen_compl] at hx
      exact absurd ⟨z, hz⟩ hx.2
  · refine ⟨{x | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Y x)},
      (isOpen_lt continuous_const
        (continuous_differential_apply hY.contMDiff_field hf.contMDiff)).mem_nhds (hY.pos x₀ hx₀),
      fun x => Y x, hY.contMDiff_field.contMDiffOn, fun y hy => ⟨hy, fun z hz => hz ▸ hTY z⟩⟩

/-- An adapted function takes its least value on the knot at the first end only. -/
theorem _root_.FloerAnalysis.IsKnotHeight.apply_one_lt (hK : ContMDiff (𝓡 1) (𝓡 3) ∞ K)
    (hf : IsKnotHeight K f) {z : Circle} (hz : z ≠ 1) : f (K 1) < f (K z) := by
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (-π) π, Circle.exp θ = z :=
    ⟨_, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩
  have hθ0 : θ ≠ 0 := fun h => hz (by simp [h])
  have hc : Continuous fun s => f (K (Circle.exp s)) :=
    hf.contMDiff.continuous.comp (hK.continuous.comp Circle.exp.continuous)
  have h0 : f (K (Circle.exp 0)) < f (K (Circle.exp θ)) := by
    rcases hθ0.lt_or_gt with h | h
    · refine strictAntiOn_of_deriv_neg (convex_Icc (-π) 0) hc.continuousOn (fun s hs => ?_)
        ⟨hθ.1, h.le⟩ (right_mem_Icc.2 (by linarith [pi_pos])) h
      rw [interior_Icc] at hs
      have hsin := sin_neg_of_neg_of_neg_pi_lt hs.2 hs.1
      exact neg_of_mul_pos_right (hf.deriv_sign s hsin.ne) hsin.le
    · refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) hc.continuousOn (fun s hs => ?_)
        (left_mem_Icc.2 pi_pos.le) ⟨h.le, hθ.2⟩ h
      rw [interior_Icc] at hs
      have hsin := sin_pos_of_pos_of_lt_pi hs.1 hs.2
      exact pos_of_mul_pos_right (hf.deriv_sign s hsin.ne') hsin.le
  simpa using h0

/-- An adapted function takes its largest value on the knot at the second end only. -/
theorem _root_.FloerAnalysis.IsKnotHeight.lt_apply_neg_one (hK : ContMDiff (𝓡 1) (𝓡 3) ∞ K)
    (hf : IsKnotHeight K f) {z : Circle} (hz : z ≠ -1) : f (K z) < f (K (-1)) := by
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (-π) π, Circle.exp θ = z :=
    ⟨_, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩
  have hπ : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
  have hπ' : Circle.exp (-π) = -1 :=
    Circle.ext (by simp [Circle.coe_exp])
  have hθ1 : θ ≠ π := fun h => hz (h ▸ hπ)
  have hθ2 : θ ≠ -π := fun h => hz (h ▸ hπ')
  have hc : Continuous fun s => f (K (Circle.exp s)) :=
    hf.contMDiff.continuous.comp (hK.continuous.comp Circle.exp.continuous)
  rcases le_total θ 0 with h | h
  · rw [← hπ']
    refine strictAntiOn_of_deriv_neg (convex_Icc (-π) 0) hc.continuousOn (fun s hs => ?_)
      (left_mem_Icc.2 (by linarith [pi_pos])) ⟨hθ.1, h⟩ (lt_of_le_of_ne hθ.1 hθ2.symm)
    rw [interior_Icc] at hs
    have hsin := sin_neg_of_neg_of_neg_pi_lt hs.2 hs.1
    exact neg_of_mul_pos_right (hf.deriv_sign s hsin.ne) hsin.le
  · rw [← hπ]
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) hc.continuousOn (fun s hs => ?_)
      ⟨h, hθ.2⟩ (right_mem_Icc.2 pi_pos.le) (lt_of_le_of_ne hθ.2 hθ1)
    rw [interior_Icc] at hs
    have hsin := sin_pos_of_pos_of_lt_pi hs.1 hs.2
    exact pos_of_mul_pos_right (hf.deriv_sign s hsin.ne') hsin.le

/-- A splitting of an adapted Morse function by a tangent field gives a flow with branches to
extrema which carries the knot and has the same cut. -/
theorem exists_linearZeroFlow_carriesKnot_isCutBy
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hf : IsKnotHeight K f)
    (hm : IsMorseFunction (𝓡 3) f) {h : M.carrier → ℝ} (hs : IsSplitting f X h)
    (hT : IsTangentField K X) :
    ∃ H : LinearZeroFlow M, H.HasBranchesToExtrema ∧ H.CarriesKnot K ∧ H.IsCutBy h := by
  have hhc := hs.cut.contMDiff.continuous
  have hne : ∀ p, IsCriticalPoint (𝓡 3) f p → h p ≠ 0 := fun p hp =>
    hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero p hp)
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, ∀ p, IsCriticalPoint (𝓡 3) f p → ε < |h p| := by
    obtain ⟨ε, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((eventually_all_finite hm.finite_setOf_isCriticalPoint).2 fun p hp =>
        (eventually_lt_nhds (abs_pos.2 (hne p hp))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨ε, h₁, h₂⟩
  obtain ⟨f', ψ₀, ψ₁, hm', hf', hfe, hiff, hlow, hψ₀, hψ₁, hax₀, hax₁, hcharts⟩ :=
    hf.exists_forall_isMorseChart_axis hK hm (C := {x | |h x| ≤ ε})
      (isClosed_le hhc.abs continuous_const) fun p hp => (hεc p hp).not_ge
  obtain ⟨X₀, hX₀, hT₀⟩ := exists_gradientLike_tangent hK hf' hm' hψ₀ hψ₁ hax₀ hax₁
    fun p hp => hcharts p ((hiff p).1 hp)
  -- near the level the given field is kept
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    (isClosed_eq hhc continuous_const) (isClosed_le continuous_const hhc.abs)
    (disjoint_left.2 fun x (hx : h x = 0) (hx' : ε ≤ |h x|) => by
      rw [hx, abs_zero] at hx'; linarith)
  set X' : M.carrier → EuclideanSpace ℝ (Fin 3) := fun x => (1 - ρ x) • X x + ρ x • X₀ x
  have hX'0 : ∀ x, ε ≤ |h x| → X' x = X₀ x := fun x hx => by simp [X', show ρ x = 1 from hρ1 hx]
  have hX' : IsGradientLike f' X' := by
    refine ⟨((contMDiff_const.sub ρ.contMDiff).smul_section
      hs.pseudoGradient.contMDiff_field).add_section (ρ.contMDiff.smul_section hX₀.1),
      fun x hx => ?_, fun p hp => ?_⟩
    · rcases le_or_gt ε |h x| with hle | hlt
      · rw [hX'0 x hle]
        exact hX₀.2.1 x hx
      · have hev : f' =ᶠ[𝓝 x] f := eventually_of_mem
          ((isOpen_lt hhc.abs continuous_const).mem_nhds hlt) fun z (hz : |h z| < ε) => hfe hz.le
        have hd : differential (𝓡 3) 𝓘(ℝ, ℝ) f' x = differential (𝓡 3) 𝓘(ℝ, ℝ) f x :=
          hev.mfderiv_eq
        change 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f' x (_ + _)
        rw [map_add, map_smul, map_smul]
        exact convex_Ioi (0 : ℝ) (hd ▸ hs.pseudoGradient.pos x fun hc => hx ((hiff x).2 hc))
          (hX₀.2.1 x hx) (sub_nonneg.2 (hρI x).2) (hρI x).1 (sub_add_cancel 1 _)
    · obtain ⟨i, φ, hφ, hlin⟩ := hX₀.2.2 p hp
      have hO : IsOpen {x | ε < |h x|} := isOpen_lt continuous_const hhc.abs
      refine ⟨i, φ.restr {x | ε < |h x|},
        hφ.restr hO (hεc p ((hiff p).1 hp)) fun _ _ => rfl, fun x hx l => ?_⟩
      rw [φ.restr_source' _ hO] at hx
      change differential (𝓡 3) (𝓡 3) φ x (X' x) l = _
      rw [hX'0 x hx.2.le]
      exact hlin x hx.1 l
  have hT' : IsTangentField K X' := hT.combination hT₀ _ _
  have hC2 : ∀ p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f' p := fun p =>
    hm'.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hz₀ : ∀ {Z}, IsGradientLike f' Z → IsLinearZero Z (K 1) 0 := fun hZ =>
    hZ.isLinearZero_of_hasMorseIndex hf'.source_critical ⟨Nat.zero_le _, ψ₀, hψ₀⟩
  have hz₁ : ∀ {Z}, IsGradientLike f' Z → IsLinearZero Z (K (-1)) 3 := fun hZ =>
    hZ.isLinearZero_of_hasMorseIndex hf'.sink_critical ⟨le_rfl, ψ₁, hψ₁⟩
  have hKi := hK.isImmersion.contMDiff
  obtain ⟨X'', φ, h'', hφ, hXK, -, hB⟩ := hX'.exists_branches_to_extrema hm'
    (K₀ := range K ∪ {x | h x = 0})
    ((isCompact_range hK.isEmbedding.continuous).isClosed.union (isClosed_eq hhc continuous_const))
    fun x hx => by
      have key : ∀ i, IsLinearZero X' x i → i = 0 ∨ i = 3 := fun i hi => by
        have hc := hX'.isCriticalPoint_of_field_eq_zero hi.field_eq_zero
        rcases hx with ⟨z, rfl⟩ | hx
        · rcases hf'.eq_or_eq_of_isCriticalPoint hKi hc with rfl | rfl
          exacts [.inl ((hz₀ hX').unique hi).symm, .inr ((hz₁ hX').unique hi).symm]
        · exact absurd hx (hne x ((hiff x).1 hc))
      exact ⟨fun hi => by simpa using key 1 hi, fun hi => by simpa using key 2 hi⟩
  have hmem : ∀ t z, φ t (K z) ∈ range K := flow_mem_range_knot hK h''.1 hφ fun z => by
    rw [hXK (Or.inl ⟨z, rfl⟩)]
    exact hT' z
  have hend : ∀ {z : Circle} {l : Filter ℝ} [l.NeBot] {p : M.carrier},
      IsCriticalPoint (𝓡 3) f' p → Tendsto (fun t => φ t (K z)) l (𝓝 p) →
      p = K 1 ∨ p = K (-1) := fun {z l _ p} hp hlim => by
    obtain ⟨w, rfl⟩ := (isCompact_range hK.isEmbedding.continuous).isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun t => hmem t z)
    exact (hf'.eq_or_eq_of_isCriticalPoint hKi hp).imp (congrArg K) (congrArg K)
  have hmono : ∀ z : Circle, Monotone fun t => f' (φ t (K z)) := fun z =>
    h''.monotone_height hφ hm'.1 (K z)
  refine ⟨h''.linearZeroFlow hm' hφ, hB, ⟨hK.isEmbedding.continuous, hK.isEmbedding.injective,
    (h''.mem_linearZeroFlow_zeros hm' hφ).2 (hz₀ h''),
    (h''.mem_linearZeroFlow_zeros hm' hφ).2 (hz₁ h''), hmem, fun z hz => ?_, fun z hz => ?_⟩,
    ⟨hs.cut.contMDiff, fun x hx => ?_⟩, fun i p hp => ?_⟩
  · obtain ⟨p, hp, hlim⟩ := h''.exists_tendsto_atBot hφ hm' (K z)
    rcases hend hp hlim with rfl | rfl
    · exact hlim
    · have := (hmono z).le_of_tendsto ((hm'.1.continuous.tendsto _).comp hlim) 0
      simp only [hφ.map_zero] at this
      exact absurd this (hf'.lt_apply_neg_one hKi hz).not_ge
  · obtain ⟨p, hp, hlim⟩ := h''.exists_tendsto_atTop hφ hm' (K z)
    rcases hend hp hlim with rfl | rfl
    · have := (hmono z).ge_of_tendsto ((hm'.1.continuous.tendsto _).comp hlim) 0
      simp only [hφ.map_zero] at this
      exact absurd this (hf'.apply_one_lt hKi hz).not_ge
    · exact hlim
  · have e : X'' x = X x := by
      rw [hXK (Or.inr hx)]
      simp [X', show ρ x = 0 from hρ0 hx]
    change 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h x (X'' x)
    rw [e]
    exact hs.cut.pos x hx
  · have hp' := (h''.mem_linearZeroFlow_zeros hm' hφ).1 hp
    have hc := h''.isCriticalPoint_of_field_eq_zero hp'.field_eq_zero
    obtain ⟨j, ψ, hψ, hlin⟩ := h''.2.2 p hc
    have hzero : IsLinearZero X'' p (min j 3) :=
      ⟨min_le_right _ _, ψ, hψ.1, hψ.2.1, hψ.2.2.1, fun x hx l => by
        rw [morseSign_min]; exact hlin x hx l⟩
    obtain rfl := hp'.unique hzero
    rw [hs.neg_iff p ((hiff p).1 hc), ← hlow, hψ.isLowCritical_iff (hC2 p)]
    omega

end FloerAnalysis.KnotSplit

namespace FloerAnalysis.MOV

open KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- A knot splitting set of an adapted Morse function is a side relative to the knot. -/
theorem isKnotSide_of_isKnotSplittingSet [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {f : M.carrier → ℝ}
    (hf : IsKnotHeight K f) (hm : IsMorseFunction (𝓡 3) f) {U : Set M.carrier}
    (hU : IsKnotSplittingSet K f U) : IsKnotSide K U := by
  obtain ⟨X, h, hs, hT, rfl⟩ := hU
  obtain ⟨H₀, hB, hK₀, hc₀⟩ := exists_linearZeroFlow_carriesKnot_isCutBy hK hf hm hs hT
  obtain ⟨H, hcK, hc⟩ := exists_heegaardFlow_carriesKnot_isCutBy hB hK₀ hc₀
  obtain ⟨m⟩ := H.nonempty_middleSurface
  obtain ⟨g, k, hg, -, hgl, hsm, hset⟩ := exists_isKnotHeight_isSplitting m hcK hK
  obtain ⟨c, ψ, hcs, hψ, he⟩ := exists_smul_flow_image_eq H.contMDiff_field H.isFlow
    H.exists_tendsto_atBot H.exists_tendsto_atTop hsm.cut hc.cut fun p hp => by
      obtain ⟨i, hi⟩ := H.exists_mem_zeros p hp
      have hcp := hgl.isCriticalPoint_of_field_eq_zero hp
      obtain ⟨j, φ, hφ, hlin⟩ := hgl.2.2 p hcp
      have hzero : IsLinearZero H.field p (min j 3) :=
        ⟨min_le_right _ _, φ, hφ.1, hφ.2.1, hφ.2.2.1, fun x hx l => by
          rw [morseSign_min]; exact hlin x hx l⟩
      obtain rfl := (H.isLinearZero i p hi).unique hzero
      rw [hsm.neg_iff p hcp, hc.neg_iff _ p hi,
        hφ.isLowCritical_iff (hg.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
      omega
  have hT' : IsTangentField K fun x => c x • H.field x := fun z => by
    obtain ⟨u, hu⟩ := isTangentField_of_flow_mem hK H.isFlow hcK.flow_mem z
    exact ⟨c (K z) • u, by rw [map_smul, hu]⟩
  have hY := hcs.smul_section H.contMDiff_field
  have hmv : IsKnotMovable K m.lowSide {x | h x < 0} := .single
    ⟨ψ, fun x => c x • H.field x, hY, hT',
      by simp [LinearZeroFlow.field_eq_zero hcK.source_mem],
      by simp [LinearZeroFlow.field_eq_zero hcK.sink_mem], hψ, hset ▸ he⟩
  exact ⟨⟨H, m⟩, hcK, hmv.isFlowMovableKeeping hK⟩

/-- A side relative to a knot is moved keeping the knot to a knot splitting set of an adapted
Morse function. -/
theorem IsKnotSide.exists_isKnotSplittingSet
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {U : Set M.carrier}
    (hU : IsKnotSide K U) :
    ∃ (f : M.carrier → ℝ) (V : Set M.carrier), IsMorseFunction (𝓡 3) f ∧ IsKnotHeight K f ∧
      IsKnotSplittingSet K f V ∧ IsFlowMovableKeeping (range K) V U := by
  obtain ⟨N, hcK, hN⟩ := hU
  obtain ⟨f, h, hf, hfK, -, hs, hset⟩ := exists_isKnotHeight_isSplitting N.middle hcK hK
  exact ⟨f, _, hf, hfK, ⟨N.flow.field, h, hs,
    isTangentField_of_flow_mem hK N.flow.isFlow hcK.flow_mem, hset⟩, hN⟩

end FloerAnalysis.MOV

end
