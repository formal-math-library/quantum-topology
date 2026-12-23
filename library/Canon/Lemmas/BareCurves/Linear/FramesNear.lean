/-
Frames of a threefold along the boundary of a curve, and adapted rotations, with given values near
finitely many points.
-/
import Canon.Lemmas.BareCurves.Linear.AdaptedRotation
import Canon.Lemmas.BareCurves.Linear.FrameTurns
import Canon.Lemmas.BareCurves.Linear.PlanesNear

/-!
# Adapted rotations with given values near finitely many points

Two fields along a compact holomorphic curve are given near finitely many points.  There they are
the last two vectors of frames along the boundary that close up, and of an adapted rotation.  The
frames are turned, until their second vectors have the given directions at the points, and then
joined to the given ones by segments.

## Main results

* `BareCurves.IsBorderedCurve.exists_closingFrames_nhdsSet`: the frames.
* `BareCurves.IsBorderedCurve.exists_adaptedRotation_eq`: the rotation.
-/

open Filter Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Combinations of the vectors of a frame with positive determinant are frames. -/
theorem exists_frame_combination (i : M → X) (F : OrientedFrameBundle o) {α β γ δ : ℝ}
    (h : 0 < α * δ - β * γ) (x y : ℝ) : ∃ F' : OrientedFrameBundle o, F'.1.1 = F.1.1 ∧
      frameVector (E := E) i F' 0 = frameVector i F 0 ∧
      frameVector (E := E) i F' 1 =
        x • frameVector i F 0 + α • frameVector i F 1 + β • frameVector i F 2 ∧
      frameVector (E := E) i F' 2 =
        y • frameVector i F 0 + γ • frameVector i F 1 + δ • frameVector i F 2 := by
  obtain ⟨⟨m, w⟩, b, hb, hw⟩ := F
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    b'.reindex (finCongr finrank_euclideanSpace_fin)
  have hB : ∀ k, frameVector (E := E) i (⟨(m, w), b, hb, hw⟩ : OrientedFrameBundle o) k =
      threefoldDeriv i m (B k) := fun k => by
    refine congrArg (threefoldDeriv (E := E) i m) ?_
    show _ = b'.reindex _ k
    rw [Basis.reindex_apply]
    exact congrArg (fun t : TangentBundle (𝓡 3) M => (t.2 : EuclideanSpace ℝ (Fin 3))) (hw _)
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![B 0, x • B 0 + α • B 1 + β • B 2, y • B 0 + γ • B 1 + δ • B 2]
  have hv : 0 < b'.det (v ∘ finCongr finrank_euclideanSpace_fin) := by
    rw [← Basis.det_reindex, Basis.det_apply, Matrix.det_fin_three]
    refine h.trans_eq ?_
    simp [Basis.toMatrix_apply, v, B]
    ring
  obtain ⟨c, hc, hcv⟩ := b'.exists_basis_of_det_pos hv
  have hD : ∀ k, threefoldDeriv (E := E) i m (c (finCongr finrank_euclideanSpace_fin.symm k)) =
      threefoldDeriv i m (v k) := fun k => congrArg (threefoldDeriv i m) (congrFun hcv _)
  refine ⟨⟨(m, fun k => ⟨m, c k⟩), c, hc.trans hb, fun _ => rfl⟩, rfl, (hD 0).trans (hB 0).symm,
    (hD 1).trans ?_, (hD 2).trans ?_⟩
  · rw [hB, hB, hB]
    simp [v]
  · rw [hB, hB, hB]
    simp [v]

variable [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- Frames that differ in one vector are homotopic. -/
theorem IsBorderedCurve.homotopic_of_eq_off (hu : IsBorderedCurve J i u) {Y : Type*}
    [TopologicalSpace Y] {f f' : C(Y, OrientedFrameBundle o)} (h : ∀ p, i (f' p).1.1 = i (f p).1.1)
    (k : Fin 3) (hk : ∀ p, ∀ l ≠ k, frameVector (E := E) i (f' p) l = frameVector i (f p) l) :
    f.Homotopic f' := by
  refine OrientedFrameBundle.homotopic_of_eq_off f f' (finCongr finrank_euclideanSpace_fin.symm k)
    (fun p => (hu.isSmoothEmbedding.isEmbedding.injective (h p)).symm) fun p l hl => ?_
  obtain ⟨l, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective l
  refine (OrientedFrameBundle.totalSpaceMk_vec (f p) _).symm.trans (Eq.symm ?_)
  exact hu.frame_snd_eq (f' p) (h p) (hk p l fun h => hl (congrArg _ h))

/-- Positive frames that begin with the direction of the boundary. -/
theorem IsBorderedCurve.exists_boundaryFrame_coefficients (hu : IsBorderedCurve J i u) {p : S}
    {F F' : OrientedFrameBundle o} (hF : i F.1.1 = u p)
    (h : ∃ r > 0, frameVector i F 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r))
    (hF' : i F'.1.1 = u p)
    (h' : ∃ r > 0, frameVector i F' 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) :
    ∃ α β γ δ x y : ℝ, 0 < α * δ - β * γ ∧
      frameVector (E := E) i F' 1 =
        x • frameVector i F 0 + α • frameVector i F 1 + β • frameVector i F 2 ∧
      frameVector (E := E) i F' 2 =
        y • frameVector i F 0 + γ • frameVector i F 1 + δ • frameVector i F 2 := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  refine hu.exists_frame_coefficients (hF'.trans hF.symm) (div_pos hr' hr) ?_
  rw [h', h, ← map_smul]
  congr 1
  ext k
  fin_cases k <;> simp [hr.ne']

variable [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S] {Z : Set S}
  {ξ ν : S → E}

/-- Frames that close up, with second vectors of given directions at finitely many points. -/
theorem IsBorderedCurve.exists_closingFrames_direction (hu : IsBorderedCurve J i u)
    (hc : IsSpinTest closes) (hZ : Z.Finite)
    (h : ∀ p ∈ Z, p ∈ (𝓡∂ 2).boundary S → ∃ F : OrientedFrameBundle o, i F.1.1 = u p ∧
      (∃ r > 0, frameVector i F 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
        frameVector i F 1 = ξ p) :
    ∃ (w : Fin 3 → S → E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)),
      (∀ k, IsSmoothAlong u (w k)) ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, ∃ r > 0, w 0 p = curveDeriv u p (EuclideanSpace.single 1 r)) ∧
      (∀ p, i (f p).1.1 = u p ∧ ∀ k, frameVector i (f p) k = w k p) ∧
      (∀ γ : C(Circle, (𝓡∂ 2).boundary S), closes (f.comp γ)) ∧
      ∀ p ∈ Z, p ∈ (𝓡∂ 2).boundary S → ∃ r > (0 : ℝ), ∃ x : ℝ, ξ p = x • w 0 p + r • w 1 p := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨w, f, hw, hw0, hf, hcl⟩ := hu.exists_closingFrames hc
  -- the angles
  have hθ : ∀ p, ∃ t : ℝ, p ∈ Z → p ∈ (𝓡∂ 2).boundary S → ∃ r > (0 : ℝ), ∃ x : ℝ,
      ξ p = x • w 0 p + r • (Real.cos t • w 1 p + Real.sin t • w 2 p) := fun p => by
    by_cases hp : p ∈ Z ∧ p ∈ (𝓡∂ 2).boundary S
    · obtain ⟨F, hF, hF0, hF1⟩ := h p hp.1 hp.2
      obtain ⟨h1, h2⟩ := hf ⟨p, hp.2⟩
      obtain ⟨α, β, γ, δ, x, -, h3, h4, -⟩ := hu.exists_boundaryFrame_coefficients h1
        (h2 0 ▸ hw0 p hp.2) hF hF0
      have h5 : (⟨α, β⟩ : ℂ) ≠ 0 := fun h => by
        obtain ⟨rfl, rfl⟩ := Complex.ext_iff.1 h
        simp at h3
      refine ⟨Complex.arg ⟨α, β⟩, fun _ _ => ⟨‖(⟨α, β⟩ : ℂ)‖, norm_pos_iff.2 h5, x, ?_⟩⟩
      rw [smul_add, smul_smul, smul_smul, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
        ← hF1, h4, h2, h2, h2, add_assoc]
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hp⟩
  choose θ₀ hθ₀ using hθ
  obtain ⟨θ, hθ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡∂ 2) (n := ⊤)
    (t := fun p => {t | p ∈ Z → t = θ₀ p}) (fun p s hs t ht a b _ _ hab hp => by
      rw [hs hp, ht hp, ← add_smul, hab, one_smul]) fun p₀ =>
    ⟨θ₀ p₀, by
      filter_upwards [(hZ.sdiff (t := {p₀})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl]
        with p hp hpZ
      by_contra h
      exact hp ⟨hpZ, fun h' => h (congrArg θ₀ (Set.mem_singleton_iff.1 h').symm)⟩⟩
  -- the turned frames
  have h12 : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 2 := by simp
  let w₁ : Fin 3 → S → E := ![w 0, fun p => Real.cos (θ p) • w 1 p + Real.sin (θ p) • w 2 p,
    fun p => -Real.sin (θ p) • w 1 p + Real.cos (θ p) • w 2 p]
  let f₁ : C((𝓡∂ 2).boundary S, OrientedFrameBundle o) :=
    (OrientedFrameBundle.rotationMap _ _ h12).comp
      (ContinuousMap.prodMk ⟨fun p => Circle.exp (θ p), by fun_prop⟩ f)
  have hff₁ : f.Homotopic f₁ := ⟨{
    toFun x := OrientedFrameBundle.rotationMap _ _ h12 (Circle.exp (x.1 * θ x.2), f x.2)
    map_zero_left p := by
      simp only [Icc.coe_zero, zero_mul, Circle.exp_zero]
      exact OrientedFrameBundle.rotationMap_one _ _ h12 (f p)
    map_one_left p := by
      simp only [Icc.coe_one, one_mul]
      rfl }⟩
  refine ⟨w₁, f₁, fun k => ?_, hw0, fun p => ⟨(hf p).1, fun k => ?_⟩, fun γ =>
    hc.of_homotopic (f.comp γ) _ (hff₁.comp (.refl γ)) (hcl γ), fun p hp hpS => ?_⟩
  · have h1 := Real.contDiff_cos.contMDiff.comp θ.contMDiff
    have h2 := Real.contDiff_sin.contMDiff.comp θ.contMDiff
    fin_cases k
    exacts [hw 0, contMDiff_field_add (isSmoothAlong_smul h1 (hw 1)) (isSmoothAlong_smul h2 (hw 2)),
      contMDiff_field_add (isSmoothAlong_smul h2.neg (hw 1)) (isSmoothAlong_smul h1 (hw 2))]
  · refine (frameVector_rotationLoop i (f p) h12 (Circle.exp (θ p)) k).trans ?_
    rw [(hf p).2, (hf p).2, (hf p).2, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    fin_cases k <;> rfl
  · obtain ⟨r, hr, x, h1⟩ := hθ₀ p hp hpS
    rw [← hθ p hp] at h1
    exact ⟨r, hr, x, h1⟩

/-- **Frames that close up, with given values near finitely many points.** -/
theorem IsBorderedCurve.exists_closingFrames_nhdsSet (hu : IsBorderedCurve J i u)
    (hc : IsSpinTest closes) (hZ : Z.Finite) (hξ : IsSmoothAlong u ξ) (hν : IsSmoothAlong u ν)
    (hb : ∀ᶠ p in 𝓝ˢ Z, p ∈ (𝓡∂ 2).boundary S → ∃ F : OrientedFrameBundle o, i F.1.1 = u p ∧
      (∃ r > 0, frameVector i F 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
        frameVector i F 1 = ξ p ∧ frameVector i F 2 = ν p) :
    ∃ (w : Fin 3 → S → E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)),
      (∀ k, IsSmoothAlong u (w k)) ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, ∃ r > 0, w 0 p = curveDeriv u p (EuclideanSpace.single 1 r)) ∧
      (∀ p, i (f p).1.1 = u p ∧ ∀ k, frameVector i (f p) k = w k p) ∧
      (∀ γ : C(Circle, (𝓡∂ 2).boundary S), closes (f.comp γ)) ∧
      ∀ᶠ p in 𝓝ˢ Z, w 1 p = ξ p ∧ w 2 p = ν p := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨w, f, hw, hw0, hf, hcl, hξw⟩ := hu.exists_closingFrames_direction hc hZ fun p hp hpS => by
    obtain ⟨F, hF, hF0, hF1, -⟩ := hb.self_of_nhdsSet p hp hpS
    exact ⟨F, hF, hF0, hF1⟩
  have hf0 : ∀ p : (𝓡∂ 2).boundary S, ∃ r > 0, frameVector i (f p) 0 =
      curveDeriv (E := E) u p (EuclideanSpace.single 1 r) := fun p => (hf p).2 0 ▸ hw0 p p.2
  -- the coefficients in the frames as functions
  obtain ⟨N, hN⟩ := exists_isNormalProjection hu
  obtain ⟨n, a, b, ha, -, hab, -⟩ := exists_isSummand hu (hN.isSubbundle hu)
  have hB : IsClosed ((𝓡∂ 2).boundary S) := (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  have hind : ∀ p ∈ (𝓡∂ 2).boundary S, LinearIndependent ℂ ![a p (w 1 p), a p (w 2 p)] :=
    fun p hp => (hN.linearIndependent_iff (hab p)).2 fun r s r' s' h => by
      obtain ⟨t, ht, h0⟩ := hf0 ⟨p, hp⟩
      obtain ⟨h1, h2⟩ := hf ⟨p, hp⟩
      exact hu.eq_zero_of_frame_mem_range h1 ht.ne' h0 (by rwa [h2, h2])
  obtain ⟨μ, hμ, hμB⟩ := exists_form_nhdsSet (ha _ (hw 1)) (ha _ (hw 2)) hB hind
  obtain ⟨μ', hμ', hμB'⟩ := exists_form_nhdsSet (ha _ (hw 2)) (ha _ (hw 1)) hB fun p hp =>
    LinearIndependent.pair_symm_iff.1 (hind p hp)
  have hμc : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ x α β : ℝ,
      μ p (a p (x • w 0 p + α • w 1 p + β • w 2 p)) = α ∧
        μ' p (a p (x • w 0 p + α • w 1 p + β • w 2 p)) = β := fun p hp x α β => by
    have h0 : a p (w 0 p) = 0 := by
      obtain ⟨r, -, h⟩ := hw0 p hp
      rw [← (hab p _).2.1, (hN.eq_zero_iff p _).2 ⟨_, h.symm⟩, map_zero]
    obtain ⟨h1, h2⟩ := hμB.self_of_nhdsSet p hp
    obtain ⟨h3, h4⟩ := hμB'.self_of_nhdsSet p hp
    have h5 : ∀ κ : (Fin n → ℂ) →L[ℂ] ℂ, κ (a p (x • w 0 p + α • w 1 p + β • w 2 p)) =
        α • κ (a p (w 1 p)) + β • κ (a p (w 2 p)) := fun κ => by
      let L : E →L[ℝ] ℂ := (κ.restrictScalars ℝ).comp (a p)
      show L _ = α • L _ + β • L _
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        show L (w 0 p) = 0 from (congrArg κ h0).trans (map_zero κ), smul_zero, zero_add]
    rw [h5, h5, h1, h2, h3, h4]
    simp
  have hμs : ∀ κ : S → (Fin n → ℂ) →L[ℂ] ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] ℂ) ∞ κ →
      ∀ v, IsSmoothAlong u v → Continuous fun p => (κ p (a p (v p))).re := fun κ hκ v hv =>
    Complex.continuous_re.comp (hκ.continuous.clm_apply (ha v hv).continuous)
  have hO : ∀ᶠ p in 𝓝ˢ Z, p ∈ (𝓡∂ 2).boundary S →
      0 < (μ p (a p (ξ p))).re ∧ 0 < (μ' p (a p (ν p))).re := by
    refine eventually_nhdsSet_iff_forall.2 fun z hz => ?_
    by_cases hzS : z ∈ (𝓡∂ 2).boundary S
    · obtain ⟨F, hF, hF0, hF1, hF2⟩ := hb.self_of_nhdsSet z hz hzS
      obtain ⟨h1, h2⟩ := hf ⟨z, hzS⟩
      obtain ⟨α, β, γ, δ, x, y, h3, h4, h5⟩ :=
        hu.exists_boundaryFrame_coefficients h1 (hf0 ⟨z, hzS⟩) hF hF0
      obtain ⟨r, hr, x', h6⟩ := hξw z hz hzS
      rw [h2, h2, h2] at h4 h5
      have h7 := hμc z hzS x α β
      have h8 := hμc z hzS x' r 0
      rw [← h4, hF1] at h7
      rw [zero_smul, add_zero, ← h6] at h8
      obtain rfl : α = r := Complex.ofReal_injective (h7.1.symm.trans h8.1)
      obtain rfl : β = 0 := Complex.ofReal_injective (h7.2.symm.trans h8.2)
      rw [zero_mul, sub_zero] at h3
      refine ((hμs μ hμ ξ hξ).continuousAt.eventually (lt_mem_nhds ?_)).and
        ((hμs μ' hμ' ν hν).continuousAt.eventually (lt_mem_nhds ?_)) |>.mono fun p hp _ => hp
      · exact hr.trans_eq (congrArg Complex.re h8.1).symm
      · show 0 < (μ' z (a z (ν z))).re
        rw [← hF2, h5, (hμc z hzS y γ δ).2]
        exact (pos_iff_pos_of_mul_pos h3).1 hr
    · filter_upwards [hB.isOpen_compl.mem_nhds hzS] with p hp h
      exact absurd h hp
  -- segments from the frames to the given vectors
  obtain ⟨χ, hχ, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 2) (n := ⊤)
    hZ.isClosed (subset_interior_iff_mem_nhdsSet.2 (hO.and hb))
  let w' : Fin 3 → S → E := ![w 0, fun p => (1 - χ p) • w 1 p + χ p • ξ p,
    fun p => (1 - χ p) • w 2 p + χ p • ν p]
  have hw' : ∀ k, IsSmoothAlong u (w' k) := fun k => by
    have h1 := contMDiff_const (c := (1 : ℝ)).sub χ.contMDiff
    fin_cases k
    exacts [hw 0, contMDiff_field_add (isSmoothAlong_smul h1 (hw 1)) (isSmoothAlong_smul
      χ.contMDiff hξ), contMDiff_field_add (isSmoothAlong_smul h1 (hw 2)) (isSmoothAlong_smul
        χ.contMDiff hν)]
  have key : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ α β γ δ x y : ℝ, 0 < α ∧ 0 < α * δ - β * γ ∧
      w' 1 p = x • w 0 p + α • w 1 p + β • w 2 p ∧
      w' 2 p = y • w 0 p + γ • w 1 p + δ • w 2 p := fun p hp => by
    by_cases h : χ p = 0
    · refine ⟨1, 0, 0, 1, 0, 0, one_pos, by simp, ?_, ?_⟩
      · show (1 - χ p) • w 1 p + χ p • ξ p = _
        rw [h]
        simp
      · show (1 - χ p) • w 2 p + χ p • ν p = _
        rw [h]
        simp
    · obtain ⟨h1, h2⟩ := not_imp_comm.1 (hχ0 p) h
      obtain ⟨h3, h4⟩ := h1 hp
      obtain ⟨F, hF, hF0, hF1, hF2⟩ := h2 hp
      obtain ⟨h5, h6⟩ := hf ⟨p, hp⟩
      obtain ⟨α, β, γ, δ, x, y, h7, h8, h9⟩ :=
        hu.exists_boundaryFrame_coefficients h5 (hf0 ⟨p, hp⟩) hF hF0
      rw [h6, h6, h6, hF1] at h8
      rw [h6, h6, h6, hF2] at h9
      rw [h8, (hμc p hp x α β).1] at h3
      rw [h9, (hμc p hp y γ δ).2] at h4
      have hχp : 0 < χ p := lt_of_le_of_ne (hχI p).1 (Ne.symm h)
      have hχp' : 0 ≤ 1 - χ p := sub_nonneg.2 (hχI p).2
      have h10 := mul_pos hχp h3
      have h11 := mul_pos hχp h4
      refine ⟨1 - χ p + χ p * α, χ p * β, χ p * γ, 1 - χ p + χ p * δ, χ p * x, χ p * y,
        add_pos_of_nonneg_of_pos hχp' h10, ?_, ?_, ?_⟩
      · linear_combination mul_pos (mul_pos hχp hχp) h7 + mul_nonneg hχp' (add_pos h10 h11).le +
          mul_self_nonneg (1 - χ p)
      · show (1 - χ p) • w 1 p + χ p • ξ p = _
        rw [h8]
        module
      · show (1 - χ p) • w 2 p + χ p • ν p = _
        rw [h9]
        module
  obtain ⟨f₁, hf₁⟩ := hu.exists_frames (o := o) (w := ![w 0, w' 1, w 2]) (fun k => by
    fin_cases k
    exacts [hw 0, hw' 1, hw 2]) fun p hp => by
      obtain ⟨α, β, -, -, x, -, h1, -, h2, -⟩ := key p hp
      obtain ⟨F, hF, hF0, hF1, hF2⟩ := exists_frame_combination (E := E) i (f ⟨p, hp⟩) (γ := 0)
        (δ := 1) (β := β) (by simpa using h1) x 0
      obtain ⟨h3, h4⟩ := hf ⟨p, hp⟩
      rw [h4, h4, h4] at hF1 hF2
      refine ⟨F, (congrArg i hF).trans h3, fun k => ?_⟩
      fin_cases k
      exacts [hF0.trans (h4 0), hF1.trans h2.symm, hF2.trans (by simp)]
  obtain ⟨f', hf'⟩ := hu.exists_frames (o := o) hw' fun p hp => by
    obtain ⟨α, β, γ, δ, x, y, -, h1, h2, h3⟩ := key p hp
    obtain ⟨F, hF, hF0, hF1, hF2⟩ := exists_frame_combination (E := E) i (f ⟨p, hp⟩) h1 x y
    obtain ⟨h4, h5⟩ := hf ⟨p, hp⟩
    rw [h5, h5, h5] at hF1 hF2
    refine ⟨F, (congrArg i hF).trans h4, fun k => ?_⟩
    fin_cases k
    exacts [hF0.trans (h5 0), hF1.trans h2.symm, hF2.trans h3.symm]
  have h1 : f.Homotopic f₁ := hu.homotopic_of_eq_off
    (fun p => (hf₁ p).1.trans (hf p).1.symm) 1 fun p k hk => by
      rw [(hf₁ p).2, (hf p).2]
      fin_cases k
      exacts [rfl, absurd rfl hk, rfl]
  have h2 : f₁.Homotopic f' := hu.homotopic_of_eq_off
    (fun p => (hf' p).1.trans (hf₁ p).1.symm) 2 fun p k hk => by
      rw [(hf' p).2, (hf₁ p).2]
      fin_cases k
      exacts [rfl, rfl, absurd rfl hk]
  refine ⟨w', f', hw', hw0, hf', fun γ =>
    hc.of_homotopic (f.comp γ) _ ((h1.trans h2).comp (.refl γ)) (hcl γ), hχ.mono fun p hp => ?_⟩
  show (1 - χ p) • w 1 p + χ p • ξ p = ξ p ∧ (1 - χ p) • w 2 p + χ p • ν p = ν p
  rw [hp]
  simp

/-- **Adapted rotations with given values near finitely many points**: there they turn the field `ξ`
to `ν`.  Components without boundary that contain one of the points are treated as the components
with boundary. -/
theorem IsBorderedCurve.exists_adaptedRotation_eq (hu : IsBorderedCurve J i u)
    (hc : IsSpinTest closes) (hZ : Z.Finite) (hξ : IsSmoothAlong u ξ) (hν : IsSmoothAlong u ν)
    (hi : ∀ p ∈ Z, ∀ a b c d : ℝ, a • ξ p + b • ν p + structureAt J (u p) (c • ξ p + d • ν p) ∈
      range (curveDeriv (E := E) u p) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hb : ∀ᶠ p in 𝓝ˢ Z, p ∈ (𝓡∂ 2).boundary S → ∃ F : OrientedFrameBundle o, i F.1.1 = u p ∧
      (∃ r > 0, frameVector i F 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
        frameVector i F 1 = ξ p ∧ frameVector i F 2 = ν p) :
    ∃ (I : S → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) (e : S → E),
      IsNormalRotation J u I ∧ IsFrameFor (E := E) i closes u f ∧
      (∀ p, Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S ∪ Z) →
        ∀ v, I p v = -I p (I p (structureAt J (u p) v))) ∧
      (∀ p : (𝓡∂ 2).boundary S,
        I p (frameVector i (f p) 1) = -I p (I p (frameVector i (f p) 2))) ∧
      IsSmoothAlong u e ∧ (∀ p, e p ≠ 0 ∧ I p (e p) = structureAt J (u p) (e p)) ∧
      (∀ p : (𝓡∂ 2).boundary S, e p =
        -I p (I p (frameVector i (f p) 1 - structureAt J (u p) (frameVector i (f p) 2)))) ∧
      ∀ᶠ p in 𝓝ˢ Z, I p (ξ p) = ν p ∧ I p (ν p) = -ξ p ∧ e p = ξ p - structureAt J (u p) (ν p) ∧
        ∀ h : p ∈ (𝓡∂ 2).boundary S,
          frameVector i (f ⟨p, h⟩) 1 = ξ p ∧ frameVector i (f ⟨p, h⟩) 2 = ν p := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨N, hN, hNZ⟩ := hu.exists_isNormalProjection_nhdsSet hZ.isClosed hξ hν hi
  obtain ⟨w, f, hw, hw0, hf, hcl, hwZ⟩ := hu.exists_closingFrames_nhdsSet hc hZ hξ hν hb
  obtain ⟨V, hV, hZV, hVW⟩ := hZ.isCompact.exists_isOpen_closure_subset (inter_mem (hNZ.and hwZ)
    (((hu.isOpen_setOf_independent hξ hν).inter (isOpen_biUnion fun z (_ : z ∈ Z) =>
      isOpen_connectedComponent (x := z))).mem_nhdsSet.2 fun z hz =>
        ⟨hi z hz, mem_biUnion hz mem_connectedComponent⟩))
  obtain ⟨I, e, hI, hII, hIN, he, heI, hIe⟩ := hN.exists_rotation hu
    (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).union isClosed_closure)
    subset_union_left (hw 1) (hw 2) fun p hp a b c d h => by
      rcases hp with hp | hp
      · obtain ⟨r, hr, h0⟩ := hw0 p hp
        obtain ⟨h1, h2⟩ := hf ⟨p, hp⟩
        exact hu.eq_zero_of_frame_mem_range h1 hr.ne' ((h2 0).trans h0) (by rwa [h2, h2])
      · obtain ⟨⟨-, h1, h2⟩, h3, -⟩ := hVW hp
        rw [h1, h2] at h
        exact h3 a b c d h
  have hII' : ∀ p v, -I p (I p v) = N p v := fun p v => neg_eq_iff_eq_neg.2 (hII p v)
  refine ⟨I, f, e, hI, ⟨fun p => ⟨(hf p).1, ?_⟩, hcl⟩, fun p hp v => ?_, fun p => ?_, he, heI,
    fun p => ?_, ?_⟩
  · rw [(hf p).2]
    exact hw0 p p.2
  · rw [hII', hIN p (disjoint_union_right.2 ⟨(disjoint_union_right.1 hp).1, ?_⟩)]
    refine Set.disjoint_left.2 fun q hq hqV => ?_
    obtain ⟨z, hz, hqz⟩ := mem_iUnion₂.1 (hVW hqV).2.2
    refine Set.disjoint_left.1 hp ?_ (.inr hz)
    rw [connectedComponent_eq hq, ← connectedComponent_eq hqz]
    exact mem_connectedComponent
  · rw [hII', (hf p).2, (hf p).2, (hIe p (.inl p.2)).1]
  · rw [hII', (hf p).2, (hf p).2, (hIe p (.inl p.2)).2]
  · filter_upwards [hV.mem_nhdsSet.2 hZV] with p hp
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hVW (subset_closure hp)
    obtain ⟨h5, h6⟩ := hIe p (.inr (subset_closure hp))
    rw [h3, h4, h2] at h5
    rw [h3, h4, map_sub, hN.map_structure, h1, h2] at h6
    refine ⟨h5, ?_, h6, fun h => ?_⟩
    · rw [← h5, hII, h1]
    · rw [(hf _).2, (hf _).2]
      exact ⟨h3, h4⟩

end BareCurves
