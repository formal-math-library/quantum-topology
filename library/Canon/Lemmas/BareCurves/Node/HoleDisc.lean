/-
Lemmas only: the disc of a hole preserves the orientation.
-/
import Canon.Lemmas.BareCurves.Node.FlatTangents
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The orientation of the disc of a hole

Near an interior point that lies on the threefold a curve is parametrised by a disc, and the curves
with a hole there have a new boundary.  Along it they are holomorphic, so their first flat
coordinate preserves the orientation.  Hence so does the disc.

## Main results

* `BareCurves.Hole.isLocalDiffeomorphAt_disc`: the disc is a local diffeomorphism.
* `BareCurves.Hole.preservesAt_disc`: it preserves the orientation.
-/

open Filter Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The plane as the complex numbers. -/
private abbrev L : R2 ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- Maps to the plane with a complex differential. -/
private theorem preservesAt_plane {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ R2 H}
    {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    {o : Manifold.Orientation I N} {f : N → ℂ} {p : N} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f p)
    (b : Basis (Fin 2) ℝ R2)
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun p) {q : ℂ}
    (hq : q ≠ 0) (h0 : (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f p (b 0)) = q)
    (h1 : (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f p (b 1)) = Complex.I * q) :
    o.PreservesAt (Manifold.Orientation.euclidean 2) (L.symm ∘ f) p := by
  refine (Manifold.Orientation.preservesAt_euclidean_iff_det_pos finrank_euclideanSpace_fin _ hb).2
    ?_
  have h2 (v : R2) : (show R2 from mfderiv I (𝓡 2) (L.symm ∘ f) p v) =
      L.symm (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f p v) :=
    DFunLike.congr_fun (L.symm.hasFDerivAt.hasMFDerivAt.comp p hf.hasMFDerivAt).mfderiv v
  have h3 : (fun j : Fin 2 => (show R2 from mfderiv I (𝓡 2) (L.symm ∘ f) p
      ((b.reindex (finCongr finrank_euclideanSpace_fin.symm))
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm j)))) =
          ![L.symm q, L.symm (Complex.I * q)] := by
    ext1 j
    rw [h2, Basis.reindex_apply]
    fin_cases j
    · exact congrArg L.symm h0
    · exact congrArg L.symm h1
  refine lt_of_lt_of_eq (Complex.normSq_pos.2 hq) (Eq.trans ?_ (congrArg _ h3).symm)
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Complex.normSq_apply]

/-- The first flat coordinate along the new boundary. -/
private theorem circle_add_div {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    Complex.I * s * Complex.exp (θ * Complex.I) +
      (s ^ 2 : ℝ) / (Complex.I * s * Complex.exp (θ * Complex.I)) = -2 * s * Complex.sin θ := by
  have h2 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have h3 := Complex.exp_ne_zero (θ * Complex.I)
  have h4 : (s ^ 2 : ℝ) / (Complex.I * s * Complex.exp (θ * Complex.I)) =
      -Complex.I * s * Complex.exp (-θ * Complex.I) := by
    rw [div_eq_iff (by simp [h2]), neg_mul (θ : ℂ), Complex.exp_neg]
    push_cast
    field_simp
    linear_combination (1 : ℂ) * Complex.I_sq
  rw [h4, Complex.sin]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J₀ : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {u : BareMap (range i)} (B : Hole J₀ i t₀ u)

/-- The disc preserves the orientation near the new boundary. -/
private theorem Hole.exists_preservesAt {r : ℝ} (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    ∃ a ∈ ball (0 : ℂ) B.radius, (Manifold.Orientation.euclidean 2).PreservesAt
      (BorderedRiemannSurface.orientation u.carrier) (B.disc ∘ L) (L.symm a) := by
  have hρ := B.radius_pos
  obtain ⟨s, hs, rfl⟩ : ∃ s > 0, s ^ 2 = r := ⟨√r, Real.sqrt_pos.2 hr.1, Real.sq_sqrt hr.1.le⟩
  have hsρ : s < B.radius := lt_of_pow_lt_pow_left₀ 2 hρ.le hr.2
  have hinj : InjOn B.disc (ball 0 B.radius) := fun a ha b hb hab =>
    congrArg Subtype.val (B.isOpenEmbedding_disc.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  have hball {a : ℂ} (ha : a ∈ ball (0 : ℂ) B.radius) (ha' : s ≤ ‖a‖) :
      B.disc a ∉ B.disc '' {a | ‖a‖ ^ 2 < s ^ 2} := by
    rintro ⟨b, hb, hab⟩
    have hb' : ‖b‖ < s := lt_of_pow_lt_pow_left₀ 2 hs.le hb
    obtain rfl := hinj (mem_ball_zero_iff.2 (hb'.trans hsρ)) ha hab
    exact hb'.not_ge ha'
  have hQ {a : ℂ} (ha : a ∈ ball (0 : ℂ) B.radius) (ha' : s ≤ ‖a‖) :
      (s ^ 2, (B.curve (s ^ 2)).toFun (B.map (s ^ 2) (B.disc a))) ∈ B.region ∧
        B.chart (s ^ 2) ((B.curve (s ^ 2)).toFun (B.map (s ^ 2) (B.disc a))) 0 =
          a + (s ^ 2 : ℝ) / a := by
    rw [B.curve_map _ hr _ (hball ha ha')]
    obtain ⟨h1, h2⟩ := B.path_disc (s ^ 2) (by simpa [abs_of_pos hρ] using hr.2) a ha
      (by rw [abs_of_nonneg (sq_nonneg s)]; nlinarith)
    exact ⟨h1, by rw [h2]; rfl⟩
  let v := B.curve (s ^ 2)
  obtain ⟨hv, hv'⟩ := B.isEdgeHolomorphic _ hr
  let Q (y : v.carrier) : ℂ := B.chart (s ^ 2) (v.toFun y) 0
  have hQs {y : v.carrier} (hy : (s ^ 2, v.toFun y) ∈ B.region) :
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Q y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0).contMDiff.contMDiffAt.comp y
      (ContMDiffAt.comp (f := fun y => ((s ^ 2 : ℝ), v.toFun y)) y
        (B.isFlatChart.contMDiffOn.contMDiffAt (B.isFlatChart.isOpen.mem_nhds hy))
          (contMDiffAt_const.prodMk hv.contMDiffAt))
  -- the new boundary
  let circ (θ : ℝ) : ℂ := Complex.I * s * Complex.exp (θ * Complex.I)
  have hcirc (θ : ℝ) : ‖circ θ‖ = s := by simp [circ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hs]
  have hcirc' (θ : ℝ) : circ θ ∈ ball (0 : ℂ) B.radius :=
    mem_ball_zero_iff.2 ((hcirc θ).trans_lt hsρ)
  let c (θ : ℝ) : v.carrier := B.map (s ^ 2) (B.disc (circ θ))
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c := by
    have h1 : ContDiff ℝ ∞ circ := contDiff_const.mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
    exact (B.contMDiffOn_map _ hr).comp_contMDiff
      (B.contMDiffOn_disc.comp_contMDiff h1.contMDiff hcirc') fun θ => hball (hcirc' θ) (hcirc θ).ge
  have hcb (θ : ℝ) : c θ ∈ (𝓡∂ 2).boundary v.carrier :=
    (B.map_mem_boundary_iff _ hr _ (hball (hcirc' θ) (hcirc θ).ge)).2
      (.inr ⟨circ θ, by simp [hcirc], rfl⟩)
  have hy₀ := (hQ (hcirc' 0) (hcirc 0).ge).1
  have hd : HasDerivAt (Q ∘ c) (-2 * s) 0 := by
    have h1 (θ : ℝ) : (Q ∘ c) θ = -2 * s * Complex.sin θ :=
      (hQ (hcirc' θ) (hcirc θ).ge).2.trans (circle_add_div hs θ)
    have h2 := (Complex.hasDerivAt_sin (0 : ℝ)).comp_ofReal.const_mul (-2 * s : ℂ)
    rw [Complex.ofReal_zero, Complex.cos_zero, mul_one] at h2
    exact h2.congr_of_eventuallyEq (.of_forall h1)
  -- the differential of the first flat coordinate
  let D : R2 →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Q (c 0)
  have hD1 : D (EuclideanSpace.single 1 1) ≠ 0 := fun h0 => by
    let x : R2 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c 0 (1 : ℝ)
    have h1 : x 0 = 0 := Manifold.mfderiv_apply_zero_eq_zero (hc.mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint (hcb 0) _
    have h2 : x = x 1 • EuclideanSpace.single 1 1 := by
      ext l
      fin_cases l <;> simp [h1]
    have h3 : D x = -2 * s := by
      have h4 := mfderiv_comp 0 ((hQs hy₀).mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp) (x := 0))
      rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h4
      exact (DFunLike.congr_fun h4 (1 : ℝ)).symm.trans (one_smul ℝ _)
    rw [h2, map_smul, h0, smul_zero] at h3
    have h4 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    simp [h4] at h3
  have hD0 : D (EuclideanSpace.single 0 1) = Complex.I * D (EuclideanSpace.single 1 1) := by
    let D₁ : R2 →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (c 0)
    let D₂ : E →L[ℝ] (Fin 3 → ℂ) :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart (s ^ 2)) (v.toFun (c 0))
    have h1 (x : R2) : D x = D₂ (D₁ x) 0 :=
      DFunLike.congr_fun ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 => ℂ) 0).hasMFDerivAt.comp (c 0)
          ((B.isFlatChart.mdifferentiableAt hy₀).hasMFDerivAt.comp (c 0)
            (hv.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv x
    rw [h1, h1]
    have h2 := congrArg D₂ (hv' (c 0) (hcb 0))
    exact congrFun (h2.trans (B.isFlatChart.mfderiv_structure _ hy₀ _)) 0
  have hP : (BorderedRiemannSurface.orientation v.carrier).PreservesAt
      (Manifold.Orientation.euclidean 2) (L.symm ∘ Q) (c 0) :=
    preservesAt_plane ((hQs hy₀).mdifferentiableAt (by simp))
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1))
      (congrArg Basis.orientation (Basis.eq_of_apply_eq fun l => by simp [planeBasis])) hD1
      (congrArg D (by simp)) ((congrArg D (by simp)).trans hD0)
  -- a point near the new boundary
  have hdisc {a : ℂ} (ha : a ∈ ball (0 : ℂ) B.radius) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ B.disc a :=
    B.contMDiffOn_disc.contMDiffAt (isOpen_ball.mem_nhds ha)
  have hcont : Tendsto (fun t : ℝ => t * circ 0) (𝓝[>] 1) (𝓝 (circ 0)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 1, t * circ 0 ∈ ball (0 : ℂ) B.radius ∧ s < ‖t * circ 0‖ := by
    filter_upwards [hcont (isOpen_ball.mem_nhds (hcirc' 0)), self_mem_nhdsWithin] with t h1 ht
    refine ⟨h1, ?_⟩
    rw [norm_mul, hcirc, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_of_lt ht))]
    exact lt_mul_of_one_lt_left hs ht
  have h2 : Tendsto (fun t : ℝ => B.map (s ^ 2) (B.disc (t * circ 0))) (𝓝[>] 1) (𝓝 (c 0)) := by
    refine ((B.contMDiffOn_map _ hr).continuousOn _ (hball (hcirc' 0) (hcirc 0).ge)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(hdisc (hcirc' 0)).continuousAt.tendsto.comp hcont, ?_⟩)
    filter_upwards [h1] with t ht using hball ht.1 ht.2.le
  obtain ⟨t, h3, ha, ha'⟩ := ((h2.eventually (hP.eventually
    ((L.symm.contDiff.contMDiff.contMDiffAt.comp (c 0) (hQs hy₀)).of_le (by simp)))).and h1).exists
  generalize (t : ℂ) * circ 0 = a at h3 ha ha'
  refine ⟨a, ha, ?_⟩
  have hx : B.disc a ∉ B.disc '' {a | ‖a‖ ^ 2 ≤ s ^ 2} := by
    rintro ⟨b, hb, hab⟩
    have hb' : ‖b‖ ≤ s := le_of_sq_le_sq hb hs.le
    obtain rfl := hinj (mem_ball_zero_iff.2 (hb'.trans_lt hsρ)) ha hab
    exact hb'.not_gt ha'
  have hmap := B.preservesAt_map _ hr _ hx
  let h (b : ℂ) : ℂ := b + (s ^ 2 : ℝ) / b
  have h4 : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      ((L.symm ∘ Q) ∘ (B.map (s ^ 2) ∘ (B.disc ∘ L))) (L.symm a) := by
    have ha0 : a ≠ 0 := fun h => by simp [h, hs.not_gt] at ha'
    have h5 : HasDerivAt h (1 - (s ^ 2 : ℝ) / a ^ 2) a := by
      refine ((hasDerivAt_id a).add
        ((hasDerivAt_inv ha0).const_mul ((s ^ 2 : ℝ) : ℂ))).congr_deriv ?_
      simp [sub_eq_add_neg, div_eq_mul_inv]
    have h6 : HasFDerivAt (h ∘ L) _ (L.symm a) := HasFDerivAt.comp (L.symm a)
      ((L.apply_symm_apply a).symm ▸ h5.hasFDerivAt.restrictScalars ℝ) L.hasFDerivAt
    have h7 (v : R2) : (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (h ∘ L) (L.symm a) v) =
        L v * (1 - (s ^ 2 : ℝ) / a ^ 2) :=
      (DFunLike.congr_fun (mfderiv_eq_fderiv.trans h6.fderiv) v).trans
        (congrArg (fun z => L v * (1 - (s ^ 2 : ℝ) / z ^ 2)) (L.apply_symm_apply a))
    refine (preservesAt_plane (f := h ∘ L) (q := 1 - (s ^ 2 : ℝ) / a ^ 2)
      h6.differentiableAt.mdifferentiableAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (Basis.orientation_reindex _ _) ?_ ((h7 _).trans ?_)
      ((h7 _).trans ?_)).congr_of_eventuallyEq ?_
    · intro h8
      have h9 : ‖a‖ ^ 2 = s ^ 2 := by
        rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 ha0), one_mul] at h8
        rw [← norm_pow, h8, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)]
      exact (pow_lt_pow_left₀ ha' hs.le two_ne_zero).ne' h9
    · simp [L]
    · simp [L]
    · have h8 : IsOpen {b : R2 | L b ∈ ball (0 : ℂ) B.radius ∧ s < ‖L b‖} :=
        (isOpen_ball.preimage L.continuous).inter (isOpen_lt continuous_const L.continuous.norm)
      filter_upwards [h8.mem_nhds ((congrArg (fun z => z ∈ ball (0 : ℂ) B.radius ∧ s < ‖z‖)
        (L.apply_symm_apply a)).mpr ⟨ha, ha'⟩)] with b hb
      exact congrArg L.symm (hQ hb.1 hb.2.le).2.symm
  have hK : IsCompact (B.disc '' {b | ‖b‖ ^ 2 ≤ s ^ 2}) := by
    have h5 : {b : ℂ | ‖b‖ ^ 2 ≤ s ^ 2} = closedBall 0 s := by
      ext b
      rw [mem_closedBall_zero_iff]
      exact sq_le_sq₀ (norm_nonneg b) hs.le
    rw [h5]
    exact (isCompact_closedBall _ _).image_of_continuousOn
      (B.contMDiffOn_disc.continuousOn.mono (closedBall_subset_ball hsρ))
  have h5 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (B.map (s ^ 2)) (B.disc a) :=
    ((B.contMDiffOn_map _ hr).contMDiffAt (mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx)
      (compl_subset_compl.2 (image_mono fun b hb =>
        (show ‖b‖ ^ 2 < s ^ 2 from hb).le)))).mdifferentiableAt (by simp)
  have h6 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (B.disc ∘ L) (L.symm a) :=
    ((congrArg (MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc) (L.apply_symm_apply a)).mpr
      ((hdisc ha).mdifferentiableAt (by simp))).comp _ L.differentiableAt.mdifferentiableAt
  have h7 := L.apply_symm_apply a
  generalize L.symm a = b at h4 h6 h7 ⊢
  subst h7
  have h8 := (L.symm.contDiff.contMDiff.contMDiffAt.comp _
    (hQs (hQ ha ha'.le).1)).mdifferentiableAt (n := ∞) (by simp)
  exact .of_comp_left hmap (.of_comp_left h3 h4 h8 (h5.comp b h6)) h5 h6

/-- The disc of a hole is a local diffeomorphism. -/
theorem Hole.isLocalDiffeomorphAt_disc (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {a : ℂ}
    (ha : a ∈ ball 0 B.radius) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ B.disc a := by
  let δ : ℂ →L[ℝ] R2 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc a
  have h1 : Function.Injective δ := (injective_iff_map_eq_zero δ).2 fun z hz => by
    let D₁ : R2 →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc a)
    let D₂ : E →L[ℝ] (Fin 3 → ℂ) :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart 0) (u.toFun (B.disc a))
    have h2 : D₂ (D₁ (δ z)) = ![z, -Complex.I * z, 0] := B.mfderiv_chart_disc hu ha z
    rw [hz, map_zero, map_zero] at h2
    exact (congrFun h2 0).symm
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint ?_
    ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (δ : ℂ →ₗ[ℝ] R2)) (by simp)).1 h1⟩
  filter_upwards [isOpen_ball.mem_nhds ha] with a ha
  exact B.contMDiffOn_disc.contMDiffAt (isOpen_ball.mem_nhds ha)

/-- **The disc of a hole preserves the orientation.** -/
theorem Hole.preservesAt_disc (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ ball 0 B.radius) :
    (Manifold.Orientation.euclidean 2).PreservesAt (BorderedRiemannSurface.orientation u.carrier)
      (fun a => B.disc (Complex.orthonormalBasisOneI.repr.symm a)) a := by
  have h1 (a : R2) (ha : a ∈ ball 0 B.radius) :
      IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (B.disc ∘ L) a := by
    have h2 : L a ∈ ball (0 : ℂ) B.radius := mem_ball_zero_iff.2
      ((Complex.orthonormalBasisOneI.repr.symm.norm_map a).trans_lt (mem_ball_zero_iff.1 ha))
    exact (L.toDiffeomorph.isLocalDiffeomorph a).comp _ _ (B.isLocalDiffeomorphAt_disc hu h2)
  have hr := half_pos (pow_pos B.radius_pos 2)
  obtain ⟨b, hb, h2⟩ := B.exists_preservesAt ⟨hr, half_lt_self (pow_pos B.radius_pos 2)⟩
  exact h2.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (convex_ball (0 : R2) B.radius).isPreconnected h1 (mem_ball_zero_iff.2
      ((Complex.orthonormalBasisOneI.repr.norm_map b).trans_lt (mem_ball_zero_iff.1 hb))) ha

end BareCurves
