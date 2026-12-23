/-
Frames of a contact form in the coordinates of a tube.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.EmbeddedContact.Flat.TubeFrame
import Canon.Lemmas.Manifold.LocalFramePull
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm

/-!
# Frames in the coordinates of a tube

We write an orthonormal frame of a contact form, and the almost complex structure that it gives on
the product with the line, in the coordinates of a tube.

## Main results

* `EmbeddedContact.Flat.tubeStructure_eq_frameMul`: the almost complex structure.
* `EmbeddedContact.Flat.IsContactTube.exists_isTubeFrame`: the frame near the axis.
* `EmbeddedContact.Flat.IsContactTube.form_eq`: contact forms with the same tube.
-/

open Filter Manifold3 Matrix SeibergWitten.VortexSurface Set Topology
open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

/-- Functions near the axis of a tube extend. -/
theorem exists_contDiff_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T r : ℝ}
    (hr : 0 < r) {f : ℝ × ℂ → V} (hf : ContDiffOn ℝ ∞ f {p | ‖p.2‖ < r})
    (hp : ∀ t z, ‖z‖ < r → f (t + T, z) = f (t, z)) :
    ∃ g : ℝ × ℂ → V, ContDiff ℝ ∞ g ∧ (∀ t z, g (t + T, z) = g (t, z)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r / 4 → g p = f p := by
  have hr4 : 0 < r / 4 := by positivity
  refine ⟨fun p => (1 - cutoff (r / 4) p.2) • f p, contDiff_iff_contDiffAt.2 fun p => ?_,
    fun t z => ?_, fun p hp => ?_⟩
  · rcases lt_or_ge ‖p.2‖ r with h | h
    · exact (contDiff_const.sub ((contDiff_cutoff _).comp contDiff_snd)).contDiffAt.smul
        (hf.contDiffAt ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds h))
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        (show 2 * (r / 4) < ‖p.2‖ by linarith)] with q hq
      rw [cutoff_eq_one hr4 (le_of_lt hq), sub_self, zero_smul]
  · rcases lt_or_ge ‖z‖ r with h | h
    · simp only [hp t z h]
    · simp only [cutoff_eq_one hr4 (show 2 * (r / 4) ≤ ‖z‖ by linarith), sub_self, zero_smul]
  · simp only [cutoff_eq_zero hr4 hp, sub_zero, one_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {Ψ : ℝ × ℂ → M} {T ρ : ℝ}
  {H K : ℝ × ℂ → ℝ}

/-- The function of a contact tube may be changed outside the tube. -/
theorem IsContactTube.congr (h : IsContactTube α T ρ Ψ H) (hK : ContDiff ℝ ∞ K)
    (hKp : ∀ t z, K (t + T, z) = K (t, z)) (heq : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → K p = H p) :
    IsContactTube α T ρ Ψ K where
  radius_pos := h.radius_pos
  contMDiffOn := h.contMDiffOn
  eq_iff := h.eq_iff
  contDiff := hK
  periodic := hKp
  form_apply p v hp := by rw [heq p hp, h.form_apply p v hp]
  apply_zero t := by rw [heq _ (h.norm_axis_lt t), h.apply_zero]
  fderiv_zero t := by
    have h1 : K =ᶠ[𝓝 (t, 0)] H := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds (h.norm_axis_lt t)]
        with p hp using heq p hp
    rw [h1.fderiv_eq, h.fderiv_zero]

/-- Two contact forms with the same tube agree where their functions do. -/
theorem IsContactTube.form_eq (h : IsContactTube α T ρ Ψ H) (h' : IsContactTube α' T ρ Ψ K)
    {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) (hD : Function.Surjective (modelDeriv Ψ p)) (heq : K p = H p) :
    α' (Ψ p) = α (Ψ p) := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  obtain ⟨w, hw⟩ := hD (u 0)
  have h1 : u = fun _ => modelDeriv Ψ p w := funext fun i => by
    rw [hw, Subsingleton.elim i 0]
  rw [h1]
  exact (h'.form_apply p w hp).trans (heq ▸ (h.form_apply p w hp).symm)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {v v' : M → Fin 3 → ℝ}

/-- The almost complex structure depends only on the frame at the point. -/
theorem leftMul_congr {x : M} (h : ∀ k, e' k x = e k x) (hv : v' x = v x) :
    leftMul he' v' x = leftMul he v x := by
  have h1 : he'.toBasisAt (mem_univ x) = he.toBasisAt (mem_univ x) :=
    Module.Basis.eq_of_apply_eq fun k => by
      rw [he'.toBasisAt_coe, he.toBasisAt_coe, h]
  unfold leftMul
  rw [h1, hv]

variable {p : ℝ × ℂ} {E : Fin 3 → ℝ × ℂ}

theorem equivFun_symm_eq_modelDeriv
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hE : ∀ k, e k (Ψ p) = modelDeriv Ψ p (E k)) (c : Fin 3 → ℝ) :
    (he.toBasisAt (mem_univ (Ψ p))).equivFun.symm c = modelDeriv Ψ p (frameSum E c) := by
  rw [frameSum_apply, map_sum]
  refine ((he.toBasisAt (mem_univ (Ψ p))).equivFun_symm_apply c).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_smul, ← hE]
  exact congrArg (c k • ·) (he.toBasisAt_coe (mem_univ (Ψ p)) k)

/-- The vectors of a frame in coordinates are a basis. -/
theorem isInvertible_frameSum (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hE : ∀ k, e k (Ψ p) = modelDeriv Ψ p (E k)) : (frameSum E).IsInvertible := by
  have h1 : Function.Injective (frameSum E) := fun c c' h =>
    (he.toBasisAt (mem_univ (Ψ p))).equivFun.symm.injective (by
      rw [equivFun_symm_eq_modelDeriv he hE, h, equivFun_symm_eq_modelDeriv he hE])
  exact ⟨(LinearEquiv.ofBijective (frameSum E).toLinearMap
    ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      h1⟩).toContinuousLinearEquiv, rfl⟩

/-- **The structure of a frame in coordinates.** -/
theorem tubeStructure_eq_frameMul (hD : Function.Injective (modelDeriv Ψ p))
    (hE : ∀ k, e k (Ψ p) = modelDeriv Ψ p (E k)) :
    tubeStructure (leftMul he v) Ψ p = frameMul E (v (Ψ p)) := by
  have h1 (c : ℝ) (q : ℝ × ℂ) : Ends.tubeDeriv 1 Ψ p (c, q) = (c, modelDeriv Ψ p q) :=
    Prod.ext (one_smul ℝ c) rfl
  have h2 : (Ends.tubeDeriv 1 Ψ p).IsInvertible := Ends.isInvertible_tubeDeriv fun w w' h => by
    rw [← Prod.mk.eta (p := w), ← Prod.mk.eta (p := w'), h1, h1, Prod.mk_inj] at h
    exact Prod.ext h.1 (hD h.2)
  have h3 := isInvertible_frameSum he hE
  refine ContinuousLinearMap.ext fun w => h2.inverse_apply_eq.2 ?_
  have h4 : w = (w.1, frameSum E ((frameSum E).inverse w.2)) :=
    Prod.ext rfl (h3.self_apply_inverse w.2).symm
  generalize (frameSum E).inverse w.2 = c at h4
  have h5 : leftMul he v (Ψ p) (w.1, modelDeriv Ψ p (frameSum E c)) =
      (-(v (Ψ p) ⬝ᵥ c), modelDeriv Ψ p (frameSum E (w.1 • v (Ψ p) + v (Ψ p) ⨯₃ c))) := by
    let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (Ψ p))
    have h6 (c : Fin 3 → ℝ) : modelDeriv Ψ p (frameSum E c) = B.equivFun.symm c :=
      (equivFun_symm_eq_modelDeriv he hE c).symm
    rw [h6, h6]
    refine Eq.trans (b := (-(v (Ψ p) ⬝ᵥ B.equivFun (B.equivFun.symm c)),
      B.equivFun.symm (w.1 • v (Ψ p) + v (Ψ p) ⨯₃ B.equivFun (B.equivFun.symm c)))) rfl ?_
    rw [LinearEquiv.apply_symm_apply]
  rw [h4, frameMul_apply h3, h1, ← h5, ← h1]
  rfl

/-- **The frame in the coordinates** of a contact tube. -/
theorem IsContactTube.exists_isTubeFrame (hΨ : IsContactTube α T ρ Ψ H) (h : IsReebFrame o he α v)
    (hT : 0 < T) (he0 : ∀ t k, e k (Ψ (t, 0)) = modelDeriv Ψ (t, 0) (stdFrame k)) :
    ∃ s > 0, s < ρ ∧ ∃ E : ℝ × ℂ → Fin 3 → ℝ × ℂ, ContDiff ℝ ∞ E ∧
      (∀ t z, E (t + T, z) = E (t, z)) ∧ (∀ t, E (t, 0) = stdFrame) ∧
      IsTubeFrame s H E (fun p => v (Ψ p)) ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < s →
        Function.Bijective (modelDeriv Ψ p) ∧ ∀ k, e k (Ψ p) = modelDeriv Ψ p (E p k) := by
  have hα := h.isContactForm
  obtain ⟨r, hr0, hr⟩ := exists_pos hT hΨ.contDiff hΨ.periodic hΨ.apply_zero hΨ.fderiv_zero
  have hb (p : ℝ × ℂ) (hp : ‖p.2‖ < min r ρ) : Function.Bijective (modelDeriv Ψ p) :=
    hΨ.bijective_mfderiv (hp.trans_le (min_le_right _ _)) (hα.1.differentiableWithinAt _)
      (hr p (hp.trans_le (min_le_left _ _))).1.ne'
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < min r ρ} := isOpen_lt (by fun_prop) continuous_const
  have hl (p : ℝ × ℂ) (hp : ‖p.2‖ < min r ρ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ p :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_of_mem (hopen.mem_nhds hp) fun y hy =>
        hΨ.contMDiffAt (lt_of_lt_of_le hy (min_le_right _ _))) (hb p hp)
  have h1 := he.mpullback isOpen_univ (mapsTo_univ Ψ {q : ℝ × ℂ | ‖q.2‖ < min r ρ}) hl
  let f (p : ℝ × ℂ) (k : Fin 3) : ℝ × ℂ := VectorField.mpullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (e k) p
  have hf : ContDiffOn ℝ ∞ f {p | ‖p.2‖ < min r ρ} := contDiffOn_pi.2 fun k =>
    contMDiffOn_vectorSpace_iff_contDiffOn.1 (h1.contMDiffOn k)
  have hfe (p : ℝ × ℂ) (hp : ‖p.2‖ < min r ρ) (k : Fin 3) : e k (Ψ p) = modelDeriv Ψ p (f p k) :=
    ((hl p hp).mfderiv_mpullback (e k)).symm
  have hfp (t : ℝ) (z : ℂ) (hz : ‖z‖ < min r ρ) : f (t + T, z) = f (t, z) := by
    have hz' : ‖z‖ < ρ := hz.trans_le (min_le_right _ _)
    have h2 : modelDeriv Ψ (t + T, z) = modelDeriv Ψ (t, z) := by
      simpa using hΨ.modelDeriv_add_mul (t := t) hz' 1
    have h3 : Ψ (t + T, z) = Ψ (t, z) := ((hΨ.eq_iff (t, z) (t + T, z) hz' hz').2
      ⟨rfl, 1, by simp⟩).symm
    refine funext fun k => (hb (t, z) hz).1 ?_
    rw [← hfe (t, z) hz k, ← h2, ← hfe (t + T, z) hz k, h3]
  have hr' : 0 < min r ρ := lt_min hr0 hΨ.radius_pos
  obtain ⟨E, hE, hEp, hEf⟩ := exists_contDiff_eq hr' hf hfp
  have hs {p : ℝ × ℂ} (hp : ‖p.2‖ < min r ρ / 4) : ‖p.2‖ < min r ρ := by linarith
  have hEe (p : ℝ × ℂ) (hp : ‖p.2‖ < min r ρ / 4) (k : Fin 3) :
      e k (Ψ p) = modelDeriv Ψ p (E p k) := by rw [hEf p hp.le, hfe p (hs hp)]
  have hsum (p : ℝ × ℂ) (hp : ‖p.2‖ < min r ρ / 4) (c : Fin 3 → ℝ) :
      modelDeriv Ψ p (frameSum (E p) c) = ∑ k, c k • e k (Ψ p) := by
    rw [frameSum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, hEe p hp]
      rfl
  refine ⟨min r ρ / 4, by positivity, by linarith [min_le_right r ρ], E, hE, hEp, fun t => ?_,
    ⟨fun p hp => ⟨hE.contDiffAt, ?_⟩, fun p hp => isInvertible_frameSum he (hEe p hp),
      fun p hp => h.dotProduct_self (Ψ p), fun p hp => (hb p (hs hp)).1 ?_, fun p hp a b => ?_⟩,
    fun p hp => ⟨hb p (hs hp), hEe p hp⟩⟩
  · have h2 : ‖((t, 0) : ℝ × ℂ).2‖ < min r ρ / 4 := by simpa using hr'
    exact funext fun k => (hb (t, 0) (hs h2)).1 ((hEe (t, 0) h2 k).symm.trans (he0 t k))
  · exact contMDiffAt_iff_contDiffAt.1 (h.contMDiff.contMDiffAt.comp p
      (hΨ.contMDiffAt ((hs hp).trans_le (min_le_right _ _))))
  · refine (hsum p hp _).trans ((Reeb.eq_field hα (h.isReebVector (Ψ p))).trans ?_)
    exact (Reeb.eq_field hα (hΨ.isReebVector ((hs hp).trans_le (min_le_right _ _)) rfl
      (hr p ((hs hp).trans_le (min_le_left _ _))).1.ne')).symm
  · have h2 := hΨ.extDeriv_apply ((hs hp).trans_le (min_le_right _ _))
      (hα.1.differentiableWithinAt _) (frameSum (E p) a) (frameSum (E p) b)
    rw [tubeArea_apply, ← h2, ← h.extDeriv_apply (Ψ p) a b, ← hsum p hp, ← hsum p hp]
    rfl

end EmbeddedContact.Flat
