/-
Mapping classes of a bordered surface by maps that are the identity near the boundary.
-/
import Canon.Casson.Morita.Proofs.Core.Dnb.Capping
import Canon.Casson.Morita.Proofs.Core.Dnb.DiscFamilies
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Representatives that are the identity near the boundary

Seen in the plane of the capping disc a diffeomorphism fixing the boundary is a smooth map of the
outside of the unit disc that fixes the circle, which extends smoothly across the circle and
points outwards there.  A supported isotopy takes it away, so every mapping class has a
representative that is the identity near the boundary.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_eq_id_near_boundary`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

variable {S X : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  (κ : QuantumRep.Capping S X 1) {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡 2) X}

/-- **The map in the plane.** A diffeomorphism fixing the boundary is, on a closed round annulus
outside the capping disc, the restriction of a smooth map of the plane which fixes the circle. -/
theorem exists_planeGerm (f : Surface.diffeoGroup o (∅ : Set S)) :
    ∃ (ψ : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ ψ ∧ (∀ v ∈ sphere (0 : ℂ) 1, ψ v = v) ∧
      ∀ v : ℂ, 1 ≤ ‖v‖ → ‖v‖ ≤ 1 + δ → 1 ≤ ‖ψ v‖ ∧
        κ.extendDiffeoHom o f (planeDisc κ v) = planeDisc κ (ψ v) := by
  set F := κ.extendDiffeoHom o f
  set e := planeDisc κ
  set ψ₀ : ℂ → ℂ := fun v => invFun e (F (e v)) with hψ₀
  set W : Set ℂ := {v | F (e v) ∈ range e} with hWdef
  have hW : IsOpen W := (isOpenEmbedding_planeDisc κ).isOpen_range.preimage
    (F.continuous.comp (contMDiff_planeDisc κ).continuous)
  have hfixd : ∀ v : ℂ, ‖v‖ ≤ 1 → F (e v) = e v := fun v hv =>
    κ.extendMap_disc f.2.1.2 0 (by rwa [LinearIsometryEquiv.norm_map])
  -- polar coordinates on the half-plane, lifted to the bordered surface
  set Q : ℂ → ℂ := fun w => ((1 + w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I)
  have hQ : ContDiff ℝ ∞ Q := (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add Complex.reCLM.contDiff)).mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const))
  set ρ := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set q : EuclideanHalfSpace 2 → ℂ := fun u => Q (ρ.symm u.1)
  have hq : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ q :=
    (hQ.comp ρ.symm.contDiff).contMDiff.comp (ModelWithCorners.contMDiff (𝓡∂ 2))
  have hqn : ∀ u, 1 ≤ ‖q u‖ := fun u => by
    have h0 : (ρ.symm u.1).re = u.1 0 := by simp [ρ, Complex.orthonormalBasisOneI]
    have h1 := u.2
    simp only [q, Q, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, h0]
    rw [abs_of_nonneg (by linarith)]
    linarith
  set L : EuclideanHalfSpace 2 → S := fun u =>
    ((planeDisc_mem_range_iff κ).2 (hqn u)).choose
  have hL : ∀ u, κ.map (L u) = e (q u) := fun u =>
    ((planeDisc_mem_range_iff κ).2 (hqn u)).choose_spec
  have hLs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ L := contMDiff_of_comp_map κ <| by
    rw [show κ.map ∘ L = e ∘ q from funext hL]
    exact (contMDiff_planeDisc κ).comp hq
  have hFq : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun u => F (e (q u)) := by
    rw [show (fun u => F (e (q u))) = κ.map ∘ (f : S ≃ₜ S) ∘ L from funext fun u => by
      rw [← hL u]; exact κ.extendMap_map _ _]
    exact κ.contMDiff_map.comp ((Surface.contMDiff_of_mem_diffeoGroup f.2).comp hLs)
  have hG : ContDiffOn ℝ ∞ (fun u => ψ₀ (Q (ρ.symm u)))
      (range (𝓡∂ 2) ∩ (fun u => Q (ρ.symm u)) ⁻¹' W) := by
    have h := ((contMDiffOn_invFun (injective_planeDisc κ) (contMDiff_planeDisc κ)
      (bijective_mfderiv_planeDisc κ)).comp (hFq.contMDiffOn (s := q ⁻¹' W))
        (fun u hu => hu)).comp ((ModelWithCorners.contMDiffOn_symm (𝓡∂ 2) (n := ∞)).mono
          (inter_subset_left (t := (fun u => Q (ρ.symm u)) ⁻¹' W))) fun u hu => by
            show Q (ρ.symm ((𝓡∂ 2).symm u).1) ∈ W
            rw [show ((𝓡∂ 2).symm u).1 = u from (𝓡∂ 2).right_inv hu.1]
            exact hu.2
    refine (contMDiffOn_iff_contDiffOn.1 h).congr fun u hu => ?_
    simp only [comp_apply, q, ψ₀]
    rw [show ((𝓡∂ 2).symm u).1 = u from (𝓡∂ 2).right_inv hu.1]
  -- the map is smooth up to the circle
  have hlocal : ∀ y ∈ W, 1 ≤ ‖y‖ → ∃ N ∈ 𝓝 y, IsOpen N ∧
      ContDiffOn ℝ ∞ ψ₀ (N ∩ {v | 1 ≤ ‖v‖}) := by
    intro y hyW hy1
    have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    set N : Set ℂ := W ∩ (fun v => v / y) ⁻¹' Complex.slitPlane
    have hN : IsOpen N := hW.inter
      (Complex.isOpen_slitPlane.preimage (continuous_id.div_const y))
    have hyN : y ∈ N := ⟨hyW, by simp [div_self hy0, Complex.slitPlane]⟩
    refine ⟨N, hN.mem_nhds hyN, hN, ?_⟩
    set P : ℂ → ℂ := fun v => ((‖v‖ - 1 : ℝ) : ℂ) +
      ((Complex.log (v / y)).im + Complex.arg y : ℝ) * Complex.I
    have hP : ContDiffOn ℝ ∞ P (N ∩ {v | 1 ≤ ‖v‖}) := by
      intro v hv
      refine ContDiffAt.contDiffWithinAt ((Complex.ofRealCLM.contDiff.contDiffAt.comp v
        ((contDiffAt_norm ℝ (norm_pos_iff.1 (zero_lt_one.trans_le hv.2))).sub contDiffAt_const)).add
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp v ((Complex.imCLM.contDiff.contDiffAt.comp v
            (((Complex.contDiffAt_log (n := ∞) hv.1.2).restrict_scalars ℝ).comp v
              (contDiffAt_id.div_const y))).add contDiffAt_const)).mul contDiffAt_const))
    have hQP : ∀ v, Q (P v) = v := fun v => by
      simp only [Q, P, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, add_sub_cancel, Complex.log_im]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      calc _ = ((‖v / y‖ : ℂ) * Complex.exp (↑(Complex.arg (v / y)) * Complex.I)) *
            ((‖y‖ : ℂ) * Complex.exp (↑(Complex.arg y) * Complex.I)) := by
              rw [norm_div, Complex.ofReal_div]
              field_simp [norm_ne_zero_iff.2 hy0]
        _ = v := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I,
            div_mul_cancel₀ v hy0]
    refine (hG.comp (ρ.contDiff.comp_contDiffOn hP) fun v hv => ⟨?_, ?_⟩).congr fun v hv => ?_
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (ρ (P v)) 0
      simpa [ρ, P, Complex.orthonormalBasisOneI] using hv.2
    · show Q (ρ.symm (ρ (P v))) ∈ W
      rw [ρ.symm_apply_apply, hQP]
      exact hv.1.1
    · simp only [comp_apply, ρ.symm_apply_apply, hQP]
  -- the extension
  obtain ⟨η, hη, hηW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hW
    fun v hv => ⟨v, (hfixd v (mem_closedBall_zero_iff.1 hv)).symm⟩
  rw [thickening_closedBall hη zero_le_one] at hηW
  set C : Set ℂ := {v | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + η / 2}
  have hCW : ∀ v ∈ C, v ∈ W := fun v hv =>
    hηW (mem_ball_zero_iff.2 (by linarith [hv.2]))
  obtain ⟨ψ, hψ, hψC⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, ℂ))
    (V' := ℂ) (C := C) (f := ψ₀) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun y hy => by
    obtain ⟨N, hN, -, hψN⟩ := hlocal y (hCW y hy) hy.1
    have hρ : ContDiff ℝ ∞ fun v : ℂ => ‖v‖ ^ 2 - 1 := (contDiff_norm_sq ℝ).sub contDiff_const
    have hset : {v : ℂ | 1 ≤ ‖v‖} = {v | 0 ≤ ‖v‖ ^ 2 - 1} := by
      ext v
      simp only [mem_ofPred_eq, sub_nonneg, one_le_sq_iff_one_le_abs, abs_norm]
    obtain ⟨g, O, hO, hyO, hg, hgψ⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
      isOpen_univ (mem_univ y) hρ.contDiffOn (v := y) (by
        rw [((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1).fderiv]
        simp only [_root_.smul_apply, innerSL_apply_apply,
          real_inner_self_eq_norm_sq, nsmul_eq_mul]
        have := hy.1
        positivity) hN (hset ▸ hψN)
    refine ⟨O, hO.mem_nhds hyO, g, hg.contMDiffOn, fun v hv => hgψ v hv.1 ?_⟩
    have := hset.subset hv.2.1
    exact this
  have hval : ∀ v ∈ C, F (e v) = e (ψ v) := fun v hv => by
    rw [hψC hv]
    exact (invFun_eq (hCW v hv)).symm
  refine ⟨ψ, η / 2, by linarith, contMDiff_iff_contDiff.1 hψ, fun v hv => ?_, fun v h1 h2 => ?_⟩
  · have hv1 := mem_sphere_zero_iff_norm.1 hv
    exact injective_planeDisc κ ((hval v ⟨hv1.ge, by linarith⟩).symm.trans (hfixd v hv1.le))
  · refine ⟨(planeDisc_mem_range_iff κ).1 ?_, hval v ⟨h1, h2⟩⟩
    obtain ⟨x, hx⟩ := (planeDisc_mem_range_iff κ).2 h1
    show e (ψ v) ∈ range κ.map
    rw [← hval v ⟨h1, h2⟩, show e v = κ.map x from hx.symm]
    exact ⟨(f : S ≃ₜ S) x, (κ.extendMap_map _ x).symm⟩

/-- **The map points outwards.** -/
theorem re_fderiv_mul_conj_pos {ψ ψ' : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ContDiff ℝ ∞ ψ') (hfix : ∀ v ∈ sphere (0 : ℂ) 1, ψ v = v)
    (hfix' : ∀ v ∈ sphere (0 : ℂ) 1, ψ' v = v)
    (hout : ∀ v : ℂ, 1 ≤ ‖v‖ → ‖v‖ ≤ 1 + δ → 1 ≤ ‖ψ v‖)
    (hinv : ∀ᶠ v in 𝓝ˢ (sphere (0 : ℂ) 1), 1 ≤ ‖v‖ → ψ' (ψ v) = v) {y : ℂ}
    (hy : y ∈ sphere (0 : ℂ) 1) : 0 < (fderiv ℝ ψ y y * starRingEnd ℂ y).re := by
  have hy1 := mem_sphere_zero_iff_norm.1 hy
  have hd := (hψ.differentiable (by simp) y).hasFDerivAt
  have hd' := (hψ'.differentiable (by simp) y).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => y + s • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add y
  have hψline : HasDerivAt (fun s : ℝ => ψ (y + s • y)) (fderiv ℝ ψ y y) 0 :=
    hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖y + s • y‖ = 1 + s := fun s hs => by
    rw [show y + s • y = (1 + s) • y by rw [add_smul, one_smul], norm_smul, hy1,
      Real.norm_of_nonneg (by linarith), mul_one]
  -- the squared norm grows
  have hnn : 0 ≤ (fderiv ℝ ψ y y * starRingEnd ℂ y).re := by
    have h := (hψline.norm_sq).tendsto_slope_zero_right
    have h2 : 0 ≤ 2 * inner ℝ (ψ (y + (0 : ℝ) • y)) (fderiv ℝ ψ y y) := by
      refine ge_of_tendsto h ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
        with s (hs : 0 < s) (hs' : s < δ)
      have h1 := hout (y + s • y) (by rw [hnorm s hs.le]; linarith)
        (by rw [hnorm s hs.le]; linarith)
      simp only [zero_add, smul_eq_mul, zero_smul, add_zero, hfix y hy, hy1]
      exact mul_nonneg (inv_nonneg.2 hs.le) (by nlinarith)
    rw [zero_smul, add_zero, hfix y hy, Complex.inner] at h2
    linarith
  refine hnn.lt_of_ne fun h0 => ?_
  -- otherwise the radial vector would be tangent
  set a := (fderiv ℝ ψ y y * starRingEnd ℂ y).im
  have hmap : fderiv ℝ ψ y y = a • (Complex.I * y) := by
    have hyy : starRingEnd ℂ y * y = 1 := by rw [Complex.conj_mul', hy1]; norm_num
    calc fderiv ℝ ψ y y = fderiv ℝ ψ y y * starRingEnd ℂ y * y := by
          rw [mul_assoc, hyy, mul_one]
      _ = a • (Complex.I * y) := by
          conv_lhs => rw [← Complex.re_add_im (fderiv ℝ ψ y y * starRingEnd ℂ y), ← h0]
          rw [Complex.real_smul]
          simp [a, mul_assoc]
  have htan : fderiv ℝ ψ' y (Complex.I * y) = Complex.I * y := by
    have hc : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * y) (Complex.I * y) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const y
      simpa using h
    have h := hd'.comp_hasDerivAt_of_eq 0 hc (by simp)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).unique hc
    exact (hfix' _ (mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hy1, one_mul]))).symm
  have hback : HasDerivAt (fun s : ℝ => ψ' (ψ (y + s • y))) (fderiv ℝ ψ' y (fderiv ℝ ψ y y)) 0 :=
    hd'.comp_hasDerivAt_of_eq 0 hψline (by simp [hfix y hy])
  have hback' : fderiv ℝ ψ' y (fderiv ℝ ψ y y) = y := by
    refine (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hback.hasDerivWithinAt.congr_of_eventuallyEq ?_
      ?_) hline.hasDerivWithinAt
    · have ht : Tendsto (fun s : ℝ => y + s • y) (𝓝[Ici 0] 0) (𝓝 y) := by
        have := hline.continuousAt.tendsto
        simp only [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually ((eventually_nhdsSet_iff_forall.1 hinv) y hy),
        self_mem_nhdsWithin] with s hs (hs' : 0 ≤ s)
      exact (hs (by rw [hnorm s hs']; linarith)).symm
    · simp [hfix y hy, hfix' y hy]
  rw [hmap, map_smul, htan] at hback'
  have hy0 : y ≠ 0 := norm_pos_iff.1 (by rw [hy1]; exact one_pos)
  have h1 : (a : ℂ) * Complex.I = 1 := mul_right_cancel₀ hy0 (by
    rw [one_mul, mul_assoc, ← Complex.real_smul, hback'])
  simpa using congrArg Complex.re h1

/-- **Every mapping class has a representative which is the identity near the boundary.** -/
theorem exists_eq_id_near_boundary (hκ : o.Preserves o' κ.map)
    (f : Surface.diffeoGroup o (∅ : Set S)) :
    ∃ f' : Surface.diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f' : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f ∧
      ∃ U : Set S, IsOpen U ∧ (𝓡∂ 2).boundary S ⊆ U ∧ ∀ x ∈ U, (f' : S ≃ₜ S) x = x := by
  obtain ⟨ψ, δ, hδ, hψ, hfix, hval⟩ := exists_planeGerm κ f
  obtain ⟨ψ', δ', hδ', hψ', hfix', hval'⟩ := exists_planeGerm κ f⁻¹
  have hinv : ∀ᶠ v in 𝓝ˢ (sphere (0 : ℂ) 1), 1 ≤ ‖v‖ → ψ' (ψ v) = v := by
    have hopen : IsOpen (ball (0 : ℂ) (1 + δ) ∩ ψ ⁻¹' ball 0 (1 + δ')) :=
      isOpen_ball.inter (isOpen_ball.preimage hψ.continuous)
    refine eventually_of_mem (hopen.mem_nhdsSet.2 fun v hv => ?_) fun v hv h1 => ?_
    · have hv1 := mem_sphere_zero_iff_norm.1 hv
      simp [hfix v hv, hv1, hδ, hδ']
    · obtain ⟨hψ1, hψF⟩ := hval v h1 (mem_ball_zero_iff.1 hv.1).le
      refine injective_planeDisc κ ?_
      rw [← (hval' (ψ v) hψ1 (mem_ball_zero_iff.1 hv.2).le).2, ← hψF, map_inv]
      exact (κ.extendDiffeoHom o f).symm_apply_apply _
  obtain ⟨Θ, hΘ, hΘfix, hΘout, hΘψ⟩ := exists_supportedFamily_circle (O := ball (0 : ℂ) 2)
    isOpen_univ (subset_univ _) hψ.contDiffOn hfix
    (fun y hy => re_fderiv_mul_conj_pos hδ hψ hψ' hfix hfix'
      (fun v h1 h2 => (hval v h1 h2).1) hinv hy)
    isOpen_ball fun v hv => by simp [mem_sphere_zero_iff_norm.1 hv]
  obtain ⟨Θ', hΘ', hΘinv⟩ := exists_inverse_supportedFamily hΘ
  obtain ⟨Q, hQ, hQs, hQe, hQo, hQ1⟩ := exists_discFamily o' (injective_planeDisc κ)
    (contMDiff_planeDisc κ) (bijective_mfderiv_planeDisc κ) hΘ'
  have hΘ'r : ∀ t v, 1 ≤ ‖Θ' t v‖ ↔ 1 ≤ ‖v‖ := fun t v => by
    obtain ⟨Θ'', -, hr⟩ := hΘ'.2.2.1
    have hv : Θ t (Θ' t v) = v := by
      obtain ⟨w, hw⟩ : ∃ w, Θ t w = v := by
        obtain ⟨Λ, -, h⟩ := hΘ.2.2.1
        exact ⟨Λ t v, (h t v).2⟩
      rw [← hw, hΘinv]
    conv_rhs => rw [← hv]
    exact (hΘout t _).symm
  have hrange : ∀ t, Q t '' range κ.map = range κ.map := fun t => by
    rw [range_map_eq, image_compl_eq (Q t).bijective, ← image_comp]
    refine congrArg compl (Subset.antisymm ?_ fun y hy => ?_)
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨Θ' t v, ?_, (hQe t v).symm⟩
      rw [mem_ball_zero_iff, ← not_le] at hv ⊢
      rwa [hΘ'r]
    · obtain ⟨v, hv, rfl⟩ := hy
      refine ⟨Θ t v, ?_, ?_⟩
      · rw [mem_ball_zero_iff, ← not_le] at hv ⊢
        rwa [hΘout]
      · rw [comp_apply, hQe, hΘinv]
  have hQfix : ∀ t, ∀ b ∈ (𝓡∂ 2).boundary S, Q t (κ.map b) = κ.map b := fun t b hb => by
    obtain ⟨v, hv, hvb⟩ := image_boundary_eq κ ▸ mem_image_of_mem κ.map hb
    rw [← hvb, hQe]
    exact congrArg _ (by conv_lhs => rw [← hΘfix t v hv, hΘinv])
  obtain ⟨p, hp⟩ := exists_restrict hκ (hQ 1) (hrange 1) (hQfix 1)
  refine ⟨p * f, ?_, ?_⟩
  · have h1 := mk_eq_of_family (o := o) hκ hQ hQs hrange hQfix (f₀ := 1) (f₁ := p)
      (fun x => by rw [hQ1 0 hΘ'.2.1]; rfl) hp
    rw [QuotientGroup.mk_mul, ← h1, QuotientGroup.mk_one, one_mul]
  · obtain ⟨N, hN, hsN, hNψ⟩ := eventually_nhdsSet_iff_exists.1
      (hΘψ.and (eventually_of_mem (isOpen_ball.mem_nhdsSet.2 (fun v hv => by
        simp [mem_sphere_zero_iff_norm.1 hv, hδ] : sphere (0 : ℂ) 1 ⊆ ball 0 (1 + δ)))
          fun v hv => mem_ball_zero_iff.1 hv))
    refine ⟨κ.map ⁻¹' (planeDisc κ '' N),
      ((isOpenEmbedding_planeDisc κ).isOpenMap _ hN).preimage κ.contMDiff_map.continuous,
      fun b hb => ?_, fun x ⟨v, hv, hvx⟩ => κ.injective_map ?_⟩
    · obtain ⟨v, hv, hvb⟩ := image_boundary_eq κ ▸ mem_image_of_mem κ.map hb
      exact ⟨v, hsN hv, hvb⟩
    · obtain ⟨hΘv, hvδ⟩ := hNψ v hv
      show κ.map ((p : S ≃ₜ S) ((f : S ≃ₜ S) x)) = κ.map x
      rw [hp, show κ.map ((f : S ≃ₜ S) x) = κ.extendDiffeoHom o f (κ.map x) from
        (κ.extendMap_map _ x).symm, ← hvx,
        (hval v ((planeDisc_mem_range_iff κ).1 ⟨x, hvx.symm⟩) hvδ.le).2, hQe, ← hΘv, hΘinv]

end FiniteTypeFoundations.MoritaCore
