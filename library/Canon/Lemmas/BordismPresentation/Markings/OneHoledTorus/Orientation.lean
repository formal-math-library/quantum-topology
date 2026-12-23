/-
Homeomorphisms of the torus which agree somewhere with an orientation-preserving map.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Point
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Surface.TorusHomeoTwist

/-!
# Orientation of homeomorphisms of the torus

The torus is connected, so a homeomorphism which agrees near one point with a smooth
orientation-preserving map preserves orientation everywhere.

## Main results

* `BordismPresentation.OneHoledTorus.homeomorphPreserves_of_eventuallyEq`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Module Filter Metric Surface

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The two angles reach every point of the torus. -/
theorem surjective_anglesTorus : Surjective anglesTorus := fun p => by
  obtain ⟨s, hs⟩ := Circle.exp_surjective p.1
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
  exact ⟨⟨s, t - Real.pi⟩, Prod.ext hs ((congrArg Circle.exp (by ring)).trans ht)⟩

/-- The two angles are injective on discs of radius `1`. -/
theorem injOn_anglesTorus (v : ℂ) : InjOn anglesTorus (ball v 1) := by
  intro a ha b hb h
  have hab : ‖a - b‖ < 2 := by
    have := dist_triangle_right a b v
    rw [mem_ball] at ha hb
    rw [← dist_eq_norm]
    linarith
  have h1 := Complex.abs_re_le_norm (a - b)
  have h2 := Complex.abs_im_le_norm (a - b)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  refine Complex.ext (Torus.eq_of_exp_eq_of_abs_sub_lt (congrArg Prod.fst h)
    (by linarith [Real.pi_gt_three])) ?_
  have := Torus.eq_of_exp_eq_of_abs_sub_lt (a := Real.pi + a.im) (b := Real.pi + b.im)
    (congrArg Prod.snd h) (by rw [add_sub_add_left_eq_sub]; linarith [Real.pi_gt_three])
  linarith

/-- Carrying the orientation of the plane along `P`, then along `P.symm` followed by `A`, is
carrying it along `A`. -/
theorem reindex_map_symm_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P A : ℂ ≃ₗ[ℝ] E) :
    _root_.Orientation.reindex ℝ E (finCongr (rfl : finrank ℝ E = finrank ℝ E))
      (_root_.Orientation.map (Fin (finrank ℝ E)) (P.symm.trans A)
        (_root_.Orientation.reindex ℝ E (finCongr P.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ ℂ)) P PlanarDomain.complexOrientation))) =
      _root_.Orientation.reindex ℝ E
        ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
        (_root_.Orientation.map (Fin 2) A Complex.orientation) := by
  simp only [PlanarDomain.complexOrientation]
  induction Complex.orientation using Module.Ray.ind with | h w hw =>
  simp only [_root_.Orientation.map_apply]
  refine congrArg _ (Subtype.ext ?_)
  ext m
  show (w _ : ℝ) = w _
  refine congrArg w (funext fun i => ?_)
  exact P.symm_apply_apply _

/-- A homeomorphism of the torus which agrees near one point with a smooth map that preserves
orientation there preserves orientation. -/
theorem homeomorphPreserves_of_eventuallyEq {k : Circle × Circle ≃ₜ Circle × Circle}
    {f : Circle × Circle → Circle × Circle}
    (hf : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ f) {x₁ : Circle × Circle}
    (hor : torusOrientation.PreservesAt torusOrientation f x₁) (he : ⇑k =ᶠ[𝓝 x₁] f) :
    torusOrientation.HomeomorphPreserves torusOrientation k := by
  have hE := PlanarDomain.finrank_cylinder
  have hk : Continuous (k ∘ anglesTorus) := k.continuous.comp contMDiff_anglesTorus.continuous
  have hi : ∀ v, InjOn (k ∘ anglesTorus) (ball v 1) := fun v =>
    k.injective.comp_injOn (injOn_anglesTorus v)
  -- preserving orientation is open and closed in the plane
  set G : Set ℂ := {v | PreservesOrientationAt torusOrientation (k ∘ anglesTorus) v}
  have hG : IsClopen G := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun v hv => ?_),
      isOpen_iff_mem_nhds.2 fun v hv => eventually_preservesOrientationAt hE isOpen_ball
        hk.continuousOn (hi v) (mem_ball_self one_pos) hv⟩
    have h := (preservesOrientationAt_or_conj hE torusOrientation isOpen_ball hk.continuousOn
      (hi v) (mem_ball_self one_pos)).resolve_left hv
    have h' := eventually_preservesOrientationAt (φ := (k ∘ anglesTorus) ∘ conj) hE
      (isOpen_ball.preimage Complex.continuous_conj) (hk.comp Complex.continuous_conj).continuousOn
      ((hi v).comp (starRingEnd ℂ).injective.injOn fun _ hw => hw)
      (by rw [mem_preimage, Complex.conj_conj]; exact mem_ball_self one_pos) h
    filter_upwards [Complex.continuous_conj.continuousAt.eventually h'] with w hw hw'
    exact not_preservesOrientationAt_conj hw' hw
  obtain ⟨v₁, rfl⟩ := surjective_anglesTorus x₁
  have hfd : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞ (f ∘ anglesTorus) :=
    hf.comp contMDiff_anglesTorus
  have he' : f ∘ anglesTorus =ᶠ[𝓝 v₁] k ∘ anglesTorus :=
    (contMDiff_anglesTorus.continuous.continuousAt.eventually he).mono fun _ h => Eq.symm h
  have hv₁ : v₁ ∈ G :=
    (preservesOrientationAt_of_preservesAt (hfd.mdifferentiableAt (by simp))
      (.of_forall fun w => hfd.continuous.continuousAt)
      (hor.comp (preservesAt_anglesTorus v₁) (hf.mdifferentiableAt (by simp))
        (contMDiff_anglesTorus.mdifferentiableAt (by simp)))).congr he'
  have hall : G = univ := hG.eq_univ ⟨v₁, hv₁⟩
  intro x _
  obtain ⟨v, rfl⟩ := surjective_anglesTorus x
  obtain ⟨A, hAo, hop⟩ := (hall ▸ mem_univ v : v ∈ G)
  obtain ⟨P, hP, hPo⟩ := preservesAt_anglesTorus v
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞ anglesTorus v :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun w => contMDiff_anglesTorus w)
      (by rw [show (mfderiv 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) anglesTorus v : ℂ → _) = P from
        funext fun u => (hP u).symm]; exact P.bijective)
  let x := anglesTorus v
  let y := k x
  let j := hL.localInverse
  have hxj : x ∈ j.source := hL.localInverse_mem_source
  have hjv : j x = v := hL.localInverse_left_inv hL.localInverse_mem_target
  let E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let P' : ℂ ≃ₗ[ℝ] E := P
  let A' : ℂ ≃ₗ[ℝ] E := A
  set φ := extChartAt ((𝓡 1).prod (𝓡 1)) x with hφ
  set ψ := extChartAt ((𝓡 1).prod (𝓡 1)) y with hψ
  let g : ℂ → ℂ := fun w => A'.symm (ψ (k (anglesTorus w)))
  let Pc : ℂ →L[ℝ] E := LinearMap.toContinuousLinearMap (P' : ℂ →ₗ[ℝ] E)
  let aff : ℂ → E := fun u => φ x + Pc (u - v)
  let B : ℂ → ℂ := fun u => j (φ.symm (aff u))
  have haffc : Continuous aff := by fun_prop
  have haffv : aff v = φ x := by simp [aff]
  have hBv : B v = v := by
    show j (φ.symm (aff v)) = v
    rw [haffv, φ.left_inv (mem_extChartAt_source x), hjv]
  have hB : IsOrientationPreservingAt B v := by
    have hjd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) j x :=
      hL.localInverse_contMDiffAt.mdifferentiableAt (by simp)
    have h1 : HasFDerivAt (fun u => j (φ.symm u))
        (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) j x : E →L[ℝ] ℂ) (φ x) := by
      have h := hjd.hasMFDerivAt.2
      rw [ModelWithCorners.range_eq_univ] at h
      refine hasFDerivWithinAt_univ.1 ?_
      simpa [writtenInExtChartAt, Function.comp_def, hφ, chartAt_self_eq] using h
    have h2 : HasFDerivAt aff Pc v :=
      ((Pc.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const v)).const_add (φ x)).congr_fderiv
        (by simp)
    have h1' : HasFDerivAt (fun u => j (φ.symm u))
        (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) j x : E →L[ℝ] ℂ) (aff v) := by rwa [haffv]
    have h12 : HasFDerivAt B
        ((mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) j x : E →L[ℝ] ℂ).comp Pc) v :=
      HasFDerivAt.comp v h1' h2
    refine isOrientationPreservingAt_of_hasFDerivAt_id (h12.congr_fderiv
      (ContinuousLinearMap.ext fun u => ?_)) ?_
    · have h3 := mfderiv_comp v hjd (contMDiff_anglesTorus.mdifferentiableAt (by simp))
      have he : (j ∘ anglesTorus : ℂ → ℂ) =ᶠ[𝓝 v] id := hL.localInverse_eventuallyEq_left
      rw [he.mfderiv_eq, mfderiv_id] at h3
      show (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) j x : E →L[ℝ] ℂ) (P u) = u
      exact (congrArg (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) j x) (hP u)).trans
        (DFunLike.congr_fun h3 u).symm
    · have hs : ∀ᶠ u in 𝓝 v, aff u ∈ φ.target ∧ φ.symm (aff u) ∈ j.source := by
        refine haffc.continuousAt.eventually (p := fun e => e ∈ φ.target ∧ φ.symm e ∈ j.source) ?_
        rw [haffv]
        exact (eventually_of_mem (extChartAt_target_mem_nhds (I := (𝓡 1).prod (𝓡 1)) x)
          fun _ h => h).and (extChartAt_preimage_mem_nhds (j.open_source.mem_nhds hxj))
      filter_upwards [hs] with u hu
      exact ContinuousAt.comp (g := j) (f := fun u => φ.symm (aff u))
        (j.contMDiffOn_toFun.continuousOn.continuousAt (j.open_source.mem_nhds hu.2))
        (ContinuousAt.comp (g := φ.symm) ((continuousOn_extChartAt_symm x).continuousAt
          ((isOpen_extChartAt_target x).mem_nhds hu.1)) haffc.continuousAt)
  have hgg : IsOrientationPreservingAt (g ∘ B) v :=
    IsOrientationPreservingAt.comp (k := g)
      (show IsOrientationPreservingAt g (B v) by rw [hBv]; exact hop) hB
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hgg.exists_ball_homotopy
  let Pi : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (P'.symm : E →ₗ[ℝ] ℂ)
  let Ac : ℂ →L[ℝ] E := LinearMap.toContinuousLinearMap (A' : ℂ →ₗ[ℝ] E)
  let u : Circle × Circle → ℂ := fun z => v + Pi (φ z - φ x)
  let U : Set (Circle × Circle) :=
    ((φ.source ∩ j.source) ∩ k ⁻¹' ψ.source) ∩ u ⁻¹' ball v ε
  have hu : ∀ z ∈ φ.source, φ.symm (aff (u z)) = z := fun z hz => by
    have : aff (u z) = φ z := by
      show φ x + P' (v + P'.symm (φ z - φ x) - v) = φ z
      rw [add_sub_cancel_left, P'.apply_symm_apply, add_sub_cancel]
    rw [this, φ.left_inv hz]
  refine ⟨P.symm.trans A, U, fun q => ψ y + Ac (K (q.2, u q.1)), ?_, ?_,
    fun z hz => hz.1.1.1, fun z hz => hz.1.2, ?_, fun z hz => ?_⟩
  · rw [← hPo]
    exact (reindex_map_symm_trans P' A').trans hAo
  · have hua : ContinuousAt u x :=
      continuousAt_const.add (Pi.continuous.continuousAt.comp
        ((continuousAt_extChartAt x).sub continuousAt_const))
    refine inter_mem (inter_mem (inter_mem (extChartAt_source_mem_nhds x)
      (j.open_source.mem_nhds hxj))
      (k.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds y)))
      (hua.preimage_mem_nhds ?_)
    have hux : u x = v := by
      show v + Pi (φ x - φ x) = v
      rw [sub_self, map_zero, add_zero]
    rw [hux]
    exact ball_mem_nhds v hε
  · refine continuousOn_const.add (Ac.continuous.comp_continuousOn ?_)
    refine hK.comp (f := fun q : (Circle × Circle) × ℝ => (q.2, u q.1)) (continuousOn_snd.prodMk
      ?_) fun q hq => ⟨hq.2, hq.1.2⟩
    exact continuousOn_const.add (Pi.continuous.comp_continuousOn
      (((continuousOn_extChartAt x).comp continuousOn_fst fun q hq => hq.1.1.1.1).sub
        continuousOn_const))
  · obtain ⟨h0, h1⟩ := hK01 _ hz.2
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · show ψ y + A' (K (0, u z)) = ψ (k z)
      have hgz : g (B (u z)) = A'.symm (ψ (k z)) := by
        show A'.symm (ψ (k (anglesTorus (j (φ.symm (aff (u z))))))) = _
        rw [hu z hz.1.1.1, hL.localInverse_right_inv hz.1.1.2]
      rw [h0, Function.comp_apply, Function.comp_apply, hgz, hBv, map_sub, A'.apply_symm_apply]
      show ψ y + (ψ (k z) - A' (A'.symm (ψ y))) = _
      rw [A'.apply_symm_apply, add_sub_cancel]
    · show ψ y + A' (K (1, u z)) - ψ y = A' (P'.symm (φ z - φ x))
      rw [h1, add_sub_cancel_left]
      exact congrArg A' (add_sub_cancel_left _ _)
    · show ψ y + A' (K (t, u z)) = ψ y ↔ z = x
      rw [add_eq_left, LinearEquiv.map_eq_zero_iff, hK0 t ht _ hz.2]
      refine ⟨fun h => ?_, fun h => by simp [u, h]⟩
      have h' : P'.symm (φ z - φ x) = 0 := add_eq_left.1 h
      exact φ.injOn hz.1.1.1 (mem_extChartAt_source x)
        (sub_eq_zero.1 ((LinearEquiv.map_eq_zero_iff _).1 h'))

end BordismPresentation.OneHoledTorus
