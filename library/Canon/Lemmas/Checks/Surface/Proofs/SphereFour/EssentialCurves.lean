/-
Essential curves of a sphere with four marked points.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.NielsenThurston
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.SymmetricChart
import Canon.Bridge.Proofs.Sutured.SphereCurve
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.NielsenThurston
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Lemmas.Topology.CircleMaps

/-!
# Essential curves of a sphere with four marked points

A smooth simple closed curve of a sphere is the equator up to a diffeomorphism.  If the sphere has
four marked points and the curve is essential, each side has two of them, and points of one side
can be moved at will.  So a marked diffeomorphism carries any essential curve to any other.

## Main results

* `Checks.SphereFour.exists_image_range_eq`
-/

noncomputable section

open Set Function Topology Module Surface
open scoped Manifold ContDiff

namespace Checks.SphereFour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1

private local instance fact_finrank_three : Fact (finrank ℝ E3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- The equator of the round sphere. -/
def equator : Set S2 :=
  {v | (v : E3) 2 = 0}

/-- A smooth simple closed curve of a sphere is the image of the equator. -/
theorem exists_diffeomorph_image_equator (o : Manifold.Orientation (𝓡 2) M)
    (hM : Canon.IsSurfaceOfType 0 0 M) (x : Canon.SimpleClosedCurve (𝓡 2) M) :
    ∃ T : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M, (Manifold.sphereOrientation 2).Preserves o T ∧
      T '' equator = x.range := by
  obtain ⟨Φ⟩ := Canon.FourPuncturedSphere.exists_diffeomorph_sphere o.toOther hM
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  set c : ℝ → S2 := fun t => Φ (x (t / (2 * Real.pi))) with hc
  have hper : Periodic c (2 * Real.pi) := fun t => by
    show Φ (x _) = Φ (x _)
    rw [add_div, div_self hpi, x.periodic]
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c :=
    Φ.contMDiff.comp (x.contMDiff_toFun.comp (contDiff_id.div_const _).contMDiff)
  have hinj : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t h => by
    obtain ⟨n, hn⟩ := x.injective_mod _ _ (Φ.injective h)
    refine ⟨-n, ?_⟩
    field_simp at hn
    push_cast
    linarith
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t ≠ 0 := fun t h => by
    have hm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => 2 * Real.pi * s :=
      (contDiff_const.mul contDiff_id).contMDiff
    have hx : x.toFun = Φ.symm ∘ (c ∘ fun s => 2 * Real.pi * s) := funext fun s => by
      simp [hc, mul_div_cancel_left₀ _ hpi]
    have ht : ∀ s, s = t → mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c s = 0 := by
      rintro _ rfl
      exact h
    refine x.immersion (t / (2 * Real.pi)) ?_
    rw [hx, mfderiv_comp _ (Φ.symm.contMDiff.mdifferentiableAt (by simp))
      ((hcs.comp hm).mdifferentiableAt (by simp)),
      mfderiv_comp _ (hcs.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp)),
      ht _ (mul_div_cancel₀ _ hpi)]
    exact (mfderiv (𝓡 2) (𝓡 2) Φ.symm _).map_zero
  have hce : Manifold.circleDescent c ∘ Circle.exp = c := funext (Manifold.circleDescent_exp hper)
  obtain ⟨Θ, hΘ⟩ := Sutured.exists_diffeomorph_curve_equator (γ := Manifold.circleDescent c)
    (Manifold.contMDiff_circleDescent hcs hper) (Manifold.injective_circleDescent hinj)
    fun z => by
      have h := Manifold.injective_mfderiv_of_comp_circleExp (e := Manifold.circleDescent c)
        (t := Complex.arg z)
        ((Manifold.contMDiff_circleDescent hcs hper).mdifferentiableAt (by simp))
        (by rw [hce]; exact hd _)
      rwa [Circle.exp_arg] at h
  -- the curve is the whole equator
  have hcr : range (Manifold.circleDescent c) = Φ '' x.range := by
    rw [Manifold.range_circleDescent hper, Canon.SimpleClosedCurve.range, ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨2 * Real.pi * t, by simp [hc, mul_div_cancel_left₀ _ hpi]⟩
  have hn : ∀ v ∈ equator, (⟨(v : E3) 0, (v : E3) 1⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := fun v hv => by
    have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere v)
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      show (v : E3) 2 = 0 from hv] at h
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  have hne : ∀ v ∈ equator, ∀ w ∈ equator, (⟨(v : E3) 0, (v : E3) 1⟩ : ℂ) =
      ⟨(w : E3) 0, (w : E3) 1⟩ → v = w := fun v hv w hw h => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Complex.mk.injEq] at h
    fin_cases i
    exacts [h.1, h.2, hv.trans hw.symm]
  have heq : range (fun z => Θ (Manifold.circleDescent c z)) = equator := by
    refine Subset.antisymm (by rintro _ ⟨z, rfl⟩; exact hΘ z) fun v hv => ?_
    let g : Circle → Circle := fun z => ⟨_, hn _ (hΘ z)⟩
    have hg : Continuous g := by
      have h1 : Continuous fun z => (Θ (Manifold.circleDescent c z) : E3) :=
        continuous_subtype_val.comp (Θ.contMDiff.continuous.comp
          (Manifold.contMDiff_circleDescent hcs hper).continuous)
      exact Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
        (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp h1).prodMk
          ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp h1))) _
    obtain ⟨z, hz⟩ := Circle.surjective_of_continuous_of_injective hg (fun z w h =>
      Manifold.injective_circleDescent hinj (Θ.injective (hne _ (hΘ z) _ (hΘ w)
        (congrArg Subtype.val h)))) ⟨_, hn v hv⟩
    exact ⟨z, hne _ (hΘ z) _ hv (congrArg Subtype.val hz)⟩
  let T : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M := (Φ.trans Θ).symm
  have hT : T '' equator = x.range := by
    rw [← heq, range_comp' Θ, hcr, ← image_comp, ← image_comp]
    exact (image_congr fun y _ => (Φ.trans Θ).symm_apply_apply y).trans (image_id _)
  have : ConnectedSpace S2 := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph (Manifold.sphereOrientation 2) o T
    with h | h
  · exact ⟨T, h, hT⟩
  -- the antipodal map keeps the equator and reverses the orientation
  let A : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S2 := Sutured.sphereIso (LinearIsometryEquiv.neg ℝ)
  have hA : (Manifold.sphereOrientation 2).Preserves (-Manifold.sphereOrientation 2) A := by
    refine (Manifold.Orientation.preserves_or_neg_of_diffeomorph _ _ A).resolve_left fun hA => ?_
    have hA' : ⇑A = fun v : S2 => -v := funext fun v => Subtype.ext (Sutured.coe_sphereIso _ v)
    have := (Manifold.preserves_neg_sphereOrientation_iff 2).1 (hA' ▸ hA)
    exact absurd this (by decide)
  have h' := Manifold.Orientation.preserves_neg_neg_iff.2 h
  rw [Manifold.Orientation.neg_neg] at h'
  refine ⟨A.trans T, h'.comp hA (T.mdifferentiable (by simp)) (A.mdifferentiable (by simp)), ?_⟩
  have hAe : A '' equator = equator := by
    have hmem : ∀ v ∈ equator, A v ∈ equator := fun v hv =>
      (congrArg (fun w : E3 => w 2) (Sutured.coe_sphereIso _ v)).trans (neg_eq_zero.2 hv)
    refine Subset.antisymm (image_subset_iff.2 hmem) fun v hv => ⟨_, hmem v hv, ?_⟩
    exact Subtype.ext (neg_neg (v : E3))
  exact (image_comp T A equator).trans ((congrArg (T '' ·) hAe).trans hT)

/-- The open half of the round sphere on one side of the equator. -/
def halfSphere (ε : ℝ) : Set S2 :=
  {v | 0 < ε * (v : E3) 2}

/-- A closed half of the round sphere is a disc. -/
theorem exists_disc_halfSphere {ε : ℝ} (hε : ε * ε = 1) :
    ∃ f : Metric.closedBall (0 : ℂ) 1 → S2, IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = equator ∧
      f '' {z | ‖(z : ℂ)‖ < 1} = halfSphere ε := by
  have hle : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ^ 2 ≤ 1 := fun z =>
    (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 z.2)
  have hS : ∀ z : Metric.closedBall (0 : ℂ) 1,
      (!₂[(z : ℂ).re, (z : ℂ).im, ε * √(1 - ‖(z : ℂ)‖ ^ 2)] : E3) ∈ S2 := fun z => by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    have h1 := Real.mul_self_sqrt (sub_nonneg.2 (hle z))
    have h2 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Fin.sum_univ_three, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    linear_combination (1 - ‖(z : ℂ)‖ ^ 2) * hε + ε ^ 2 * h1 - h2
  let f : Metric.closedBall (0 : ℂ) 1 → S2 := fun z => ⟨_, hS z⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.norm.pow 2)))
  have hfi : Injective f := fun z w h => by
    have h0 := congrArg (fun v : S2 => (v : E3) 0) h
    have h1 := congrArg (fun v : S2 => (v : E3) 1) h
    exact Subtype.ext (Complex.ext h0 h1)
  have hsurj : ∀ v : S2, 0 ≤ ε * (v : E3) 2 → ∃ z, f z = v ∧
      ‖(z : ℂ)‖ ^ 2 = 1 - (v : E3) 2 ^ 2 := fun v hv => by
    have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere v)
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
    have hz : ‖(⟨(v : E3) 0, (v : E3) 1⟩ : ℂ)‖ ^ 2 = 1 - (v : E3) 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      linarith
    refine ⟨⟨⟨(v : E3) 0, (v : E3) 1⟩, mem_closedBall_zero_iff.2 ?_⟩, Subtype.ext ?_, hz⟩
    · exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith)
    · have h2 : √(1 - ‖(⟨(v : E3) 0, (v : E3) 1⟩ : ℂ)‖ ^ 2) = ε * (v : E3) 2 := by
        rw [hz, ← Real.sqrt_sq hv]
        congr 1
        linear_combination -(v : E3) 2 ^ 2 * hε
      refine PiLp.ext fun i => ?_
      fin_cases i
      · rfl
      · rfl
      · show ε * √(1 - ‖(⟨(v : E3) 0, (v : E3) 1⟩ : ℂ)‖ ^ 2) = (v : E3) 2
        rw [h2, ← mul_assoc, hε, one_mul]
  refine ⟨f, (hf.isClosedEmbedding hfi).isEmbedding, Subset.antisymm ?_ fun v hv => ?_,
    Subset.antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    show ε * √(1 - ‖(z : ℂ)‖ ^ 2) = 0
    rw [show ‖(z : ℂ)‖ = 1 from hz]
    simp
  · obtain ⟨z, rfl, hz⟩ := hsurj v (by rw [show (v : E3) 2 = 0 from hv, mul_zero])
    rw [show (f z : E3) 2 = 0 from hv] at hz
    exact ⟨z, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    show 0 < ε * (ε * √(1 - ‖(z : ℂ)‖ ^ 2))
    rw [← mul_assoc, hε, one_mul]
    exact Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 hz))
  · obtain ⟨z, rfl, hz⟩ := hsurj v hv.le
    refine ⟨z, (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_, rfl⟩
    have h0 : (f z : E3) 2 ≠ 0 := right_ne_zero_of_mul (show 0 < ε * (f z : E3) 2 from hv).ne'
    have := pow_pos (abs_pos.2 h0) 2
    rw [sq_abs] at this
    linarith

omit [IsManifold (𝓡 2) ∞ M] in
/-- On each side of an essential curve there are at least two marked points. -/
theorem one_lt_card_halfSphere {P : Finset M} (T : S2 ≃ₜ M)
    (h : IsEssentialCurveSystem (𝓡 2) (P : Set M) (T '' equator)) {ε : ℝ} (hε : ε * ε = 1)
    {A : Finset M} (hA : ∀ p, p ∈ A ↔ p ∈ P ∧ T.symm p ∈ halfSphere ε) : 1 < A.card := by
  obtain ⟨f, hf, hfE, hfS⟩ := exists_disc_halfSphere hε
  have hint : (𝓡 2).interior M \ (P : Set M) = (P : Set M)ᶜ := by
    rw [ModelWithCorners.interior_eq_univ, compl_eq_univ_sdiff]
  have hTf : IsEmbedding (T ∘ f) := T.isEmbedding.comp hf
  have hC : (T ∘ f) '' {z | ‖(z : ℂ)‖ = 1} = T '' equator := by rw [image_comp, hfE]
  obtain ⟨h1, h2⟩ :=
    h.essential_of_isSimpleClosedCurve (BoundsDisk.isSimpleClosedCurve ⟨_, hTf, hC⟩)
  by_contra hcard
  rw [not_lt, Finset.card_le_one] at hcard
  -- the marked points of the disc
  have hmem : ∀ z, T (f z) ∈ (P : Set M) → T (f z) ∈ A := fun z hz => by
    refine (hA _).2 ⟨hz, ?_⟩
    rw [T.symm_apply_apply, ← hfS]
    refine ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => ?_, rfl⟩
    exact (h.subset (hC ▸ mem_image_of_mem (T ∘ f) h1)).2 hz
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · have hz : ∀ z, T (f z) ∈ (𝓡 2).interior M \ (P : Set M) := fun z =>
      hint ▸ fun hz => Finset.notMem_empty _ (hmem z hz)
    refine h1 (BoundsDisk.isContractibleCurve ⟨_, hTf.codRestrict _ hz, ?_⟩)
    refine Subtype.val_injective.image_injective ?_
    rw [← image_comp, image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h.subset), ← hC]
    rfl
  · refine h2 (IsPeripheralLoopAround.isPeripheralLoop (v := p) IsEmbedding.subtypeVal ?_)
    rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h.subset), Subtype.range_coe,
      hint, compl_compl]
    obtain ⟨hpP, hpS⟩ := (hA p).1 hp
    rw [← hfS] at hpS
    obtain ⟨z, hz, hzp⟩ := hpS
    refine ⟨hpP, T ∘ f, hTf, hC, ⟨z, hz, (congrArg T hzp).trans (T.apply_symm_apply p)⟩, ?_⟩
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    exact hcard _ (hmem w hw) _ hp

/-- Finitely many points of a connected open set can be moved to as many others. -/
theorem exists_diffeomorph_image_finset (o : Manifold.Orientation (𝓡 2) M) {W : Set M}
    (hWo : IsOpen W) (hW : IsPreconnected W) {A B : Finset M} (hA : (A : Set M) ⊆ W)
    (hB : (B : Set M) ⊆ W) (hAB : A.card = B.card) :
    ∃ φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, φ '' A = B ∧ (∀ z ∉ W, φ z = z) ∧ o.Preserves o φ := by
  let e : A ≃ B := Finset.equivOfCardEq hAB
  obtain ⟨φ, hφ, hφW, hφo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (by simp) hWo hW (fun x _ => BoundarylessManifold.isInteriorPoint)
    (x := fun a : A => (a : M)) (y := fun a => (e a : M)) Subtype.val_injective
    (Subtype.val_injective.comp e.injective) (fun a => hA a.2) fun a => hB (e a).2
  refine ⟨φ, Subset.antisymm ?_ fun b hb => ?_, hφW, hφo o⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hφ ⟨a, ha⟩ ▸ (e ⟨a, ha⟩).2
  · exact ⟨_, (e.symm ⟨b, hb⟩).2, (hφ _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩))⟩

/-- On a sphere with four marked points every essential curve is carried to every other by a
diffeomorphism that keeps the orientation and the marked points. -/
theorem exists_image_range_eq (o : Manifold.Orientation (𝓡 2) M) (hM : Canon.IsSurfaceOfType 0 0 M)
    {P : Finset M} (hP : P.card = 4) {x y : Canon.SimpleClosedCurve (𝓡 2) M}
    (hx : IsEssentialCurveSystem (𝓡 2) (P : Set M) x.range)
    (hy : IsEssentialCurveSystem (𝓡 2) (P : Set M) y.range) :
    ∃ D : diffeoGroup o (P : Set M), (D : M ≃ₜ M) '' x.range = y.range := by
  classical
  obtain ⟨T, hTo, hT⟩ := exists_diffeomorph_image_equator o hM x
  obtain ⟨U, hUo, hU⟩ := exists_diffeomorph_image_equator o hM y
  -- the marked points on each side
  let A : (S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M) → ℝ → Finset M := fun T ε =>
    P.filter fun p => T.symm p ∈ halfSphere ε
  have hdis : ∀ v : S2, v ∈ halfSphere 1 → v ∉ halfSphere (-1) := fun v h1 h2 => by
    have h1' : 0 < 1 * (v : E3) 2 := h1
    have h2' : 0 < -1 * (v : E3) 2 := h2
    linarith
  have hcard : ∀ T : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M,
      IsEssentialCurveSystem (𝓡 2) (P : Set M) (T '' equator) →
        (A T 1).card = 2 ∧ (A T (-1)).card = 2 := fun T h => by
    have h1 := one_lt_card_halfSphere T.toHomeomorph h (ε := 1) (by norm_num)
      (A := A T 1) fun p => Finset.mem_filter
    have h2 := one_lt_card_halfSphere T.toHomeomorph h (ε := -1) (by norm_num)
      (A := A T (-1)) fun p => Finset.mem_filter
    have h3 : Disjoint (A T 1) (A T (-1)) := Finset.disjoint_filter.2 fun p _ => hdis _
    have h4 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ P :
      A T 1 ⊆ P) (Finset.filter_subset _ P : A T (-1) ⊆ P))
    rw [Finset.card_union_of_disjoint h3, hP] at h4
    omega
  have hTc := hcard T (hT ▸ hx)
  have hUc := hcard U (hU ▸ hy)
  let Δ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M := T.symm.trans U
  have hmove : ∀ ε : ℝ, ε * ε = 1 → (A T ε).card = (A U ε).card → ∃ φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M,
      (∀ p ∈ P, T.symm p ∈ halfSphere ε → φ (Δ p) ∈ A U ε) ∧
        (∀ v ∉ halfSphere ε, φ (U v) = U v) ∧ o.Preserves o φ := fun ε hε hc => by
    obtain ⟨f, hf, -, hfS⟩ := exists_disc_halfSphere hε
    have hb : IsPreconnected {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert (convex_ball (0 : ℂ) 1).isPreconnected
      ext z
      refine ⟨?_, fun hz => ⟨⟨z, Metric.ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact mem_ball_zero_iff.2 hw
    have ho : IsOpen (halfSphere ε) := isOpen_lt continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val))
    obtain ⟨φ, hφ, hφW, hφo⟩ := exists_diffeomorph_image_finset o (W := U '' halfSphere ε)
      (A := (A T ε).image Δ) (B := A U ε) (U.toHomeomorph.isOpenMap _ ho)
      (hfS ▸ (hb.image f hf.continuous.continuousOn).image U U.continuous.continuousOn)
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
        exact ⟨_, (Finset.mem_filter.1 hp).2, rfl⟩)
      (fun q hq => ⟨_, (Finset.mem_filter.1 hq).2, U.apply_symm_apply q⟩)
      ((Finset.card_image_of_injective _ Δ.injective).trans hc)
    refine ⟨φ, fun p hp hpT => ?_, fun v hv => hφW _ fun ⟨w, hw, h⟩ => hv (U.injective h ▸ hw), hφo⟩
    exact hφ.subset (mem_image_of_mem φ (Finset.mem_image_of_mem Δ (Finset.mem_filter.2 ⟨hp, hpT⟩)))
  obtain ⟨φ, hφ, hφf, hφo⟩ := hmove 1 (by norm_num) (hTc.1.trans hUc.1.symm)
  obtain ⟨φ', hφ', hφf', hφo'⟩ := hmove (-1) (by norm_num) (hTc.2.trans hUc.2.symm)
  let D : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M := (Δ.trans φ).trans φ'
  have hDP : D '' (P : Set M) = P := by
    rw [← Finset.coe_image, Finset.coe_inj]
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun p hp => ?_)
      (Finset.card_image_of_injective _ D.injective).ge
    rcases lt_trichotomy ((T.symm p : E3) 2) 0 with h | h | h
    · have h' : T.symm p ∈ halfSphere (-1) := show 0 < -1 * (T.symm p : E3) 2 by linarith
      show φ' (φ (U (T.symm p))) ∈ P
      rw [hφf _ fun h1 => hdis _ h1 h']
      exact Finset.mem_of_mem_filter _ (hφ' p hp h')
    · exact absurd hp (hx.subset (hT ▸ ⟨T.symm p, h, T.apply_symm_apply p⟩)).2
    · have hq := Finset.mem_filter.1 (hφ p hp (show 0 < 1 * (T.symm p : E3) 2 by linarith))
      show φ' (φ (Δ p)) ∈ P
      rw [← U.apply_symm_apply (φ (Δ p)), hφf' _ (hdis _ hq.2), U.apply_symm_apply]
      exact hq.1
  have hDo : o.Preserves o D := by
    have hΔ : o.Preserves o Δ := hUo.comp (hTo.of_inverse T.apply_symm_apply
      (T.mdifferentiable (by simp)) (T.symm.mdifferentiable (by simp)))
      (U.mdifferentiable (by simp)) (T.symm.mdifferentiable (by simp))
    exact hφo'.comp (hφo.comp hΔ (φ.mdifferentiable (by simp)) (Δ.mdifferentiable (by simp)))
      (φ'.mdifferentiable (by simp)) ((Δ.trans φ).mdifferentiable (by simp))
  refine ⟨⟨D.toHomeomorph, ?_⟩, ?_⟩
  · rw [diffeoGroup_eq_of_boundaryless]
    exact ⟨⟨D.contMDiff, D.symm.contMDiff, hDo⟩, hDP⟩
  · have hE : ∀ v ∈ equator, D (T v) = U v := fun v hv => by
      have h0 : ∀ ε, v ∉ halfSphere ε := fun ε h =>
        right_ne_zero_of_mul (show 0 < ε * (v : E3) 2 from h).ne' hv
      show φ' (φ (U (T.symm (T v)))) = U v
      rw [T.symm_apply_apply, hφf v (h0 1), hφf' v (h0 (-1))]
    rw [← hT, ← hU, ← image_comp]
    exact image_congr hE

end Checks.SphereFour
