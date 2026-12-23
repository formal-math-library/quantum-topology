/-
The flow lines of the real part on the circle and their signs.
-/
import Canon.Geometry.Manifold.MorseTheory.AInfinity
import Canon.Lemmas.ComplementaryLemmas.CircleMorse.Hessian

/-!
# The flow lines of the real part on the circle

Two flow lines lead from the lowest point to the highest point, one along each half-circle.  Their
signs are opposite.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CircleMorse

variable {g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
  (fun z : Circle => TangentSpace (𝓡 1) z)}

/-- The gradient is determined by the metric. -/
theorem eq_grad (hg : ∀ z, g.inner z (turn z) (turn z) = 1) {z : Circle} {u : TangentSpace (𝓡 1) z}
    (h : ∀ w, g.inner z u w = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) re z w) : u = grad z := by
  by_contra hne
  have h0 : g.inner z (u - grad z) = 0 := ContinuousLinearMap.ext fun w => by
    rw [map_sub]
    exact sub_eq_zero.2 ((h w).trans (inner_grad hg z w).symm)
  refine (g.pos z _ (sub_ne_zero.2 hne)).ne' ?_
  rw [h0]
  rfl

/-- The flow lines of the gradient are the integral curves of the gradient field. -/
theorem isGradientTrajectoryOn_iff (hg : ∀ z, g.inner z (turn z) (turn z) = 1) {γ : ℝ → Circle}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGradientTrajectoryOn (𝓡 1) g re γ s ↔ IsMIntegralCurveOn (I := 𝓡 1) γ grad s := by
  refine forall₂_congr fun t ht => ⟨fun ⟨h, _, h'⟩ => ?_, fun h => ?_⟩
  · refine h.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    exact (eq_grad hg h').trans (one_smul ℝ _).symm
  · refine ⟨h.mdifferentiableWithinAt, contMDiff_re.mdifferentiable (by simp) _, fun w => ?_⟩
    rw [h.mfderivWithin (hs.uniqueMDiffOn t ht)]
    refine Eq.trans ?_ (inner_grad hg (γ t) w)
    exact congrArg (fun v => g.inner (γ t) v w) (one_smul ℝ (grad (γ t)))

theorem stableManifold_eq (hg : ∀ z, g.inner z (turn z) (turn z) = 1) (q : Circle) :
    stableManifold (𝓡 1) g univ re q = flowLimitSet (𝓡 1) grad q atTop (Ici 0) := by
  ext y
  simp only [stableManifold, flowLimitSet, mem_ofPred_eq, mem_univ, true_and, mapsTo_univ,
    isGradientTrajectoryOn_iff hg (uniqueDiffOn_Ici 0)]
  exact exists_congr fun γ => and_left_comm

/-- The negative space at a point other than the lowest one is the tangent line. -/
theorem stableTangentSpace_one (hg : ∀ z, g.inner z (turn z) (turn z) = 1) {y : Circle}
    (hy : y ≠ bottom) : stableTangentSpace (𝓡 1) g univ re 1 y = ⊤ := by
  rw [stableTangentSpace, stableManifold_eq hg]
  exact span_chartTangentCone (mem_of_superset (isOpen_ne.mem_nhds hy) fun _ => mem_stable)

/-- The negative space at the lowest point is zero. -/
theorem stableTangentSpace_bottom (hg : ∀ z, g.inner z (turn z) (turn z) = 1) :
    stableTangentSpace (𝓡 1) g univ re bottom bottom = ⊥ := by
  rw [stableTangentSpace, stableManifold_eq hg, Submodule.span_eq_bot]
  refine fun v hv => tangentConeAt_subset_zero (fun h => ?_) hv
  obtain ⟨y, ⟨-, hy, hy'⟩, hne⟩ := accPt_iff_nhds.1 h univ univ_mem
  refine hne (((extChartAt (𝓡 1) bottom).right_inv hy').symm.trans ?_)
  rw [eq_bottom_of_flow hy]

/-- A nonzero vector is a basis of the line, and of its zero subspace there is the empty basis. -/
theorem exists_basis {u : EuclideanSpace ℝ (Fin 1)} (hu : u ≠ 0)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin 1))} (hV : V = ⊤ ∨ V = ⊥) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i, (b i : EuclideanSpace ℝ (Fin 1)) = u := by
  rcases hV with rfl | rfl
  · have h : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) = 1 := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    refine ⟨(FiniteDimensional.basisSingleton (Fin 1) h ⟨u, trivial⟩
      (fun e => hu (congrArg Subtype.val e))).reindex (finCongr h.symm), fun i => ?_⟩
    simp
  · have h : Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) = 0 := finrank_bot ℝ _
    exact ⟨Module.finBasis ℝ _, fun i => (finCongr h i).elim0⟩

/-- The orientation of a subspace of the line by the vector `u`. -/
def orient (u : EuclideanSpace ℝ (Fin 1)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) :
    Orientation ℝ V (Fin (Module.finrank ℝ V)) := by
  classical
  exact if h : ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
    ∀ i, (b i : EuclideanSpace ℝ (Fin 1)) = u then h.choose.orientation
      else (Module.finBasis ℝ V).orientation

theorem isOrientedBasis_orient {u : EuclideanSpace ℝ (Fin 1)} (hu : u ≠ 0)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin 1))} (hV : V = ⊤ ∨ V = ⊥) {n : ℕ}
    (hn : n = Module.finrank ℝ V) (ε : ℤˣ) :
    IsOrientedBasis (orient u V) (fun _ : Fin n => ((ε : ℤ) : ℝ) • u) ((ε ^ n : ℤˣ) : ℤ) := by
  have h := exists_basis hu hV
  have hb := h.choose_spec
  set b := h.choose with hb'
  have hm (i : Fin n) : ((ε : ℤ) : ℝ) • u ∈ V := by
    rw [← hb (Fin.cast hn i)]
    exact V.smul_mem _ (b _).2
  have hdet : b.det (fun i => ⟨((ε : ℤ) : ℝ) • u, hm (Fin.cast hn.symm i)⟩) =
      ((ε ^ n : ℤˣ) : ℤ) := by
    have e : (fun i => ⟨((ε : ℤ) : ℝ) • u, hm (Fin.cast hn.symm i)⟩ :
        Fin (Module.finrank ℝ V) → V) = fun i => ((ε : ℤ) : ℝ) • b i :=
      funext fun i => Subtype.ext (congrArg (((ε : ℤ) : ℝ) • ·) (hb i).symm)
    rw [e, AlternatingMap.map_smul_univ (c := fun _ => ((ε : ℤ) : ℝ)), Module.Basis.det_self,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hn]
    simp
  unfold orient
  rw [dif_pos h]
  refine ⟨hn, hm, b.det, b.det_ne_zero, rfl, ?_⟩
  rw [hdet]
  rcases Int.units_eq_one_or (ε ^ n) with e | e <;> rw [e] <;> norm_num

theorem continuous_flow (w : ℝ) : Continuous (flow w) :=
  continuous_iff_continuousAt.2 fun t => (isMIntegralCurve_flow w t).continuousAt

/-- The two flow lines run along the two half-circles. -/
theorem im_flow_pos (ε : ℤˣ) (t : ℝ) : 0 < ((ε : ℤ) : ℝ) * im (flow ((ε : ℤ) : ℝ) t) := by
  rw [flow, im_exp, angle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  set u := ((ε : ℤ) : ℝ) * Real.exp (-t) with hu
  have h : ((ε : ℤ) : ℝ) * u = Real.exp (-t) := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [hu]
  have h1 : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 := Real.exp_pos (-t)
  have e : ((ε : ℤ) : ℝ) * (2 * (u / √(1 + u ^ 2)) * (1 / √(1 + u ^ 2))) =
      2 * Real.exp (-t) / √(1 + u ^ 2) ^ 2 := by
    rw [← h]
    field_simp
  rw [e]
  positivity

/-- The signs of the two flow lines from the lowest point to the highest point are opposite. -/
theorem isInducedSign_flow (hg : ∀ z, g.inner z (turn z) (turn z) = 1) (ε : ℤˣ) :
    IsInducedSign (𝓡 1) g univ re (p := bottom) (q := 1) (orient (turn bottom) _)
      (orient (turn 1) _) (flow ((ε : ℤ) : ℝ)) ((-ε : ℤˣ) : ℤ) := by
  have hne (t : ℝ) : flow ((ε : ℤ) : ℝ) t ≠ bottom := by
    intro h
    have := im_flow_pos ε t
    rw [h, im_bottom, mul_zero] at this
    exact lt_irrefl _ this
  have hε : (((-ε : ℤˣ) : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have hc : Continuous fun z : Circle =>
      (⟨z, (((-ε : ℤˣ) : ℤ) : ℝ) • turn z⟩ : TangentBundle (𝓡 1) Circle) :=
    (ContMDiff.const_smul_section contMDiff_turn).continuous
  refine ⟨0, fun t _ => (((-ε : ℤˣ) : ℤ) : ℝ) • turn (flow ((ε : ℤ) : ℝ) t), fun i => i.elim0,
    fun _ => (((-ε : ℤˣ) : ℤ) : ℝ) • turn 1, 1, ((-ε : ℤˣ) : ℤ), fun t => ?_, fun t _ => ?_,
    fun t => ?_, fun _ => ?_, fun i => i.elim0, fun _ => ?_, ?_, ?_, (one_mul _).symm⟩
  · have hpos := im_flow_pos ε t
    refine ⟨(((ε : ℤ) : ℝ) * im (flow ((ε : ℤ) : ℝ) t))⁻¹, inv_pos.2 hpos, ?_⟩
    have e : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (flow ((ε : ℤ) : ℝ)) t (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) =
        (-im (flow ((ε : ℤ) : ℝ) t)) • turn (flow ((ε : ℤ) : ℝ) t) := by
      rw [(isMIntegralCurve_flow ((ε : ℤ) : ℝ) t).mfderiv]
      exact one_smul ℝ _
    rw [e]
    have e' : (((-ε : ℤˣ) : ℤ) : ℝ) = (((ε : ℤ) : ℝ) * im (flow ((ε : ℤ) : ℝ) t))⁻¹ *
        -im (flow ((ε : ℤ) : ℝ) t) := by
      have h := right_ne_zero_of_mul hpos.ne'
      field_simp
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    exact (congrArg (· • (turn (flow ((ε : ℤ) : ℝ) t) : EuclideanSpace ℝ (Fin 1))) e').trans
      (smul_smul _ _ _).symm
  · rw [stableTangentSpace_one hg (hne t)]
    trivial
  · exact LinearIndependent.of_subsingleton (ι := Fin 1) 0 (smul_ne_zero hε (turn_ne_zero _))
  · exact hc.comp (continuous_flow _)
  · exact (hc.tendsto 1).comp (tendsto_flow_atTop _)
  · have h := isOrientedBasis_orient (turn_ne_zero bottom) (Or.inr (stableTangentSpace_bottom hg))
      (n := 0) (by rw [stableTangentSpace_bottom hg, finrank_bot]) 1
    rwa [pow_zero, Subsingleton.elim (fun _ : Fin 0 => _) fun i : Fin 0 => i.elim0] at h
  · have h := isOrientedBasis_orient (turn_ne_zero 1)
      (Or.inl (stableTangentSpace_one hg one_ne_bottom)) (n := 1) (by
        rw [stableTangentSpace_one hg one_ne_bottom, finrank_top, finrank_euclideanSpace_fin]) (-ε)
    rwa [pow_one] at h

/-- The two half-circles are disjoint. -/
theorem eq_of_flow_eq {ε ε' : ℤˣ} {t t' : ℝ}
    (h : flow ((ε : ℤ) : ℝ) t = flow ((ε' : ℤ) : ℝ) t') : ε = ε' := by
  have h₁ := im_flow_pos ε t
  have h₂ := im_flow_pos ε' t'
  rw [h] at h₁
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    first | rfl | (push_cast at h₁ h₂; linarith)

/-- The two flow lines are at the points `±i` at the time `0`. -/
theorem flow_zero_eq (ε : ℤˣ) :
    re (flow ((ε : ℤ) : ℝ) 0) = 0 ∧ im (flow ((ε : ℤ) : ℝ) 0) = ((ε : ℤ) : ℝ) := by
  have e : angle ((ε : ℤ) : ℝ) 0 = ((ε : ℤ) : ℝ) * (Real.pi / 2) := by
    rw [angle, neg_zero, Real.exp_zero, mul_one]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast
    · rw [Real.arctan_one]
      ring
    · rw [Real.arctan_neg, Real.arctan_one]
      ring
  rw [flow, re_exp, im_exp, e]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- Every flow line from the lowest point to the highest point is one of the two, up to a shift of
time. -/
theorem exists_eq_flow {γ : ℝ → Circle} (hγ : IsMIntegralCurve (I := 𝓡 1) γ grad)
    (h₀ : Tendsto γ atBot (𝓝 bottom)) (h₁ : Tendsto γ atTop (𝓝 1)) :
    ∃ (ε : ℤˣ) (s : ℝ), ∀ t, γ t = flow ((ε : ℤ) : ℝ) (t + s) := by
  have hc : Continuous fun t => re (γ t) := continuous_re.comp
    (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt)
  obtain ⟨t₀, ht₀⟩ : ∃ t, re (γ t) = 0 := by
    have h₂ := ((continuous_re.tendsto bottom).comp h₀).eventually
      (eventually_le_nhds (b := (0 : ℝ)) (by rw [re_bottom]; norm_num))
    have h₃ := ((continuous_re.tendsto 1).comp h₁).eventually
      (eventually_ge_nhds (b := (0 : ℝ)) (by rw [re_one]; norm_num))
    exact mem_range_of_exists_le_of_exists_ge hc h₂.exists h₃.exists
  have him : im (γ t₀) = 1 ∨ im (γ t₀) = -1 := by
    have h := re_sq_add_im_sq (γ t₀)
    rw [ht₀] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, im (γ t₀) = (ε : ℤ) :=
    him.elim (fun h => ⟨1, by simpa using h⟩) fun h => ⟨-1, by simpa using h⟩
  have h₂ : γ (0 + t₀) = flow ((ε : ℤ) : ℝ) 0 := by
    rw [zero_add]
    exact ext_re_im (ht₀.trans (flow_zero_eq ε).1.symm) (hε.trans (flow_zero_eq ε).2.symm)
  have h₃ := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (contMDiff_grad.of_le (by norm_cast)) (hγ.comp_add t₀) (isMIntegralCurve_flow _) h₂
  refine ⟨ε, -t₀, fun t => ?_⟩
  rw [← h₃, Function.comp_apply, neg_add_cancel_right]

theorem isFlowLine (hg : ∀ z, g.inner z (turn z) (turn z) = 1) (ε : ℤˣ) :
    IsGradientTrajectoryOn (𝓡 1) g re (flow ((ε : ℤ) : ℝ)) univ ∧
      MapsTo (flow ((ε : ℤ) : ℝ)) univ univ ∧ Tendsto (flow ((ε : ℤ) : ℝ)) atBot (𝓝 bottom) ∧
        Tendsto (flow ((ε : ℤ) : ℝ)) atTop (𝓝 1) :=
  ⟨(isGradientTrajectoryOn_iff hg uniqueDiffOn_univ).2
    ((isMIntegralCurve_flow _).isMIntegralCurveOn _), mapsTo_univ _ _,
      tendsto_flow_atBot (by exact_mod_cast ε.ne_zero), tendsto_flow_atTop _⟩

/-- The two flow lines cancel. -/
theorem isSignedFlowCount_zero (hg : ∀ z, g.inner z (turn z) (turn z) = 1) :
    IsSignedFlowCount (𝓡 1) g univ re bottom 1 (orient (turn bottom) _) (orient (turn 1) _) 0 := by
  have hs (ε : ℤˣ) : ((-ε : ℤˣ) : ℤ) = if 0 < im (flow ((ε : ℤ) : ℝ) 0) then -1 else 1 := by
    rw [(flow_zero_eq ε).2]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  refine ⟨Finset.univ.map ⟨fun ε : ℤˣ => flow ((ε : ℤ) : ℝ), fun ε ε' h =>
    eq_of_flow_eq (t := 0) (t' := 0) (congrFun h 0)⟩, fun γ => if 0 < im (γ 0) then -1 else 1,
    fun γ hγ => ?_, fun γ hγ => ?_, ?_⟩
  · obtain ⟨ε, -, rfl⟩ := Finset.mem_map.1 hγ
    have h := isInducedSign_flow hg ε
    rw [hs] at h
    exact ⟨isFlowLine hg ε, h⟩
  · obtain ⟨hγ, -, h₀, h₁⟩ := hγ
    obtain ⟨ε, s, h⟩ := exists_eq_flow (isMIntegralCurve_iff_isMIntegralCurveOn.2
      ((isGradientTrajectoryOn_iff hg uniqueDiffOn_univ).1 hγ)) h₀ h₁
    refine ⟨_, ⟨Finset.mem_map_of_mem _ (Finset.mem_univ ε), s, h⟩, ?_⟩
    rintro γ' ⟨hγ', s', h'⟩
    obtain ⟨ε', -, rfl⟩ := Finset.mem_map.1 hγ'
    rw [eq_of_flow_eq ((h 0).symm.trans (h' 0))]
  · rw [Finset.sum_map]
    exact (Finset.sum_congr rfl fun ε _ => (hs ε).symm).trans (by decide) |>.symm

end ComplementaryLemmas.CircleMorse
