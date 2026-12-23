/-
Frames of a threefold along the boundary of a curve that close up turn evenly.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.BoundaryCircles
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.Manifold.FrameRotationMap
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Turns of frames along the boundary

Two families of positive frames of a threefold along the boundary of a curve begin with the
direction of the boundary.  The second vector of one family turns in the plane of the last vectors
of the other one.  If both families close up in a spin structure, then the number of turns is even
along each boundary circle, and the function that describes the turns has a square root.

## Main results

* `BareCurves.exists_contMDiff_sq_eq`: square roots of functions on the circle.
* `BareCurves.IsBorderedCurve.exists_frame_coefficients`: frames with the same first direction.
* `BareCurves.IsBorderedCurve.exists_sq_eq`: frames that close up.
-/

open Filter Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Square roots of functions on the circle** with an even winding number. -/
theorem exists_contMDiff_sq_eq {v : Circle → ℂ} (hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ v)
    (h0 : ∀ z, v z ≠ 0)
    (h : Even (Circle.degree (Circle.unitDirection ⟨v, hv.continuous⟩ h0))) :
    ∃ g : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ z, g z ^ 2 = v z := by
  obtain ⟨m, hm⟩ := h
  set d := Circle.unitDirection ⟨v, hv.continuous⟩ h0 with hd
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    ((Circle.degree_zpow_mul_zpow d (.id Circle) 1 (-(m + m))).trans (by
      rw [hm, Circle.degree_id]
      ring))
  have hd2 : ∀ z, d z = (z ^ m * Circle.exp (φ z / 2)) ^ 2 := fun z => by
    have h1 : d z ^ (1 : ℤ) * z ^ (-(m + m)) = Circle.exp (φ z) := hφ z
    rw [zpow_one, zpow_neg, mul_inv_eq_iff_eq_mul] at h1
    rw [h1, mul_pow, ← zpow_natCast, ← zpow_mul, sq, ← Circle.exp_add, add_halves, mul_comm]
    congr 2
    push_cast
    ring
  let g : Circle → ℂ := fun z => (√‖v z‖ : ℝ) * ((z ^ m * Circle.exp (φ z / 2) : Circle) : ℂ)
  have hg2 : ∀ z, g z ^ 2 = v z := fun z => by
    rw [mul_pow, ← Circle.coe_pow, ← hd2, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), hd,
      Circle.coe_unitDirection]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 z)))
  have hgc : Continuous g := (Complex.continuous_ofReal.comp hv.continuous.norm.sqrt).mul
    (continuous_subtype_val.comp ((continuous_zpow m).mul
      (Circle.exp.continuous.comp (φ.continuous.div_const 2))))
  refine ⟨g, fun z₀ => ?_, hg2⟩
  have hg0 : g z₀ ≠ 0 := fun h => h0 z₀ (by rw [← hg2, h, zero_pow two_ne_zero])
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => g z₀ * Complex.exp (Complex.log (w / v z₀) * 2⁻¹))
      (v z₀) := by
    have h2 : ContDiffAt ℂ ∞ (fun w : ℂ => w / v z₀) (v z₀) := contDiffAt_id.div_const _
    exact (contDiffAt_const.mul (((Complex.contDiffAt_log (by
      rw [div_self (h0 z₀)]
      exact Complex.one_mem_slitPlane)).comp _ h2).mul contDiffAt_const).cexp).restrict_scalars ℝ
  refine (h1.contMDiffAt.comp z₀ (hv z₀)).congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ z in 𝓝 z₀, 0 < (g z / g z₀).re := by
    have h3 : ContinuousAt (fun z => (g z / g z₀).re) z₀ :=
      (Complex.continuous_re.comp (hgc.div_const _)).continuousAt
    refine h3.eventually (lt_mem_nhds ?_)
    simp [div_self hg0]
  filter_upwards [h2] with z hz
  have h3 : g z / g z₀ ≠ 0 := fun h => by simp [h] at hz
  have h4 := Complex.sq_cpow_two_inv hz
  rw [Complex.cpow_def_of_ne_zero (pow_ne_zero 2 h3), div_pow, hg2, hg2] at h4
  show g z = g z₀ * Complex.exp (Complex.log (v z / v z₀) * 2⁻¹)
  rw [h4, mul_div_cancel₀ _ hg0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {f f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}

/-- A vector of a frame is determined by its image in the manifold. -/
theorem IsBorderedCurve.frame_snd_eq (hu : IsBorderedCurve J i u) (F : OrientedFrameBundle o)
    {m : M} (hm : i F.1.1 = i m) {k : Fin 3} {v : EuclideanSpace ℝ (Fin 3)}
    (h : frameVector (E := E) i F k = threefoldDeriv i m v) :
    F.1.2 (finCongr finrank_euclideanSpace_fin.symm k) = ⟨m, v⟩ := by
  obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective hm
  exact (OrientedFrameBundle.totalSpaceMk_vec F _).symm.trans
    (congrArg (Bundle.TotalSpace.mk F.1.1) (hu.injective_threefoldDeriv F.1.1 h))

/-- **Positive frames with the same first direction.** -/
theorem IsBorderedCurve.exists_frame_coefficients (hu : IsBorderedCurve J i u)
    {F F' : OrientedFrameBundle o} (hF : i F'.1.1 = i F.1.1) {r : ℝ} (hr : 0 < r)
    (h0 : frameVector (E := E) i F' 0 = r • frameVector i F 0) :
    ∃ α β γ δ x y : ℝ, 0 < α * δ - β * γ ∧
      frameVector (E := E) i F' 1 =
        x • frameVector i F 0 + α • frameVector i F 1 + β • frameVector i F 2 ∧
      frameVector (E := E) i F' 2 =
        y • frameVector i F 0 + γ • frameVector i F 1 + δ • frameVector i F 2 := by
  obtain ⟨⟨m, w⟩, b, hb, hw⟩ := F
  obtain ⟨⟨m', w'⟩, b', hb', hw'⟩ := F'
  obtain rfl : m' = m := hu.isSmoothEmbedding.isEmbedding.injective hF
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    b.reindex (finCongr finrank_euclideanSpace_fin)
  let B' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    b'.reindex (finCongr finrank_euclideanSpace_fin)
  have hB : ∀ k, frameVector (E := E) i (⟨(m', w), b, hb, hw⟩ : OrientedFrameBundle o) k =
      threefoldDeriv i m' (B k) := fun k => by
    refine congrArg (threefoldDeriv (E := E) i m') ?_
    show _ = b.reindex _ k
    rw [Basis.reindex_apply]
    exact congrArg (fun t : TangentBundle (𝓡 3) M => (t.2 : EuclideanSpace ℝ (Fin 3))) (hw _)
  have hB' : ∀ k, frameVector (E := E) i (⟨(m', w'), b', hb', hw'⟩ : OrientedFrameBundle o) k =
      threefoldDeriv i m' (B' k) := fun k => by
    refine congrArg (threefoldDeriv (E := E) i m') ?_
    show _ = b'.reindex _ k
    rw [Basis.reindex_apply]
    exact congrArg (fun t : TangentBundle (𝓡 3) M => (t.2 : EuclideanSpace ℝ (Fin 3))) (hw' _)
  have h1 : 0 < B.det B' := (Basis.orientation_eq_iff_det_pos B B').1
    ((Basis.orientation_reindex b _).trans ((congrArg _ (hb.trans hb'.symm)).trans
      (Basis.orientation_reindex b' _).symm))
  have h2 : B' 0 = r • B 0 := hu.injective_threefoldDeriv m' (by
    rw [map_smul, ← hB, ← hB', h0])
  have h3 : B.det B' = r * (B.repr (B' 1) 1 * B.repr (B' 2) 2 -
      B.repr (B' 1) 2 * B.repr (B' 2) 1) := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, h2, map_smul, Basis.repr_self]
    simp
    ring
  have h4 : ∀ k, frameVector (E := E) i (⟨(m', w'), b', hb', hw'⟩ : OrientedFrameBundle o) k =
      B.repr (B' k) 0 • frameVector i (⟨(m', w), b, hb, hw⟩ : OrientedFrameBundle o) 0 +
        B.repr (B' k) 1 • frameVector i (⟨(m', w), b, hb, hw⟩ : OrientedFrameBundle o) 1 +
          B.repr (B' k) 2 • frameVector i (⟨(m', w), b, hb, hw⟩ : OrientedFrameBundle o) 2 :=
    fun k => by
      rw [hB', hB, hB, hB]
      conv_lhs => rw [← B.sum_repr (B' k), Fin.sum_univ_three]
      simp only [map_add, map_smul]
  exact ⟨_, _, _, _, _, _, (pos_iff_pos_of_mul_pos (h3 ▸ h1)).1 hr, h4 1, h4 2⟩

variable [BorderedRiemannSurface S] [CompactSpace S]

/-- **Frames that close up turn evenly**: the second vector of the frames `f'` turns an even number
of times in the frames `f`. -/
theorem IsBorderedCurve.exists_sq_eq (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes)
    (hf : IsFrameFor (E := E) i closes u f) (hf' : IsFrameFor (E := E) i closes u f') {v : S → ℂ}
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v) (hv0 : ∀ p ∈ (𝓡∂ 2).boundary S, v p ≠ 0)
    (h : ∀ p : (𝓡∂ 2).boundary S, ∃ x : ℝ, frameVector (E := E) i (f' p) 1 =
      x • frameVector i (f p) 0 + (v p).re • frameVector i (f p) 1 +
        (v p).im • frameVector i (f p) 2) :
    ∃ g : S → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ p ∈ (𝓡∂ 2).boundary S, g p ^ 2 = v p := by
  obtain ⟨K, φ, hφ, hφs, -, hext⟩ := exists_boundaryCircles S
  let e : Fin 3 → Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm
  have he : ∀ {k l}, k ≠ l → e k ≠ e l := fun h => (Equiv.injective _).ne h
  have h12 : e 1 ≠ e 2 := he (by simp)
  have key : ∀ k, ∃ g : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ z, g z ^ 2 = v (φ k z) :=
    fun k => by
      refine exists_contMDiff_sq_eq (hv.comp (hφ k)) (fun z => hv0 _ (φ k z).2) ?_
      set d := Circle.unitDirection ⟨v ∘ fun z => (φ k z : S), (hv.comp (hφ k)).continuous⟩
        fun z => hv0 _ (φ k z).2 with hd
      let c₁ : C(Circle, OrientedFrameBundle o) :=
        (OrientedFrameBundle.rotationMap (e 1) (e 2) h12).comp (d.prodMk (f.comp (φ k)))
      let c₂ : C(Circle, OrientedFrameBundle o) :=
        (OrientedFrameBundle.rotationMap (e 1) (e 2) h12).comp
          ((⟨fun z => z ^ Circle.degree d, continuous_zpow _⟩ : C(Circle, Circle)).prodMk
            (f.comp (φ k)))
      have h1 : c₁.Homotopic c₂ := (ContinuousMap.Homotopic.refl _).comp
        ((Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm).prodMk
          (ContinuousMap.Homotopic.refl _))
      have hv0' : ∀ (F : OrientedFrameBundle o) z,
          OrientedFrameBundle.rotatedVec F (e 1) (e 2) z (e 0) = F.vec (e 0) := fun F z =>
        (if_neg (he (by simp))).trans (if_neg (he (by simp)))
      have hv1' : ∀ (F : OrientedFrameBundle o) (z : Circle),
          OrientedFrameBundle.rotatedVec F (e 1) (e 2) z (e 1) =
            (z : ℂ).re • F.vec (e 1) + (z : ℂ).im • F.vec (e 2) := fun F z => if_pos rfl
      have h2 : c₁.Homotopic (f'.comp (φ k)) := by
        refine OrientedFrameBundle.homotopic_of_scaled_sheared _ _ (i₀ := e 0) (i₁ := e 1)
          (i₂ := e 2) (he (by simp)) (he (by simp)) h12 (fun l => ?_) (fun z => ?_) fun z => ?_
        · obtain ⟨l, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective l
          fin_cases l
          exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
        · obtain ⟨hm, r, hr, h3⟩ := hf.1 (φ k z)
          obtain ⟨hm', r', hr', h3'⟩ := hf'.1 (φ k z)
          refine ⟨r' / r, div_pos hr' hr, hu.frame_snd_eq (f' (φ k z)) (hm'.trans hm.symm) ?_⟩
          refine h3'.trans (Eq.trans ?_ (map_smul (threefoldDeriv (E := E) i (f (φ k z)).1.1) _
            _).symm)
          have h4 : threefoldDeriv (E := E) i (f (φ k z)).1.1
              (OrientedFrameBundle.vec (c₁ z) (e 0)) =
                curveDeriv u (φ k z) (EuclideanSpace.single 1 r) :=
            (congrArg (threefoldDeriv (E := E) i (f (φ k z)).1.1) (hv0' (f (φ k z)) (d z))).trans h3
          rw [h4, ← map_smul]
          congr 1
          ext l
          fin_cases l <;> simp [hr.ne']
        · obtain ⟨x, hx⟩ := h (φ k z)
          refine ⟨‖v (φ k z)‖, x, norm_pos_iff.2 (hv0 _ (φ k z).2), hu.frame_snd_eq (f' (φ k z))
            ((hf'.1 _).1.trans (hf.1 _).1.symm) ?_⟩
          let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := threefoldDeriv i (f (φ k z)).1.1
          have h4 : D (OrientedFrameBundle.vec (c₁ z) (e 0)) = frameVector i (f (φ k z)) 0 :=
            congrArg D (hv0' (f (φ k z)) (d z))
          have h5 : D (OrientedFrameBundle.vec (c₁ z) (e 1)) =
              (d z : ℂ).re • frameVector i (f (φ k z)) 1 +
                (d z : ℂ).im • frameVector i (f (φ k z)) 2 :=
            (congrArg D (hv1' (f (φ k z)) (d z))).trans ((map_add D _ _).trans
              (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _)))
          refine hx.trans (Eq.trans ?_ ((map_add D _ _).trans
            (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _))).symm)
          have h6 : ‖v (φ k z)‖ ≠ 0 := norm_ne_zero_iff.2 (hv0 _ (φ k z).2)
          have h7 : (d z : ℂ) = v (φ k z) / (‖v (φ k z)‖ : ℝ) := rfl
          rw [h4, h5, smul_add, smul_smul, smul_smul, h7, Complex.div_ofReal_re,
            Complex.div_ofReal_im, mul_div_cancel₀ _ h6, mul_div_cancel₀ _ h6]
          abel
      refine ((hc.turn (f.comp (φ k)) c₂ _ fun z => rfl).1
        (hc.of_homotopic _ _ (h2.symm.trans h1) (hf'.2 _))).1 (hf.2 _)
  choose g hg hgv using key
  obtain ⟨A, hA, hAφ⟩ := hext (fun k z => (g k z).re) fun k =>
    Complex.reCLM.contDiff.contMDiff.comp (hg k)
  obtain ⟨B, hB, hBφ⟩ := hext (fun k z => (g k z).im) fun k =>
    Complex.imCLM.contDiff.contMDiff.comp (hg k)
  refine ⟨fun p => Complex.equivRealProdCLM.symm (A p, B p),
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp (hA.prodMk_space hB), fun p hp => ?_⟩
  obtain ⟨k, z, hz⟩ := hφs ⟨p, hp⟩
  obtain rfl : ((φ k z : (𝓡∂ 2).boundary S) : S) = p := congrArg Subtype.val hz
  show Complex.equivRealProdCLM.symm (A (φ k z), B (φ k z)) ^ 2 = _
  rw [hAφ, hBφ, ← hgv]
  rfl

end BareCurves
