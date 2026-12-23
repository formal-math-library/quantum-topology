/-
A plane chart of the four-marked sphere with a diffeomorphism exchanging the sides of the circle.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.CircleStabiliser
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.SphereModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PeriodicCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A symmetric chart

On the round sphere with the points `-1`, `0`, `1` and infinity marked, `z ↦ -1 / z` keeps the
circle about `-1 / 2` through its own pair of antipodes `(-1 ± √5) / 2` and exchanges the origin
with infinity. Concentric circles join it to the circle round `-1` and `0` without meeting a
marked point, so some chart of any four points of a sphere has a diffeomorphism of the surface
that keeps this circle and carries the missed point to that of the origin.

## Main results

* `Export.SphereFour.exists_symmetric_chart`: the chart.
-/

noncomputable section

open Set Function Metric Complex Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff

namespace Export.SphereFour

/-- The circle about `-1 / 2` that `z ↦ -1 / z` keeps. -/
def invariantCircle : Set ℂ := sphere (-(1 / 2) : ℂ) (Real.sqrt 5 / 2)

/-- The invariant circle in coordinates. -/
theorem mem_invariantCircle {z : ℂ} : z ∈ invariantCircle ↔ normSq z + z.re = 1 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h0 : (0 : ℝ) < Real.sqrt 5 / 2 := by positivity
  rw [invariantCircle, mem_sphere, dist_eq_norm, Complex.norm_def,
    Real.sqrt_eq_iff_mul_self_eq_of_pos h0, normSq_apply, normSq_apply]
  simp
  constructor <;> intro h <;> nlinarith

/-- The inversion keeps the invariant circle. -/
theorem neg_one_div_mem_invariantCircle {z : ℂ} (hz : z ∈ invariantCircle) :
    z ≠ 0 ∧ -1 / z ∈ invariantCircle := by
  rw [mem_invariantCircle] at hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  refine ⟨hz0, mem_invariantCircle.2 ?_⟩
  have hn : normSq z ≠ 0 := normSq_eq_zero.not.2 hz0
  simp [Complex.div_re]
  field_simp
  linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

omit [T2Space M] [CompactSpace M] in
/-- A plane chart or its mirror image preserves the orientation. -/
theorem isOrientationPreserving_or_conj (o : ManifoldOrientation (𝓡 2) M) {ψ : ℂ → M}
    {P : Finset M} (hψ : IsPlaneChart ψ P) :
    IsOrientationPreserving Canon.Manifold.planeOrientation o ψ ∨
      IsOrientationPreserving Canon.Manifold.planeOrientation o (ψ ∘ Complex.conjCLE) := by
  have key : ∀ {f : ℂ → M}, IsPlaneChart f P → ∀ {o' : ManifoldOrientation (𝓡 2) M},
      PreservesOrientationAt Canon.Manifold.planeOrientation o' f 0 →
        IsOrientationPreserving Canon.Manifold.planeOrientation o' f := fun hf _ h z =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hf.contMDiff.of_le (by simp)).contMDiffAt) (fun y _ => hf.bijective_mfderiv y)
      (mem_univ 0) h (mem_univ z)
  rcases preservesOrientationAt_or_neg (o := Canon.Manifold.planeOrientation) (o' := o)
    (hψ.bijective_mfderiv 0) with h | h
  · exact .inl (key hψ h)
  refine .inr (key hψ.comp_conj ?_)
  refine (preservesOrientationAt_or_neg (o := Canon.Manifold.planeOrientation) (o' := o)
    (hψ.comp_conj.bijective_mfderiv 0)).resolve_right fun hneg => ?_
  have hψ0 : PreservesOrientationAt Canon.Manifold.planeOrientation (-o) ψ
      (Complex.conjCLE 0) := by
    rwa [map_zero]
  have hc : PreservesOrientationAt Canon.Manifold.planeOrientation
      Canon.Manifold.planeOrientation (Complex.conjCLE : ℂ → ℂ) 0 :=
    PreservesOrientationAt.of_comp_left (g := ψ) (o'' := -o) hψ0 hneg
      (hψ.contMDiff.mdifferentiableAt (by simp))
      (Complex.conjCLE.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  have hd : differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.conjCLE : ℂ → ℂ) 0 =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [differential, mfderiv_eq_fderiv]
    exact Complex.conjCLE.fderiv
  unfold PreservesOrientationAt at hc
  rw [hd, map_zero] at hc
  have hpos := (preservesOrientation_self_iff_det_pos _ _).1 hc
  norm_num [Complex.det_conjAe] at hpos

omit [T2Space M] [CompactSpace M] in
/-- A plane chart followed by a marked diffeomorphism is a plane chart. -/
theorem isPlaneChart_comp {o : ManifoldOrientation (𝓡 2) M} {ψ : ℂ → M} {P : Finset M}
    (hψ : IsPlaneChart ψ P) (h : markedDiffeomorphismGroup o (P : Set M)) :
    IsPlaneChart (fun z => (h : M ≃ₜ M) (ψ z)) P := by
  have hd : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) (h : M ≃ₜ M) x) := fun x =>
    let D : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M :=
      { toEquiv := (h : M ≃ₜ M).toEquiv
        contMDiff_toFun := h.2.1.1
        contMDiff_invFun := h.2.1.2 }
    (D.mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨h.2.1.1.comp hψ.contMDiff, (h : M ≃ₜ M).isOpenEmbedding.comp hψ.isOpenEmbedding,
    fun z => ?_, ?_⟩
  · have e := mfderiv_comp z (g := (h : M ≃ₜ M)) (f := ψ) (h.2.1.1.mdifferentiableAt (by simp))
      (hψ.contMDiff.mdifferentiableAt (by simp))
    show Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((h : M ≃ₜ M) ∘ ψ) z)
    rw [e]
    exact (hd _).comp (hψ.bijective_mfderiv z)
  · obtain ⟨p, hr, hP⟩ := hψ.exists_infinity
    refine ⟨(h : M ≃ₜ M) p, ?_, ?_⟩
    · rw [range_comp' (h : M ≃ₜ M) ψ, hr]
      exact (image_compl_eq (h : M ≃ₜ M).bijective).trans (congrArg compl image_singleton)
    · have hi : (h : M ≃ₜ M) '' (P : Set M) = P := h.2.2.2
      refine (hi.symm.trans (congrArg (fun S => (h : M ≃ₜ M) '' S) hP)).trans ?_
      rw [image_insert_eq, image_image]

omit [T2Space M] [CompactSpace M] in
/-- A plane chart followed by an orientation preserving map stays orientation preserving. -/
theorem isOrientationPreserving_comp {o : ManifoldOrientation (𝓡 2) M} {ψ : ℂ → M} {P : Finset M}
    (hψ : IsPlaneChart ψ P) (hor : IsOrientationPreserving Canon.Manifold.planeOrientation o ψ)
    (h : markedDiffeomorphismGroup o (P : Set M)) :
    IsOrientationPreserving Canon.Manifold.planeOrientation o
      (fun z => (h : M ≃ₜ M) (ψ z)) :=
  IsOrientationPreserving.comp (show IsOrientationPreserving o o (h : M ≃ₜ M) from h.2.2.1) hor
    (h.2.1.1.mdifferentiable (by simp)) (hψ.contMDiff.mdifferentiable (by simp))

/-- A sphere with four marked points has a chart with a diffeomorphism that exchanges `0` and
infinity and is read as `z ↦ -1 / z`. -/
theorem exists_inversion_chart (o : ManifoldOrientation (𝓡 2) M) (hM : IsSurfaceOfType 0 0 M)
    {P : Finset M} (hP : P.card = 4) :
    ∃ (ψ : ℂ → M) (p : M) (s : markedDiffeomorphismGroup o (P : Set M)),
      IsPlaneChart ψ P ∧ range ψ = {p}ᶜ ∧
      (∀ z ≠ 0, (s : M ≃ₜ M) (ψ z) = ψ (-1 / z)) ∧ (s : M ≃ₜ M) p = ψ 0 := by
  classical
  obtain ⟨Φ⟩ := exists_diffeomorph_sphere o hM
  obtain ⟨η, q, k, hs, hemb, hbij, hr, hk, hk0, hkq⟩ := exists_model_chart o Φ
  have hne : ∀ z, η z ≠ q := fun z h => by
    have := mem_range_self (f := η) z
    rw [hr, h] at this
    exact this rfl
  let Q : Fin 4 → M := ![q, η (-1), η 0, η 1]
  have hQ : Injective Q := by
    have hi := hemb.injective
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [Q, hne, (hne _).symm, hi.eq_iff] at h ⊢ <;> norm_num at h
  let e := P.equivFinOfCardEq hP
  have := hM.connectedSpace
  obtain ⟨g, hg, -, hgQ⟩ := exists_diffeomorph_apply_eq o hQ
    (Subtype.val_injective.comp e.symm.injective)
  obtain ⟨G, -, hG⟩ := IsIsotopicToIdIn.exists_markedDiffeomorphism (P := (∅ : Set M)) o
    (by simpa using hg)
  have hGQ : ∀ i, (G : M ≃ₜ M) (Q i) = e.symm i := fun i => (hG _).trans (hgQ i)
  have hPQ : (P : Set M) =
      insert ((G : M ≃ₜ M) q) ((fun z => (G : M ≃ₜ M) (η z)) '' (points : Set ℂ)) := by
    ext x
    constructor
    · intro hx
      have h := hGQ (e ⟨x, hx⟩)
      rw [e.symm_apply_apply] at h
      rw [← show (G : M ≃ₜ M) (Q (e ⟨x, hx⟩)) = x from h]
      generalize e ⟨x, hx⟩ = i
      fin_cases i <;> simp [Q, points]
    · have hm : ∀ i, (G : M ≃ₜ M) (Q i) ∈ (P : Set M) := fun i => by
        rw [hGQ]
        exact (e.symm i).2
      rintro (rfl | ⟨z, hz, rfl⟩)
      · exact hm 0
      simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hm 1
      · exact hm 2
      · exact hm 3
  set ψ : ℂ → M := fun z => (G : M ≃ₜ M) (η z) with hψdef
  set p := (G : M ≃ₜ M) q with hp
  set s := G * k * G⁻¹ with hs'
  have hsG : ∀ x, (s : M ≃ₜ M) ((G : M ≃ₜ M) x) = (G : M ≃ₜ M) ((k : M ≃ₜ M) x) := fun x =>
    congrArg (fun y => (G : M ≃ₜ M) ((k : M ≃ₜ M) y)) ((G : M ≃ₜ M).symm_apply_apply x)
  have hsz : ∀ z ≠ 0, (s : M ≃ₜ M) (ψ z) = ψ (-1 / z) := fun z hz =>
    (hsG _).trans (congrArg _ (hk z hz))
  have hs0 : (s : M ≃ₜ M) (ψ 0) = p := (hsG _).trans (congrArg _ hk0)
  have hsp : (s : M ≃ₜ M) p = ψ 0 := (hsG _).trans (congrArg _ hkq)
  have himg : (s : M ≃ₜ M) '' (P : Set M) = P := by
    have h1 : (s : M ≃ₜ M) (ψ 1) = ψ (-1) := by simpa using hsz 1 one_ne_zero
    have h2 : (s : M ≃ₜ M) (ψ (-1)) = ψ 1 := by
      simpa using hsz (-1) (neg_ne_zero.2 one_ne_zero)
    rw [hPQ]
    simp only [points, Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
      h1, h2, hs0, hsp]
    aesop
  have hψ : IsPlaneChart ψ P := by
    let D : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M :=
      { toEquiv := (G : M ≃ₜ M).toEquiv
        contMDiff_toFun := G.2.1.1
        contMDiff_invFun := G.2.1.2 }
    refine ⟨G.2.1.1.comp hs, (G : M ≃ₜ M).isOpenEmbedding.comp hemb, fun z => ?_, p, ?_, hPQ⟩
    · have e := mfderiv_comp z (g := (G : M ≃ₜ M)) (f := η)
        (G.2.1.1.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
      show Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((G : M ≃ₜ M) ∘ η) z)
      rw [e]
      exact (D.mfderivToContinuousLinearEquiv (by simp) (η z)).bijective.comp (hbij z)
    · rw [hψdef, range_comp' (G : M ≃ₜ M) η, hr]
      exact (image_compl_eq (G : M ≃ₜ M).bijective).trans (congrArg compl image_singleton)
  exact ⟨ψ, p, ⟨s, s.2.1, s.2.2.1, himg⟩, hψ, by
    obtain ⟨p', hr', -⟩ := hψ.exists_infinity
    rw [hψdef, range_comp' (G : M ≃ₜ M) η, hr]
    exact (image_compl_eq (G : M ≃ₜ M).bijective).trans (congrArg compl image_singleton),
    hsz, hsp⟩

/-- A sphere with four marked points has an orientation preserving chart with a diffeomorphism
that keeps the circle round `-1` and `0`, carries the missed point to the image of `0` and that of
`-1` to that of `1`. -/
theorem exists_symmetric_chart (o : ManifoldOrientation (𝓡 2) M) (hM : IsSurfaceOfType 0 0 M)
    {P : Finset M} (hP : P.card = 4) :
    ∃ (ψ : ℂ → M) (p : M) (s : markedDiffeomorphismGroup o (P : Set M)),
      IsPlaneChart ψ P ∧ IsOrientationPreserving Canon.Manifold.planeOrientation o ψ ∧
      range ψ = {p}ᶜ ∧ (s : M ≃ₜ M) p = ψ 0 ∧ (s : M ≃ₜ M) (ψ (-1)) = ψ 1 ∧
      (s : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' circleSet := by
  obtain ⟨ψ₁, p, s, hψ₁, hr₁, hsz₁, hsp₁⟩ := exists_inversion_chart o hM hP
  obtain ⟨ψ, hψ, hor, hr, hsz, hsp⟩ : ∃ ψ : ℂ → M, IsPlaneChart ψ P ∧
      IsOrientationPreserving Canon.Manifold.planeOrientation o ψ ∧ range ψ = {p}ᶜ ∧
      (∀ z ≠ 0, (s : M ≃ₜ M) (ψ z) = ψ (-1 / z)) ∧ (s : M ≃ₜ M) p = ψ 0 := by
    rcases isOrientationPreserving_or_conj o hψ₁ with h | h
    · exact ⟨ψ₁, hψ₁, h, hr₁, hsz₁, hsp₁⟩
    refine ⟨_, hψ₁.comp_conj, h, by rw [Complex.conjCLE.surjective.range_comp, hr₁],
      fun z hz => ?_, by rw [comp_apply, map_zero, hsp₁]⟩
    simp only [comp_apply, Complex.conjCLE_apply]
    rw [hsz₁ _ ((map_ne_zero _).2 hz), map_div₀, map_neg, map_one]
  -- the image of the invariant circle is kept
  have hkeep : (s : M ≃ₜ M) '' (ψ '' invariantCircle) = ψ '' invariantCircle := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, (neg_one_div_mem_invariantCircle hz).2,
        (hsz z (neg_one_div_mem_invariantCircle hz).1).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hz0, hz'⟩ := neg_one_div_mem_invariantCircle hz
      refine ⟨_, ⟨_, hz', rfl⟩, ?_⟩
      rw [hsz _ (neg_one_div_mem_invariantCircle hz').1]
      field_simp
  -- concentric circles join it to the circle round two points
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := by positivity
  let r : ℝ → ℝ := fun t => 9 / 10 + (Real.sqrt 5 / 2 - 9 / 10) * Real.smoothTransition t
  have hrlo : ∀ t, 9 / 10 ≤ r t := fun t => by
    have : 9 / 10 ≤ Real.sqrt 5 / 2 := by nlinarith
    have := mul_nonneg (sub_nonneg.2 this) (Real.smoothTransition.nonneg t)
    simp only [r]
    linarith
  have hrhi : ∀ t, r t ≤ Real.sqrt 5 / 2 := fun t => by
    have : 0 ≤ Real.sqrt 5 / 2 - 9 / 10 := by nlinarith
    have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) this
    simp only [r]
    linarith
  have hrne : ∀ t, r t ≠ 0 := fun t => (lt_of_lt_of_le (by norm_num) (hrlo t)).ne'
  let Γ : ℝ → SimpleClosedCurve (𝓡 2) M := fun t =>
    hψ.pushCurve (Homeomorph.refl ℂ) (one_mem (diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ))
      (SimpleClosedCurve.roundCircle (-(1 / 2)) (r t) (hrne t))
  have hΓ : ∀ t, (Γ t).range = ψ '' sphere (-(1 / 2) : ℂ) (r t) := fun t => by
    have hc : range (fun u => (-(1 / 2) : ℂ) + r t * SimpleClosedCurve.unitCircle u) =
        sphere (-(1 / 2) : ℂ) (r t) := by
      ext z
      rw [mem_sphere, dist_eq_norm]
      constructor
      · rintro ⟨u, rfl⟩
        simp [SimpleClosedCurve.norm_unitCircle,
          abs_of_pos (lt_of_lt_of_le (by norm_num) (hrlo t) : 0 < r t)]
      · intro hz
        obtain ⟨u, hu⟩ : ∃ u, SimpleClosedCurve.unitCircle u =
            (z - -(1 / 2)) / (r t : ℂ) := by
          set w := (z - -(1 / 2)) / (r t : ℂ) with hw
          have hwn : ‖w‖ = 1 := by
            rw [hw, norm_div, hz, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (lt_of_lt_of_le (by norm_num) (hrlo t)), div_self (hrne t)]
          refine ⟨arg w / (2 * Real.pi), ?_⟩
          have h := norm_mul_exp_arg_mul_I w
          rw [hwn, ofReal_one, one_mul] at h
          refine Eq.trans ?_ h
          show exp _ = exp _
          congr 1
          push_cast
          field_simp
        exact ⟨u, by dsimp only; rw [hu, mul_div_cancel₀ _ (ofReal_ne_zero.2 (hrne t))]; ring⟩
    rw [← hc, ← range_comp]
    rfl
  have hiso : (Γ 0).IsIsotopicRel (Γ 1) (P : Set M) := by
    refine ⟨Γ, ?_, fun t => ?_, rfl, rfl⟩
    · have hR : ContDiff ℝ ∞ fun q : ℝ × ℝ => (r q.1 : ℂ) := by
        have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => r q.1 :=
          contDiff_const.add (contDiff_const.mul
            (Real.smoothTransition.contDiff.comp contDiff_fst))
        exact ofRealCLM.contDiff.comp h
      have hU : ContDiff ℝ ∞ fun q : ℝ × ℝ => SimpleClosedCurve.unitCircle q.2 := by
        have h := (contMDiff_iff_contDiff.1
          SimpleClosedCurve.unitCircle.contMDiff_toFun).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ))
        exact h
      have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          (-(1 / 2) : ℂ) + (r q.1 : ℂ) * SimpleClosedCurve.unitCircle q.2 :=
        contDiff_const.add (hR.mul hU)
      have h := hψ.contMDiff.comp hf.contMDiff
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    · rw [hΓ, disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hP'
      rw [mem_sphere, dist_eq_norm] at hz
      have hz' := (chart_mem_iff hψ).1 hP'
      have h1 := hrlo t
      have h2 := hrhi t
      have h3 : Real.sqrt 5 / 2 < 3 / 2 := by nlinarith
      simp only [points, Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl | rfl <;> norm_num at hz <;> linarith
  obtain ⟨D, hD1, hD⟩ := hiso.exists_image_eq o P.finite_toSet.isClosed
  rw [hΓ, hΓ, show r 0 = 9 / 10 by simp [r], show r 1 = Real.sqrt 5 / 2 by simp [r],
    ← circleSet_eq] at hD
  have hDP : ∀ x ∈ P, (D : M ≃ₜ M) x = x := fun x hx => by
    obtain ⟨F, G, -, -, -, -, hF, -, h1⟩ := MappingClassGroup.mk_eq_one_iff.1 hD1
    rw [← h1, hF 1 x hx]
  have hpP : p ∈ P := by
    obtain ⟨q, hq, hPq⟩ := hψ.exists_infinity
    have hqp : q = p := by
      have : ({q}ᶜ : Set M) = {p}ᶜ := hq.symm.trans hr
      exact singleton_injective (compl_injective this)
    exact Finset.mem_coe.1 (hPq.symm.subset (hqp ▸ mem_insert _ _))
  refine ⟨fun z => (D : M ≃ₜ M) (ψ z), p, s, isPlaneChart_comp hψ D,
    isOrientationPreserving_comp hψ hor D, ?_, ?_, ?_, ?_⟩
  · rw [range_comp' (D : M ≃ₜ M) ψ, hr]
    refine (image_compl_eq (D : M ≃ₜ M).bijective).trans (congrArg compl ?_)
    rw [image_singleton, hDP p hpP]
  · dsimp only
    rw [hsp, hDP (ψ 0) (Finset.mem_coe.1 ((chart_mem_iff hψ).2 (by simp [points])))]
  · dsimp only
    rw [hDP _ (Finset.mem_coe.1 ((chart_mem_iff hψ).2 (by simp [points]))),
      hDP _ (Finset.mem_coe.1 ((chart_mem_iff hψ).2 (by simp [points])))]
    simpa using hsz (-1) (neg_ne_zero.2 one_ne_zero)
  · rw [← image_image (D : M ≃ₜ M) ψ, hD]
    exact hkeep

end Export.SphereFour

end
