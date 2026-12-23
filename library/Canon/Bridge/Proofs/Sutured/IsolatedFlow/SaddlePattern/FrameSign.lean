/-
The sign of the determinant of a differential between oriented three-manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positive frames along flows and in charts

Three tangent vectors at a point form a positive frame when their determinant in the preferred
chart, times the sign of the orientation there, is positive.  The maps of a flow carry positive
frames to positive frames, and so does a chart near a point at which it is positive.

## Main definitions

* `Canon.Sutured.frameVolume`

## Main results

* `Canon.Sutured.frameVolume_flow_pos_iff`
* `Canon.Sutured.eventually_frameVolume_chart`
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard orientation of the model space. -/
def stdOrientation : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation

/-- The determinant of three vectors in the standard basis. -/
def det3 : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det

/-- The standard determinant in coordinates. -/
theorem det3_apply (u v w : E3) : det3 ![u, v, w] =
    u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - v 0 * u 1 * w 2 + v 0 * u 2 * w 1
      + w 0 * u 1 * v 2 - w 0 * u 2 * v 1 := by
  simp [det3, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
  ring

/-- The standard determinant under a linear map. -/
theorem det3_map (L : E3 →L[ℝ] E3) (u v w : E3) :
    det3 ![L u, L v, L w] = L.det * det3 ![u, v, w] := by
  have h : ![L u, L v, L w] = (L : E3 →ₗ[ℝ] E3) ∘ ![u, v, w] := by
    ext i; fin_cases i <;> rfl
  rw [h, det3, Basis.det_comp]

variable {P M M' : Type*} [TopologicalSpace P]
  [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']

/-- The determinant of the differential, signed by the two orientations. -/
def signedDet (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M')
    (f : M → M') (x : M) : ℝ :=
  o'.sign stdOrientation (f x) * o.sign stdOrientation x *
    (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) f x).det

/-- The sign of the signed determinant is locally constant along a family of maps in whose
coordinates the differential varies continuously. -/
theorem eventually_signedDet_mul_pos (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M') {f : P → M → M'} {g : P → M} {p₀ : P}
    (hg : ContinuousAt g p₀) (hf : ContinuousAt (fun p => f p (g p)) p₀)
    (hd : ContinuousAt (inTangentCoordinates (𝓡 3) (𝓡 3) g (fun p => f p (g p))
      (fun p => mfderiv (𝓡 3) (𝓡 3) (f p) (g p)) p₀) p₀)
    (hne : (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) (f p₀) (g p₀)).det ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, 0 < signedDet o o' (f p) (g p) * signedDet o o' (f p₀) (g p₀) := by
  set x₀ := g p₀ with hx₀
  set y₀ := f p₀ x₀ with hy₀
  let D : P → E3 →L[ℝ] E3 := fun p => mfderiv (𝓡 3) (𝓡 3) (f p) (g p)
  let T : P → E3 →L[ℝ] E3 := inTangentCoordinates (𝓡 3) (𝓡 3) g (fun p => f p (g p)) D p₀
  have hev : ∀ᶠ p in 𝓝 p₀, g p ∈ (chartAt E3 x₀).source ∧ f p (g p) ∈ (chartAt E3 y₀).source :=
    (hg.eventually_mem (chart_source_mem_nhds E3 x₀)).and
      (hf.eventually_mem (chart_source_mem_nhds E3 y₀))
  have hT : ∀ᶠ p in 𝓝 p₀, (T p).det =
      (tangentCoordChange (𝓡 3) (f p (g p)) y₀ (f p (g p))).det * (D p).det *
        (tangentCoordChange (𝓡 3) x₀ (g p) (g p)).det := by
    filter_upwards [hev] with p hp
    have h := inTangentCoordinates_eq (I := 𝓡 3) (I' := 𝓡 3) g (fun p => f p (g p)) D hp.1 hp.2
    show (T p).det = _
    rw [show T p = _ from h]
    simp [ContinuousLinearMap.det, LinearMap.det_comp, mul_assoc]
    rfl
  have hT₀ : (T p₀).det = (D p₀).det := by
    have hM : tangentCoordChange (𝓡 3) x₀ x₀ x₀ = ContinuousLinearMap.id ℝ E3 :=
      ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x₀)
    have hM' : tangentCoordChange (𝓡 3) y₀ y₀ y₀ = ContinuousLinearMap.id ℝ E3 :=
      ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source y₀)
    rw [hT.self_of_nhds, ← hx₀, ← hy₀, hM, hM']
    simp [ContinuousLinearMap.det]
  have hcont : ContinuousAt (fun p => (T p).det * (T p₀).det) p₀ :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hd).mul continuousAt_const
  have hpos : 0 < (T p₀).det * (T p₀).det := mul_self_pos.2 (hT₀ ▸ hne)
  filter_upwards [hev, hT, hcont.eventually (eventually_gt_nhds hpos),
    hg.eventually (o.eventually_sign_mul_det_pos stdOrientation x₀),
    hf.eventually (o'.eventually_sign_mul_det_pos stdOrientation y₀)] with p hp hTp hTT hx hy
  rw [hTp, hT₀] at hTT
  have hinv := Manifold.det_tangentCoordChange_mul_det (I := 𝓡 3)
    (mem_chart_source E3 (g p)) hp.1
  set a := (tangentCoordChange (𝓡 3) (f p (g p)) y₀ (f p (g p))).det
  set b := (tangentCoordChange (𝓡 3) x₀ (g p) (g p)).det
  set b' := (tangentCoordChange (𝓡 3) (g p) x₀ (g p)).det
  have key : 0 < (signedDet o o' (f p) (g p) * signedDet o o' (f p₀) x₀) *
      (a * b * b') ^ 2 := by
    have h1 := mul_pos (mul_pos hy hx) hTT
    have e : (a * b * b') ^ 2 = a ^ 2 := by rw [mul_assoc, hinv, mul_one]
    rw [e]
    unfold signedDet
    show 0 < o'.sign stdOrientation (f p (g p)) * o.sign stdOrientation (g p) * (D p).det *
      (o'.sign stdOrientation y₀ * o.sign stdOrientation x₀ * (D p₀).det) * a ^ 2
    exact h1.trans_eq (by
      linear_combination (o'.sign stdOrientation (f p (g p)) * o'.sign stdOrientation y₀ *
        o.sign stdOrientation (g p) * o.sign stdOrientation x₀ *
        (D p).det * (D p₀).det * a ^ 2) * hinv)
  exact pos_of_mul_pos_left key (sq_nonneg _)

/-- The determinant of three tangent vectors, signed by the orientation. -/
def frameVolume (o : Manifold.Orientation (𝓡 3) M) (x : M) (u v w : E3) : ℝ :=
  o.sign stdOrientation x * det3 ![u, v, w]

/-- The volume of a frame is linear in its middle vector. -/
theorem frameVolume_add_smul (o : Manifold.Orientation (𝓡 3) M) (x : M) (a b : ℝ)
    (u v v' w : E3) : frameVolume o x u (a • v + b • v') w =
      a * frameVolume o x u v w + b * frameVolume o x u v' w := by
  simp only [frameVolume, det3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Under the differential of a map the volume of a frame is multiplied by the signed
determinant. -/
theorem frameVolume_map (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M')
    (f : M → M') (x : M) (u v w : E3) :
    let L : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) f x
    frameVolume o' (f x) (L u) (L v) (L w) = signedDet o o' f x * frameVolume o x u v w := by
  intro L
  have hs : o.sign stdOrientation x * o.sign stdOrientation x = 1 := by
    rw [Manifold.Orientation.sign]; split_ifs <;> norm_num
  simp only [frameVolume, det3_map, signedDet]
  linear_combination -(o'.sign stdOrientation (f x) * L.det * det3 ![u, v, w]) * hs

/-- An invertible differential has a non-zero determinant. -/
theorem det_ne_zero_of_bijective {L : E3 →L[ℝ] E3} (hL : Function.Bijective L) : L.det ≠ 0 := by
  let A : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofBijective (L : E3 →ₗ[ℝ] E3) hL
  exact A.isUnit_det'.ne_zero

variable {X : M → E3} {φ : ℝ → M → M}

/-- **The maps of a flow carry positive frames to positive frames.** -/
theorem frameVolume_flow_pos_iff (o : Manifold.Orientation (𝓡 3) M) (hφ : IsFlowOf φ X) (t : ℝ)
    (x : M) (u v w : E3) :
    let L : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) (φ t) x
    0 < frameVolume o (φ t x) (L u) (L v) (L w) ↔ 0 < frameVolume o x u v w := by
  intro L
  set F : ℝ → ℝ := fun r => signedDet o o (φ r) x
  have hd : ∀ r y, MDifferentiableAt (𝓡 3) (𝓡 3) (φ r) y := fun r y =>
    ((hφ.contMDiff.comp ((contMDiff_const (c := r)).prodMk contMDiff_id)) y).mdifferentiableAt
      (by simp)
  have hF : ∀ r, (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) (φ r) x).det ≠ 0 := by
    intro r
    refine det_ne_zero_of_bijective ?_
    have key : ∀ (a b : M → M) (p : M), MDifferentiableAt (𝓡 3) (𝓡 3) b p →
        MDifferentiableAt (𝓡 3) (𝓡 3) a (b p) → (a ∘ b) = id →
        Function.Injective (mfderiv (𝓡 3) (𝓡 3) b p) := by
      intro a b p hb ha hab v v' hv
      have h1 := mfderiv_comp p ha hb
      rw [hab, mfderiv_id] at h1
      have h2 : ∀ z, z = mfderiv (𝓡 3) (𝓡 3) a (b p) (mfderiv (𝓡 3) (𝓡 3) b p z) :=
        fun z => DFunLike.congr_fun h1 z
      rw [h2 v, h2 v', hv]
    have hinj := key (φ (-r)) (φ r) x (hd r x) (hd (-r) _)
      (funext fun y => by simp [← hφ.map_add, hφ.map_zero])
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) (φ r) x) : E3 →ₗ[ℝ] E3))).1 hinj⟩
  have hloc : ∀ r₀, ∀ᶠ r in 𝓝 r₀, 0 < F r * F r₀ := fun r₀ => by
    refine eventually_signedDet_mul_pos o o (g := fun _ => x) continuousAt_const
      ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt) ?_ (hF r₀)
    exact (ContMDiffAt.mfderiv (m := 0) φ (fun _ => x) (hφ.contMDiff.contMDiffAt
      (x := (r₀, x))) contMDiffAt_const (by simp)).continuousAt
  have hclopen : IsClopen {r | 0 < F r * F 0} := by
    refine ⟨isOpen_compl_iff.1 ?_, ?_⟩ <;> rw [isOpen_iff_mem_nhds] <;> intro r hr <;>
      filter_upwards [hloc r] with r' hr'
    · intro h
      exact hr (show 0 < F r * F 0 by
        nlinarith [mul_pos hr' h, mul_self_nonneg (F r'), mul_self_nonneg (F r)])
    · show 0 < F r' * F 0
      nlinarith [mul_pos hr' (show 0 < F r * F 0 from hr), mul_self_nonneg (F r'),
        mul_self_nonneg (F r)]
  have h0 : F 0 = 1 := by
    have hid : φ 0 = id := funext hφ.map_zero
    show signedDet o o (φ 0) x = 1
    have hL : (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) (id : M → M) x).det = 1 := by
      rw [show (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) (id : M → M) x) =
        ContinuousLinearMap.id ℝ E3 from mfderiv_id]
      exact LinearMap.det_id
    rw [hid]
    show o.sign stdOrientation x * o.sign stdOrientation x * _ = (1 : ℝ)
    rw [hL, mul_one, Manifold.Orientation.sign]
    split_ifs <;> norm_num
  have hpos : 0 < F t := by
    have : t ∈ {r | 0 < F r * F 0} := by
      rw [(isClopen_iff.1 hclopen).resolve_left fun h => by
        have : (0 : ℝ) ∈ {r | 0 < F r * F 0} := by simp [h0]
        rw [h] at this
        exact this]
      trivial
    simpa [h0] using this
  rw [frameVolume_map o o (φ t) x u v w]
  exact mul_pos_iff_of_pos_left hpos

/-- **Positive frames in a chart.**  If the coordinate frame of a chart is positive at a point, a
frame at a nearby point is positive iff its coordinates have positive determinant. -/
theorem eventually_frameVolume_chart (o : Manifold.Orientation (𝓡 3) M)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {p : M}
    (hp : p ∈ e.source)
    (hb : ∃ b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) p),
      (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
      b.orientation = o.toFun p) :
    ∀ᶠ x in 𝓝 p, ∀ u v w : E3,
      let L : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) e x
      0 < frameVolume o x u v w ↔ 0 < det3 ![L u, L v, L w] := by
  obtain ⟨b, hbe, hbo⟩ := hb
  set oE : Manifold.Orientation (𝓡 3) E3 := Manifold.Orientation.ofModel (𝓡 3) stdOrientation
  have hsE : ∀ y, oE.sign stdOrientation y = 1 := fun y => Manifold.Orientation.sign_of_eq rfl
  set D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) e p
  have hDb : Function.Bijective D := (MorseDynamics.mdifferentiable_chart he).mfderiv_bijective hp
  have hne := det_ne_zero_of_bijective hDb
  let A : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofBijective (D : E3 →ₗ[ℝ] E3) hDb
  let b₀ : Basis (Fin (finrank ℝ E3)) ℝ E3 := b
  have hmap : b₀.map A = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm) :=
    Basis.eq_of_apply_eq fun k => by
      rw [Basis.map_apply, Basis.reindex_apply]
      refine (hbe k).trans ?_
      simp
      rfl
  have hcard : Fintype.card (Fin (finrank ℝ E3)) = finrank ℝ E3 := by simp
  have hor : _root_.Orientation.map _ A (o.toFun p) = stdOrientation := by
    rw [← hbo]
    show _root_.Orientation.map _ A b₀.orientation = _
    rw [← Basis.orientation_map, hmap]
    rfl
  have hdet : LinearMap.det (A : E3 →ₗ[ℝ] E3) = D.det := rfl
  have hpp : 0 < signedDet o oE e p := by
    show 0 < oE.sign stdOrientation (e p) * o.sign stdOrientation p * D.det
    rw [hsE, one_mul, ← hdet]
    by_cases h1 : @Eq (_root_.Orientation ℝ E3 (Fin (finrank ℝ E3))) (o.toFun p) stdOrientation
    · rw [Manifold.Orientation.sign_of_eq h1, one_mul]
      exact (_root_.Orientation.map_eq_iff_det_pos _ A hcard).1 (h1 ▸ hor)
    · rw [Manifold.Orientation.sign_of_ne h1, neg_one_mul, neg_pos]
      have h2 : o.toFun p = -stdOrientation :=
        (_root_.Orientation.eq_or_eq_neg _ _ hcard).resolve_left h1
      refine (_root_.Orientation.map_eq_neg_iff_det_neg stdOrientation A hcard).1 ?_
      rw [h2] at hor
      erw [_root_.Orientation.map_neg] at hor
      exact neg_injective (hor.trans (neg_neg stdOrientation).symm)
  have hec : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e p :=
    (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hp)
  filter_upwards [eventually_signedDet_mul_pos o oE (f := fun _ => e) (g := id) continuousAt_id
    hec.continuousAt (hec.mfderiv_const (m := 0) (by simp)).continuousAt hne] with x hx
  intro u v w L
  have h := frameVolume_map o oE e x u v w
  simp only [frameVolume, hsE, one_mul] at h
  rw [h]
  exact (mul_pos_iff_of_pos_left (pos_of_mul_pos_left hx hpp.le)).symm

end Canon.Sutured

end
