/-
A picture that continues across a wall into a tube: place and angle go opposite ways.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.AngleSense.Tube
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Across the wall of a tube

In positive coordinates of a three-manifold let the second point out of a part pictured in the
sphere, and let the picture take the wall to the rim of a tube, the place a function of the first
coordinate and the angle a function of the third plus one of the first.  Continued across the wall
by shrinking the radius, the picture is injective, so preserves orientation on both sides; inside
the tube it is, up to positive coordinates, the product of the place, the reversed second
coordinate and the angle.  So the place falls exactly when the angle rises.

## Main results

* `Canon.CraneYetter.strictAntiOn_iff_strictMonoOn_of_tube`
-/

open Set Metric Filter Topology Function Module
open scoped Manifold

noncomputable section

namespace Canon.CraneYetter

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The box of three intervals, the middle one about zero. -/
def wallBox (I J : Set ℝ) (η : ℝ) : Set R3 :=
  {u | u 0 ∈ I ∧ u 1 ∈ Ioo (-η) η ∧ u 2 ∈ J}

/-- The box is open. -/
theorem isOpen_wallBox {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (η : ℝ) :
    IsOpen (wallBox I J η) :=
  (hI.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
      (hJ.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))

/-- The box is convex. -/
theorem convex_wallBox {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J) (η : ℝ) :
    Convex ℝ (wallBox I J η) :=
  (hI.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap).inter
    (((convex_Ioo (-η) η).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap).inter
      (hJ.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap))

/-- Place, reversed second coordinate and angle. -/
def wallMap (s θ β : ℝ → ℝ) (u : R3) : R3 :=
  !₂[s (u 0), -u 1, θ (u 2) + β (u 0)]

/-- The product is continuous on the box. -/
theorem continuousOn_wallMap {s θ β : ℝ → ℝ} {I J : Set ℝ} {η : ℝ} (hs : ContinuousOn s I)
    (hθ : ContinuousOn θ J) (hβ : ContinuousOn β I) :
    ContinuousOn (wallMap s θ β) (wallBox I J η) := by
  have h0 : ContinuousOn (fun u : R3 => u 0) (wallBox I J η) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn
  have h2 : ContinuousOn (fun u : R3 => u 2) (wallBox I J η) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · simpa [Function.comp_def] using hs.comp h0 fun u hu => hu.1
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.neg).continuousOn
  · simpa [Function.comp_def, Pi.add_def] using
      (hθ.comp h2 fun u hu => hu.2.2).add (hβ.comp h0 fun u hu => hu.1)

/-- With signs on the axes the product preserves orientation when the place and the angle, signed,
rise and the three signs multiply to minus one. -/
theorem preservingAt_wallMap_comp {s θ β : ℝ → ℝ} {I J : Set ℝ} {η : ℝ} (hI : IsOpen I)
    (hJ : IsOpen J) (hs : ContinuousOn s I) (hθ : ContinuousOn θ J) (hβ : ContinuousOn β I)
    (hsm : StrictMonoOn s I) (hθm : StrictMonoOn θ J) {a c : ℝ} (ha : a = 1 ∨ a = -1)
    (hc : c = 1 ∨ c = -1) {p : R3} (hp : p ∈ wallBox I J η) :
    (a * c = -1 → IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (standardOrientation 3)
      (wallMap (fun x => a * s x) (fun x => c * θ x) fun x => c * β x) p) ∧
    (a * c = 1 → IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (-standardOrientation 3)
      (wallMap (fun x => a * s x) (fun x => c * θ x) fun x => c * β x) p) := by
  set U := wallBox I J η
  have hU : IsOpen U := isOpen_wallBox hI hJ η
  set f : R3 → R3 := fun u => !₂[s (u 0), u 1, θ (u 2) + β (u 0)]
  set L : R3 →L[ℝ] R3 := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm :
      (Fin 3 → ℝ) →L[ℝ] R3).comp (ContinuousLinearMap.pi fun i =>
        (![a, -1, c] i) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ))
  have hL : ∀ u, L u = !₂[a * u 0, -u 1, c * u 2] := fun u => by
    ext i
    fin_cases i <;> simp [L]
  have hfc : ContinuousOn f U := by
    have h := continuousOn_wallMap (η := η) hs hθ hβ
    refine ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_))
    have hi : ∀ k, ContinuousOn (fun u => wallMap s θ β u k) U := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn h
    fin_cases i
    · simpa [wallMap] using hi 0
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousOn
    · simpa [wallMap] using hi 2
  have hfi : InjOn f U := fun v hv w hw e => by
    have e0 := congrArg (fun x : R3 => x 0) e
    have e1 := congrArg (fun x : R3 => x 1) e
    have e2 := congrArg (fun x : R3 => x 2) e
    simp [f] at e0 e1 e2
    have h0 := hsm.injOn hv.1 hw.1 e0
    have h2 := hθm.injOn hv.2.2 hw.2.2 (by rw [h0] at e2; linarith)
    ext i
    fin_cases i <;> assumption
  have hdeg : _root_.IsOrientationPreservingAt f p := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
    refine isOrientationPreservingAt_of_segment hε (hfc.mono hεU) fun t ht y hy h => hy.2 ?_
    have e : ∀ i, (1 - t) * (f y i - f p i) + t * (y i - p i) = 0 := fun i => by
      simpa using congrArg (fun x : R3 => x i) h
    have hmono : ∀ {g : ℝ → ℝ} {S : Set ℝ}, StrictMonoOn g S → ∀ {x z : ℝ}, x ∈ S → z ∈ S →
        (1 - t) * (g x - g z) + t * (x - z) = 0 → x = z := by
      intro g S hg x z hx hz h0
      rcases lt_trichotomy x z with hlt | rfl | hlt
      · have h1 := hg hx hz hlt
        rcases ht.1.eq_or_lt with rfl | ht'
        · simp at h0; linarith
        · nlinarith [mul_pos ht' (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 h1).le]
      · rfl
      · have h1 := hg hz hx hlt
        rcases ht.1.eq_or_lt with rfl | ht'
        · simp at h0; linarith
        · nlinarith [mul_pos ht' (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 h1).le]
    have hyU := hεU hy.1
    have h0 : y 0 = p 0 := hmono hsm hyU.1 hp.1 (by simpa [f] using e 0)
    have h1 : y 1 = p 1 := by
      have := e 1
      simp [f] at this
      linarith
    have h2 : y 2 = p 2 := hmono hθm hyU.2.2 hp.2.2 (by
      have := e 2
      simp [f, h0] at this
      linarith)
    show y = p
    ext i
    fin_cases i <;> assumption
  have hf : IsTopologicallyOrientationPreservingAt (standardOrientation 3) (standardOrientation 3)
      f p :=
    ⟨ContinuousLinearEquiv.refl ℝ _, preservesOrientation_id _, by
      simpa [chartAt_self_eq] using Bridge.otherPreservingAt_of_preservingAt hdeg⟩
  have hdet : LinearMap.det L.toLinearMap = -(a * c) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hL]
  have hLi : Injective L := fun v w e => by
    rw [hL, hL] at e
    have e0 := congrArg (fun x : R3 => x 0) e
    have e1 := congrArg (fun x : R3 => x 1) e
    have e2 := congrArg (fun x : R3 => x 2) e
    simp at e0 e1 e2
    ext i
    fin_cases i
    · rcases ha with rfl | rfl <;> simpa using e0
    · exact e1
    · rcases hc with rfl | rfl <;> simpa using e2
  have hcomp : ∀ {o' : ManifoldOrientation (𝓡 3) R3},
      IsTopologicallyOrientationPreservingAt (standardOrientation 3) o' L (f p) →
        IsTopologicallyOrientationPreservingAt (standardOrientation 3) o'
          (wallMap (fun x => a * s x) (fun x => c * θ x) fun x => c * β x) p := fun hLp =>
    ((isTopologicallyOrientationPreservingAt_comp_iff hU hp hfc hfi isOpen_univ (mem_univ _)
      L.continuous.continuousOn hLi.injOn hf).2 hLp).congr
        (Eventually.of_forall fun u => by
          rw [comp_apply, hL]
          ext i
          fin_cases i <;> simp [f, wallMap, mul_add])
  have hd : HasFDerivAt L L (f p) := L.hasFDerivAt
  refine ⟨fun hac => hcomp ?_, fun hac => hcomp ?_⟩ <;>
    refine isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ _)
      L.continuous.continuousOn hLi.injOn hd.differentiableAt.mdifferentiableAt ?_ <;>
    rw [show differential (𝓡 3) (𝓡 3) L (f p) = L from hd.hasMFDerivAt.mfderiv]
  · exact (preservesOrientation_self_iff_det_pos _ _).2 (by rw [hdet, hac]; norm_num)
  · refine (preservesOrientation_or_neg ?_ _ _).resolve_left fun h => ?_
    · exact (Module.End.isUnit_iff _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (by rw [hdet, hac]; norm_num))
    · have := (preservesOrientation_self_iff_det_pos L.toLinearMap _).1 h
      rw [hdet, hac] at this
      norm_num at this

variable {Y : ClosedOrientedManifold 3} {B : BlockArcs} {j : Fin 10} {R : Set Y.carrier}
  {F : Y.carrier → SphereThree} {ψ : R3 → Y.carrier} {a a' c c' η : ℝ} {s θ β : ℝ → ℝ}

/-- **The sense of the angle at a tube.** -/
theorem strictAntiOn_iff_strictMonoOn_of_tube (hF : ContinuousOn F R)
    (hFi : InjOn F R)
    (hpos : ∀ y ∈ interior R, IsTopologicallyOrientationPreservingAt Y.orientation
      orientedSphereThree.orientation F y)
    (ha : a < a') (hc : c < c') (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hψc : ContinuousOn ψ (wallBox (Ioo a a') (Ioo c c') η))
    (hψi : InjOn ψ (wallBox (Ioo a a') (Ioo c c') η))
    (hψ : ∀ u ∈ wallBox (Ioo a a') (Ioo c c') η,
      IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation ψ u)
    (hψR : ∀ u ∈ wallBox (Ioo a a') (Ioo c c') η, ψ u ∈ R ↔ u 1 ≤ 0)
    (hs : ContinuousOn s (Ioo a a')) (hsi : InjOn s (Ioo a a'))
    (hsI : MapsTo s (Ioo a a') (Icc 0 1))
    (hθ : ContinuousOn θ (Ioo c c')) (hθi : InjOn (fun x => Circle.exp (θ x)) (Ioo c c'))
    (hβ : ContinuousOn β (Ioo a a'))
    (hrim : ∀ u ∈ wallBox (Ioo a a') (Ioo c c') η, u 1 = 0 → F (ψ u) = toSphereThree
      (ribbonTube (B.arc j) (s (u 0), (Circle.exp (θ (u 2) + β (u 0)) : ℂ))))
    (hout : ∀ y ∈ R, ∀ x ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ < 1 →
      F y ≠ toSphereThree (ribbonTube (B.arc j) (x, z))) :
    StrictAntiOn s (Ioo a a') ↔ StrictMonoOn θ (Ioo c c') := by
  set U := wallBox (Ioo a a') (Ioo c c') η
  have hU : IsOpen U := isOpen_wallBox isOpen_Ioo isOpen_Ioo η
  have hUc : IsPreconnected U :=
    (convex_wallBox (convex_Ioo a a') (convex_Ioo c c') η).isPreconnected
  set A : Set R3 := {u | u 1 ≤ 0}
  set A' : Set R3 := {u | 0 ≤ u 1}
  have hA : IsClosed A :=
    isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const
  have hA' : IsClosed A' :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  set M := wallMap s θ β
  set T : R3 → SphereThree := fun v => toSphereThree (tubeSpace B j (tubePolar v))
  set g := T ∘ M
  set f := F ∘ ψ
  have hMc : ContinuousOn M U := continuousOn_wallMap hs hθ hβ
  have hTc : Continuous T :=
    (continuous_toSphereThree.comp (continuous_tubeSpace B j)).comp continuous_tubePolar
  have hTeq : ∀ u, g u = toSphereThree (ribbonTube (B.arc j)
      (s (u 0), ((1 - u 1 : ℝ) : ℂ) * Circle.exp (θ (u 2) + β (u 0)))) := fun u => by
    simp only [g, comp_apply, T, tubeSpace, M, wallMap]
    congr 3
    rw [Circle.coe_exp]
    apply Complex.ext <;>
        simp [tubePolar, sub_eq_add_neg, Complex.exp_re, Complex.exp_im]
  have hnorm : ∀ u : R3, ‖((1 - u 1 : ℝ) : ℂ) * Circle.exp (θ (u 2) + β (u 0))‖ = |1 - u 1| :=
    fun u => by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hgi : InjOn g U := fun v hv w hw e => by
    rw [hTeq, hTeq] at e
    have hb : ∀ u ∈ U, 0 < 1 - u 1 ∧ 1 - u 1 ≤ 3 / 2 := fun u hu =>
      ⟨by linarith [hu.2.1.2], by linarith [hu.2.1.1]⟩
    obtain ⟨-, h⟩ := B.ribbonTube_inj j j _ _
      (by rw [hnorm, abs_of_pos (hb v hv).1]; exact (hb v hv).2)
      (by rw [hnorm, abs_of_pos (hb w hw).1]; exact (hb w hw).2) (toSphereThree_injective e)
    obtain ⟨h0, hz⟩ := Prod.ext_iff.1 h
    have h0' := hsi hv.1 hw.1 h0
    have h1 : v 1 = w 1 := by
      have := congrArg norm hz
      simp only [hnorm, abs_of_pos (hb v hv).1, abs_of_pos (hb w hw).1] at this
      linarith
    simp only [h1, h0', Circle.exp_add, Circle.coe_mul] at hz
    have hne : ((1 - w 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hb w hw).1.ne'
    have h2 : Circle.exp (θ (v 2)) = Circle.exp (θ (w 2)) :=
      Subtype.ext (mul_right_cancel₀ (Circle.coe_ne_zero _) (mul_left_cancel₀ hne hz))
    have h2' := hθi hv.2.2 hw.2.2 h2
    ext i
    fin_cases i <;> assumption
  have hψint : ∀ u ∈ U, u 1 < 0 → ψ u ∈ interior R := fun u hu h1 => by
    have ho : IsOpen (U ∩ {u | u 1 < 0}) := hU.inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const)
    refine mem_interior.2 ⟨ψ '' (U ∩ {u | u 1 < 0}), ?_, isOpen_image_of_injOn_of_chartedSpace
      finrank_euclideanSpace_fin ho (hψc.mono inter_subset_left) (hψi.mono inter_subset_left),
      ⟨u, ⟨hu, h1⟩, rfl⟩⟩
    rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
    exact (hψR v hv).2 hv1.le
  have hfc : ContinuousOn f (A ∩ U) :=
    hF.comp (hψc.mono inter_subset_right) fun u hu => (hψR u hu.2).2 hu.1
  have hfi : InjOn f (A ∩ U) := fun v hv w hw e =>
    hψi hv.2 hw.2 (hFi ((hψR v hv.2).2 hv.1) ((hψR w hw.2).2 hw.1) e)
  have hwall : ∀ u ∈ U, u 1 = 0 → f u = g u := fun u hu h1 => by
    rw [hTeq, h1]
    simpa [f] using hrim u hu h1
  have hne : ∀ x ∈ A ∩ U, ∀ y ∈ A' ∩ U, f x = g y → x = y := fun x hx y hy e => by
    rcases (show (0 : ℝ) ≤ y 1 from hy.1).eq_or_lt with h | h
    · exact hfi hx ⟨h.symm.le, hy.2⟩ (e.trans (hwall y hy.2 h.symm).symm)
    · rw [hTeq] at e
      refine absurd e (hout _ ((hψR x hx.2).2 hx.1) _ (hsI hy.2.1) _ ?_)
      rw [hnorm, abs_of_pos (by linarith [hy.2.2.1.2])]
      linarith
  obtain ⟨u₀, hu₀⟩ : ∃ x, x ∈ Ioo a a' := nonempty_Ioo.2 ha
  obtain ⟨w₀, hw₀⟩ : ∃ x, x ∈ Ioo c c' := nonempty_Ioo.2 hc
  set p : R3 := !₂[u₀, -(η / 2), w₀]
  set q : R3 := !₂[u₀, η / 2, w₀]
  have hp : p ∈ U := ⟨by simpa [p] using hu₀,
    by simp [p]; constructor <;> linarith, by simpa [p] using hw₀⟩
  have hq : q ∈ U := ⟨by simpa [q] using hu₀,
    by simp [q]; constructor <;> linarith, by simpa [q] using hw₀⟩
  have hp1 : p 1 < 0 := by simp [p]; linarith
  have hq1 : 0 < q 1 := by simp [q]; linarith
  have hfp : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      orientedSphereThree.orientation f p :=
    (isTopologicallyOrientationPreservingAt_comp_iff
      (hU.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const))
      ⟨hp, hp1⟩ (hψc.mono inter_subset_left) (hψi.mono inter_subset_left) isOpen_interior
      (hψint p hp hp1) (hF.mono interior_subset) (hFi.mono interior_subset) (hψ p hp)).2
        (hpos _ (hψint p hp hp1))
  have hgq : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (ManifoldOrientation.sphere 3) g q := by
    refine (isTopologicallyOrientationPreservingAt_iff_of_glue hU hUc hA hA'
      (fun u _ => le_total (u 1) 0) hfc (hTc.comp_continuousOn (hMc.mono inter_subset_right))
      hfi (hgi.mono inter_subset_right)
      (fun u hu => hwall u hu.2 (le_antisymm hu.1.1 hu.1.2)) hne ⟨?_, hp⟩ ⟨?_, hq⟩).1 hfp
    · exact interior_maximal (s := A) (t := {u : R3 | u 1 < 0}) (fun u (hu : u 1 < 0) => hu.le)
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const) hp1
    · exact interior_maximal (s := A') (t := {u : R3 | 0 < u 1}) (fun u (hu : 0 < u 1) => hu.le)
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous) hq1
  -- so the product preserves orientation inside the tube
  have hMi : InjOn M U := fun v hv w hw e => hgi hv hw (congrArg T e)
  have hMq : M q 1 ∈ Ioo (-1 : ℝ) (1 / 2) := by
    simp [M, wallMap, q]
    constructor <;> linarith
  have hMpos : ¬IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (-standardOrientation 3) M q := fun hrev => by
    set V : Set R3 := M '' U
    have hV : IsOpen V :=
      isOpen_image_of_injOn_of_chartedSpace finrank_euclideanSpace_fin hU hMc hMi
    have hTi : InjOn T V := by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ e
      rw [hgi hv hw e]
    have h := (isTopologicallyOrientationPreservingAt_comp_iff hU hq hMc hMi hV
      (mem_image_of_mem M hq) hTc.continuousOn hTi hrev).2
        (preservingAt_tubeCoord B j hMq).neg
    have h' := h.neg
    rw [neg_neg] at h'
    exact hgq.not_neg_left
      ((hTc.comp_continuousOn hMc).continuousAt (hU.mem_nhds hq)) h'
  have hθi' : InjOn θ (Ioo c c') := fun x hx y hy e =>
    hθi hx hy (congrArg (fun r : ℝ => Circle.exp r) e)
  have key : ∀ {σ τ : ℝ → ℝ}, ContinuousOn σ (Ioo a a') → ContinuousOn τ (Ioo c c') →
      StrictMonoOn σ (Ioo a a') → StrictMonoOn τ (Ioo c c') →
      ∀ {e e' : ℝ}, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) → (∀ x, s x = e * σ x) →
        (∀ x, θ x = e' * τ x) → e * e' ≠ 1 := by
    intro σ τ hσc hτc hσ hτ e e' he he' hse hθe hee
    refine hMpos ?_
    have hb : (fun x => e' * (e' * β x)) = β := funext fun x => by
      rcases he' with rfl | rfl <;> simp
    have h := (preservingAt_wallMap_comp (β := fun x => e' * β x) isOpen_Ioo isOpen_Ioo hσc hτc
      (continuousOn_const.mul hβ) hσ hτ he he' hq).2 hee
    rw [hb, show (fun x => e * σ x) = s from (funext hse).symm,
      show (fun x => e' * τ x) = θ from (funext hθe).symm] at h
    exact h
  rcases hs.strictMonoOn_of_injOn_Ioo ha hsi with hm | hm <;>
    rcases hθ.strictMonoOn_of_injOn_Ioo hc hθi' with hm' | hm'
  · exact absurd (by norm_num) (key hs hθ hm hm' (.inl rfl) (.inl rfl) (fun x => (one_mul _).symm)
      fun x => (one_mul _).symm)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, hxy⟩ := (show ∃ x ∈ Ioo a a', u₀ < x from
        ⟨(u₀ + a') / 2, ⟨by linarith [hu₀.1, hu₀.2], by linarith [hu₀.2]⟩, by linarith [hu₀.2]⟩)
      linarith [hm hu₀ hx hxy, h hu₀ hx hxy]
    · obtain ⟨x, hx, hxy⟩ := (show ∃ x ∈ Ioo c c', w₀ < x from
        ⟨(w₀ + c') / 2, ⟨by linarith [hw₀.1, hw₀.2], by linarith [hw₀.2]⟩, by linarith [hw₀.2]⟩)
      linarith [hm' hw₀ hx hxy, h hw₀ hx hxy]
  · exact ⟨fun _ => hm', fun _ => hm⟩
  · exact absurd (by norm_num) (key (σ := fun x => -s x) (τ := fun x => -θ x) hs.neg hθ.neg
      (fun x hx y hy h => neg_lt_neg (hm hx hy h)) (fun x hx y hy h => neg_lt_neg (hm' hx hy h))
      (.inr rfl) (.inr rfl) (fun x => by simp) fun x => by simp)

end Canon.CraneYetter
