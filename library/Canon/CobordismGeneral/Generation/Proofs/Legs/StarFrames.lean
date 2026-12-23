import Canon.CobordismGeneral.Generation.Proofs.Analysis.AxisBlow
import Canon.Lemmas.CobordismGeneral.Sites.FrameCoords

/-!
# Frames carried along the shrink across an axis

A map of coordinates about an axis into a Euclidean space, in which one time is the coordinate of
the axis, has at each point a tangent vector with time one which differs from the velocity of the
axis by a vector orthogonal to the tangent vectors with time zero.  There is only one, its
coordinates are smooth along fibres and are those of the axis on the axis.
Its difference from the value on the axis, divided by the scale, turns frames at the scaled
points into frames of the shrunk coordinates, continuously through scale zero.

## Main definitions

* `CobordismGeneral.Generation.axisVector`: the coordinates of that tangent vector.
* `CobordismGeneral.Generation.blowFrame`: the frames of the shrunk coordinates.

## Main results

* `CobordismGeneral.Generation.eq_axisVector`: what determines it.
* `CobordismGeneral.Generation.isSmoothAlongFibres_axisVector`, `axisVector_single`.
* `CobordismGeneral.Generation.continuousOn_blowFrame`, `linearIndependent_blowFrame`,
  `axisScale_blowFrame`.
-/

open Canon.Bordism Set Filter Matrix
open CobordismLow.Sites (dotMap dotMap_apply dotMap_comm dotMap_self_pos continuous_dotMap)
open CobordismGeneral.Sites (dotGram frameCoords frameCoords_apply isUnit_det_dotGram)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {d N n m : ℕ}

section Frames

/-- A determinant of entries smooth in a point is smooth. -/
private theorem contDiff_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin d) (Fin d) ℝ} (h : ∀ i j, ContDiff ℝ ∞ fun z ↦ A z i j) :
    ContDiff ℝ ∞ fun z ↦ (A z).det := by
  simp only [det_apply']
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ h _ _)

/-- The coordinates in independent vectors are smooth in the vectors and in the point. -/
theorem contDiffOn_frameCoords :
    ContDiffOn ℝ ∞ (fun z : (Fin d → (Fin N → ℝ) × (Fin n → ℝ)) × ((Fin N → ℝ) × (Fin n → ℝ)) ↦
      frameCoords z.1 z.2) {z | (dotGram z.1).det ≠ 0} := by
  let E := (Fin d → (Fin N → ℝ) × (Fin n → ℝ)) × ((Fin N → ℝ) × (Fin n → ℝ))
  have hd : ContDiff ℝ ∞ fun a : (Fin N → ℝ) × (Fin n → ℝ) ↦ dotMap a :=
    ({ toFun := dotMap
       map_add' := fun a b ↦ ContinuousLinearMap.ext fun e ↦ by
        simp [dotMap_comm _ e]
       map_smul' := fun (r : ℝ) a ↦ ContinuousLinearMap.ext fun e ↦ by
        simp [dotMap_comm _ e] } :
      ((Fin N → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ
      ).toContinuousLinearMap.contDiff
  have hv : ∀ i, ContDiff ℝ ∞ fun z : E ↦ z.1 i := fun i ↦
    (contDiff_apply ℝ ((Fin N → ℝ) × (Fin n → ℝ)) i).comp contDiff_fst
  have hG : ∀ i j, ContDiff ℝ ∞ fun z : E ↦ dotGram z.1 i j := fun i j ↦
    (hd.comp (hv i)).clm_apply (hv j)
  have hA : ∀ i j, ContDiff ℝ ∞ fun z : E ↦ (dotGram z.1).adjugate i j := fun i j ↦ by
    simp only [adjugate_apply]
    refine contDiff_det fun a b ↦ ?_
    simp only [updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact hG a b
  refine contDiffOn_pi.2 fun i ↦ ContDiffOn.congr ?_ (f := fun z ↦ (dotGram z.1).det⁻¹ *
    ∑ j, (dotGram z.1).adjugate i j * dotMap (z.1 j) z.2) fun z hz ↦ ?_
  · exact ((contDiff_det hG).contDiffOn.inv fun z hz ↦ hz).mul (ContDiff.sum fun j _ ↦
      (hA i j).mul ((hd.comp (hv j)).clm_apply contDiff_snd)).contDiffOn
  · rw [frameCoords_apply, inv_def, Ring.inverse_eq_inv', smul_mulVec]
    rfl

/-- The difference of a point and its coordinates in independent vectors is orthogonal to their
combinations. -/
theorem dotMap_sum_frameCoords {v : Fin d → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : LinearIndependent ℝ v) (e : (Fin N → ℝ) × (Fin n → ℝ)) (i : Fin d) :
    dotMap (v i) (∑ j, frameCoords v e j • v j) = dotMap (v i) e := by
  have he : dotMap (v i) (∑ j, frameCoords v e j • v j) =
      (dotGram v *ᵥ frameCoords v e) i := by
    simp [dotGram, mulVec, dotProduct, mul_comm]
  rw [he, frameCoords_apply, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_dotGram h), one_mulVec]

end Frames

variable {P : Type} (p : Fin d) (x : Fin n)
  (φ : Coord d × P → (Fin N → ℝ) × (Fin n → ℝ))

/-- The images of the coordinate vectors. -/
def pushBasis (q : Coord d × P) (i : Fin d) : (Fin N → ℝ) × (Fin n → ℝ) :=
  fibreDeriv φ q (Pi.single i 1)

/-- The velocity of the axis under a point. -/
def axisPush (q : Coord d × P) : (Fin N → ℝ) × (Fin n → ℝ) :=
  fibreDeriv φ (Pi.single p (q.1 p), q.2) (Pi.single p 1)

/-- The coordinates of the tangent vector with time `x` one which differs from the velocity of
the axis by a vector orthogonal to the tangent vectors with time zero: the projection of the
velocity moved along the gradient of the time. -/
def axisVector (q : Coord d × P) : Coord d :=
  let g := frameCoords (pushBasis φ q) (0, Pi.single x 1)
  let a := frameCoords (pushBasis φ q) (axisPush p φ q)
  a + ((1 - a p) / g p) • g

variable {φ} {dom : Set (Coord d × P)} {q : Coord d × P}

/-- The derivative is the combination of the images of the coordinate vectors. -/
theorem fibreDeriv_eq_sum (c : Coord d) :
    fibreDeriv φ q c = ∑ i, c i • pushBasis φ q i := by
  conv_lhs => rw [pi_eq_sum_univ' c, map_sum]
  simp only [map_smul]
  rfl

/-- Where the axis vector is defined: at a point over the axis in the domain. -/
def axisDom (dom : Set (Coord d × P)) : Set (Coord d × P) :=
  dom ∩ {q | (Pi.single p (q.1 p), q.2) ∈ dom}

/-- The images of the coordinate vectors are independent. -/
theorem linearIndependent_pushBasis (hinj : Function.Injective (fibreDeriv φ q)) :
    LinearIndependent ℝ (pushBasis φ q) :=
  by
    have h := (Pi.basisFun ℝ (Fin d)).linearIndependent.map' (fibreDeriv φ q).toLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    rwa [show (fibreDeriv φ q).toLinearMap ∘ Pi.basisFun ℝ (Fin d) = pushBasis φ q from
      funext fun i ↦ by simp [pushBasis]] at h

/-- The coordinates of the projection of a point, seen by tangent vectors. -/
theorem dotMap_fibreDeriv_frameCoords (hinj : Function.Injective (fibreDeriv φ q))
    (e : (Fin N → ℝ) × (Fin n → ℝ)) (v : Coord d) :
    dotMap (fibreDeriv φ q v) (fibreDeriv φ q (frameCoords (pushBasis φ q) e)) =
      dotMap (fibreDeriv φ q v) e := by
  rw [dotMap_comm, dotMap_comm (fibreDeriv φ q v) e, fibreDeriv_eq_sum v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotMap_comm, fibreDeriv_eq_sum, dotMap_sum_frameCoords (linearIndependent_pushBasis hinj),
    dotMap_comm]

/-- The time is the product with its unit vector. -/
theorem dotMap_unitTime (z : (Fin N → ℝ) × (Fin n → ℝ)) :
    dotMap z (0, Pi.single x 1) = z.2 x := by
  simp [dotMap_apply, Pi.single_apply]

section Pen

variable (hpen : ∀ v, (fibreDeriv φ q v).2 x = v p)
  (hinj : Function.Injective (fibreDeriv φ q))
include hpen

include hinj in
/-- The gradient of the time has positive time. -/
theorem gradCoord_pos : 0 < frameCoords (pushBasis φ q) (0, Pi.single x 1) p := by
  set g := frameCoords (pushBasis φ q) (0, Pi.single x 1)
  have h := fun v ↦ (dotMap_fibreDeriv_frameCoords hinj (0, Pi.single x 1) v).trans
    ((dotMap_unitTime x _).trans (hpen v))
  have hg : g ≠ 0 := fun e ↦ by
    have h1 := h (Pi.single p 1)
    change dotMap _ (fibreDeriv φ q g) = _ at h1
    simp [e] at h1
  rw [← h g]
  exact dotMap_self_pos fun e ↦ hg (hinj (e.trans (map_zero _).symm))

include hinj in
/-- It has time one. -/
theorem axisVector_self : axisVector p x φ q p = 1 := by
  have hg := (gradCoord_pos p x hpen hinj).ne'
  simp [axisVector, hg]

include hinj in
/-- It differs from the velocity of the axis by a vector orthogonal to the tangent vectors with
time zero. -/
theorem dotMap_axisVector {v : Coord d} (hv : v p = 0) :
    dotMap (fibreDeriv φ q v) (fibreDeriv φ q (axisVector p x φ q)) =
      dotMap (fibreDeriv φ q v) (axisPush p φ q) := by
  simp only [axisVector, map_add, map_smul, dotMap_fibreDeriv_frameCoords hinj,
    dotMap_unitTime x, hpen, hv, smul_zero, add_zero]

include hinj in
/-- **It is the only such vector.** -/
theorem eq_axisVector {c : Coord d} (hc : c p = 1) (h : ∀ v : Coord d, v p = 0 →
    dotMap (fibreDeriv φ q v) (fibreDeriv φ q c) =
      dotMap (fibreDeriv φ q v) (axisPush p φ q)) : c = axisVector p x φ q := by
  have h0 : (c - axisVector p x φ q) p = 0 := by
    simp [hc, axisVector_self p x hpen hinj]
  refine sub_eq_zero.1 (hinj (?_ : _ = fibreDeriv φ q 0))
  rw [map_zero]
  by_contra hne
  refine (dotMap_self_pos hne).ne' ?_
  rw [show dotMap (fibreDeriv φ q (c - axisVector p x φ q))
    (fibreDeriv φ q (c - axisVector p x φ q)) = dotMap (fibreDeriv φ q (c - axisVector p x φ q))
    (fibreDeriv φ q c - fibreDeriv φ q (axisVector p x φ q)) by rw [map_sub], map_sub,
    h _ h0, dotMap_axisVector p x hpen hinj h0, sub_self]

include hinj in
/-- **On the axis it is the velocity of the axis.** -/
theorem axisVector_single (hq : q.1 = Pi.single p (q.1 p)) :
    axisVector p x φ q = Pi.single p 1 :=
  (eq_axisVector p x hpen hinj (by simp) fun v _ ↦ by rw [axisPush, ← hq]).symm

end Pen

variable [TopologicalSpace P] (hdom : IsOpen dom)
include hdom

/-- The domain is open. -/
theorem isOpen_axisDom : IsOpen (axisDom p dom) :=
  hdom.inter (hdom.preimage (((continuous_single p).comp
    ((continuous_apply p).comp continuous_fst)).prodMk continuous_snd))

variable (hφ : IsSmoothAlongFibres φ dom)
  (hX : ∀ q ∈ dom, (φ q).2 x = q.1 p)
  (hinj : ∀ q ∈ dom, Function.Injective (fibreDeriv φ q))
include hφ hX

/-- The time of the images. -/
theorem fibreDeriv_axisTime (hq : q ∈ dom) (v : Coord d) : (fibreDeriv φ q v).2 x = v p :=
  hφ.fibreDeriv_section hdom
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) x).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)))
    (ι := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) p) hX hq v

include hinj

/-- **The axis vector is smooth along fibres.** -/
theorem isSmoothAlongFibres_axisVector :
    IsSmoothAlongFibres (axisVector p x φ) (axisDom p dom) := by
  have hO := isOpen_axisDom p hdom
  have hD := hφ.fibreDeriv hdom
  have happ : ∀ v : Coord d, IsSmoothAlongFibres (fun q ↦ fibreDeriv φ q v) dom := fun v ↦
    hD.comp_left (ContinuousLinearMap.apply ℝ ((Fin N → ℝ) × (Fin n → ℝ)) v)
  have hw : IsSmoothAlongFibres (axisPush p φ) (axisDom p dom) :=
    (happ (Pi.single p 1)).comp (IsSmoothAlongFibres.of_contDiff
      (g := fun u : Coord d ↦ (Pi.single p (u p) : Coord d))
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin d ↦ ℝ) ∞ p).comp (contDiff_apply ℝ ℝ p)))
      hO hdom fun q hq ↦ hq.2
  have hv : IsSmoothAlongFibres (pushBasis φ) (axisDom p dom) :=
    (hD.mono inter_subset_left).comp_left
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.apply ℝ ((Fin N → ℝ) × (Fin n → ℝ)) (Pi.single i 1))
  let E := (Fin d → (Fin N → ℝ) × (Fin n → ℝ)) × ((Fin N → ℝ) × (Fin n → ℝ))
  let g : E → Coord d := fun z ↦ frameCoords z.1 (0, Pi.single x 1)
  let a : E → Coord d := fun z ↦ frameCoords z.1 z.2
  let W : Set E := {z | (dotGram z.1).det ≠ 0} ∩ g ⁻¹' {c | c p ≠ 0}
  have hW₀ : IsOpen {z : E | (dotGram z.1).det ≠ 0} :=
    isOpen_ne_fun (Continuous.matrix_det (continuous_matrix fun i j ↦
      (continuous_dotMap.comp ((continuous_apply i).comp continuous_fst)).clm_apply
        ((continuous_apply j).comp continuous_fst))) continuous_const
  have hg : ContDiffOn ℝ ∞ g {z | (dotGram z.1).det ≠ 0} :=
    contDiffOn_frameCoords.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun z hz ↦ hz
  have hW : IsOpen W := hg.continuousOn.isOpen_inter_preimage hW₀
    (isOpen_ne_fun (continuous_apply p) continuous_const)
  have hG : ContDiffOn ℝ ∞ (fun z ↦ a z + ((1 - a z p) / g z p) • g z) W := by
    have ha : ContDiffOn ℝ ∞ a W := contDiffOn_frameCoords.mono inter_subset_left
    have hg' : ContDiffOn ℝ ∞ g W := hg.mono inter_subset_left
    exact ha.add (((contDiffOn_const.sub ((contDiff_apply ℝ ℝ p).comp_contDiffOn ha)).div
      ((contDiff_apply ℝ ℝ p).comp_contDiffOn hg') fun z hz ↦ hz.2).smul hg')
  have hS : IsSmoothAlongFibres
      (fun y : E × P ↦ a y.1 + ((1 - a y.1 p) / g y.1 p) • g y.1) (W ×ˢ univ) :=
    isSmoothAlongFibres_iff_forall.2 fun k ↦
      IsContDiffAlongFibres.of_contDiffOn hW (hG.of_le (mod_cast le_top))
  have hvw : IsSmoothAlongFibres (F := E) (fun q ↦ (pushBasis φ q, axisPush p φ q))
      (axisDom p dom) := hv.prodMk hw
  have hc := hS.comp hvw hO (hW.prod isOpen_univ) fun q hq ↦
    ⟨⟨(isUnit_det_dotGram (linearIndependent_pushBasis (hinj q hq.1))).ne_zero,
      (gradCoord_pos p x (fibreDeriv_axisTime p x hdom hφ hX hq.1) (hinj q hq.1)).ne'⟩, trivial⟩
  exact hc.congr hO fun q _ ↦ rfl

variable {u : Coord d} {s : P} {r : ℝ}

omit hdom hφ hX hinj [TopologicalSpace P] in
/-- Scaled points over the axis lie over it. -/
theorem mem_blowDom_axisDom (hq : (u, s, r) ∈ blowDom p dom) :
    (u, s, r) ∈ blowDom p (axisDom p dom) :=
  ⟨⟨hq.1, by simpa using hq.1⟩, ⟨hq.2, by simpa using hq.1⟩⟩

/-- **The blown up axis vector is smooth along fibres**, through scale zero. -/
theorem isSmoothAlongFibres_axisBlow_axisVector :
    IsSmoothAlongFibres (axisBlow p (axisVector p x φ)) (blowDom p dom) :=
  (isSmoothAlongFibres_axisBlow p (isOpen_axisDom p hdom)
    (isSmoothAlongFibres_axisVector p x hdom hφ hX hinj)).mono
    fun _ hq ↦ mem_blowDom_axisDom p hq

/-- At the point of the axis it is the unit vector. -/
theorem axisVector_axis (hu : (Pi.single p (u p), s) ∈ dom) :
    axisVector p x φ (Pi.single p (u p), s) = Pi.single p 1 :=
  axisVector_single p x (fibreDeriv_axisTime p x hdom hφ hX hu) (hinj _ hu) (by simp)

/-- It has no component along the axis. -/
theorem axisBlow_axisVector_self (hq : (u, s, r) ∈ blowDom p dom) :
    axisBlow p (axisVector p x φ) (u, s, r) p = 0 := by
  have hv : ∀ q ∈ axisDom p dom, axisVector p x φ q p = 1 := fun q hq ↦
    axisVector_self p x (fibreDeriv_axisTime p x hdom hφ hX hq.1) (hinj q hq.1)
  have hq' := mem_blowDom_axisDom p hq
  rcases eq_or_ne r 0 with rfl | hr
  · rw [axisBlow_zero]
    have h₀ : HasFDerivAt (fun e ↦ axisVector p x φ (e, s))
        (fibreDeriv (axisVector p x φ) (Pi.single p (u p), s)) (Pi.single p (u p)) :=
      (isSmoothAlongFibres_axisVector p x hdom hφ hX hinj).hasFDerivAt
        (q := (Pi.single p (u p), s)) hq'.1
    have h₁ := hasFDerivAt_pi'.1 h₀ p
    have h₂ : HasFDerivAt (fun e ↦ axisVector p x φ (e, s) p) (0 : Coord d →L[ℝ] ℝ)
        (Pi.single p (u p)) :=
      (hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq
        (eventually_of_mem (((isOpen_axisDom p hdom).preimage
          (Continuous.prodMk_left s)).mem_nhds hq'.1) fun e he ↦ hv (e, s) he)
    exact DFunLike.congr_fun (h₁.unique h₂) (axisCross p u)
  · rw [axisBlow_of_ne p hr]
    simp [hv _ hq'.1, hv _ hq'.2]

omit hdom hφ hX hinj [TopologicalSpace P] in
/-- The frames of the shrunk coordinates: the frames at the scaled points with the blown up axis
vector added, by their components along the axis and the complement of the scale. -/
def blowFrame (φ : Coord d × P → (Fin N → ℝ) × (Fin n → ℝ))
    (K : Coord d × P → Fin m → Coord d) (z : Coord d × P × ℝ) (i : Fin m) : Coord d :=
  K (axisScale p z.2.2 z.1, z.2.1) i +
    ((1 - z.2.2) * K (axisScale p z.2.2 z.1, z.2.1) i p) • axisBlow p (axisVector p x φ) z

variable {K : Coord d × P → Fin m → Coord d}

omit hdom hφ hX hinj [TopologicalSpace P] in
/-- At scale one they are the given frames. -/
@[simp]
theorem blowFrame_one : blowFrame p x φ K (u, s, 1) = K (u, s) := by
  funext i
  simp [blowFrame]

omit hdom hφ hX hinj [TopologicalSpace P] in
/-- On the axis they are the given frames. -/
theorem blowFrame_single (hu : u = Pi.single p (u p)) :
    blowFrame p x φ K (u, s, r) = K (u, s) := by
  have hc : axisCross p u = 0 := by rw [hu, axisCross_single]
  have hs : axisScale p r u = u := by rw [axisScale_apply, hc, smul_zero, add_zero, ← hu]
  have hb : axisBlow p (axisVector p x φ) (u, s, r) = 0 := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp [hc]
    · simp [axisBlow_of_ne p hr, hs, ← hu]
  funext i
  simp [blowFrame, hs, hb]

/-- **They are continuous**, through scale zero. -/
theorem continuousOn_blowFrame (hK : ContinuousOn K dom) :
    ContinuousOn (blowFrame p x φ K) (blowDom p dom) := by
  have hS : Continuous fun z : Coord d × P × ℝ ↦ (axisScale p z.2.2 z.1, z.2.1) := by
    change Continuous fun z : Coord d × P × ℝ ↦
      (axisPart p z.1 + z.2.2 • axisCross p z.1, z.2.1)
    fun_prop
  have hB := (isSmoothAlongFibres_axisBlow_axisVector p x hdom hφ hX hinj).continuousOn
  refine continuousOn_pi.2 fun i ↦ ?_
  have hKi : ContinuousOn (fun z : Coord d × P × ℝ ↦ K (axisScale p z.2.2 z.1, z.2.1) i)
      (blowDom p dom) :=
    ((continuous_apply i).comp_continuousOn hK).comp hS.continuousOn fun z hz ↦ hz.2
  have hc : Continuous fun z : Coord d × P × ℝ ↦ 1 - z.2.2 := by fun_prop
  exact hKi.add ((hc.continuousOn.mul ((continuous_apply p).comp_continuousOn hKi)).smul hB)

/-- **They are independent** where the given frames are. -/
theorem linearIndependent_blowFrame (hq : (u, s, r) ∈ blowDom p dom)
    (hK : LinearIndependent ℝ (K (axisScale p r u, s))) :
    LinearIndependent ℝ (blowFrame p x φ K (u, s, r)) := by
  let B := axisBlow p (axisVector p x φ) (u, s, r)
  let L : Coord d →ₗ[ℝ] Coord d :=
    LinearMap.id + ((1 - r) • LinearMap.proj p).smulRight B
  have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv ↦ by
    have hv' : v + ((1 - r) * v p) • B = 0 := by simpa [L] using hv
    have hp : v p = 0 := by
      have hB : B p = 0 := axisBlow_axisVector_self p x hdom hφ hX hinj hq
      simpa [hB] using congrFun hv' p
    simpa [hp] using hv'
  exact by
    have h := hK.map' L hL
    rwa [show L ∘ K (axisScale p r u, s) = blowFrame p x φ K (u, s, r) from
      funext fun i ↦ by simp [L, B, blowFrame]] at h

/-- **Their images under the scaling** combine the frames at the scaled points and the axis
vector. -/
theorem axisScale_blowFrame (hq : (u, s, r) ∈ blowDom p dom) (i : Fin m) :
    axisScale p r (blowFrame p x φ K (u, s, r) i) = r • K (axisScale p r u, s) i +
      ((1 - r) * K (axisScale p r u, s) i p) • axisVector p x φ (axisScale p r u, s) := by
  have hB := axisBlow_axisVector_self p x hdom hφ hX hinj hq
  have e := smul_axisBlow p (φ := axisVector p x φ) (u := u) (s := s) (r := r)
  rw [axisVector_axis p x hdom hφ hX hinj hq.1] at e
  simp only [blowFrame, map_add, map_smul]
  rw [← e]
  set w := K (axisScale p r u, s) i
  rw [axisScale_apply p r w, axisScale_apply p r (axisBlow p (axisVector p x φ) (u, s, r)),
    axisCross_eq_self p hB, hB, Pi.single_zero, zero_add,
    show axisCross p w = w - Pi.single p (w p) by simp [axisCross, axisPart_apply]]
  have hw : (Pi.single p (w p) : Coord d) = w p • Pi.single p 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hw]
  module

end CobordismGeneral.Generation
