import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.GraphMarking
import Canon.Lemmas.DefectTQFT.AGS.BandCoordinates
import Canon.Lemmas.LinearAlgebra.Orientation.Prod.Basic
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Surface.IntervalCircle
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The annulus round the hole of a band of the standard pattern

In the sheet of a loop of the standard pattern the strip, the two legs and the bar enclose a
rectangle.  A ring of ellipses round it lies in the sheet; carried to a surface by a fat graph
and run counterclockwise in the plane, it preserves orientation with the height growing outwards,
as the fat graph reverses the orientation of the plane.

## Main definitions

* `DefectTQFT.AGS.sheetExt i`: the sheet as a map of the whole plane.
* `DefectTQFT.AGS.sheetAnnulus e i`: the annulus in the surface.

## Main results

* `DefectTQFT.AGS.isEmbedding_sheetAnnulus`, `DefectTQFT.AGS.contMDiff_sheetAnnulus`,
  `DefectTQFT.AGS.preserves_sheetAnnulus`.
-/

open Set Function Filter Module FactorizationHomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.AGS

open BandCoordinates

variable {g : ℕ} (i : Fin (2 * g))

/-- Below the strip a point next to the middle of a band lies in the sheet if it is outside the
rectangle that the band encloses. -/
theorem mem_sheetSet {q : EuclideanSpace ℝ (Fin 2)} (h : -2 < q 1) (h1 : q 1 < 1)
    (hx : |q 0 - handleMid i| < 5 / 4)
    (hb : 0 < q 1 ∨ 3 / 4 < |q 0 - handleMid i| ∨ q 1 < -1) :
    q ∈ sheetSet (standardPattern g) i := by
  by_cases hy : 0 < q 1
  · exact Or.inl ⟨hy, h1⟩
  · refine Or.inr ((mem_band_iff i (not_lt.1 hy)).2 ⟨?_, ?_⟩)
    · rcases (hb.resolve_left hy) with hb | hb
      · exact lt_max_of_lt_left (by linarith)
      · exact lt_max_of_lt_right (by linarith)
    · exact max_lt (by linarith) (by linarith)

open Classical in
/-- The sheet of a loop, as a map of the whole plane. -/
def sheetExt (q : EuclideanSpace ℝ (Fin 2)) : GluingPattern.Carrier.{0} (standardPattern g) :=
  if h : q ∈ sheetSet (standardPattern g) i then sheet _ i ⟨q, h⟩
  else basePoint (standardPattern g)

theorem sheetExt_of_mem {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ sheetSet (standardPattern g) i) : sheetExt i q = sheet _ i ⟨q, h⟩ :=
  dif_pos h

theorem injOn_sheetExt :
    InjOn (sheetExt i) (sheetSet (standardPattern g) i) := fun q hq q' hq' h => by
  rw [sheetExt_of_mem i hq, sheetExt_of_mem i hq'] at h
  exact congrArg (fun m : GluingPattern.Carrier.{0} (standardPattern g) => m.down.1.1) h

theorem isOpen_sheetSet : IsOpen (sheetSet (standardPattern g) i) :=
  ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)).union
    (GluingPattern.isOpen_band _ i)

theorem continuousOn_sheetExt : ContinuousOn (sheetExt i) (sheetSet (standardPattern g) i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((sheet _ i).continuous).congr fun q => (sheetExt_of_mem i q.2).symm

/-- The identity from the plane to the model of the surfaces over the plane. -/
private theorem hasMFDerivAt_planeHomeomorph (q : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffAt (𝓡 2) (orthantCorners ∅) ∞ planeHomeomorph q ∧
      HasMFDerivAt (𝓡 2) (orthantCorners ∅) planeHomeomorph q
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  have hu : range (orthantCorners (∅ : Finset (Fin 2))) = univ := by
    refine eq_univ_of_forall fun v => ?_
    exact ⟨planeHomeomorph v, rfl⟩
  have hfun : (planeHomeomorph : EuclideanSpace ℝ (Fin 2) → Orthant ∅) =
      (orthantCorners (∅ : Finset (Fin 2))).symm := by
    funext v
    obtain ⟨w, hw⟩ : v ∈ range (orthantCorners (∅ : Finset (Fin 2))) := hu ▸ mem_univ v
    rw [← hw, ModelWithCorners.left_inv]
    exact Subtype.ext rfl
  rw [hfun]
  constructor
  · have h := ModelWithCorners.contMDiffOn_symm (I := orthantCorners (∅ : Finset (Fin 2))) (n := ∞)
    rw [hu] at h
    exact h.contMDiffAt univ_mem
  · have h := (orthantCorners (∅ : Finset (Fin 2))).hasMFDerivWithinAt_symm
      (x := q) (hu ▸ mem_univ q)
    rw [hu] at h
    exact h.hasMFDerivAt univ_mem

theorem contMDiffAt_sheetExt {q : EuclideanSpace ℝ (Fin 2)}
    (h : q ∈ sheetSet (standardPattern g) i) :
    ContMDiffAt (𝓡 2) (orthantCorners ∅) ∞ (sheetExt i) q ∧
      mfderiv (𝓡 2) (orthantCorners ∅) (sheetExt i) q =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hn := (isOpen_sheetSet i).mem_nhds h
  have hc : ContinuousAt (sheetExt i) q := (continuousOn_sheetExt i).continuousAt hn
  have heq : GluingPattern.proj.{0} (standardPattern g) ∘ sheetExt i =ᶠ[𝓝 q] planeHomeomorph := by
    filter_upwards [hn] with v hv
    rw [comp_apply, sheetExt_of_mem i hv]
    exact Subtype.ext rfl
  obtain ⟨h1, h2⟩ := hasMFDerivAt_planeHomeomorph q
  have hsm : ContMDiffAt (𝓡 2) (orthantCorners ∅) ∞ (sheetExt i) q :=
    (Manifold.contMDiffAt_iff_comp_of_atlas_eq
      (GluingPattern.atlas_eq_proj.{0} (standardPattern g)) hc).2 (h1.congr_of_eventuallyEq heq)
  refine ⟨hsm, ?_⟩
  rw [← Manifold.mfderiv_comp_of_atlas_eq (GluingPattern.atlas_eq_proj.{0} (standardPattern g))
    (hsm.mdifferentiableAt (by simp)), heq.mfderiv_eq]
  exact h2.mfderiv

/-- The point of the ellipse of size `s` round the rectangle of a band over a point of the
circle. -/
def ovalPoint (s : ℝ) (z : Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[handleMid i + s * (23 / 20) * (z : ℂ).re, -1 / 2 + s * (13 / 10) * (z : ℂ).im]

theorem ovalPoint_mem {s : ℝ} (hs : 9 / 10 ≤ s) (hs' : s ≤ 21 / 20) (z : Circle) :
    ovalPoint i s z ∈ sheetSet (standardPattern g) i := by
  have h := Surface.circle_re_sq_add_im_sq z
  have hc : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)
  have hi : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z)
  obtain ⟨hi1, hi2⟩ := abs_le.1 hi
  have hx : ovalPoint i s z 0 - handleMid i = s * (23 / 20) * (z : ℂ).re := by simp [ovalPoint]
  have hy : ovalPoint i s z 1 = -1 / 2 + s * (13 / 10) * (z : ℂ).im := by simp [ovalPoint]
  refine mem_sheetSet i (by rw [hy]; nlinarith) (by rw [hy]; nlinarith)
    (by rw [hx, abs_mul, abs_of_nonneg (by linarith)]; nlinarith [abs_nonneg (z : ℂ).re]) ?_
  rw [hx, hy, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s * (23 / 20))]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hre : |(z : ℂ).re| ≤ 50 / 69 := by
    nlinarith [abs_nonneg (z : ℂ).re]
  have him : |(z : ℂ).im| ≤ 50 / 117 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hre2 : (z : ℂ).re ^ 2 ≤ (50 / 69) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him2 : (z : ℂ).im ^ 2 ≤ (50 / 117) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  nlinarith

theorem eq_of_ovalPoint_eq {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {z z' : Circle}
    (h : ovalPoint i s z = ovalPoint i s' z') : s = s' ∧ z = z' := by
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
  simp [ovalPoint] at h0 h1
  have ha : s * (z : ℂ).re = s' * (z' : ℂ).re := by linarith
  have hb : s * (z : ℂ).im = s' * (z' : ℂ).im := by linarith
  have hsq : s ^ 2 = s' ^ 2 := by
    linear_combination (s * (z : ℂ).re + s' * (z' : ℂ).re) * ha +
      (s * (z : ℂ).im + s' * (z' : ℂ).im) * hb - s ^ 2 * Surface.circle_re_sq_add_im_sq z +
      s' ^ 2 * Surface.circle_re_sq_add_im_sq z'
  obtain rfl : s = s' := (pow_left_inj₀ hs.le hs'.le two_ne_zero).1 hsq
  exact ⟨rfl, Subtype.ext (Complex.ext (mul_left_cancel₀ hs.ne' ha)
    (mul_left_cancel₀ hs.ne' hb))⟩

/-- The ring of ellipses, with the size growing with the second coordinate. -/
def ringPoint (p : Circle × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ovalPoint i (9 / 10 + 3 / 20 * p.2) p.1

theorem ringPoint_mem {p : Circle × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    ringPoint i p ∈ sheetSet (standardPattern g) i :=
  ovalPoint_mem i (by linarith [hp.1]) (by linarith [hp.2]) p.1

theorem contMDiff_ringPoint :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (ringPoint i) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hz : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞
      fun p : Circle × ℝ => ((p.1 : ℂ), p.2) :=
    (hc.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
      (!₂[handleMid i + (9 / 10 + 3 / 20 * q.2) * (23 / 20) * q.1.re,
        -1 / 2 + (9 / 10 + 3 / 20 * q.2) * (13 / 10) * q.1.im] : EuclideanSpace ℝ (Fin 2)) := by
    have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    refine contDiff_piLp' 2 fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  exact hF.contMDiff.comp hz

private theorem hasDerivAt_vec {a b : ℝ → ℝ} {a' b' u : ℝ} (ha : HasDerivAt a a' u)
    (hb : HasDerivAt b b' u) :
    HasDerivAt (fun x => (!₂[a x, b x] : EuclideanSpace ℝ (Fin 2))) !₂[a', b'] u := by
  have h : HasDerivAt (fun x => ![a x, b x]) ![a', b'] u :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨by simpa using ha, by simpa using hb⟩)
  exact (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt u h

/-- Wound on the plane, the ring reverses orientation: counterclockwise, then outwards. -/
private theorem preservesAt_ringPoint_exp {u v : ℝ} (hv : 0 ≤ v) :
    (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt
      (-Manifold.Orientation.euclidean 2)
      (fun q : ℝ × ℝ => ringPoint i (Circle.exp (2 * Real.pi * q.1), q.2)) (u, v) := by
  have hre : ∀ x : ℝ, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ x : ℝ, (Circle.exp x : ℂ).im = Real.sin x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun q => ringPoint i (Circle.exp (2 * Real.pi * q.1), q.2) with hFdef
  set σ := 9 / 10 + 3 / 20 * v with hσ
  set c := Real.cos (2 * Real.pi * u) with hc
  set s := Real.sin (2 * Real.pi * u) with hs
  obtain ⟨D, hD, hD1, hD2⟩ : ∃ D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), HasFDerivAt F D (u, v) ∧
      (D (1, 0) = !₂[σ * (23 / 20) * (-(2 * Real.pi) * s), σ * (13 / 10) * (2 * Real.pi * c)]) ∧
      D (0, 1) = !₂[3 / 20 * (23 / 20) * c, 3 / 20 * (13 / 10) * s] := by
    have hd : DifferentiableAt ℝ F (u, v) := by
      have hdF : ContDiff ℝ ∞ F := by
        simp only [hFdef, ringPoint, ovalPoint, hre, him]
        refine contDiff_piLp' 2 fun k => ?_
        fin_cases k <;> simp <;> fun_prop
      exact (hdF.differentiable (by simp)) _
    refine ⟨fderiv ℝ F (u, v), hd.hasFDerivAt, ?_, ?_⟩
    · have h := (hd.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v)))
      refine h.unique ?_
      simp only [hFdef, ringPoint, ovalPoint, hre, him, comp_def]
      refine hasDerivAt_vec ?_ ?_
      · have := ((((hasDerivAt_id u).const_mul (2 * Real.pi)).cos).const_mul
          (σ * (23 / 20))).const_add (handleMid i)
        simpa [hσ, hs, mul_comm, mul_assoc, mul_left_comm] using this
      · have := ((((hasDerivAt_id u).const_mul (2 * Real.pi)).sin).const_mul
          (σ * (13 / 10))).const_add (-1 / 2 : ℝ)
        simpa [hσ, hc, mul_comm, mul_assoc, mul_left_comm] using this
    · have h := (hd.hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_const v (u : ℝ)).prodMk (hasDerivAt_id v)))
      refine h.unique ?_
      simp only [hFdef, ringPoint, ovalPoint, hre, him, comp_def]
      refine hasDerivAt_vec ?_ ?_
      · have := (((((hasDerivAt_id v).const_mul (3 / 20 : ℝ)).const_add (9 / 10)).mul_const
          (23 / 20 : ℝ)).mul_const c).const_add (handleMid i)
        simpa [hc] using this
      · have := (((((hasDerivAt_id v).const_mul (3 / 20 : ℝ)).const_add (9 / 10)).mul_const
          (13 / 10 : ℝ)).mul_const s).const_add (-1 / 2 : ℝ)
        simpa [hs] using this
  have hm : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) F (u, v) D := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hD.hasMFDerivAt
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (show finrank ℝ (ℝ × ℝ) = 2 by simp)
    finrank_euclideanSpace_fin (Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    _root_.Orientation.prod_singleton_orientation ?_ ?_
  · exact (Basis.orientation_reindex _ _).symm
  · have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have key : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        fun k => D (Basis.finTwoProd ℝ k)) < 0 := by
      rw [Basis.det_apply, Matrix.det_fin_two]
      simp [Basis.toMatrix_apply, hD1, hD2]
      have : 0 < σ := by rw [hσ]; linarith
      nlinarith [mul_pos this Real.pi_pos]
    exact lt_of_eq_of_lt (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun k => L (Basis.finTwoProd ℝ k)))
      hm.mfderiv) key

theorem preservesAt_ringPoint {p : Circle × ℝ} (hp : 0 ≤ p.2) :
    (Surface.circleOrientation.prod Manifold.lineOrientation).PreservesAt
      (-Manifold.Orientation.euclidean 2) (ringPoint i) p := by
  obtain ⟨z, v⟩ := p
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 * Real.pi * u :=
    ⟨t / (2 * Real.pi), by field_simp⟩
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun x : ℝ => Circle.exp (2 * Real.pi * x) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hu' : Manifold.lineOrientation.Preserves Surface.circleOrientation
      fun x : ℝ => Circle.exp (2 * Real.pi * x) := fun x => by
    refine Manifold.Orientation.PreservesAt.comp (g := Circle.exp)
      (Surface.preserves_circleExp _) ?_
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
      ((contDiff_const.mul contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    refine Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl ?_
    simp [Real.pi_pos]
  have hc : (Manifold.lineOrientation.prod Manifold.lineOrientation).Preserves
      (Surface.circleOrientation.prod Manifold.lineOrientation)
      (Prod.map (fun x : ℝ => Circle.exp (2 * Real.pi * x)) id) :=
    Manifold.Orientation.Preserves.prodMap hu' (Manifold.Orientation.Preserves.id _)
      (hu.mdifferentiable (by simp)) mdifferentiable_id
  exact (hc (u, v)).of_comp_right (preservesAt_ringPoint_exp i (u := u) hp)
    ((contMDiff_ringPoint i).mdifferentiableAt (by simp))
    (((hu.mdifferentiable (by simp)) _).prodMap mdifferentiableAt_id)

end DefectTQFT.AGS

namespace DefectTQFT.AGS

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}
  {g : ℕ}
  (e : FatGraph (standardPattern g) o) (i : Fin (2 * g))

/-- The annulus round the rectangle of a band, carried to the surface. -/
def sheetAnnulus : C(Circle × Icc (0 : ℝ) 1, S) where
  toFun p := e.toMap (sheetExt i (ringPoint i (p.1, (p.2 : ℝ))))
  continuous_toFun := e.toMap.continuous.comp ((continuousOn_sheetExt i).comp_continuous
    ((contMDiff_ringPoint i).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    fun p => ringPoint_mem i p.2.2)

theorem isEmbedding_sheetAnnulus : Topology.IsEmbedding (sheetAnnulus e i) := by
  refine ((sheetAnnulus e i).continuous.isClosedEmbedding fun p p' h => ?_).isEmbedding
  obtain ⟨h1, h2⟩ := eq_of_ovalPoint_eq i (by linarith [p.2.2.1]) (by linarith [p'.2.2.1])
    (injOn_sheetExt i (ringPoint_mem i (p := (p.1, (p.2 : ℝ))) p.2.2)
      (ringPoint_mem i (p := (p'.1, (p'.2 : ℝ))) p'.2.2) (e.isFatGraphEmbedding.1.injective h))
  exact Prod.ext h2 (Subtype.ext (by linarith))

/-- The fat graph carried round the ring preserves orientation. -/
private theorem preservesAt_graph {p : Circle × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (e.toMap ∘ sheetExt i ∘ ringPoint i) p ∧
      (Surface.circleOrientation.prod Manifold.lineOrientation).PreservesAt o
        (e.toMap ∘ sheetExt i ∘ ringPoint i) p := by
  have : IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0} (standardPattern g)) :=
    IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨hs, hd⟩ := contMDiffAt_sheetExt i (ringPoint_mem i hp)
  have he : ContMDiff (orthantCorners ∅) (𝓡 2) ∞ e.toMap :=
    e.isFatGraphEmbedding.2.1.contMDiff
  set oC := Manifold.orientationOfAtlasEq (I := orthantCorners ∅)
    (GluingPattern.atlas_eq_proj.{0} (standardPattern g))
    ((Manifold.Orientation.euclidean 2).toFun 0)
  have hse : (Manifold.Orientation.euclidean 2).PreservesAt oC (sheetExt i) (ringPoint i p) :=
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos
      (o := Manifold.Orientation.euclidean 2) (o₂ := oC) rfl rfl hd (by simp)
  have heo : oC.Preserves (-o) e.toMap := e.isFatGraphEmbedding.2.2.1
  refine ⟨(he.contMDiffAt.comp _ hs).comp _ (contMDiff_ringPoint i).contMDiffAt, ?_⟩
  have h1 : (-Manifold.Orientation.euclidean 2).PreservesAt o (e.toMap ∘ sheetExt i)
      (ringPoint i p) := by
    refine Manifold.Orientation.PreservesAt.comp (g := e.toMap)
      ((Manifold.Orientation.neg_preserves_iff.2 heo) _)
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 hse)
      ((he _).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  exact h1.comp (preservesAt_ringPoint i hp.1)
    ((he.contMDiffAt.comp _ hs).mdifferentiableAt (by simp))
    ((contMDiff_ringPoint i).mdifferentiableAt (by simp))

theorem contMDiff_sheetAnnulus :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ (sheetAnnulus e i) := fun p =>
  (preservesAt_graph e i (p := (p.1, (p.2 : ℝ))) p.2.2).1.comp p
    (f := fun p : Circle × Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ)))
    (contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).contMDiffAt

theorem preserves_sheetAnnulus :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o
      (sheetAnnulus e i) := fun p => by
  obtain ⟨h1, h2⟩ := preservesAt_graph e i (p := (p.1, (p.2 : ℝ))) p.2.2
  exact h2.comp (f := fun p : Circle × Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ)))
    (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
      Manifold.Orientation.preserves_subtypeVal_Icc mdifferentiable_id
      (contMDiff_subtypeVal_Icc.mdifferentiable (n := ∞) (by simp)) p)
    (h1.mdifferentiableAt (by simp))
    ((contMDiff_fst.prodMk
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).mdifferentiableAt (n := ∞) (by simp))

end DefectTQFT.AGS
