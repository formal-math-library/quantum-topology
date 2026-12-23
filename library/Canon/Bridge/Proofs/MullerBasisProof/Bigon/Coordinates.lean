/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Bridge.Proofs.MullerBasisProof.Reduction.Straighten
import Canon.Lemmas.Skein.MullerShift.HalfPlanePlus
import Canon.Lemmas.Skein.PuncturedEdges
import Mathlib.Analysis.Convex.Contractible

/-!
# The bigon in the upper half of the complex plane

The half-plane without the origin is read in the complex plane by `z = -x₁ + x₀ i`, so that it
becomes the closed upper half-plane without `0`; its two edges are the negative and the positive
real half-lines, and along both of them the boundary runs in the direction of increasing real
part.  The polar coordinates identify it with the strip, the left edge going to the negative
half-line.

## Main statements

* `Skein.MullerBigon.exists_isOrientedHalfDisc`: every boundary point has a chart.
* `Skein.MullerBigon.boundaryPrecedes_iff`: the order along the two edges.
* `Skein.MullerBigon.isMarkedEmbedding_toPunctured`,
  `Skein.MullerBigon.isMarkedEmbedding_ofPunctured`: the strip is the half-plane without origin.
* `Skein.MullerBigon.coord_toPunctured`: a horizontal segment of the strip is a semicircle.
-/

open scoped Manifold ContDiff Topology
open Set Complex

noncomputable section

namespace Skein.MullerBigon

open HalfPlaneStraightening PuncturedHalfPlane

/-- The complex coordinate of a point of the half-plane without the origin. -/
def coord (x : puncturedHalfPlane) : ℂ :=
  HalfPlaneStraightening.toComplex x.1.1

/-- The point of the half-plane without the origin with a given complex coordinate. -/
def point (w : ℂ) : puncturedHalfPlane :=
  incl ((𝓡∂ 2).symm (ofComplex w))

/-- The imaginary part of a coordinate is the distance to the boundary line. -/
theorem coord_im (x : puncturedHalfPlane) : (coord x).im = x.1.1 0 := rfl

/-- The real part of a coordinate is minus the second coordinate. -/
theorem coord_re (x : puncturedHalfPlane) : (coord x).re = -x.1.1 1 := rfl

/-- The coordinates lie in the closed upper half-plane. -/
theorem coord_im_nonneg (x : puncturedHalfPlane) : 0 ≤ (coord x).im := x.1.2

/-- No coordinate is zero. -/
theorem coord_ne_zero (x : puncturedHalfPlane) : coord x ≠ 0 := fun h =>
  x.2 (ext_val ((coord_im x).symm.trans (congrArg Complex.im h))
    (by
      have e : -x.1.1 1 = 0 := (coord_re x).symm.trans (congrArg Complex.re h)
      exact neg_eq_zero.1 e))

/-- The point of a complex number of the closed upper half-plane. -/
theorem coe_halfPoint {w : ℂ} (hw : 0 ≤ w.im) :
    ((𝓡∂ 2).symm (ofComplex w)).1 = ofComplex w :=
  (𝓡∂ 2).right_inv ((Surface.HalfSpace.mem_range_model_iff _).2 hw)

/-- The point of a nonzero complex number is not the origin. -/
theorem halfPoint_ne_zero {w : ℂ} (hw : 0 ≤ w.im) (hw0 : w ≠ 0) :
    (𝓡∂ 2).symm (ofComplex w) ≠ 0 := fun h => hw0 (by
  have e := congrArg HalfPlaneStraightening.toComplex
    ((coe_halfPoint hw).symm.trans (congrArg Subtype.val h))
  rw [toComplex_ofComplex] at e
  rw [e]
  change (⟨-(0 : EuclideanSpace ℝ (Fin 2)) 1, (0 : EuclideanSpace ℝ (Fin 2)) 0⟩ : ℂ) = 0
  apply Complex.ext <;> simp)

/-- The coordinate of a point. -/
theorem coord_point {w : ℂ} (hw : 0 ≤ w.im) (hw0 : w ≠ 0) : coord (point w) = w := by
  rw [coord, point, coe_incl (halfPoint_ne_zero hw hw0), coe_halfPoint hw, toComplex_ofComplex]

/-- The point of a coordinate. -/
theorem point_coord (x : puncturedHalfPlane) : point (coord x) = x := by
  rw [point, coord, ofComplex_toComplex]
  exact (congrArg incl ((𝓡∂ 2).left_inv x.1)).trans (incl_coe x)

/-- The coordinate is smooth. -/
theorem contMDiff_coord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ coord :=
  contDiff_toComplex.comp_contMDiff
    ((ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := ∞)).comp contMDiff_subtype_val)

/-- The coordinate is continuous. -/
theorem continuous_coord : Continuous coord :=
  contMDiff_coord.continuous

/-- Away from `0`, the point of a complex number of the closed upper half-plane is smooth. -/
theorem contMDiffOn_point :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ point {w | 0 ≤ w.im ∧ w ≠ 0} :=
  contMDiffOn_incl.comp
    (((𝓡∂ 2).contMDiffOn_symm (n := ∞)).comp contDiff_ofComplex.contMDiff.contMDiffOn
      fun _ hw => (Surface.HalfSpace.mem_range_model_iff _).2 hw.1)
    fun _ hw => halfPoint_ne_zero hw.1 hw.2

/-- Away from `0`, the point of a complex number of the closed upper half-plane is continuous. -/
theorem continuousOn_point : ContinuousOn point {w | 0 ≤ w.im ∧ w ≠ 0} :=
  contMDiffOn_point.continuousOn

/-- Smooth maps into the closed upper half-plane without `0` give smooth maps of points. -/
theorem contMDiffOn_point_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → ℂ} {K : Set V} (hu : ContDiffOn ℝ ∞ u K)
    (him : ∀ v ∈ K, 0 ≤ (u v).im) (hne : ∀ v ∈ K, u v ≠ 0) :
    ContMDiffOn 𝓘(ℝ, V) (𝓡∂ 2) ∞ (fun v => point (u v)) K :=
  contMDiffOn_point.comp hu.contMDiffOn fun v hv => ⟨him v hv, hne v hv⟩

/-- A curve whose coordinate has nonzero velocity has nonzero velocity. -/
theorem mfderivWithin_ne_zero {γ : ℝ → puncturedHalfPlane} {u : ℝ → ℂ} {t : ℝ} {d : ℂ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t) (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : HasDerivAt u d t) (hd : d ≠ 0) (he : ∀ s ∈ Icc (0 : ℝ) 1, coord (γ s) = u s) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t ≠ 0 := by
  intro h0
  have huq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have k : fderivWithin ℝ (coord ∘ γ) (Icc (0 : ℝ) 1) t = 0 := by
    rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin t
      (contMDiff_coord.mdifferentiableAt (by simp)) hγ huq.uniqueMDiffWithinAt, h0]
    exact ContinuousLinearMap.comp_zero _
  rw [fderivWithin_congr (f₁ := coord ∘ γ) he (he t ht),
    hu.hasFDerivAt.hasFDerivWithinAt.fderivWithin huq] at k
  exact hd (by simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) k)

/-- A point lies on the boundary exactly when its coordinate is real. -/
theorem mem_boundary_iff (x : puncturedHalfPlane) :
    x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ (coord x).im = 0 :=
  PuncturedHalfPlane.mem_boundary_iff x

/-- The real part of the coordinate of a boundary point is not zero. -/
theorem re_ne_zero {x : puncturedHalfPlane} (hx : x ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    (coord x).re ≠ 0 := fun h =>
  val_one_ne_zero_of_mem_boundary hx (neg_eq_zero.1 h)

/-- The two edges are the negative and the positive real half-lines. -/
theorem connectedComponentIn_eq_iff {x y : puncturedHalfPlane}
    (hx : x ∈ (𝓡∂ 2).boundary puncturedHalfPlane)
    (hy : y ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) x =
        connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) y ↔
      ((coord x).re < 0 ↔ (coord y).re < 0) := by
  rw [PuncturedHalfPlane.connectedComponentIn_eq_iff hx hy, coord_re, coord_re, neg_lt_zero,
    neg_lt_zero]

/-! ### Charts at the boundary and the order along the edges -/

/-- An increasing smooth map of the line onto a half-line gives a chart at the edge. -/
theorem isOrientedHalfDisc_of_deriv_pos {g g' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ s, HasDerivAt g (g' s) s) (hpos : ∀ s, 0 < g' s) (hne : ∀ s, g s ≠ 0) :
    IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (fun x => incl (pt (x.1 0) (g (x.1 1)) x.2)) := by
  have hne0 : ∀ x : EuclideanHalfSpace 2, pt (x.1 0) (g (x.1 1)) x.2 ≠ 0 := fun x =>
    ne_zero_of_val (Or.inr (by rw [pt_val_one]; exact hne _))
  have hQ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[v 0, g (v 1)] : EuclideanSpace ℝ (Fin 2)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    · exact hg.comp
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞
      fun x : EuclideanHalfSpace 2 => pt (x.1 0) (g (x.1 1)) x.2 :=
    contMDiff_of_contDiffOn hQ.contDiffOn fun x => rfl
  refine ⟨fun x => (((contMDiffOn_incl _ (hne0 x)).contMDiffAt
      (isOpen_compl_zero.mem_nhds (hne0 x))).comp x (hG x)), fun x => ?_, fun x _ y _ h => ?_,
    fun x => ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (g := incl)
      (preservesAt_incl halfPlaneOrientation (hne0 x)) ?_
      (((contMDiffOn_incl _ (hne0 x)).contMDiffAt
        (isOpen_compl_zero.mem_nhds (hne0 x))).mdifferentiableAt (by simp))
      (hG.mdifferentiableAt (by simp))
    refine (preservesAt_halfPlane_of_hasFDerivAt
      (G := fun x : EuclideanHalfSpace 2 => pt (x.1 0) (g (x.1 1)) x.2)
      (Q := fun v => !₂[v 0, g (v 1)]) (fun y => rfl) x
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      ((hd _).comp_hasFDerivAt x.1
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt) ?_).2
    simp [hpos]
  · have e : pt (x.1 0) (g (x.1 1)) x.2 = pt (y.1 0) (g (y.1 1)) y.2 := by
      rw [← coe_incl (hne0 x), ← coe_incl (hne0 y)]
      exact congrArg Subtype.val h
    refine ext_val (by simpa using congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) e) ?_
    exact (strictMono_of_hasDerivAt_pos hd hpos).injective
      (by simpa using congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) e)
  · rw [incl_mem_boundary_iff (hne0 x), pt_val_zero]

/-- The half-line with sign `ε` through the exponential. -/
theorem isOrientedHalfDisc_exp {ε a b : ℝ} (hε : ε ≠ 0) (ha : 0 < ε * a) :
    IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (fun x => incl (pt (x.1 0) (ε * Real.exp (a * x.1 1 + b)) x.2)) := by
  refine isOrientedHalfDisc_of_deriv_pos (g := fun s => ε * Real.exp (a * s + b))
    (g' := fun s => ε * a * Real.exp (a * s + b)) (by fun_prop) (fun s => ?_)
    (fun s => mul_pos ha (Real.exp_pos _)) fun s => mul_ne_zero hε (Real.exp_pos _).ne'
  have h := (((hasDerivAt_id s).const_mul a).add_const b).exp.const_mul ε
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- Every boundary point of the half-plane without the origin has a chart. -/
theorem exists_isOrientedHalfDisc {p : puncturedHalfPlane}
    (hp : p ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    ∃ ψ, IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ψ ∧
      ψ 0 = p := by
  set y := p.1.1 1
  have hy : y ≠ 0 := val_one_ne_zero_of_mem_boundary hp
  have habs : 0 < |y| := abs_pos.2 hy
  refine ⟨_, isOrientedHalfDisc_exp (ε := y / |y|) (a := y / |y|) (b := Real.log |y|)
    (div_ne_zero hy habs.ne') (mul_self_pos.2 (div_ne_zero hy habs.ne')), ?_⟩
  refine (congrArg incl (ext_val ?_ ?_)).trans (incl_coe p)
  · rw [pt_val_zero]
    exact ((PuncturedHalfPlane.mem_boundary_iff p).1 hp).symm
  · rw [pt_val_one,
      show (0 : EuclideanHalfSpace 2).1 1 = 0 from rfl, mul_zero, zero_add,
      Real.exp_log habs, div_mul_cancel₀ _ habs.ne']

/-- **The order along the edges**: on each of the two half-lines the boundary runs in the
direction of increasing real part. -/
theorem boundaryPrecedes_iff {v w : puncturedHalfPlane}
    (hv : v ∈ (𝓡∂ 2).boundary puncturedHalfPlane)
    (hw : w ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    BoundaryPrecedes (halfPlaneOrientation.restrictOpens puncturedHalfPlane) v w ↔
      ((coord v).re < 0 ↔ (coord w).re < 0) ∧ (coord v).re < (coord w).re := by
  constructor
  · rintro ⟨ψ, hψ, x, hx, y, hy, hx0, hy0, hlt, rfl, rfl⟩
    have hval : IsOrientedHalfDisc halfPlaneOrientation (Subtype.val ∘ ψ) := by
      refine ⟨contMDiff_subtype_val.comp hψ.1, fun z => ?_,
        fun a ha b hb h => hψ.2.2.1 ha hb (Subtype.ext h), fun z => ?_⟩
      · exact Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.restrictOpens_preserves halfPlaneOrientation puncturedHalfPlane _)
          (hψ.2.1 z) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
          (hψ.1.mdifferentiableAt (by simp))
      · rw [← hψ.2.2.2 z, PuncturedHalfPlane.mem_boundary_iff,
          Surface.HalfSpace.mem_boundary_iff]
        rfl
    refine ⟨?_, neg_lt_neg (HalfPlaneBoundary.snd_lt_snd_of_isOrientedHalfDisc hval hx0 hy0 hlt)⟩
    rw [coord_re, coord_re, neg_lt_zero, neg_lt_zero]
    have := PuncturedBoundary.val_one_mul_pos hψ.1.continuous hψ.2.2.2 (x.1 1) (y.1 1)
    rw [show bd (x.1 1) = x from ext_val (by simp [bd, hx0]) (by simp [bd]),
      show bd (y.1 1) = y from ext_val (by simp [bd, hy0]) (by simp [bd])] at this
    constructor <;> intro h <;> nlinarith
  · rintro ⟨hiff, hlt⟩
    set a := v.1.1 1 with ha
    set b := w.1.1 1 with hb
    have hba : b < a := by simpa [coord_re] using hlt
    have hab : 0 < a ↔ 0 < b := by simpa [coord_re] using hiff
    have ha0 : a ≠ 0 := val_one_ne_zero_of_mem_boundary hv
    have hb0 : b ≠ 0 := val_one_ne_zero_of_mem_boundary hw
    have hla : 0 < |a| := abs_pos.2 ha0
    have hlb : 0 < |b| := abs_pos.2 hb0
    set k := (Real.log |a| - Real.log |b|) / 2
    obtain ⟨ε, hε, hεa, hεb, hεk⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ε * |a| = a ∧ ε * |b| = b ∧ 0 < ε * k := by
      rcases lt_or_gt_of_ne ha0 with h | h
      · have hb' : b < 0 := lt_of_le_of_ne (not_lt.1 fun e => (h.trans (hab.2 e)).false) hb0
        refine ⟨-1, by norm_num, by rw [abs_of_neg h]; ring, by rw [abs_of_neg hb']; ring, ?_⟩
        have : Real.log |a| < Real.log |b| :=
          Real.log_lt_log hla (by rw [abs_of_neg h, abs_of_neg hb']; linarith)
        simp only [k]
        linarith
      · have hb' : 0 < b := hab.1 h
        refine ⟨1, one_ne_zero, by rw [abs_of_pos h, one_mul], by rw [abs_of_pos hb', one_mul], ?_⟩
        have : Real.log |b| < Real.log |a| :=
          Real.log_lt_log hlb (by rw [abs_of_pos h, abs_of_pos hb']; linarith)
        simp only [k]
        linarith
    have hmem : ∀ u : ℝ, |u| ≤ 3 → pt 0 u le_rfl ∈ standardHalfDisc := fun u hu i => by
      fin_cases i <;> simp [hu]
    refine ⟨_, isOrientedHalfDisc_exp (b := (Real.log |a| + Real.log |b|) / 2) hε hεk,
      pt 0 1 le_rfl, hmem 1 (by norm_num), pt 0 (-1) le_rfl, hmem (-1) (by norm_num),
      pt_val_zero .., pt_val_zero .., by simp, ?_, ?_⟩
    · refine (congrArg incl (ext_val ?_ ?_)).trans (incl_coe v)
      · simpa using ((PuncturedHalfPlane.mem_boundary_iff v).1 hv).symm
      · simp only [pt_val_one]
        rw [show k * 1 + (Real.log |a| + Real.log |b|) / 2 = Real.log |a| by simp only [k]; ring,
          Real.exp_log hla, hεa]
    · refine (congrArg incl (ext_val ?_ ?_)).trans (incl_coe w)
      · simpa using ((PuncturedHalfPlane.mem_boundary_iff w).1 hw).symm
      · simp only [pt_val_one]
        rw [show k * -1 + (Real.log |a| + Real.log |b|) / 2 = Real.log |b| by simp only [k]; ring,
          Real.exp_log hlb, hεb]

/-! ### The strip -/

/-- The inverse of the polar coordinates preserves the orientations. -/
theorem preserves_ofPunctured :
    (halfPlaneOrientation.restrictOpens puncturedHalfPlane).Preserves Bigon.orientation
      Bigon.ofPunctured := by
  intro y
  have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := Bigon.ofPunctured)
    (preserves_toPunctured (Bigon.ofPunctured y))
    (by
      rw [show Bigon.ofPunctured ∘ Bigon.toPunctured = id from
        funext Bigon.ofPunctured_toPunctured]
      exact Manifold.Orientation.preservesAt_id _ _)
    (Bigon.contMDiff_ofPunctured.mdifferentiableAt (by simp))
    (Bigon.contMDiff_toPunctured.mdifferentiableAt (by simp))
  rwa [Bigon.toPunctured_ofPunctured] at h

/-- The polar coordinates are an embedding of surfaces with boundary. -/
theorem isMarkedEmbedding_toPunctured :
    IsMarkedEmbedding Bigon.orientation (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      ((𝓡∂ 2).boundary puncturedHalfPlane) Bigon.toPunctured :=
  IsMarkedEmbedding.of_inverse Bigon.ofPunctured_toPunctured Bigon.toPunctured_ofPunctured
    Bigon.contMDiff_toPunctured Bigon.contMDiff_ofPunctured preserves_toPunctured
    preserves_ofPunctured

/-- The inverse of the polar coordinates is an embedding of surfaces with boundary. -/
theorem isMarkedEmbedding_ofPunctured :
    IsMarkedEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane) Bigon.orientation
      ((𝓡∂ 2).boundary puncturedHalfPlane)
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Bigon.ofPunctured :=
  IsMarkedEmbedding.of_inverse Bigon.toPunctured_ofPunctured Bigon.ofPunctured_toPunctured
    Bigon.contMDiff_ofPunctured Bigon.contMDiff_toPunctured preserves_ofPunctured
    preserves_toPunctured

/-- The point `(t, y)` of the strip has the coordinate `e ^ y • (-cos (π t), sin (π t))`. -/
theorem coord_toPunctured (p : Icc (0 : ℝ) 1 × ℝ) :
    coord (Bigon.toPunctured p) = ⟨-(Real.exp p.2 * Real.cos (Real.pi * (p.1 : ℝ))),
      Real.exp p.2 * Real.sin (Real.pi * (p.1 : ℝ))⟩ := by
  apply Complex.ext
  · rw [coord_re, (Bigon.toPunctured_val p).2]
  · exact (Bigon.toPunctured_val p).1

/-- The half-plane without the origin is contractible, being the strip. -/
theorem contractibleSpace_puncturedHalfPlane : ContractibleSpace puncturedHalfPlane := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  exact Bigon.puncturedDiffeomorph.toHomeomorph.symm.contractibleSpace

end Skein.MullerBigon
