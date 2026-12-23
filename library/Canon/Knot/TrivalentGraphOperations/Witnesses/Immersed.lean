/-
The examples of the operations have piecewise smoothly immersed pieces.
-/
import Canon.Lemmas.Knot.TrivalentGraph.OfAmbient
import Canon.Knot.TrivalentGraph.Witnesses.SquareSweep
import Canon.Knot.TrivalentGraphOperations.Witnesses.Handcuff
import Canon.Topology.Knot.KnottedTrivalentGraph.Widening.ExampleThetaOperations

/-!
# The examples of the operations are piecewise smooth

The ribbon graphs in a thickened annulus and in space from which the examples of the operations
on knotted trivalent graphs are carried into the 3-sphere have smooth pieces, or pieces that are
smooth between corners, under maps into the 3-sphere that lift to smooth immersions.
-/

open Set Metric Function
open scoped ContDiff

namespace KTGOperationPairs

open Knot Knot.KTG

/-- The derivative of the angle coordinate of the chart of the thickened annulus. -/
theorem hasDerivAt_φ (y : ℝ) :
    HasDerivAt φ (3 / Real.pi * (1 / (1 + (y - 1 / 2) ^ 2))) y := by
  have h : HasDerivAt (fun y => 3 / Real.pi * Real.arctan (y - 1 / 2) + 3 / 2)
      (3 / Real.pi * (1 / (1 + (y - 1 / 2) ^ 2) * 1)) y :=
    ((((hasDerivAt_id' y).sub_const (1 / 2)).arctan).const_mul (3 / Real.pi)).add_const (3 / 2)
  rw [mul_one] at h
  exact h

/-- The angle coordinate of the chart of the thickened annulus is smooth. -/
theorem contDiff_φ : ContDiff ℝ ∞ φ := by
  unfold φ
  exact (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const))).add
    contDiff_const

/-- The angle coordinate after an affine change of the variable is an immersion of the line. -/
theorem exists_hasDerivAt_φ_affine (c d : ℝ) (hd : d ≠ 0) (t : ℝ) :
    ∃ D ≠ 0, HasDerivAt (fun t => φ (c + t * d)) D t :=
  ⟨_, mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) Real.pi_ne_zero)
      (one_div_ne_zero (by positivity))) (by rwa [one_mul]),
    (hasDerivAt_φ _).comp t (((hasDerivAt_id t).mul_const d).const_add c)⟩

/-- An affine map of the line with nonzero slope is an immersion. -/
theorem exists_hasDerivAt_affine (c d : ℝ) (hd : d ≠ 0) (t : ℝ) :
    ∃ D ≠ 0, HasDerivAt (fun t => c + t * d) D t :=
  ⟨_, by rwa [one_mul], ((hasDerivAt_id t).mul_const d).const_add c⟩

variable {f : Amb → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {G : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 4)}

/-- A rectangle of the annulus, mapped by a product of immersions of the line, is piecewise
immersed under a map with a smooth immersed lift; `swap` says which parameter gives the angle. -/
theorem isPiecewiseImmersed_pt (hG : ContDiff ℝ ∞ G) (hGi : ∀ p, Injective (fderiv ℝ G p))
    (hfG : ∀ x θ z : ℝ, (f ((x, (θ : AddCircle (3 : ℝ))), z) : EuclideanSpace ℝ (Fin 4)) =
      G ((x, θ), z))
    {Y : Type*} {coord : Y → ℝ × ℝ} {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hg' : ∀ t, ∃ D ≠ 0, HasDerivAt g D t) (hh' : ∀ t, ∃ D ≠ 0, HasDerivAt h D t)
    (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hL : Injective L) {u : Y → Amb}
    (hu : ∀ y, u y = pt (g (L (coord y)).1) (h (L (coord y)).2)) :
    IsPiecewiseImmersed coord fun y => (f (u y) : EuclideanSpace ℝ (Fin 4)) := by
  let P : ℝ × ℝ → ℝ × ℝ := fun q => (g q.1, h q.2)
  have hP : ContDiff ℝ ∞ P := (hg.comp contDiff_fst).prodMk (hh.comp contDiff_snd)
  have hP' : ∀ q, Injective (fderiv ℝ P q) := fun q => by
    obtain ⟨a, ha, ga⟩ := hg' q.1
    obtain ⟨b, hb, hb'⟩ := hh' q.2
    exact injective_fderiv_prodMap ga hb' ha hb
  refine (IsPiecewiseImmersed.of_immersion (P ∘ L) (f := fun y => P (L (coord y))) (fun _ => rfl)
    (fun _ => (hP.comp L.contDiff).contDiffAt) fun y => injective_fderiv_comp
      (hP.differentiable (by simp) _) L.differentiableAt (hP' _)
      (injective_fderiv_clm L hL _)).comp
    (G := G ∘ ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) (hG.comp (ContinuousLinearMap.contDiff _))
    (fun q => injective_fderiv_comp (hG.differentiable (by simp) _)
      (ContinuousLinearMap.differentiableAt _) (hGi _)
      (injective_fderiv_clm _ (fun a b e => (Prod.mk.inj e).1) q)) fun y => ?_
  rw [hu, pt, hfG]
  rfl

variable (hG : ContDiff ℝ ∞ G) (hGi : ∀ p, Injective (fderiv ℝ G p))
  (hfG : ∀ x θ z : ℝ, (f ((x, (θ : AddCircle (3 : ℝ))), z) : EuclideanSpace ℝ (Fin 4)) =
    G ((x, θ), z))
include hG hGi hfG

/-- The vertex discs of the theta graphs in the thickened annulus are smooth. -/
theorem isPiecewiseImmersed_thetaDisc (v : Fin 2) :
    IsPiecewiseImmersed Subtype.val
      fun p : closedBall (0 : ℝ × ℝ) 1 => (f (thetaDisc v p) : EuclideanSpace ℝ (Fin 4)) :=
  isPiecewiseImmersed_pt hG hGi hfG (g := fun t => 1 / 2 + t * (3 / 8))
    (h := fun t => φ (![5 / 16, 11 / 16] v + t * (1 / 16))) (by fun_prop)
    (contDiff_φ.comp (by fun_prop)) (exists_hasDerivAt_affine _ _ (by norm_num))
    (exists_hasDerivAt_φ_affine _ _ (by norm_num)) (ContinuousLinearMap.id ℝ _) injective_id
    fun p => by simp only [thetaDisc, ContinuousLinearMap.id_apply]; congr 2 <;> ring

/-- A band across the thickened annulus through the chart is smooth. -/
theorem isPiecewiseImmersed_chartBand {u : unitInterval × Icc (-1 : ℝ) 1 → Amb} (x : ℝ)
    (hu : ∀ q, u q = pt (x + (q.2 : ℝ) / 8) (φ (3 / 8 + (q.1 : ℝ) / 4))) :
    IsPiecewiseImmersed (fun q : unitInterval × Icc (-1 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ)))
      fun q => (f (u q) : EuclideanSpace ℝ (Fin 4)) :=
  isPiecewiseImmersed_pt hG hGi hfG (g := fun t => x + t * (1 / 8))
    (h := fun t => φ (3 / 8 + t * (1 / 4))) (by fun_prop) (contDiff_φ.comp (by fun_prop))
    (exists_hasDerivAt_affine _ _ (by norm_num)) (exists_hasDerivAt_φ_affine _ _ (by norm_num))
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).injective
    fun q => by rw [hu]; exact pt_congr (by simp; ring) (by simp; ring_nf)

/-- A band or ring that runs round the thickened annulus at constant speed is smooth. -/
theorem isPiecewiseImmersed_roundBand {Y : Type*} {coord : Y → ℝ × ℝ} {u : Y → Amb} (x c : ℝ)
    {d : ℝ} (hd : d ≠ 0) (hu : ∀ y, u y = pt (x + (coord y).2 / 8) (c + d * (coord y).1)) :
    IsPiecewiseImmersed coord fun y => (f (u y) : EuclideanSpace ℝ (Fin 4)) :=
  isPiecewiseImmersed_pt hG hGi hfG (g := fun t => x + t * (1 / 8)) (h := fun t => c + t * d)
    (by fun_prop) (by fun_prop) (exists_hasDerivAt_affine _ _ (by norm_num))
    (exists_hasDerivAt_affine _ _ hd)
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).injective
    fun y => by rw [hu]; exact pt_congr (by simp; ring) (by simp; ring_nf)

/-- The theta graph of the unzip is piecewise smoothly immersed. -/
theorem piecesImmersed_theta : PiecesImmersed theta f := by
  have hne : θlo + 3 - θhi ≠ 0 := by
    linarith [(φ_mem (1 / 4)).1, (φ_mem (3 / 4)).2, show θlo = φ (1 / 4) from rfl,
      show θhi = φ (3 / 4) from rfl]
  refine ⟨isPiecewiseImmersed_thetaDisc hG hGi hfG, fun i => ?_, fun j => j.elim0⟩
  fin_cases i
  · exact isPiecewiseImmersed_chartBand hG hGi hfG (1 / 2) fun q => rfl
  · exact isPiecewiseImmersed_roundBand hG hGi hfG (1 / 4) θhi hne fun q => rfl
  · exact isPiecewiseImmersed_roundBand hG hGi hfG (3 / 4) θhi hne fun q => rfl

/-- The theta graph of the bubbling is piecewise smoothly immersed. -/
theorem piecesImmersed_theta2 : PiecesImmersed theta2 f := by
  have hne : θlo + 3 - θhi ≠ 0 := by
    linarith [(φ_mem (1 / 4)).1, (φ_mem (3 / 4)).2, show θlo = φ (1 / 4) from rfl,
      show θhi = φ (3 / 4) from rfl]
  refine ⟨isPiecewiseImmersed_thetaDisc hG hGi hfG, fun i => ?_, fun j => j.elim0⟩
  fin_cases i
  · exact isPiecewiseImmersed_chartBand hG hGi hfG (1 / 4) fun q => rfl
  · exact isPiecewiseImmersed_chartBand hG hGi hfG (3 / 4) fun q => rfl
  · exact isPiecewiseImmersed_roundBand hG hGi hfG (1 / 2) θhi hne fun q => rfl

/-- The core circle is piecewise smoothly immersed. -/
theorem piecesImmersed_coreCircle : PiecesImmersed coreCircle f :=
  ⟨fun v => v.elim0, fun i => i.elim0, fun _ => isPiecewiseImmersed_roundBand hG hGi hfG (1 / 2) 0
    three_ne_zero fun q => pt_congr rfl (by rw [zero_add])⟩

/-- The two circles are piecewise smoothly immersed. -/
theorem piecesImmersed_twoCircles : PiecesImmersed twoCircles f :=
  ⟨fun v => v.elim0, fun i => i.elim0, show ∀ j : Fin 2, _ from fun j =>
    isPiecewiseImmersed_roundBand hG hGi hfG (if j = 0 then 1 / 4 else 3 / 4) 0 three_ne_zero
      fun q => pt_congr rfl (by rw [zero_add])⟩

end KTGOperationPairs

namespace KTGSquareRings

open Knot Knot.KTG RibbonTrivalentGraph

variable {f : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hf : ContDiff ℝ ∞ fun x => (f x : EuclideanSpace ℝ (Fin 4)))
  (hfi : ∀ x, Injective (fderiv ℝ (fun x => (f x : EuclideanSpace ℝ (Fin 4))) x))
include hf hfi

/-- The empty graph has no pieces. -/
theorem piecesImmersed_emptyGraph : PiecesImmersed emptyGraph f :=
  piecesImmersed_of_immersion hf hfi (fun v => v.elim0) (fun i => i.elim0) fun j => j.elim0

/-- The square unknot is smooth between its corners. -/
theorem piecesImmersed_squareUnknot : PiecesImmersed squareUnknot f :=
  piecesImmersed_of_immersion hf hfi (fun v => v.elim0) (fun i => i.elim0) fun _ =>
    (isPiecewiseImmersed_sweep (1 / 2, 1 / 2) (m := 5 / 16) (w := 1 / 16) (by norm_num)
      (by norm_num)).comp (G := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
      (ContinuousLinearMap.contDiff _) (injective_fderiv_clm _ fun _ _ h => (Prod.mk.inj h).1)
      fun _ => rfl

/-- The two square rings are affine between their corners. -/
theorem piecesImmersed_splitPair : PiecesImmersed splitPair f :=
  piecesImmersed_of_immersion hf hfi (fun v => v.elim0) (fun i => i.elim0) fun j => by
    convert isPiecewiseImmersed_cyl (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)))
      (strandCentre j) 0 (a := 1 / 8) (b := 8) (by norm_num) (by norm_num) using 2 with q
    show SquareCylinder.cyl (strandCentre j + (q.2 : ℝ) / 8) (8 * q.1) 1 = _
    congr 1 <;> ring

/-- The handcuff graph is affine between the corners of its loops. -/
theorem piecesImmersed_handcuff : PiecesImmersed handcuff f := by
  refine piecesImmersed_of_immersion hf hfi (fun v => ?_) (fun i => ?_) fun j => j.elim0
  · refine .of_leftInverse
      (fun q => ((strandCentre v + q.1 / 8, 1 / 2 + q.2 / 8), (0 : ℝ)))
      (fun z => (8 * (z.1.1 - strandCentre v), 8 * (z.1.2 - 1 / 2)))
      (fun p => (handcuffDiscThick_zero _ ((handcuff_mem_closedBall_iff _).1 p.2).2).symm)
      (by fun_prop) (by fun_prop) fun q => ?_
    ext <;> simp <;> ring
  have key : ∀ x₀ : ℝ, IsPiecewiseImmersed
      (fun q : unitInterval × Icc (-1 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ)))
      fun q => handcuffLoopThick x₀ (((q.1 : ℝ), (q.2 : ℝ)), 0) := fun x₀ => by
    convert isPiecewiseImmersed_cyl
      (fun q : unitInterval × Icc (-1 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ))) x₀ (5 / 8) (a := 1 / 8)
      (b := 31 / 4) (by norm_num) (by norm_num) using 2 with q
    simp only [handcuffLoopThick, zero_div, add_zero]
    congr 1 <;> ring
  fin_cases i
  · exact key (1 / 4)
  · exact key (3 / 4)
  · refine .of_leftInverse (fun q => ((3 / 8 + q.1 / 4, 1 / 2 + q.2 / 16), (0 : ℝ)))
      (fun z => (4 * (z.1.1 - 3 / 8), 16 * (z.1.2 - 1 / 2))) (fun q => ?_) (by fun_prop)
      (by fun_prop) fun q => ?_
    · show _ = handcuffBridgeThick (((q.1 : ℝ), (q.2 : ℝ)), 0)
      simp [handcuffBridgeThick]
    · ext <;> simp <;> ring

end KTGSquareRings
