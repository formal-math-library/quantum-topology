/-
The twisted covariant derivative along the fields of the frame, and its commutators.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.TwistedPair

/-!
# The twisted covariant derivative

For two connections `A`, `B` and a field `i` of the frame, `∇ i u = e i u + A i u - u B i`
componentwise.  The twisted extended Hessian is its contraction with the symbol plus a part of
order zero that only sees the frame, so it commutes with `∇ i` up to derivatives of first order
whose coefficients see the connections through their curvatures only.

## Main definitions and results

* `FarTopology.InstantonClosed.pairDeriv`: the derivative.
* `FarTopology.InstantonClosed.twistedEnd_eq_pairDeriv`: the twisted operator as a contraction.
* `FarTopology.InstantonClosed.pairDeriv_comm`: the curvatures are the commutators.
* `FarTopology.InstantonClosed.sum_hessianSymbol_pairDeriv_comm`: the commutator with the
  twisted operator.
* `FarTopology.InstantonClosed.pairDeriv_valueMul_star`: gauge covariance.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Algebra

/-- The action `p ↦ a p - p b` of two quaternions on four components. -/
def valueTwist (a b : ℍ[ℝ]) : PairValue →L[ℝ] PairValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 fun k => a * p k - p k * b
      map_add' := fun p q => by ext k : 1; simp [mul_add, add_mul]; abel
      map_smul' := fun c p => by ext k : 1; simp [smul_sub] }

/-- The components of the action. -/
@[simp]
theorem valueTwist_apply (a b : ℍ[ℝ]) (p : PairValue) (k : Fin 4) :
    valueTwist a b p k = a * p k - p k * b := rfl

/-- The action commutes with the symbol. -/
theorem hessianSymbol_valueTwist (i : Fin 3) (a b : ℍ[ℝ]) (p : PairValue) :
    hessianSymbol i (valueTwist a b p) = valueTwist a b (hessianSymbol i p) := by
  ext k : 1
  fin_cases i <;> fin_cases k <;> simp [hessianSymbol] <;> abel

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The action of smooth functions on a smooth field is smooth. -/
theorem contMDiff_valueTwist {a b : M → ℍ[ℝ]} {u : M → PairValue}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ fun x => valueTwist (a x) (b x) (u x) := by
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
    (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])).contMDiff.comp
      (contMDiff_pi_space.2 fun k => ?_)
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => u x k :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp hu
  exact (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) ha hk).sub
    (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hk hb)

/-- The part of order zero of the frame commutes with the action. -/
theorem zeroOrder_zero_valueTwist (x : M) (a b : ℍ[ℝ]) (p : PairValue) :
    zeroOrder e (0 : Form M) x (valueTwist a b p) =
      valueTwist a b (zeroOrder e (0 : Form M) x p) := by
  ext k : 1
  fin_cases k <;>
    · simp [zeroOrder, valuePair, pairVec, extendedHessian, covDeriv, covAdjoint, starCovCurl,
        OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Fin.sum_univ_three, mul_add, add_mul,
        smul_sub, Ring.lie_def]
      abel

/-- The part of order zero is that of the frame and the bracket with the connection. -/
theorem zeroOrder_eq (B : Form M) (x : M) (p : PairValue) :
    zeroOrder e B x p = zeroOrder e (0 : Form M) x p +
      ∑ i, hessianSymbol i (valueTwist (B i x) (B i x) p) := by
  ext k : 1
  simp only [Fin.sum_univ_three]
  fin_cases k <;>
    · simp [zeroOrder, valuePair, hessianSymbol, pairVec, extendedHessian, covDeriv, covAdjoint,
        starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Fin.sum_univ_three,
        Ring.lie_def]
      abel

/-- **The twisted covariant derivative** along a field of the frame. -/
def pairDeriv (A B : Form M) (i : Fin 3) (u : M → PairValue) : M → PairValue :=
  fun x => Manifold.frameDeriv e.toFun i u x + valueTwist (A i x) (B i x) (u x)

/-- The curvature on two fields of the frame. -/
def curvaturePair (A : Form M) (i j : Fin 3) (x : M) : ℍ[ℝ] :=
  e.deriv i (A j) x - e.deriv j (A i) x -
    (∑ k, Manifold.structureFunction e.isFrame i j k x • A k x) + ⁅A i x, A j x⁆

/-- The curvature on the fields after and twice after `a` is the star of the curvature at `a`. -/
theorem curvaturePair_succ (A : Form M) (a : Fin 3) (x : M) :
    curvaturePair e A (a + 1) (a + 2) x = starCurvature e A a x := rfl

/-- The curvature on two fields is bounded by its star. -/
theorem norm_curvaturePair_le (A : Form M) (i j : Fin 3) (x : M) :
    ‖curvaturePair e A i j x‖ ≤ ∑ a, ‖starCurvature e A a x‖ := by
  have hsw : ∀ i j, curvaturePair e A i j x = -curvaturePair e A j i x := fun i j => by
    simp only [curvaturePair, Manifold.structureFunction_swap e.isFrame i j, neg_smul,
      Finset.sum_neg_distrib, Ring.lie_def]
    abel
  have h1 : ∀ a, ‖starCurvature e A a x‖ ≤ ∑ b, ‖starCurvature e A b x‖ := fun a =>
    Finset.single_le_sum (f := fun b => ‖starCurvature e A b x‖) (fun b _ => norm_nonneg _)
      (Finset.mem_univ a)
  have h0 : ∀ i, ‖curvaturePair e A i i x‖ = 0 := fun i => by
    have hs : ∀ k, Manifold.structureFunction e.isFrame i i k x = 0 := fun k => by
      have := Manifold.structureFunction_swap e.isFrame i i k x
      linarith
    simp [curvaturePair, hs, Ring.lie_def]
  have hnn : 0 ≤ ∑ b, ‖starCurvature e A b x‖ := Finset.sum_nonneg fun b _ => norm_nonneg _
  fin_cases i <;> fin_cases j
  · exact (h0 0).le.trans hnn
  · exact h1 2
  · rw [hsw, norm_neg]; exact h1 1
  · rw [hsw, norm_neg]; exact h1 2
  · exact (h0 1).le.trans hnn
  · exact h1 0
  · exact h1 1
  · rw [hsw, norm_neg]; exact h1 0
  · exact (h0 2).le.trans hnn

variable {e} {A A' B : Form M} {u : M → PairValue}

/-- The twisted derivative of a smooth field is smooth. -/
theorem contMDiff_pairDeriv (hA : IsConnection A) (hB : IsConnection B) (i : Fin 3)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ (pairDeriv e A B i u) :=
  (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun i) hu).add
    (contMDiff_valueTwist (hA i).1 (hB i).1 hu)

/-- The derivative of the action along a field. -/
theorem frameDeriv_valueTwist {a b : M → ℍ[ℝ]} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u)
    (i : Fin 3) (x : M) :
    Manifold.frameDeriv e.toFun i (fun y => valueTwist (a y) (b y) (u y)) x =
      valueTwist (e.deriv i a x) (e.deriv i b x) (u x) +
        valueTwist (a x) (b x) (Manifold.frameDeriv e.toFun i u x) := by
  ext k : 1
  have hk : ∀ {v : M → PairValue}, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ v →
      (Manifold.frameDeriv e.toFun i v x) k = e.deriv i (fun y => v y k) x := fun hv =>
    (Manifold.frameDeriv_clm_apply e.toFun i (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k)
      (hv.mdifferentiableAt (by simp))).symm
  rw [hk (contMDiff_valueTwist ha hb hu), PiLp.add_apply, valueTwist_apply, valueTwist_apply,
    hk hu]
  have hu' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => u y k) x :=
    ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp hu).mdifferentiableAt (by simp)
  have hac := ha.mdifferentiableAt (x := x) (by simp)
  have hbc := hb.mdifferentiableAt (x := x) (by simp)
  simp only [valueTwist_apply]
  have hsub : e.deriv i (fun y => a y * u y k - u y k * b y) x =
      e.deriv i (fun y => a y * u y k) x - e.deriv i (fun y => u y k * b y) x := by
    simp only [OrientedFrame.deriv, Manifold.frameDeriv]
    rw [show (fun y => a y * u y k - u y k * b y) =
      (a * fun y => u y k) - (fun y => u y k) * b from rfl,
      mfderiv_sub (hac.mul hu') (hu'.mul hbc)]
    rfl
  rw [hsub, e.deriv_fun_mul i hac hu', e.deriv_fun_mul i hu' hbc]
  abel

/-- **The curvatures are the commutators** of the twisted derivatives. -/
theorem pairDeriv_comm (hA : IsConnection A) (hB : IsConnection B)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u) (i j : Fin 3) (x : M) :
    pairDeriv e A B i (pairDeriv e A B j u) x -
        pairDeriv e A B j (pairDeriv e A B i u) x =
      (∑ k, Manifold.structureFunction e.isFrame i j k x • pairDeriv e A B k u x) +
        valueTwist (curvaturePair e A i j x) (curvaturePair e B i j x) (u x) := by
  have hd : ∀ i j, Manifold.frameDeriv e.toFun i (pairDeriv e A B j u) x =
      Manifold.frameDeriv e.toFun i (Manifold.frameDeriv e.toFun j u) x +
        (valueTwist (e.deriv i (A j) x) (e.deriv i (B j) x) (u x) +
          valueTwist (A j x) (B j x) (Manifold.frameDeriv e.toFun i u x)) := fun i j => by
    rw [← frameDeriv_valueTwist (hA j).1 (hB j).1 hu]
    exact Manifold.frameDeriv_fun_add e.toFun i
      ((Manifold.contMDiff_frameDeriv (e.contMDiff_toFun j) hu).mdifferentiableAt (by simp))
      ((contMDiff_valueTwist (hA j).1 (hB j).1 hu).mdifferentiableAt (by simp))
  have hc := Manifold.frameDeriv_frameDeriv_sub e.isFrame i j hu x
  change Manifold.frameDeriv e.toFun i (pairDeriv e A B j u) x +
      valueTwist (A i x) (B i x) (pairDeriv e A B j u x) -
    (Manifold.frameDeriv e.toFun j (pairDeriv e A B i u) x +
      valueTwist (A j x) (B j x) (pairDeriv e A B i u x)) = _
  rw [hd i j, hd j i, sub_eq_iff_eq_add.1 hc]
  ext k : 1
  simp only [pairDeriv, curvaturePair, PiLp.add_apply, PiLp.sub_apply, valueTwist_apply,
    PiLp.smul_apply, Fin.sum_univ_three, Ring.lie_def]
  simp only [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, add_mul, sub_mul, mul_add, mul_sub,
    mul_assoc]
  abel

/-- **Covariance**: the conjugate of a gauge transformation carries the twisted derivative to
that of the transformed connection. -/
theorem pairDeriv_valueMul_star {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u) (i : Fin 3) (x : M) :
    pairDeriv e (gaugeTransform e g A) B i (fun y => valueMul (star (g y)) (u y)) x =
      valueMul (star (g x)) (pairDeriv e A B i u x) := by
  have hd : Manifold.frameDeriv e.toFun i (fun y => valueMul (star (g y)) (u y)) x =
      valueMul (e.deriv i (fun y => star (g y)) x) (u x) +
        valueMul (star (g x)) (Manifold.frameDeriv e.toFun i u x) :=
    Manifold.frameDeriv_fun_bilin e.toFun i valueMul
      ((star_mem_gaugeGroup hg).1.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  rw [pairDeriv, hd, deriv_star_of_mem_gaugeGroup e hg]
  ext k : 1
  simp only [pairDeriv, PiLp.add_apply, valueTwist_apply, valueMul_apply, gaugeTransform,
    inv_eq_star_of_mem_gaugeGroup hg, mul_add, add_mul, mul_sub, mul_assoc, neg_mul]
  have hgs : ∀ w : ℍ[ℝ], g x * (star (g x) * w) = w := fun w => by
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
  simp only [hgs]
  abel

/-- The derivative along a field of a field of maps applied to a field. -/
theorem frameDeriv_fun_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : M → F →L[ℝ] F} {v : M → F} {x : M} (i : Fin 3)
    (hY : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F →L[ℝ] F) Y x)
    (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) v x) :
    Manifold.frameDeriv e.toFun i (fun y => Y y (v y)) x =
      Manifold.frameDeriv e.toFun i Y x (v x) + Y x (Manifold.frameDeriv e.toFun i v x) :=
  Manifold.frameDeriv_fun_bilin e.toFun i (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) hY hv

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The twisted operator is the contraction of the twisted derivative with the symbol, up to the
part of order zero of the frame. -/
theorem twistedEnd_eq_pairDeriv (hA : IsConnection A) (hB : IsConnection B)
    (v : QuatPairs e) (x : M) :
    twistedEnd hA hB v x = (∑ i, hessianSymbol i (pairDeriv e A B i ⇑v x)) +
      zeroOrder e (0 : Form M) x (v x) := by
  simp only [coe_twistedEnd, systemApply, twistedOrder, pairDeriv, add_apply,
    zeroOrder_eq e B x, symbolMul_apply, map_add, Finset.sum_add_distrib]
  have h : ∑ i, hessianSymbol i (valueTwist (A i x) (B i x) (v x)) =
      ∑ i, hessianSymbol i (valueTwist (B i x) (B i x) (v x)) +
        ∑ i, valueMul (A i x - B i x) (hessianSymbol i (v x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hessianSymbol_valueMul, ← map_add]
    congr 1
    ext k : 1
    simp only [PiLp.add_apply, valueTwist_apply, valueMul_apply, sub_mul]
    abel
  rw [h]
  abel

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The commutator with the twisted operator** is of first order and sees the connections
through their curvatures only. -/
theorem sum_hessianSymbol_pairDeriv_comm (hA : IsConnection A) (hB : IsConnection B)
    (j : Fin 3) {v w : QuatPairs e} (hw : ⇑w = pairDeriv e A B j ⇑v) (x : M) :
    twistedEnd hA hB w x = pairDeriv e A B j ⇑(twistedEnd hA hB v) x +
      (∑ i, hessianSymbol i
        ((∑ k, Manifold.structureFunction e.isFrame i j k x • pairDeriv e A B k ⇑v x) +
          valueTwist (curvaturePair e A i j x) (curvaturePair e B i j x) (v x))) -
      Manifold.frameDeriv e.toFun j (zeroOrder e (0 : Form M)) x (v x) := by
  have hS := contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const
  have hT : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ (pairDeriv e A B i ⇑v) := fun i =>
    contMDiff_pairDeriv hA hB i v.contMDiff
  have hσ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞
      fun y => hessianSymbol i (pairDeriv e A B i ⇑v y) := fun i =>
    (hessianSymbol i).contMDiff.comp (hT i)
  have hSv : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ fun y => zeroOrder e (0 : Form M) y (v y) :=
    Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (PairValue →L[ℝ] PairValue)) hS v.contMDiff
  have hD : Manifold.frameDeriv e.toFun j ⇑(twistedEnd hA hB v) x =
      (∑ i, hessianSymbol i (Manifold.frameDeriv e.toFun j (pairDeriv e A B i ⇑v) x)) +
        (Manifold.frameDeriv e.toFun j (zeroOrder e (0 : Form M)) x (v x) +
          zeroOrder e (0 : Form M) x (Manifold.frameDeriv e.toFun j ⇑v x)) := by
    rw [funext (twistedEnd_eq_pairDeriv hA hB v)]
    refine (Manifold.frameDeriv_fun_add e.toFun j
      ((contMDiff_finsetSum fun i _ => hσ i).mdifferentiableAt (by simp))
      (hSv.mdifferentiableAt (by simp))).trans (congrArg₂ (· + ·) ?_ ?_)
    · simp only [Fin.sum_univ_three]
      have h01 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, PairValue)
          (fun y => hessianSymbol 0 (pairDeriv e A B 0 ⇑v y) +
            hessianSymbol 1 (pairDeriv e A B 1 ⇑v y)) x :=
        ((hσ 0).add (hσ 1)).mdifferentiableAt (by simp)
      rw [Manifold.frameDeriv_fun_add e.toFun j h01
        ((hσ 2).mdifferentiableAt (by simp)), Manifold.frameDeriv_fun_add e.toFun j
        ((hσ 0).mdifferentiableAt (by simp)) ((hσ 1).mdifferentiableAt (by simp)),
        Manifold.frameDeriv_clm_apply e.toFun j (hessianSymbol 0)
          ((hT 0).mdifferentiableAt (by simp)),
        Manifold.frameDeriv_clm_apply e.toFun j (hessianSymbol 1)
          ((hT 1).mdifferentiableAt (by simp)),
        Manifold.frameDeriv_clm_apply e.toFun j (hessianSymbol 2)
          ((hT 2).mdifferentiableAt (by simp))]
    · exact frameDeriv_fun_apply j (hS.mdifferentiableAt (by simp))
        (v.contMDiff.mdifferentiableAt (by simp))
  rw [twistedEnd_eq_pairDeriv hA hB w, hw]
  have hc : ∀ i, pairDeriv e A B i (pairDeriv e A B j ⇑v) x =
      pairDeriv e A B j (pairDeriv e A B i ⇑v) x +
        ((∑ k, Manifold.structureFunction e.isFrame i j k x • pairDeriv e A B k ⇑v x) +
          valueTwist (curvaturePair e A i j x) (curvaturePair e B i j x) (v x)) := fun i =>
    (sub_eq_iff_eq_add'.1 (pairDeriv_comm hA hB v.contMDiff i j x))
  simp only [hc, map_add, Finset.sum_add_distrib]
  have hj : pairDeriv e A B j ⇑(twistedEnd hA hB v) x =
      (∑ i, hessianSymbol i (pairDeriv e A B j (pairDeriv e A B i ⇑v) x)) +
        (Manifold.frameDeriv e.toFun j (zeroOrder e (0 : Form M)) x (v x) +
          zeroOrder e (0 : Form M) x (pairDeriv e A B j ⇑v x)) := by
    change Manifold.frameDeriv e.toFun j ⇑(twistedEnd hA hB v) x +
      valueTwist (A j x) (B j x) (twistedEnd hA hB v x) = _
    rw [hD, twistedEnd_eq_pairDeriv hA hB v x, map_add, map_sum]
    simp only [pairDeriv, map_add, Finset.sum_add_distrib, hessianSymbol_valueTwist,
      zeroOrder_zero_valueTwist]
    abel
  rw [hj]
  abel

end FarTopology.InstantonClosed
