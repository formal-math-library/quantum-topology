/-
Real changes of frame with null-homotopic edges have the sign one.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.RealChange
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.SmoothContraction
import Canon.Lemmas.Matrix.DetPosMul
import Mathlib.Analysis.Matrix.Normed

/-!
# The edges of a real change of frame

On an edge of the strip a real change is a loop of real matrices.  If these loops are null-homotopic
on both edges, the change leaves the orientations of normal forms alone.

## Main definitions

* `FloerAnalysis.Orientation.ofRealMatrix`: the complex linear map of a real matrix.
* `FloerAnalysis.Orientation.HasEdgeClass`: the class of the loop on an edge.

## Main results

* `FloerAnalysis.Orientation.HasEdgeClass.mul`: the class of a product.
* `FloerAnalysis.Orientation.HasChangeSign.of_edgeClass_one`: null-homotopic edges.
-/

open Set HeegaardFloer Matrix unitInterval
open scoped ContDiff Topology Matrix.Norms.Elementwise

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

variable (d) in
/-- The complex linear map of a real matrix. -/
def ofRealMatrix : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ofMatrix (A.map Complex.ofRealHom)
      map_add' := fun A B => by
        ext v : 1
        simp [Matrix.map_add, Matrix.add_mulVec]
      map_smul' := fun c A => by
        ext v k
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }

/-- The map of a real matrix as that of a complex one. -/
theorem ofRealMatrix_apply (A : Matrix (Fin d) (Fin d) ℝ) :
    ofRealMatrix d A = ofMatrix (A.map Complex.ofRealHom) := rfl

/-- The map of the identity matrix. -/
@[simp]
theorem ofRealMatrix_one : ofRealMatrix d 1 = 1 := by
  rw [ofRealMatrix_apply, Matrix.map_one _ (map_zero _) (map_one _), ofMatrix_one]

/-- The map of a product. -/
theorem ofRealMatrix_mul (A B : Matrix (Fin d) (Fin d) ℝ) :
    ofRealMatrix d (A * B) = ofRealMatrix d A * ofRealMatrix d B := by
  rw [ofRealMatrix_apply, Matrix.map_mul, ofMatrix_mul]
  rfl

/-- The complex determinant of a real matrix. -/
theorem det_toMatrixC_ofRealMatrix (A : Matrix (Fin d) (Fin d) ℝ) :
    (toMatrixC (ofRealMatrix d A)).det = A.det := by
  rw [ofRealMatrix_apply, toMatrixC_ofMatrix]
  exact (Complex.ofRealHom.map_det A).symm

/-- A matrix of positive determinant gives an invertible map. -/
theorem isUnit_ofRealMatrix {A : Matrix (Fin d) (Fin d) ℝ} (h : A ∈ DetPos (Fin d)) :
    IsUnit (ofRealMatrix d A) := isUnit_ofMatrix <| by
  have h' : (A.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt h)
  rwa [← det_toMatrixC_ofRealMatrix, ofRealMatrix_apply, toMatrixC_ofMatrix] at h'

/-- Real matrices keep the real vectors. -/
theorem ofRealMatrix_mem_realVectors (A : Matrix (Fin d) (Fin d) ℝ) {v : Fin d → ℂ}
    (hv : v ∈ realVectors d) : ofRealMatrix d A v ∈ realVectors d := fun k => by
  simp [ofRealMatrix_apply, Matrix.mulVec, dotProduct, hv _]

variable {M N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a b : Fin d → ℝ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {η : ℤ}

/-- A smooth field of real matrices of positive determinant that tends to one is a real change. -/
theorem isRealChange_of_real (hM : ContDiffOn ℝ ∞ M strip)
    (h : ∀ p ∈ strip, ∃ A ∈ DetPos (Fin d), M p = ofRealMatrix d A)
    (hl : ∀ ε : ℤˣ, EndLimit M (fun _ => 1) ε) : IsRealChange M where
  contDiffOn := hM
  isUnit p hp := by
    obtain ⟨A, hA, e⟩ := h p hp
    exact e ▸ isUnit_ofRealMatrix hA
  commute p hp := by
    obtain ⟨A, -, e⟩ := h p hp
    exact e ▸ commute_ofMatrix _
  mem_realVectors p hp _ v hv := by
    obtain ⟨A, -, e⟩ := h p hp
    exact e ▸ ofRealMatrix_mem_realVectors A hv
  endLimit := hl

section Signs

variable (ha : IsGeneric a) (hb : IsGeneric b) (hs : IsModelSign a b sgn)
include ha hb hs

/-- Real changes joined by a segment of invertible fields have one sign. -/
theorem HasChangeSign.of_segment (h : HasChangeSign a b sgn M η) (hM : IsRealChange M)
    (hN : IsRealChange N)
    (hu : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit ((1 - τ) • M p + τ • N p)) :
    HasChangeSign a b sgn N η := by
  have e0 : M = fun p => (1 - (0 : ℝ)) • M p + (0 : ℝ) • N p := funext fun p => by module
  have e1 : N = fun p => (1 - (1 : ℝ)) • M p + (1 : ℝ) • N p := funext fun p => by module
  rw [e0] at h
  rw [e1]
  refine h.of_path (Q := fun τ p => (1 - τ) • M p + τ • N p) ha hb hs (fun τ hτ =>
    ⟨(hM.contDiffOn.const_smul (1 - τ)).add (hN.contDiffOn.const_smul τ), hu τ hτ, fun p hp =>
      (commute_smul (hM.commute p hp) _).add_left (commute_smul (hN.commute p hp) _),
      fun p hp he v hv k => ?_, fun ε => ((hM.endLimit ε).combination (hN.endLimit ε)
        (1 - τ) τ).congr_limit fun s _ => by module⟩) ⟨?_, fun v => ?_⟩
  · simp [hM.mem_realVectors p hp he v hv k, hN.mem_realVectors p hp he v hv k]
  · obtain ⟨C, hC⟩ := hM.exists_bound
    obtain ⟨C', hC'⟩ := hN.exists_bound
    exact isSupContinuous_segment continuousOn_id (C := C' + C) fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))
  · obtain ⟨C, hC⟩ := hM.exists_bound_fderivWithin v
    obtain ⟨C', hC'⟩ := hN.exists_bound_fderivWithin v
    refine (isSupContinuous_segment (c := id) continuousOn_id (C := C' + C)
      (S := fun p => fderivWithin ℝ M strip p v) (S' := fun p => fderivWithin ℝ N strip p v)
      fun p hp => (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))).congr
        fun τ _ p hp => ?_
    have h1 := ((hM.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 := ((hN.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    beta_reduce
    rw [((h1.fun_const_smul (1 - τ)).fun_add (h2.fun_const_smul τ)).fderivWithin
      (uniqueDiffOn_strip p hp)]
    rfl

/-- **A null-homotopic edge** belongs to a real change of sign one that is one on the other edge. -/
theorem exists_change_of_homotopic_refl {e : ℝ} (he : e = 0 ∨ e = 1) (hM : IsRealChange M)
    {p : Path (1 : ↥(DetPos (Fin d))) 1} (hp : p.Homotopic (.refl 1))
    (hpM : ∀ t, M (e, t) = ofRealMatrix d (p (sigmoid t)).1) :
    ∃ F, IsRealChange F ∧ HasChangeSign a b sgn F 1 ∧ (∀ t, F (e, t) = M (e, t)) ∧
      ∀ t, F (1 - e, t) = 1 := by
  have hU : IsOpen (DetPos (Fin d)) := isOpen_lt continuous_const continuous_id.matrix_det
  obtain ⟨K, T, hK, hK0, hKT, hKU⟩ := exists_smooth_contraction hU hp
  set c : ℝ → ℝ := fun s => e * s + (1 - e) * (1 - s) with hc
  have hcs : ContDiff ℝ ∞ c := by fun_prop
  have hcI : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rcases he with rfl | rfl <;> exact ⟨by simp [hc, hs.1, hs.2], by simp [hc, hs.1, hs.2]⟩
  have hce : c e = 1 ∧ c (1 - e) = 0 := by rcases he with rfl | rfl <;> simp [hc]
  have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have hfar : ∀ (ε : ℤˣ) (t : ℝ), T ≤ ((ε : ℤ) : ℝ) * t → T ≤ |t| := fun ε t h => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (by simpa using h : T ≤ t).trans (le_abs_self t)
    · exact (by simpa using h : T ≤ -t).trans (neg_le_abs t)
  -- the contraction
  set G : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    ofRealMatrix d (K (q.1 * c q.2.1, q.2.2)) with hG
  have hGs : ContDiff ℝ ∞ G := (ofRealMatrix d).contDiff.comp (hK.comp ((contDiff_fst.mul
    (hcs.comp (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)))
  have hGT : ∀ τ, ∀ q : ℝ × ℝ, T ≤ |q.2| → G (τ, q) = 1 := fun τ q hq => by
    simp only [hG, hKT _ _ hq]
    exact ofRealMatrix_one
  have hGr : ∀ τ ∈ Icc (0 : ℝ) 1, IsRealChange fun q => G (τ, q) := fun τ hτ =>
    isRealChange_of_real (hGs.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun q hq => ⟨_, by
        simpa using hKU ⟨τ * c q.1, mul_nonneg hτ.1 (hcI _ hq.1).1,
          mul_le_one₀ hτ.2 (hcI _ hq.1).1 (hcI _ hq.1).2⟩ 0 q.2, rfl⟩)
      fun ε => (EndLimit.const 1 ε).congr fun q _ hq => hGT τ q (hfar ε _ hq)
  have hG1 : HasChangeSign a b sgn (fun q => G (1, q)) 1 := by
    refine HasChangeSign.of_path (Q := fun τ q => G (τ, q)) ha hb hs ?_ hGr
      ⟨isSupContinuous_of_static hGs.continuous.continuousOn fun τ _ q _ hq => hGT τ q hq.le,
        fun v => isSupContinuous_fderivWithin_of_static hGs.contDiffOn
          (fun τ _ q _ hq => hGT τ q hq.le) v⟩
    have e0 : (fun q => G (0, q)) = fun _ => 1 := funext fun q => by
      simp only [hG, zero_mul, hK0]
      exact ofRealMatrix_one
    rw [e0]
    exact IsChange.hasChangeSign ha hb hs ⟨contDiffOn_const, fun _ _ => isUnit_one,
      fun _ _ => Commute.one_left _, fun _ _ _ => rfl, fun ε => EndLimit.const 1 ε⟩
  -- the repair
  set F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    G (1, q) + c q.1 • (M (e, q.2) - ofRealMatrix d (K (1, q.2))) with hF
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ strip, ∃ A ∈ DetPos (Fin d),
      (1 - τ) • G (1, q) + τ • F q = ofRealMatrix d A := fun τ hτ q hq =>
    ⟨_, hKU ⟨c q.1, hcI _ hq.1⟩ ⟨τ * c q.1, mul_nonneg hτ.1 (hcI _ hq.1).1,
      mul_le_one₀ hτ.2 (hcI _ hq.1).1 (hcI _ hq.1).2⟩ q.2, by
        simp only [hF, hG, one_mul, hpM, map_add, map_smul, map_sub]
        module⟩
  have hedge : ContDiff ℝ ∞ fun q : ℝ × ℝ => M (e, q.2) := contDiffOn_univ.1 <|
    hM.contDiffOn.comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun q _ => ⟨heI, mem_univ _⟩
  have hFr : IsRealChange F := by
    refine isRealChange_of_real ((hGs.comp (contDiff_const.prodMk contDiff_id)).add
      ((hcs.comp contDiff_fst).smul (hedge.sub ((ofRealMatrix d).contDiff.comp
        (hK.comp (contDiff_const.prodMk contDiff_snd)))))).contDiffOn (fun q hq => ?_) fun ε => ?_
    · obtain ⟨A, hA, h⟩ := hseg 1 (right_mem_Icc.2 zero_le_one) q hq
      exact ⟨A, hA, by rw [← h]; module⟩
    · refine ((((EndLimit.of_fst hcs.contDiffOn ε).prodMk
        ((hM.endLimit ε).atEdge heI)).comp_contDiff
          (Φ := fun q : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => 1 + q.1 • (q.2 - 1))
          (contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const)))).congr
            (T₀ := T) fun q _ hq => ?_).congr_limit fun s _ => by simp
      simp only [hF, hGT 1 q (hfar ε _ hq), hKT _ _ (hfar ε _ hq)]
      rw [DetPos.coe_one, ofRealMatrix_one]
  refine ⟨F, hFr, hG1.of_segment ha hb hs (hGr 1 (right_mem_Icc.2 zero_le_one)) hFr
    fun τ hτ q hq => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨A, hA, h⟩ := hseg τ hτ q hq
    exact h ▸ isUnit_ofRealMatrix hA
  · simp only [hF, hG, hce.1, one_mul]
    module
  · simp only [hF, hG, hce.2, one_mul, hK0]
    rw [DetPos.coe_one, ofRealMatrix_one]
    module

end Signs

/-- Pointwise products of homotopic loops at the identity are homotopic. -/
theorem homotopic_of_mul {p q r p' q' r' : Path (1 : ↥(DetPos (Fin d))) 1}
    (hp : p.Homotopic p') (hq : q.Homotopic q') (h : ∀ t, r t = p t * q t)
    (h' : ∀ t, r' t = p' t * q' t) : r.Homotopic r' := by
  obtain ⟨P⟩ := hp
  obtain ⟨Q⟩ := hq
  refine ⟨{
    toFun := fun a => P a * Q a
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · rw [P.apply_zero, Q.apply_zero]
    exact (h t).symm
  · rw [P.apply_one, Q.apply_one]
    exact (h' t).symm
  · show P (s, t) * Q (s, t) = r t
    rw [h]
    rcases ht with rfl | rfl
    · rw [P.source, Q.source, p.source, q.source]
    · rw [P.target, Q.target, p.target, q.target]

/-- The pointwise product of two loops at the identity has the product of their classes, in either
order. -/
theorem fromPath_mk_of_mul {p q r : Path (1 : ↥(DetPos (Fin d))) 1} (h : ∀ t, r t = p t * q t) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) =
        FundamentalGroup.fromPath (.mk p) * FundamentalGroup.fromPath (.mk q) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) =
        FundamentalGroup.fromPath (.mk q) * FundamentalGroup.fromPath (.mk p) := by
  have key {u v : Path (1 : ↥(DetPos (Fin d))) 1} (hw : r.Homotopic (v.trans u)) :
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) =
        FundamentalGroup.fromPath (.mk u) * FundamentalGroup.fromPath (.mk v) :=
    (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hw)).trans
      (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk_trans v u))
  refine ⟨key (homotopic_of_mul ⟨(Path.Homotopy.reflTrans p).symm⟩
    ⟨(Path.Homotopy.transRefl q).symm⟩ h fun t => ?_), key (homotopic_of_mul
      ⟨(Path.Homotopy.transRefl p).symm⟩ ⟨(Path.Homotopy.reflTrans q).symm⟩ h fun t => ?_)⟩ <;>
  · simp only [Path.trans_apply]
    split_ifs <;> simp

/-- The classes of loops of matrices of positive determinant commute. -/
theorem fundamentalGroup_detPos_mul_comm (x y : FundamentalGroup ↥(DetPos (Fin d)) 1) :
    x * y = y * x := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
  have h := fromPath_mk_of_mul (r := (p.mul q).cast (mul_one 1).symm (mul_one 1).symm) fun _ => rfl
  exact h.1.symm.trans h.2

/-- The edge `s = e` of `M` is a loop of real matrices in the class `x`. -/
def HasEdgeClass (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (e : ℝ)
    (x : FundamentalGroup ↥(DetPos (Fin d)) 1) : Prop :=
  ∃ p : Path (1 : ↥(DetPos (Fin d))) 1, FundamentalGroup.fromPath (.mk p) = x ∧
    ∀ t, M (e, t) = ofRealMatrix d (p (sigmoid t)).1

/-- The class of a product. -/
theorem HasEdgeClass.mul {e : ℝ} {x y : FundamentalGroup ↥(DetPos (Fin d)) 1}
    (h : HasEdgeClass M e x) (h' : HasEdgeClass N e y) :
    HasEdgeClass (fun p => M p * N p) e (x * y) := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨q, rfl, hq⟩ := h'
  exact ⟨(p.mul q).cast (mul_one 1).symm (mul_one 1).symm, (fromPath_mk_of_mul fun t => rfl).1,
    fun t => (congrArg₂ (· * ·) (hp t) (hq t)).trans (ofRealMatrix_mul _ _).symm⟩

/-- **A real change with null-homotopic edges** has the sign one. -/
theorem HasChangeSign.of_edgeClass_one (ha : IsGeneric a) (hb : IsGeneric b)
    (hs : IsModelSign a b sgn) (hM : IsRealChange M) (h0 : HasEdgeClass M 0 1)
    (h1 : HasEdgeClass M 1 1) : HasChangeSign a b sgn M 1 := by
  obtain ⟨p, hp, hpM⟩ := h0
  obtain ⟨q, hq, hqM⟩ := h1
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := exists_change_of_homotopic_refl ha hb hs (.inl rfl) hM
    (Path.Homotopic.Quotient.eq.1 hp) hpM
  obtain ⟨G, hG, hGs, hG1, hG0⟩ := exists_change_of_homotopic_refl ha hb hs (.inr rfl) hM
    (Path.Homotopic.Quotient.eq.1 hq) hqM
  rw [sub_zero] at hF1
  rw [sub_self] at hG0
  have hFG := hF.mul hG
  have hD := hM.mul hFG.inverse
  have hDc : IsChange fun p => M p * Ring.inverse (F p * G p) :=
    ⟨hD.contDiffOn, hD.isUnit, hD.commute, fun ⟨s, t⟩ hst hs' => by
      have hu := hM.isUnit (s, t) hst
      rcases hs' with h | h <;> obtain rfl : s = _ := h
      · simp only [hF0, hG0, mul_one]
        exact Ring.mul_inverse_cancel _ hu
      · simp only [hF1, hG1, one_mul]
        exact Ring.mul_inverse_cancel _ hu, hD.endLimit⟩
  refine (((hDc.hasChangeSign ha hb hs).mul ha hb hs (hFs.mul ha hb hs hGs hF hG) hD hFG).congr
    ha hb hs (hD.mul hFG) fun p hp => ?_)
  simp only [mul_assoc, Ring.inverse_mul_cancel _ (hFG.isUnit p hp), mul_one]

end FloerAnalysis.Orientation
