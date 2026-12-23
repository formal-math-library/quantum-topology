/-
Spinor fields without zeros, changed in one frame, and the almost complex structures they give.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Readings

/-!
# Spinor fields without zeros

In a frame a spinor field without zeros may be multiplied from the right by quaternions that are `1`
away from a closed part of the frame.  A spinor field without zeros off finitely many interior
points gives a pair.

## Main definitions and results

* `FloerAnalysis.SpinCLift.changeField T i w ψ`: the field `ψ` times `w` in the frame `i`.
* `FloerAnalysis.SpinCLift.IsSpinorField.changeField`: it is a spinor field without zeros.
* `FloerAnalysis.SpinCLift.IsSpinorField.exists_pair`: the pair of a spinor field.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis.SpinCLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {T : SpinCLift g oX} {U V K : Set X} {w : X → ℍ[ℝ]}
  {ψ : T.Index → X → ℍ[ℝ]}

variable (T) in
open Classical in
/-- The spinor field `ψ` multiplied by `w` in the frame `i`. -/
def changeField (i : T.Index) (w : X → ℍ[ℝ]) (ψ : T.Index → X → ℍ[ℝ]) (j : T.Index) (x : X) :
    ℍ[ℝ] :=
  if x ∈ T.baseSet i then T.plus j i x (ψ i x * w x) else ψ j x

theorem IsSpinorField.mono (h : T.IsSpinorField V ψ) (hU : U ⊆ V) : T.IsSpinorField U ψ where
  continuousOn i := (h.continuousOn i).mono (inter_subset_inter_right _ hU)
  plus_apply i j x hx := h.plus_apply i j x ⟨hx.1, hU hx.2⟩
  ne_zero i x hx := h.ne_zero i x ⟨hx.1, hU hx.2⟩

/-- The structure of a spinor field matters only where the field is looked at. -/
theorem IsSpinorOn.congr {J J' : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (h : T.IsSpinorOn V J ψ) (hU : U ⊆ V) (hJ : ∀ x ∈ U, J' x = J x) : T.IsSpinorOn U J' ψ :=
  ⟨h.toIsSpinorField.mono hU, fun i x hx v w e =>
    h.mul_eq i x ⟨hx.1, hU hx.2⟩ v w (hJ x hx.2 ▸ e)⟩

/-- Changes of spinors within one frame are trivial. -/
theorem plus_self {i : T.Index} {x : X} (hx : x ∈ T.baseSet i) (q : ℍ[ℝ]) :
    T.plus i i x q = q := by
  have h := (T.isSpinCMap i i x ⟨hx, hx⟩).norm_apply (T.plus i i x q - q)
  rw [map_sub, T.plus_plus i i i x ⟨⟨hx, hx⟩, hx⟩, sub_self, norm_zero, eq_comm, norm_eq_zero] at h
  exact sub_eq_zero.1 h

/-- **Changing a spinor field in one frame.** -/
theorem IsSpinorField.changeField (hψ : T.IsSpinorField U ψ) {i : T.Index}
    (hw : ContinuousOn w (T.baseSet i ∩ U)) (hw0 : ∀ x ∈ T.baseSet i ∩ U, w x ≠ 0) (hK : IsClosed K)
    (hKi : K ⊆ T.baseSet i) (hw1 : ∀ x ∈ U \ K, w x = 1) :
    T.IsSpinorField U (T.changeField i w ψ) ∧
      (∀ x ∈ T.baseSet i ∩ U, T.changeField i w ψ i x = ψ i x * w x) ∧
        ∀ j, ∀ x ∈ (T.baseSet j ∩ U) \ K, T.changeField i w ψ j x = ψ j x := by
  have hin : ∀ j, ∀ x ∈ T.baseSet i, T.changeField i w ψ j x = T.plus j i x (ψ i x * w x) :=
    fun j x hx => if_pos hx
  have hni : ∀ j, ∀ x ∉ T.baseSet i, T.changeField i w ψ j x = ψ j x := fun j x hx => if_neg hx
  have hout : ∀ j, ∀ x ∈ (T.baseSet j ∩ U) \ K, T.changeField i w ψ j x = ψ j x := by
    rintro j x ⟨⟨hj, hU⟩, hxK⟩
    by_cases hx : x ∈ T.baseSet i
    · rw [hin j x hx, hw1 x ⟨hU, hxK⟩, mul_one, hψ.plus_apply j i x ⟨⟨hj, hx⟩, hU⟩]
    · exact hni j x hx
  refine ⟨⟨fun j => continuousOn_of_locally_continuousOn fun x hx => ?_, fun j k x hx => ?_,
    fun j x hx => ?_⟩, fun x hx => (hin i x hx.1).trans (plus_self hx.1 _), hout⟩
  · by_cases hxK : x ∈ K
    · refine ⟨T.baseSet i, T.isOpen_baseSet i, hKi hxK,
        ContinuousOn.congr ?_ fun y hy => hin j y hy.2⟩
      exact ((T.continuousOn_plus j i).mono fun y hy => ⟨hy.1.1, hy.2⟩).clm_apply
        (((hψ.continuousOn i).mono fun y hy => ⟨hy.2, hy.1.2⟩).mul
          (hw.mono fun y hy => ⟨hy.2, hy.1.2⟩))
    · exact ⟨Kᶜ, hK.isOpen_compl, hxK,
        ((hψ.continuousOn j).mono inter_subset_left).congr fun y hy => hout j y hy⟩
  · by_cases hi : x ∈ T.baseSet i
    · rw [hin j x hi, hin k x hi, T.plus_plus j k i x ⟨hx.1, hi⟩]
    · rw [hni j x hi, hni k x hi, hψ.plus_apply j k x hx]
  · by_cases hi : x ∈ T.baseSet i
    · rw [hin j x hi, ← norm_ne_zero_iff, (T.isSpinCMap j i x ⟨hx.1, hi⟩).norm_apply,
        norm_ne_zero_iff]
      exact mul_ne_zero (hψ.ne_zero i x ⟨hi, hx.2⟩) (hw0 x ⟨hi, hx.2⟩)
    · rw [hni j x hi]
      exact hψ.ne_zero j x hx

/-- The quaternions `q⁻¹ i q` are imaginary units. -/
theorem inv_mul_I_mul_mul_self {q : ℍ[ℝ]} (hq : q ≠ 0) :
    q⁻¹ * (Complex.I : ℍ[ℝ]) * q * (q⁻¹ * (Complex.I : ℍ[ℝ]) * q) = -1 := by
  have hI : (Complex.I : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = -1 := by
    rw [← Quaternion.coeComplex_mul, Complex.I_mul_I]
    ext <;> simp
  rw [mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel_left₀ hq, ← mul_assoc (Complex.I : ℍ[ℝ]), hI,
    neg_one_mul, mul_neg, inv_mul_cancel₀ hq]

/-- The quaternion that multiplies the vectors in a frame as `i` multiplies the spinor field from
the other side. -/
theorem IsSpinorField.mul_conj (hψ : T.IsSpinorField U ψ) {i : T.Index} {x : X}
    (hx : x ∈ T.baseSet i ∩ U) (v : ℍ[ℝ]) :
    ψ i x * ((ψ i x)⁻¹ * (Complex.I : ℍ[ℝ]) * ψ i x * v) = (Complex.I : ℍ[ℝ]) * (ψ i x * v) := by
  rw [mul_assoc, mul_assoc, mul_inv_cancel_left₀ (hψ.ne_zero i x hx)]

/-- In every frame the vector `w` with `ψ w = i ψ v` belongs to the same tangent vector. -/
theorem IsSpinorField.frame_eq (hψ : T.IsSpinorField U ψ) {i j : T.Index} {x : X}
    (hi : x ∈ T.baseSet i) (hj : x ∈ T.baseSet j) (hU : x ∈ U) {v w v' w' : ℍ[ℝ]}
    (hv : T.frame i x v = T.frame j x v') (hw : ψ i x * w = (Complex.I : ℍ[ℝ]) * (ψ i x * v))
    (hw' : ψ j x * w' = (Complex.I : ℍ[ℝ]) * (ψ j x * v')) : T.frame i x w = T.frame j x w' := by
  obtain ⟨M, hM, h⟩ := (T.isSpinCMap i j x ⟨hi, hj⟩).exists_minus
  obtain ⟨u, hu⟩ := ((T.isQuaternionFrame i).bijective hi).2 (T.frame j x w')
  have h1 := h u w' hu (ψ j x)
  rw [hw', hM, h v v' hv, hψ.plus_apply i j x ⟨⟨hi, hj⟩, hU⟩, ← hw] at h1
  rw [mul_left_cancel₀ (hψ.ne_zero i x ⟨hi, hU⟩) h1, hu]

/-- **The structure of a spinor field** in a frame. -/
theorem IsSpinorField.isAlmostComplexFamilyOn (hψ : T.IsSpinorField U ψ) {i : T.Index}
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : ∀ x ∈ U ∩ T.baseSet i, ∀ v,
      J x (T.frame i x v) = T.frame i x ((ψ i x)⁻¹ * (Complex.I : ℍ[ℝ]) * ψ i x * v)) :
    IsAlmostComplexFamilyOn oX (U ∩ T.baseSet i) (fun _ => J) ∧
      IsOrthogonalOn g (U ∩ T.baseSet i) J := by
  have h : ContinuousOn (fun p : ℝ × X => ψ i p.2) (Icc 0 1 ×ˢ (U ∩ T.baseSet i)) :=
    (hψ.continuousOn i).comp continuousOn_snd fun p hp => ⟨hp.2.2, hp.2.1⟩
  have h0 : ∀ x ∈ U ∩ T.baseSet i, ψ i x ≠ 0 := fun x hx => hψ.ne_zero i x ⟨hx.2, hx.1⟩
  exact ((T.isQuaternionFrame i).isAlmostComplexFamilyOn inter_subset_right
    (u := fun p => (ψ i p.2)⁻¹ * (Complex.I : ℍ[ℝ]) * ψ i p.2)
    (((h.inv₀ fun p hp => h0 _ hp.2).mul continuousOn_const).mul h)
    (fun _ _ x hx => inv_mul_I_mul_mul_self (h0 x hx)) fun _ _ => hJ).imp_right
      fun h => h 0 (left_mem_Icc.2 zero_le_one)

/-- **The pair of a spinor field.** -/
theorem IsSpinorField.exists_pair {P : Finset X} (hP : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p)
    (hψ : T.IsSpinorField (P : Set X)ᶜ ψ) :
    ∃ S : AlmostComplexPair oX, S.punctures = P ∧ T.IsSpinorOn (S.punctures : Set X)ᶜ S.J ψ := by
  have hJ : ∀ x : X, ∃ J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      (x ∈ P → J = 0) ∧ (x ∉ P → ∀ i, x ∈ T.baseSet i → ∀ v,
        J (T.frame i x v) = T.frame i x ((ψ i x)⁻¹ * (Complex.I : ℍ[ℝ]) * ψ i x * v)) := fun x => by
    by_cases hx : x ∈ P
    · exact ⟨0, fun _ => rfl, fun h => absurd hx h⟩
    obtain ⟨j, hj⟩ := T.exists_mem_baseSet x
    obtain ⟨J, hJ⟩ := (T.isQuaternionFrame j).exists_mul hj
      ((ψ j x)⁻¹ * (Complex.I : ℍ[ℝ]) * ψ j x)
    refine ⟨J, fun h => absurd h hx, fun _ i hi v => ?_⟩
    obtain ⟨w, hw⟩ := ((T.isQuaternionFrame j).bijective hj).2 (T.frame i x v)
    rw [← hw, hJ]
    exact (hψ.frame_eq hi hj hx hw.symm (hψ.mul_conj ⟨hi, hx⟩ v) (hψ.mul_conj ⟨hj, hx⟩ _)).symm
  choose J hJ0 hJ using hJ
  refine ⟨⟨P, hP, J, hJ0, .of_forall_exists fun x _ => ?_⟩, rfl, hψ, fun i x hx v w e => ?_⟩
  · obtain ⟨i, hi⟩ := T.exists_mem_baseSet x
    exact ⟨T.baseSet i, T.isOpen_baseSet i, hi,
      (hψ.isAlmostComplexFamilyOn fun y hy => hJ y hy.1 i hy.2).1⟩
  · rw [hJ x hx.2 i hx.1] at e
    rw [← ((T.isQuaternionFrame i).bijective hx.1).1 e, hψ.mul_conj hx]

/-- The structure of a spinor field in a frame. -/
theorem IsSpinorOn.apply_frame
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} (h : T.IsSpinorOn U J ψ)
    {i : T.Index} {x : X} (hx : x ∈ T.baseSet i ∩ U) (v : ℍ[ℝ]) :
    J x (T.frame i x v) = T.frame i x ((ψ i x)⁻¹ * (Complex.I : ℍ[ℝ]) * ψ i x * v) := by
  obtain ⟨w, hw⟩ := ((T.isQuaternionFrame i).bijective hx.1).2 (J x (T.frame i x v))
  rw [← hw, mul_left_cancel₀ (h.ne_zero i x hx)
    ((h.mul_eq i x hx v w hw.symm).trans (h.mul_conj hx v).symm)]

/-- The structure of a spinor field is orthogonal. -/
theorem IsSpinorOn.isOrthogonalOn
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} (h : T.IsSpinorOn U J ψ) :
    IsOrthogonalOn g U J := by
  intro x hx
  obtain ⟨i, hi⟩ := T.exists_mem_baseSet x
  exact (h.isAlmostComplexFamilyOn fun y hy v => h.apply_frame ⟨hy.2, hy.1⟩ v).2 x ⟨hx, hi⟩

end FloerAnalysis.SpinCLift
