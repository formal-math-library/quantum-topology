/-
Spinor fields carried along a family of orthogonal almost complex structures.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Family
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.HomotopyTransporter
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Fields

/-!
# Spinor fields along a family of almost complex structures

When a spinor field without zeros gives the first structure of an orthogonal family, another one
gives the last structure.  Time runs in one frame after the other, and there the field is multiplied
by quaternions that carry the imaginary units of the family along.

## Main results

* `FloerAnalysis.SpinCLift.IsSpinorField.mul_eq_of_mem`: one frame shows the structure of a field.
* `FloerAnalysis.SpinCLift.IsSpinorOn.exists_transport`: the spinor field of the last structure.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis.SpinCLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {T : SpinCLift g oX} {U : Set X}

/-- **One frame shows the structure** of a spinor field at a point. -/
theorem IsSpinorField.mul_eq_of_mem {ψ : T.Index → X → ℍ[ℝ]} (hψ : T.IsSpinorField U ψ) {x : X}
    (hx : x ∈ U) {i j : T.Index} (hi : x ∈ T.baseSet i) (hj : x ∈ T.baseSet j)
    {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (h : ∀ v w, J (T.frame i x v) = T.frame i x w →
      ψ i x * w = (Complex.I : ℍ[ℝ]) * (ψ i x * v)) {v w : ℍ[ℝ]}
    (hvw : J (T.frame j x v) = T.frame j x w) :
    ψ j x * w = (Complex.I : ℍ[ℝ]) * (ψ j x * v) := by
  obtain ⟨M, hM, hMP⟩ := (T.isSpinCMap j i x ⟨hj, hi⟩).exists_minus
  obtain ⟨v', hv⟩ := ((T.isQuaternionFrame i).bijective hi).2 (T.frame j x v)
  obtain ⟨w', hw⟩ := ((T.isQuaternionFrame i).bijective hi).2 (T.frame j x w)
  rw [← hψ.plus_apply j i x ⟨⟨hj, hi⟩, hx⟩, ← hMP w w' hw.symm, ← hMP v v' hv.symm,
    h v' w' (by rw [hv, hw, hvw]), hM]

variable [CompactSpace X] [T2Space X]

/-- A spinor field is carried along a family that moves only in a closed part of one frame. -/
private theorem exists_transport_of_subset (hU : IsOpen U) {K : Set X} (hK : IsClosed K)
    {i : T.Index} (hKi : K ⊆ T.baseSet i)
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hH : IsAlmostComplexFamilyOn oX U H) (hg : ∀ t ∈ Icc (0 : ℝ) 1, IsOrthogonalOn g U (H t))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U \ K, H t x = H 0 x)
    {ψ : T.Index → X → ℍ[ℝ]} (hψ : T.IsSpinorOn U (H 0) ψ) : ∃ ψ', T.IsSpinorOn U (H 1) ψ' := by
  classical
  have hA := T.isQuaternionFrame i
  have hV : IsOpen (T.baseSet i ∩ U) := (T.isOpen_baseSet i).inter hU
  obtain ⟨u, huc, hu⟩ := hA.exists_reading inter_subset_left (hH.mono inter_subset_right)
    fun t ht x hx => hg t ht x hx.2
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  have : LocallyCompactSpace ↥(T.baseSet i ∩ U) := hV.locallyCompactSpace
  have hI : ∀ t : ℝ, 1 - max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (max_le zero_le_one (min_le_left _ _)), sub_le_self _ (le_max_left _ _)⟩
  obtain ⟨f, hfc, hf0, hfu, hf1⟩ := exists_transporter_of_homotopy
    (U := fun p : ℝ × ↥(T.baseSet i ∩ U) => u (1 - max 0 (min 1 p.1), p.2))
    (huc.comp_continuous (by fun_prop) fun p => ⟨hI p.1, p.2.2⟩)
    fun p => (hu _ (hI p.1) _ p.2.2).1
  replace hfu : ∀ y, f y * u (1, y) = u (0, y) * f y := fun y => by simpa using hfu y
  let w : X → ℍ[ℝ] := fun x => if h : x ∈ T.baseSet i ∩ U then f ⟨x, h⟩ else 1
  have hw : ∀ y : ↥(T.baseSet i ∩ U), w y = f y := fun y => dif_pos y.2
  have hwc : ContinuousOn w (T.baseSet i ∩ U) :=
    continuousOn_iff_continuous_domRestrict.2 (hfc.congr fun y => (hw y).symm)
  have hw1 : ∀ x ∈ U \ K, w x = 1 := fun x hx => by
    by_cases h : x ∈ T.baseSet i ∩ U
    · rw [hw ⟨x, h⟩]
      refine hf1 _ fun t => ?_
      have key : ∀ t ∈ Icc (0 : ℝ) 1, u (t, x) = u (0, x) := fun t ht => by
        refine mul_right_cancel₀ (one_ne_zero (α := ℍ[ℝ])) ((hA.bijective h.1).1 ?_)
        rw [← (hu t ht x h).2, ← (hu 0 (left_mem_Icc.2 zero_le_one) x h).2, h0 t ht x hx]
      exact (key _ (hI t)).trans (key _ (hI 0)).symm
    · exact dif_neg h
  obtain ⟨hφ, hφi, hφj⟩ := hψ.toIsSpinorField.changeField hwc
    (fun x hx => by rw [hw ⟨x, hx⟩]; exact hf0 _) hK hKi hw1
  refine ⟨_, hφ, fun j x hx v v' hv => ?_⟩
  by_cases hxK : x ∈ K
  · refine hφ.mul_eq_of_mem hx.2 (hKi hxK) hx.1 (fun v v' hv => ?_) hv
    have hxi : x ∈ T.baseSet i ∩ U := ⟨hKi hxK, hx.2⟩
    have hv' : v' = u (1, x) * v := (hA.bijective hxi.1).1 <| by
      rw [← hv, (hu 1 (right_mem_Icc.2 zero_le_one) x hxi).2]
    rw [hφi x hxi, hv', hw ⟨x, hxi⟩, mul_assoc, ← mul_assoc (f _), hfu, mul_assoc,
      ← mul_assoc (ψ i x), hψ.mul_eq i x hxi 1 (u (0, x)) (by
        rw [(hu 0 (left_mem_Icc.2 zero_le_one) x hxi).2, mul_one])]
    simp only [mul_one, mul_assoc]
  · rw [hφj j x ⟨hx, hxK⟩]
    exact hψ.mul_eq j x hx v v' (by
      rw [← h0 1 (right_mem_Icc.2 zero_le_one) x ⟨hx.2, hxK⟩, hv])

/-- **Spinor fields along a family.** -/
theorem IsSpinorOn.exists_transport (hU : IsOpen U)
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hH : IsAlmostComplexFamilyOn oX U H) (hg : ∀ t ∈ Icc (0 : ℝ) 1, IsOrthogonalOn g U (H t))
    {ψ : T.Index → X → ℍ[ℝ]} (hψ : T.IsSpinorOn U (H 0) ψ) : ∃ ψ', T.IsSpinorOn U (H 1) ψ' := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover T.baseSet T.isOpen_baseSet fun x _ =>
    mem_iUnion.2 (T.exists_mem_baseSet x)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t => T.baseSet i) (fun i => T.isOpen_baseSet i) fun x hx => by
      simpa using ht hx
  have hsum : ∀ x, ∑ i, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ x)]
  have hI : ∀ (s : Finset t) x, ∑ i ∈ s, ρ i x ∈ Icc (0 : ℝ) 1 := fun s x =>
    ⟨Finset.sum_nonneg fun i _ => ρ.nonneg i x, (Finset.sum_le_univ_sum_of_nonneg fun i =>
      ρ.nonneg i x).trans (hsum x).le⟩
  suffices h : ∀ s : Finset t, ∃ ψ', T.IsSpinorOn U (fun x => H (∑ i ∈ s, ρ i x) x) ψ' by
    obtain ⟨ψ', hψ'⟩ := h Finset.univ
    exact ⟨ψ', hψ'.congr subset_rfl fun x _ => by rw [hsum]⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨ψ, by simpa using hψ⟩
  | insert a s has ih =>
    obtain ⟨φ, hφ⟩ := ih
    have hJ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, ∑ i ∈ s, ρ i x + r * ρ a x ∈ Icc (0 : ℝ) 1 :=
      fun r hr x => ⟨add_nonneg (hI s x).1 (mul_nonneg hr.1 (ρ.nonneg a x)), by
        have := (hI (insert a s) x).2
        rw [Finset.sum_insert has] at this
        nlinarith [hr.2, ρ.nonneg a x]⟩
    obtain ⟨φ', hφ'⟩ := exists_transport_of_subset hU (isClosed_tsupport (ρ a)) (hρ a)
      (hH.reparam (τ := fun p => ∑ i ∈ s, ρ i p.2 + p.1 * ρ a p.2) (by fun_prop)
        fun r hr x _ => hJ r hr x) (fun r hr x hx => hg _ (hJ r hr x) x hx)
      (fun r _ x hx => by
        simp only [image_eq_zero_of_notMem_tsupport hx.2, mul_zero]) (ψ := φ) (by simpa using hφ)
    exact ⟨φ', hφ'.congr subset_rfl fun x _ => by
      rw [Finset.sum_insert has, one_mul, add_comm]⟩

end FloerAnalysis.SpinCLift
