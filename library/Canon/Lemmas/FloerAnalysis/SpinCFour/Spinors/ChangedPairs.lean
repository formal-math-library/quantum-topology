/-
The pairs of spinor fields that differ in one frame are homologous.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Punctures
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Fields
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.FinitePairs

/-!
# Spinor fields that differ in one frame

Let two spinor fields without zeros off finitely many points differ by a quaternion valued function
in a compact part of one frame.  The function is contracted off an embedded one-manifold, so the
pairs of the two fields are homologous.

## Main results

* `FloerAnalysis.SpinCLift.homologous_changeField`: the pairs are homologous.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis.SpinCLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [CompactSpace X] [T2Space X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {T : SpinCLift g oX} {K : Set X} {w : X → ℍ[ℝ]}
  {ψ : T.Index → X → ℍ[ℝ]}

/-- **Spinor fields that differ in one frame** have homologous pairs. -/
theorem homologous_changeField {S S' : AlmostComplexPair oX}
    (h : T.IsSpinorOn (S.punctures : Set X)ᶜ S.J ψ) {i : T.Index}
    (h' : T.IsSpinorOn (S'.punctures : Set X)ᶜ S'.J (T.changeField i w ψ)) {P : Finset X}
    (hP : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) (hw : ContinuousOn w (P : Set X)ᶜ)
    (hw0 : ∀ x ∉ P, w x ≠ 0) (hK : IsClosed K) (hKi : K ⊆ T.baseSet i)
    (hw1 : ∀ x ∉ K, x ∉ P → w x = 1) : S.Homologous S' := by
  classical
  let B := T.baseSet i
  have hA := T.isQuaternionFrame i
  -- the function without the punctures off the compact part
  let w' : X → ℍ[ℝ] := fun x => if x ∈ K then w x else 1
  have hw' : ∀ x ∉ P, w' x = w x := fun x hx => by
    by_cases hxK : x ∈ K
    · exact if_pos hxK
    · exact (if_neg hxK).trans (hw1 x hxK hx).symm
  have hw'1 : ∀ x ∉ K, w' x = 1 := fun x hx => if_neg hx
  have hPK : ∀ x ∉ P.filter (· ∈ K), w' x ≠ 0 := fun x hx => by
    by_cases hxK : x ∈ K
    · have hxP : x ∉ P := fun h => hx (Finset.mem_filter.2 ⟨h, hxK⟩)
      exact (hw' x hxP).trans_ne (hw0 x hxP)
    · exact (hw'1 x hxK).trans_ne one_ne_zero
  have hw'c : ContinuousOn w' (P.filter (· ∈ K) : Set X)ᶜ := fun x hx => by
    by_cases hxK : x ∈ K
    · have hxP : x ∈ (P : Set X)ᶜ := fun h => hx (Finset.mem_filter.2 ⟨h, hxK⟩)
      have h1 := P.finite_toSet.isClosed.isOpen_compl.mem_nhds hxP
      exact ((hw.continuousAt h1).congr (Filter.mem_of_superset h1 fun y hy =>
        (hw' y hy).symm)).continuousWithinAt
    · exact (continuousAt_const.congr (Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hxK)
        fun y hy => (hw'1 y hy).symm)).continuousWithinAt
  obtain ⟨C, -, hC, -, L, W, hL, hLB, hWc, hW⟩ := exists_joinedOff_one_of_punctures oX
    (T.isOpen_baseSet i) (P := P.filter (· ∈ K)) (fun x hx => hKi (Finset.mem_filter.1 hx).2)
    (fun p hp => hP p (Finset.mem_filter.1 hp).1) hw'c hPK hK.isCompact hKi hw'1
  let D : Set X := C ∪ (S.punctures ∪ S'.punctures ∪ P : Finset X)
  have hDC : ∀ x ∉ D, x ∉ C := fun x hx h => hx (.inl h)
  have hDS : ∀ x ∉ D, x ∉ S.punctures := fun x hx h => hx (.inr (by simp [h]))
  have hDS' : ∀ x ∉ D, x ∉ S'.punctures := fun x hx h => hx (.inr (by simp [h]))
  have hDP : ∀ x ∉ D, x ∉ P := fun x hx h => hx (.inr (by simp [h]))
  have hH : ∀ (t : ℝ) (x : X), ∃ J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      (x ∈ B → ∀ v, J (T.frame i x v) = T.frame i x
        ((ψ i x * W (t, x))⁻¹ * (Complex.I : ℍ[ℝ]) * (ψ i x * W (t, x)) * v)) ∧
      (x ∉ B → J = S.J x) := fun t x => by
    by_cases hx : x ∈ B
    · obtain ⟨J, hJ⟩ := hA.exists_mul hx _
      exact ⟨J, fun _ => hJ, fun h => absurd hx h⟩
    · exact ⟨S.J x, fun h => absurd h hx, fun _ => rfl⟩
  choose H hHB hHn using hH
  have hext : ∀ {x} {J J' : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {j},
      x ∈ T.baseSet j → (∀ v, J (T.frame j x v) = J' (T.frame j x v)) → J = J' :=
    fun {x J J' j} hj h => ContinuousLinearMap.ext fun v => by
      obtain ⟨q, rfl⟩ := ((T.isQuaternionFrame j).bijective hj).2 v
      exact h q
  have hJ1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ D, x ∉ L → x ∉ K → H t x = S.J x :=
      fun t ht x hx hxL hxK => by
    by_cases hxB : x ∈ B
    · refine hext hxB fun v => ?_
      rw [hHB t x hxB, ((hW x (hDC x hx)).2.2 t ht).2 hxL, hw'1 x hxK, mul_one,
        h.apply_frame ⟨hxB, hDS x hx⟩]
    · exact hHn t x hxB
  have hψ : ContinuousOn (fun p : ℝ × X => ψ i p.2 * W p) (Icc 0 1 ×ˢ (Dᶜ ∩ B)) :=
    ((h.continuousOn i).comp continuousOn_snd fun p hp => ⟨hp.2.2, hDS _ hp.2.1⟩).mul
      (hWc.mono (prod_mono_right fun x hx => hDC x hx.1))
  have hψ0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Dᶜ ∩ B, ψ i x * W (t, x) ≠ 0 := fun t ht x hx =>
    mul_ne_zero (h.ne_zero i x ⟨hx.2, hDS x hx.1⟩) ((hW x (hDC x hx.1)).2.2 t ht).1
  refine (AlmostComplexPair.homologous_of_liesOnSmoothCurves (K := D) (H := H)
    (hC.isCompact.isClosed.union (Finset.finite_toSet _).isClosed)
    (hC.liesOnSmoothCurves.union (.of_finite (Finset.finite_toSet _))) ?_
    (.of_forall_exists fun x hx => ?_) fun x hx => ⟨?_, ?_⟩).symm
  · exact fun x hx => .inr (by rcases hx with hx | hx <;> simp [Finset.mem_coe.1 hx])
  · by_cases hxB : x ∈ B
    · exact ⟨B, T.isOpen_baseSet i, hxB, (hA.isAlmostComplexFamilyOn inter_subset_right
        (((hψ.inv₀ fun p hp => hψ0 _ hp.1 _ hp.2).mul continuousOn_const).mul hψ)
        (fun t ht x hx => inv_mul_I_mul_mul_self (hψ0 t ht x hx))
        fun t _ x hx => hHB t x hx.2).1⟩
    · exact ⟨(L ∪ K)ᶜ, (hL.isClosed.union hK).isOpen_compl,
        fun h => hxB (h.elim (fun h => hLB h) fun h => hKi h),
        (S.isAlmostComplex.mono fun y hy => hDS y hy.1).congr fun t ht y hy =>
          hJ1 t ht y hy.1 (fun h => hy.2 (.inl h)) fun h => hy.2 (.inr h)⟩
  · by_cases hxB : x ∈ B
    · refine hext hxB fun v => ?_
      rw [hHB 0 x hxB, (hW x (hDC x hx)).1, hw' x (hDP x hx), h'.apply_frame ⟨hxB, hDS' x hx⟩,
        show T.changeField i w ψ i x = ψ i x * w x from (if_pos hxB).trans (plus_self hxB _)]
    · obtain ⟨j, hj⟩ := T.exists_mem_baseSet x
      rw [hHn 0 x hxB]
      refine hext hj fun v => ?_
      rw [h.apply_frame ⟨hj, hDS x hx⟩, h'.apply_frame ⟨hj, hDS' x hx⟩,
        show T.changeField i w ψ j x = ψ j x from if_neg hxB]
  · by_cases hxB : x ∈ B
    · refine hext hxB fun v => ?_
      rw [hHB 1 x hxB, (hW x (hDC x hx)).2.1, Pi.one_apply, mul_one,
        h.apply_frame ⟨hxB, hDS x hx⟩]
    · exact hHn 1 x hxB

end FloerAnalysis.SpinCLift
