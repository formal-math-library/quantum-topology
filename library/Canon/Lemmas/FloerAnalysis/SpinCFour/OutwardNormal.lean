/-
Positive normals of complex tangencies told by outward vectors.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Manifold.OrientedBoundary

/-!
# Outward vectors and positive normals

Let `J` be an almost complex structure of an oriented four-manifold and `v` a field on the boundary
such that `J v` points outward.  If `J e = e'` for vectors `e`, `e'` of the boundary, the frame
`(v, J v, e, e')` is positive, so `(J v, v, e, e')` is negative, and `(v, e, e')` is negative for
the orientation of the boundary.

## Main results

* `FloerAnalysis.isPositiveNormal_of_isOutwardPointing`: so `v` is a positive normal for the
  opposite orientation.
-/

open Module Set
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- A vector off a hyperplane in front of a basis of the hyperplane, or in its second place. -/
private theorem exists_swapped_bases {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (h4 : finrank ℝ V' = 4) {E : V →ₗ[ℝ] V'}
    (hE : Function.Injective E) (b : Basis (Fin 3) ℝ V) {n : V'} (hn : ∀ w, n ≠ E w) :
    ∃ c T : Basis (Fin 4) ℝ V', (c 0 = n ∧ ∀ i : Fin 3, c i.succ = E (b i)) ∧
      (T 0 = E (b 0) ∧ T 1 = n ∧ T 2 = E (b 1) ∧ T 3 = E (b 2)) ∧
      c.orientation ≠ T.orientation := by
  have hli : LinearIndependent ℝ (Fin.cons n (E ∘ b) : Fin 4 → V') := by
    refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' E (LinearMap.ker_eq_bot.2 hE),
      fun hs => ?_⟩
    rw [range_comp, ← Submodule.map_span] at hs
    obtain ⟨w, -, hw⟩ := hs
    exact hn w hw.symm
  let c : Basis (Fin 4) ℝ V' := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h4])
  have hc : ∀ i, c i = (Fin.cons n (E ∘ b) : Fin 4 → V') i := fun i => by simp [c]
  have hT : ∀ i, c.reindex (Equiv.swap 0 1) i = c (Equiv.swap 0 1 i) := fun i => by
    rw [Basis.reindex_apply, Equiv.symm_swap]
  refine ⟨c, c.reindex (Equiv.swap 0 1), ⟨hc 0, fun i => hc i.succ⟩, ⟨(hT 0).trans (hc 1),
    (hT 1).trans (hc 0), (hT 2).trans (hc 2), (hT 3).trans (hc 3)⟩, fun h => ?_⟩
  rw [Basis.orientation_eq_iff_det_pos] at h
  have h1 : ⇑(c.reindex (Equiv.swap 0 1)) = c ∘ Equiv.swap 0 1 := funext hT
  rw [h1, AlternatingMap.map_perm, Basis.det_self, Equiv.Perm.sign_swap (by decide)] at h
  norm_num at h

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}

/-- **Normals told by outward vectors.**  A field on the boundary that the almost complex structure
of a pair turns outward is a positive normal of the complex tangencies, for the orientation opposite
to that of the boundary. -/
theorem isPositiveNormal_of_isOutwardPointing (h : oY.IsBoundary j oX) (S : AlmostComplexPair oX)
    {v : ∀ y : Y, TangentSpace (𝓡 3) y}
    (hv : ∀ y, Manifold.IsOutwardPointing (𝓡∂ 4) (j y)
      (S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y)))) :
    IsPositiveNormal (-oY) j S.J v := by
  obtain ⟨hj, -, -, hinj, hd, hor⟩ := h
  intro y
  have hN : ∀ w, S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y)) ≠ mfderiv (𝓡 3) (𝓡∂ 4) j y w :=
    fun w hw => (hv y).notMem_range_mfderiv BoundarylessManifold.isInteriorPoint
      (hj.mdifferentiableAt one_ne_zero) ⟨w, hw.symm⟩
  refine ⟨hN, fun b h0 h12 => ?_⟩
  have hP : j y ∉ S.punctures := fun hy =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (S.isInterior _ hy) (hv y).1
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have h4' : finrank ℝ (TangentSpace (𝓡∂ 4) (j y)) = 4 := h4
  obtain ⟨c, T, ⟨hc0, hc⟩, ⟨hT0, hT1, hT2, hT3⟩, hcT⟩ := exists_swapped_bases h4'
    (E := (mfderiv (𝓡 3) (𝓡∂ 4) j y).toLinearMap) (hinj y) b hN
  have hTo := (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (j y) hP).2 T
    (by rw [hT0, hT1, h0]; rfl) (by rw [hT2, hT3]; exact h12.symm)
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) y) := b.finiteDimensional_of_finite
  refine (Orientation.eq_or_eq_neg _ (oY.toFun y) (Fintype.card_fin _)).resolve_left fun hb =>
    hcT ((Orientation.reindex ℝ (TangentSpace (𝓡∂ 4) (j y)) (finCongr h4.symm)).injective ?_)
  rw [← Basis.orientation_reindex, ← Basis.orientation_reindex, hTo]
  refine (hor y (b.reindex (finCongr h3.symm)) (c.reindex (finCongr h4.symm)) ?_ fun i => ?_).1 hb
  · have h1 : (c.reindex (finCongr h4.symm)) (Fin.cast hd 0) = c 0 := by
      rw [Basis.reindex_apply]
      exact congrArg c (Fin.ext rfl)
    rw [h1, hc0]
    exact hv y
  · have h1 : (c.reindex (finCongr h4.symm)) (Fin.cast hd i.succ) = c (Fin.cast h3 i).succ := by
      rw [Basis.reindex_apply]
      exact congrArg c (Fin.ext rfl)
    rw [h1, hc, Basis.reindex_apply]
    rfl

end FloerAnalysis
