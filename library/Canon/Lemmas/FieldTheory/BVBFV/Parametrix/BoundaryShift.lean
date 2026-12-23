/-
A shift along the boundary pointing into one part and out of the other.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.StrictlyInward
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The shift of a polarised manifold

A polarised manifold mapped smoothly into a vector space has a smooth function with values there
which at the points of the part `∂₁M` is the image of an inward tangent vector and at those of
`∂₂M` of an outward one.

## Main results

* `BVBFV.tangentCoordChange_single_zero_pos`: changes of charts keep inward vectors inward.
* `BVBFV.exists_boundaryShift`: the function.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- At a boundary point a change of charts sends the first coordinate vector to one with positive
first coordinate. -/
theorem tangentCoordChange_single_zero_pos {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W] {x₀ z : W}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) (hzb : (𝓡∂ (n + 1)).IsBoundaryPoint z) :
    0 < (tangentCoordChange (𝓡∂ (n + 1)) x₀ z z (EuclideanSpace.single 0 1)) 0 := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  set ψ := extChartAt (𝓡∂ (n + 1)) z
  have hd := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1))
    ⟨hz, mem_extChartAt_source z⟩
  have hint : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      w ∈ interior (range (𝓡∂ (n + 1))) ↔ 0 < w 0 := fun w => by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  have h0 : φ z 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hz).1 hzb
  have h0' : ψ z 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source z)).1 hzb
  have hsurj : Function.Surjective
      (tangentCoordChange (𝓡∂ (n + 1)) x₀ z z) := fun v =>
    ⟨tangentCoordChange (𝓡∂ (n + 1)) z x₀ z v,
      (tangentCoordChange_comp (I := 𝓡∂ (n + 1))
        ⟨⟨mem_extChartAt_source z, hz⟩, mem_extChartAt_source z⟩).trans
          (tangentCoordChange_self (I := 𝓡∂ (n + 1)) (mem_extChartAt_source z))⟩
  have hpos : ∃ c : ℝ, 0 < c ∧ ∃ w ∈ interior (range (𝓡∂ (n + 1))),
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) = c • (w - φ z) :=
    ⟨1, one_pos, φ z + EuclideanSpace.single 0 1, (hint _).2 (by simp [h0]), by simp⟩
  obtain ⟨c, hc, w, hw, hAw⟩ := Manifold.exists_smul_sub_of_hasFDerivWithinAt
    (𝓡∂ (n + 1)).convex_range (𝓡∂ (n + 1)).convex_range
    ⟨EuclideanSpace.single 0 1, (hint _).2 (by simp)⟩ (mem_range_self _) hd
    (Eventually.of_forall fun _ => mem_range_self _) hsurj hpos
  rw [hAw]
  have hΘ : (ψ ∘ φ.symm) (φ z) = ψ z := by simp [φ.left_inv hz]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  refine mul_pos hc ?_
  have hw0 := (hint w).1 hw
  show 0 < w 0 - (ψ ∘ φ.symm) (φ z) 0
  rw [hΘ, h0']
  linarith

variable (P : PolarisedManifold n)

/-- The points of the boundary are boundary points. -/
theorem isBoundaryPoint_incl (z : P.N) : (𝓡∂ (n + 1)).IsBoundaryPoint (P.incl z) := by
  have h : P.incl z ∈ range P.incl := mem_range_self z
  rw [P.isBoundary.2.2.1] at h
  exact h

/-- The boundary inclusion is injective. -/
theorem injective_incl : Function.Injective P.incl :=
  P.isBoundary.2.1.injective

/-- **The shift.**  For a smooth map `e` into a vector space there is a smooth `s` which at every
point of `∂₁M` is `de` of an inward vector and at every point of `∂₂M` of an outward one. -/
theorem exists_boundaryShift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : P.M → F} (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e) :
    ∃ s : P.M → F, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ s ∧
      (∀ z ∈ P.aPart, ∃ ξ : EuclideanSpace ℝ (Fin (n + 1)), 0 < ξ 0 ∧
        mvfderiv (𝓡∂ (n + 1)) e (P.incl z) ξ = s (P.incl z)) ∧
      ∀ z ∈ P.bPart, ∃ ξ : EuclideanSpace ℝ (Fin (n + 1)), ξ 0 < 0 ∧
        mvfderiv (𝓡∂ (n + 1)) e (P.incl z) ξ = s (P.incl z) := by
  classical
  set I := 𝓡∂ (n + 1)
  set A := P.incl '' P.aPart
  set B := P.incl '' P.bPart
  have hA : IsClosed A := ((P.isClopen_aPart.1).isCompact.image P.smooth_incl.continuous).isClosed
  have hB : IsClosed B :=
    ((P.isClopen_aPart.2.isClosed_compl).isCompact.image P.smooth_incl.continuous).isClosed
  have hAB : ∀ y, y ∈ A → y ∉ B := by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    exact hz' (injective_incl P h ▸ hz)
  set Dd : P.M → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] F := fun y => mvfderiv I e y with hDd
  set t : P.M → Set F := fun y => {v | (y ∈ A → v ∈ Dd y '' {ξ | 0 < ξ 0}) ∧
    (y ∈ B → v ∈ Dd y '' {ξ | ξ 0 < 0})} with ht
  have hproj : IsLinearMap ℝ fun ξ : EuclideanSpace ℝ (Fin (n + 1)) => ξ 0 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hconv : ∀ y, Convex ℝ (t y) := by
    intro y v hv w hw a b ha hb hab
    exact ⟨fun h => ((convex_halfSpace_gt hproj 0).linear_image
        (Dd y).toLinearMap)
          (hv.1 h) (hw.1 h) ha hb hab,
      fun h => ((convex_halfSpace_lt hproj 0).linear_image
        (Dd y).toLinearMap)
          (hv.2 h) (hw.2 h) ha hb hab⟩
  -- the image of a coordinate field is smooth on the domain of its chart
  have hfield : ∀ x₀ : P.M, ∀ v : EuclideanSpace ℝ (Fin (n + 1)), ∀ y ∈
      (extChartAt I x₀).source, ContMDiffAt I 𝓘(ℝ, F) ∞
        (fun y' => mvfderiv I e y' (tangentCoordChange I x₀ y' y' v)) y := by
    intro x₀ v y hy
    have hy' : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
      rwa [extChartAt_source] at hy
    set f : P.M → F := fun y' =>
      fderivWithin ℝ (e ∘ (extChartAt I x₀).symm) (range I) (extChartAt I x₀ y') v with hf
    have hev : (fun y' => mvfderiv I e y' (tangentCoordChange I x₀ y' y' v)) =ᶠ[𝓝 y] f := by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with q hq
      have hq' : q ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
        rwa [extChartAt_source] at hq
      have h1 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
        (I' := I) (I'' := 𝓘(ℝ, F)) (f := (extChartAt I x₀).symm) (g := e) (s := range I)
        (extChartAt I x₀ q) (he.mdifferentiableAt (by simp))
        (mdifferentiableWithinAt_extChartAt_symm ((extChartAt I x₀).map_source hq))
        (I.uniqueMDiffOn _ (mem_range_self _))
      rw [mfderivWithin_eq_fderivWithin,
        Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange hq',
        (extChartAt I x₀).left_inv hq] at h1
      show mvfderiv I e q (tangentCoordChange I x₀ q q v) = f q
      rw [hf]
      simp only [h1]
      rfl
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hG : ContDiffWithinAt ℝ ∞ (e ∘ (extChartAt I x₀).symm) (range I)
        (extChartAt I x₀ y) := by
      have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, F) ∞
          (e ∘ (extChartAt I x₀).symm) (range I) (extChartAt I x₀ y) :=
        he.contMDiffAt.comp_contMDiffWithinAt _
          (contMDiffWithinAt_extChartAt_symm_range x₀ ((extChartAt I x₀).map_source hy))
      exact h1.contDiffWithinAt
    have hd : ContDiffWithinAt ℝ ∞ (fun q => fderivWithin ℝ (e ∘ (extChartAt I x₀).symm)
        (range I) q v) (range I) (extChartAt I x₀ y) :=
      (hG.fderivWithin_right I.uniqueDiffOn (by simp) (mem_range_self _)).clm_apply
        contDiffWithinAt_const
    rw [← contMDiffWithinAt_univ]
    exact hd.contMDiffWithinAt.comp y (contMDiffAt_extChartAt' hy').contMDiffWithinAt
      fun q _ => mem_range_self _
  have hloc : ∀ x₀ : P.M, ∃ U ∈ 𝓝 x₀, ∃ g : P.M → F,
      ContMDiffOn I 𝓘(ℝ, F) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro x₀
    have hpos : ∀ y ∈ (extChartAt I x₀).source, (y ∈ A ∨ y ∈ B) →
        0 < (tangentCoordChange I x₀ y y (EuclideanSpace.single 0 1)) 0 := by
      rintro y hy (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) <;>
        exact tangentCoordChange_single_zero_pos hy (isBoundaryPoint_incl P z)
    by_cases hx : x₀ ∈ A
    · refine ⟨(extChartAt I x₀).source ∩ Bᶜ, inter_mem ((isOpen_extChartAt_source x₀).mem_nhds
        (mem_extChartAt_source x₀)) (hB.isOpen_compl.mem_nhds (hAB x₀ hx)), _,
        fun y hy => (hfield x₀ (EuclideanSpace.single 0 1) y hy.1).contMDiffWithinAt,
        fun y hy => ⟨fun h => ⟨_, hpos y hy.1 (Or.inl h), rfl⟩, fun h => absurd h hy.2⟩⟩
    · by_cases hx' : x₀ ∈ B
      · refine ⟨(extChartAt I x₀).source ∩ Aᶜ, inter_mem ((isOpen_extChartAt_source x₀).mem_nhds
          (mem_extChartAt_source x₀)) (hA.isOpen_compl.mem_nhds hx), _,
          fun y hy => (hfield x₀ (-EuclideanSpace.single 0 1) y hy.1).contMDiffWithinAt,
          fun y hy => ⟨fun h => absurd h hy.2, fun h => ⟨_, ?_, rfl⟩⟩⟩
        show (tangentCoordChange I x₀ y y (-EuclideanSpace.single 0 1)) 0 < 0
        rw [map_neg]
        simpa using hpos y hy.1 (Or.inr h)
      · refine ⟨Aᶜ ∩ Bᶜ, inter_mem (hA.isOpen_compl.mem_nhds hx) (hB.isOpen_compl.mem_nhds hx'),
          fun _ => 0, contMDiffOn_const,
          fun y hy => ⟨fun h => absurd h hy.1, fun h => absurd h hy.2⟩⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := I) (n := (⊤ : ℕ∞)) hconv
    hloc
  refine ⟨g, g.contMDiff, fun z hz => ?_, fun z hz => ?_⟩
  · exact (hg (P.incl z)).1 ⟨z, hz, rfl⟩
  · exact (hg (P.incl z)).2 ⟨z, hz, rfl⟩

end BVBFV
