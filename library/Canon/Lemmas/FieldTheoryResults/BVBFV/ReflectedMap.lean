/-
A second map with the same boundary values whose differential there is reflected.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.Manifold.AngularForm.Data
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Reflected maps

For a smooth map `e` of a compact manifold with boundary into a vector space there is a smooth map
with the same values on the boundary whose differential at a boundary point is that of `e` after
a reflection of the tangent space in the boundary hyperplane.  For an embedding this is the map
that makes the image charges of a kernel `(x, y) ↦ e x - e y`.

## Main results

* `FieldTheoryResults.BVBFV.exists_reflectedMap`: the map.
* `FieldTheoryResults.BVBFV.eq_and_apply_zero_eq_zero_of_reflection`: two half space vectors of which one is
  the reflection of the other are equal and tangent to the boundary.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ}

/-- Two vectors of the closed half space, one the image of the other by a reflection in the
hyperplane, are equal and lie in the hyperplane. -/
theorem eq_and_apply_zero_eq_zero_of_reflection {v w ν : EuclideanSpace ℝ (Fin (n + 1))}
    (hν : ν 0 = 1) (hv : 0 ≤ v 0) (hw : 0 ≤ w 0) (h : w = v - (2 * v 0) • ν) :
    v = w ∧ v 0 = 0 := by
  have h0 : w 0 = -(v 0) := by
    rw [h]
    simp [hν]
    ring
  have hv0 : v 0 = 0 := le_antisymm (by linarith) hv
  refine ⟨?_, hv0⟩
  rw [h, hv0, mul_zero, zero_smul, sub_zero]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a boundary point a change of charts multiplies the coordinate `0` of a vector by that of the
image of the unit vector. -/
theorem tangentCoordChange_apply_zero_eq_mul {x x' z : W}
    (hx : z ∈ (extChartAt (𝓡∂ (n + 1)) x).source) (hx' : z ∈ (extChartAt (𝓡∂ (n + 1)) x').source)
    (hzb : (𝓡∂ (n + 1)).IsBoundaryPoint z) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    tangentCoordChange (𝓡∂ (n + 1)) x x' z v 0 =
      v 0 * tangentCoordChange (𝓡∂ (n + 1)) x x' z (EuclideanSpace.single 0 1) 0 := by
  rw [extChartAt_source] at hx hx'
  have h0 : (v - v 0 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 0 := by simp
  have h := Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero hx hx' hzb h0
  rw [map_sub, map_smul] at h
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_eq_zero] at h
  exact h

/-- The derivative of a smooth map read in a chart, at a fixed vector, is smooth on the domain of
the chart. -/
theorem contMDiffOn_fderivWithin_comp_symm {e : W → F}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e) (x₀ : W) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞
      (fun y => fderivWithin ℝ (e ∘ (extChartAt (𝓡∂ (n + 1)) x₀).symm)
        (extChartAt (𝓡∂ (n + 1)) x₀).target (extChartAt (𝓡∂ (n + 1)) x₀ y) v)
      (extChartAt (𝓡∂ (n + 1)) x₀).source := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have h : ContDiffOn ℝ ∞ (fun a => fderivWithin ℝ (e ∘ φ.symm) φ.target a v) φ.target := by
    refine (ContDiffOn.fderivWithin ?_ (AngularForm.uniqueDiffOn_target x₀) le_rfl).clm_apply
      contDiffOn_const
    exact contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  refine h.contMDiffOn.comp ?_ fun y hy => φ.map_source hy
  rw [extChartAt_source]
  exact contMDiffOn_extChartAt

/-- **The reflected map.** -/
theorem exists_reflectedMap [T2Space W] [CompactSpace W] {e : W → F}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e) :
    ∃ e' : W → F, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) ∞ e' ∧
      (∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint z → e' z = e z) ∧
      ∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint z → ∃ ν : EuclideanSpace ℝ (Fin (n + 1)), ν 0 = 1 ∧
        ∀ v : EuclideanSpace ℝ (Fin (n + 1)), mvfderiv (𝓡∂ (n + 1)) e' z v =
          mvfderiv (𝓡∂ (n + 1)) e z (v - (2 * v 0) • ν) := by
  classical
  set I := 𝓡∂ (n + 1)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : W => (extChartAt I x).source) (fun x => isOpen_extChartAt_source x)
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (s := (univ : Set W))
    isClosed_univ (fun i : t => (extChartAt I i.val).source)
    (fun i => isOpen_extChartAt_source i.val) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  set D₀ : W → W → F := fun x₀ y => fderivWithin ℝ (e ∘ (extChartAt I x₀).symm)
    (extChartAt I x₀).target (extChartAt I x₀ y) (EuclideanSpace.single 0 1) with hD₀
  set S : t → W → F := fun i y => extChartAt I i.val y 0 • D₀ i.val y with hS
  have hc : ∀ i : t, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => extChartAt I i.val y 0)
      (extChartAt I i.val).source := fun i => by
    rw [extChartAt_source]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt
  have hSs : ∀ i : t, ContMDiffOn I 𝓘(ℝ, F) ∞ (S i) (extChartAt I i.val).source := fun i =>
    (hc i).smul (contMDiffOn_fderivWithin_comp_symm he i.val _)
  set T : t → W → F := fun i y => f i y • S i y with hT
  have hTs : ∀ i, ContMDiff I 𝓘(ℝ, F) ∞ (T i) := fun i =>
    (f.contMDiff_smul fun x hx => (hSs i).contMDiffAt
      ((isOpen_extChartAt_source i.val).mem_nhds (hf i hx))).of_le le_rfl
  have hT0 : ∀ i z, I.IsBoundaryPoint z → T i z = 0 := fun i z hz => by
    by_cases hzi : z ∈ (extChartAt I i.val).source
    · show f i z • extChartAt I i.val z 0 • D₀ i.val z = 0
      rw [(Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hzi).1 hz, zero_smul, smul_zero]
    · have hne : z ∉ tsupport (f i) := fun h => hzi (hf i h)
      simp [hT, image_eq_zero_of_notMem_tsupport hne]
  -- the differential of one term at a boundary point
  have hdT : ∀ i z, I.IsBoundaryPoint z → ∃ ν : EuclideanSpace ℝ (Fin (n + 1)), ν 0 = f i z ∧
      ∀ v : EuclideanSpace ℝ (Fin (n + 1)), mvfderiv I (T i) z v = mvfderiv I e z (v 0 • ν) := by
    intro i z hzb
    by_cases hzt : z ∈ tsupport (f i)
    swap
    · refine ⟨0, by rw [image_eq_zero_of_notMem_tsupport hzt]; rfl, fun v => ?_⟩
      have hev : T i =ᶠ[𝓝 z] fun _ => (0 : F) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzt] with y hy
        simp [hT, show f i y = 0 from hy]
      have h0 : mvfderiv I (T i) z = 0 := by
        rw [← mvfderiv_const (I := I) (0 : F) (x := z)]
        simp only [mvfderiv, hev.mfderiv_eq]
        rfl
      rw [h0, smul_zero]
      exact (map_zero (mvfderiv I e z)).symm
    have hzs : z ∈ (extChartAt I i.val).source := hf i hzt
    set x₀ := i.val
    set φ := extChartAt I x₀
    set a := tangentCoordChange I x₀ z z (EuclideanSpace.single 0 1) with ha
    set lam := tangentCoordChange I z x₀ z (EuclideanSpace.single 0 1) 0 with hlam
    have hone : a 0 * lam = 1 := by
      have h1 : tangentCoordChange I z x₀ z a = EuclideanSpace.single 0 1 :=
        (tangentCoordChange_comp (I := I)
          ⟨⟨hzs, mem_extChartAt_source z⟩, hzs⟩).trans (tangentCoordChange_self hzs)
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h1
      rw [tangentCoordChange_apply_zero_eq_mul (mem_extChartAt_source z) hzs hzb a] at h2
      exact h2.trans (by simp)
    refine ⟨(f i z * lam) • a, ?_, fun v => ?_⟩
    · simp [mul_assoc, mul_comm lam, hone]
    have hz0 : φ z 0 = 0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hzs).1 hzb
    have hnhds := (isOpen_extChartAt_source (I := I) x₀).mem_nhds hzs
    have hdc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => φ y 0) z :=
      ((hc i).contMDiffAt hnhds).mdifferentiableAt (by simp)
    have hdW : MDifferentiableAt I 𝓘(ℝ, F) (D₀ x₀) z :=
      ((contMDiffOn_fderivWithin_comp_symm he x₀ _).contMDiffAt hnhds).mdifferentiableAt (by simp)
    have hdf : MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) z := (f i).contMDiff.mdifferentiableAt (by simp)
    have hcv : mvfderiv I (fun y => φ y 0) z v = v 0 * lam := by
      have hz' : z ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source := by
        rwa [← extChartAt_source (I := I)]
      have h := mfderiv_comp z
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contMDiff.mdifferentiableAt
          (n := ∞) (by simp)) (mdifferentiableAt_extChartAt (I := I) hz')
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
        Manifold.mfderiv_extChartAt_eq_tangentCoordChange hz'] at h
      have h' := DFunLike.congr_fun h v
      rw [hlam, ← tangentCoordChange_apply_zero_eq_mul (mem_extChartAt_source z) hzs hzb v]
      exact h'
    have hWz : D₀ x₀ z = mvfderiv I e z a := by
      have hd := (AngularForm.hasFDerivWithinAt_comp_symm (I := I) (f := e) x₀
        (φ.map_source hzs) (he.mdifferentiableAt (by simp))).fderivWithin
          (I.uniqueDiffOn _ (extChartAt_target_subset_range x₀ (φ.map_source hzs)))
      simp only [hD₀]
      rw [AngularForm.fderivWithin_target _ x₀ (φ.map_source hzs), hd,
        ha]
      show (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] F from
        mfderiv I 𝓘(ℝ, F) e (φ.symm (φ z))) (tangentCoordChange I x₀ (φ.symm (φ z))
          (φ.symm (φ z)) _) = _
      rw [φ.left_inv hzs]
      rfl
    have hTeq : T i = fun y => (f i y * φ y 0) • D₀ x₀ y := by
      funext y
      simp only [hT, hS, smul_smul]
      rfl
    have hmul : mvfderiv I (fun y => f i y * φ y 0) z v = f i z * (v 0 * lam) := by
      rw [show (fun y => f i y * φ y 0) = (⇑(f i)) * fun y => φ y 0 from rfl,
        mvfderiv_mul hdf hdc]
      simp only [hz0, zero_smul, add_zero]
      exact congrArg (f i z * ·) hcv
    rw [hTeq, show (fun y => (f i y * φ y 0) • D₀ x₀ y) =
      (fun y => f i y * φ y 0) • D₀ x₀ from rfl,
      mvfderiv_smul
        (show MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => f i y * φ y 0) z from hdf.mul hdc) hdW]
    simp only [hz0, mul_zero, zero_smul, zero_add, hWz]
    show mvfderiv I (fun y => f i y * φ y 0) z v • mvfderiv I e z a = _
    rw [hmul, smul_smul]
    refine Eq.trans ?_ (map_smul (mvfderiv I e z) _ a).symm
    congr 1
    ring
  have hsum : ∀ s : Finset t, ContMDiff I 𝓘(ℝ, F) ∞ (fun y => ∑ i ∈ s, T i y) ∧
      ∀ z, I.IsBoundaryPoint z → ∃ ν : EuclideanSpace ℝ (Fin (n + 1)),
        ν 0 = ∑ i ∈ s, f i z ∧
          ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
            mvfderiv I (fun y => ∑ i ∈ s, T i y) z v = mvfderiv I e z (v 0 • ν) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using contMDiff_const, fun z _ => ⟨0, by simp, fun v => ?_⟩⟩
      rw [show (fun y => ∑ i ∈ (∅ : Finset t), T i y) = fun _ => (0 : F) from
        funext fun y => Finset.sum_empty, mvfderiv_const, smul_zero]
      exact (map_zero (mvfderiv I e z)).symm
    | insert a s ha ih =>
      have he' : (fun y => ∑ i ∈ insert a s, T i y) = T a + fun y => ∑ i ∈ s, T i y := by
        funext y
        simp [Finset.sum_insert ha]
      refine ⟨he' ▸ (hTs a).add ih.1, fun z hz => ?_⟩
      obtain ⟨ν₁, h₁, h₁'⟩ := hdT a z hz
      obtain ⟨ν₂, h₂, h₂'⟩ := ih.2 z hz
      refine ⟨ν₁ + ν₂, by simp [Finset.sum_insert ha, h₁, h₂], fun v => ?_⟩
      rw [he', mvfderiv_add ((hTs a).mdifferentiableAt (by simp))
        (ih.1.mdifferentiableAt (by simp))]
      rw [smul_add]
      exact (congrArg₂ (· + ·) (h₁' v) (h₂' v)).trans (map_add (mvfderiv I e z) _ _).symm
  obtain ⟨hR, hdR⟩ := hsum Finset.univ
  refine ⟨fun y => e y - (2 : ℝ) • ∑ i, T i y, he.sub
    ((contMDiff_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := (2 : ℝ))).smul hR), fun z hz => ?_,
    fun z hz => ?_⟩
  · simp [hT0 _ z hz]
  · obtain ⟨ν, hν, hν'⟩ := hdR z hz
    refine ⟨ν, ?_, fun v => ?_⟩
    · rw [hν, ← finsum_eq_sum_of_fintype]
      exact f.sum_eq_one (mem_univ z)
    · have h2 : (fun y => e y - (2 : ℝ) • ∑ i, T i y) =
          e - ((fun _ : W => (2 : ℝ)) • fun y => ∑ i, T i y) := rfl
      rw [h2, mvfderiv_sub (he.mdifferentiableAt (by simp))
        (mdifferentiableAt_const.smul (hR.mdifferentiableAt (by simp))),
        mvfderiv_smul mdifferentiableAt_const (hR.mdifferentiableAt (by simp)),
        mvfderiv_const]
      rw [mul_smul]
      refine Eq.trans ?_ (map_sub (mvfderiv I e z) v _).symm
      refine congrArg (mvfderiv I e z v - ·) ?_
      show (2 : ℝ) • mvfderiv I (fun y => ∑ i, T i y) z v +
        (0 : ℝ) • ((∑ i, T i z) : F) = _
      rw [zero_smul, add_zero]
      exact (congrArg ((2 : ℝ) • ·) (hν' v)).trans (map_smul (mvfderiv I e z) (2 : ℝ) _).symm

end FieldTheoryResults.BVBFV
