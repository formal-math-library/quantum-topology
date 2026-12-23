import Canon.Export.Skein.SimpleDiagramTangle
import Canon.Skein.SimpleMulticurveClass.Sanity
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Lemmas.Manifold.HalfPlaneCollar
import Mathlib.Tactic.FinCases

/-!
# Tests of tangles over simple diagrams

In the half-plane the two points of height `0` and `1` on the boundary line are marked.

* The band over a transverse arc between them, rising from `0` to `3`, stands over this diagram.
* It stands over no empty diagram, and not over the arc taken twice, which is no simple diagram.
* An arc tangent to the boundary at an end is no diagram of the kind.
* Such a tangle projects exactly onto the curves of its diagram, which are pairwise different.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export.SimpleDiagramTangleSanity

open Skein Skein.HomotopicMulticurves

/-- The model plane of a surface has dimension two. -/
theorem fact_finrank_plane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_plane

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Set S}

/-- A tangle over a diagram projects onto the curves of the diagram. -/
theorem image_fst_eq {T : MarkedTangle (𝓡∂ 2) M} {n : ℕ} {loop : Fin n → Bool}
    {x : Fin n → ℝ → S} (h : IsSimpleDiagramTangle T loop x) :
    Prod.fst '' T.1.1 = ⋃ i, x i '' MarkedCurve.domain (loop i) := by
  obtain ⟨-, η, r, -, -, hT⟩ := h
  rw [hT, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [image_image]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, hq.1, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t, 0), ⟨ht, by simp⟩, rfl⟩

/-- The curves of a diagram are pairwise different. -/
theorem injective_of_isSimpleDiagramTangle {T : MarkedTangle (𝓡∂ 2) M} {n : ℕ}
    {loop : Fin n → Bool} {x : Fin n → ℝ → S} (h : IsSimpleDiagramTangle T loop x) :
    Function.Injective fun i => (loop i, x i) := by
  obtain ⟨⟨c, hc, hs, -⟩, -⟩ := h
  intro i j hij
  obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ hij
  exact Multiset.inj_on_of_nodup_map (Skein.SimpleMulticurveClassSanity.nodup_of_isSimpleMulticurve hs)
    i (Finset.mem_univ i) j (Finset.mem_univ j)
    (Subtype.ext (Prod.ext ((hc i).1.trans (h1.trans (hc j).1.symm))
      ((hc i).2.trans (h2.trans (hc j).2.symm))))

end General

/-- The arc `t ↦ (t ^ (p + 1) (1 - t), t)` of the plane: for `p = 1` it is tangent to the boundary
line at its first end. -/
def plane (p : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (t ^ (p + 1) * (1 - t)) • !₂[(1 : ℝ), 0] + t • !₂[(0 : ℝ), 1]

/-- The velocity of the arc. -/
def velocity (p : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((p + 1 : ℕ) * t ^ p * (1 - t) + t ^ (p + 1) * (-1)) • !₂[(1 : ℝ), 0] + !₂[(0 : ℝ), 1]

theorem plane_zero (p : ℕ) (t : ℝ) : plane p t 0 = t ^ (p + 1) * (1 - t) := by simp [plane]

theorem plane_one (p : ℕ) (t : ℝ) : plane p t 1 = t := by simp [plane]

theorem hasDerivAt_plane (p : ℕ) (t : ℝ) : HasDerivAt (plane p) (velocity p t) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ (p + 1) * (1 - s))
      ((p + 1 : ℕ) * t ^ p * (1 - t) + t ^ (p + 1) * (-1)) t :=
    (hasDerivAt_pow (p + 1) t).mul ((hasDerivAt_id t).const_sub 1)
  have h2 := (h1.smul_const !₂[(1 : ℝ), 0]).add ((hasDerivAt_id t).smul_const !₂[(0 : ℝ), 1])
  rw [one_smul] at h2
  exact h2

theorem velocity_ne_zero (p : ℕ) (t : ℝ) : velocity p t ≠ 0 := fun h => by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [velocity] at this

/-- The two marked points. -/
def marked : Set (EuclideanHalfSpace 2) := {x | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 1)}

/-- The arc in the half-plane, constant outside `[0, 1]`. -/
def path (p : ℕ) (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨plane p (projIcc 0 1 zero_le_one t : ℝ), by
    rw [plane_zero]
    exact mul_nonneg (pow_nonneg (projIcc (0 : ℝ) 1 zero_le_one t).2.1 _)
      (by linarith [(projIcc (0 : ℝ) 1 zero_le_one t).2.2])⟩

theorem path_val (p : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (path p t).val = plane p t := by
  simp [path, projIcc_of_mem zero_le_one ht]

theorem mfderivWithin_path (p : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (path p) (Icc 0 1) t (1 : ℝ) = velocity p t := by
  have h : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (path p) (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ (velocity p t)) := by
    refine ⟨?_, ?_⟩
    · exact (Continuous.subtype_mk ((show Continuous (plane p) by unfold plane; fun_prop).comp
        (continuous_subtype_val.comp continuous_projIcc)) _).continuousWithinAt
    · have h1 := (hasDerivAt_plane p t).hasFDerivAt.hasFDerivWithinAt (s := Icc 0 1)
      have h2 : HasFDerivWithinAt (fun u => (path p u).val)
          (ContinuousLinearMap.toSpanSingleton ℝ (velocity p t)) (Icc 0 1) t :=
        HasFDerivWithinAt.congr h1 (fun u hu => path_val p hu) (path_val p ht)
      exact h2.mono fun u hu => hu.1
  rw [h.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
  exact one_smul ℝ _

theorem contMDiffOn_path (p : ℕ) : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (path p) (Icc 0 1) := by
  have h : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (plane p) (Icc 0 1) := by
    refine (ContDiff.contMDiff ?_).contMDiffOn
    unfold plane
    fun_prop
  refine (((𝓡∂ 2).contMDiffOn_symm).comp h fun t ht => ?_).congr fun t ht => ?_
  · exact ⟨path p t, path_val p ht⟩
  · show path p t = (𝓡∂ 2).symm (plane p t)
    rw [← path_val p ht]
    exact ((𝓡∂ 2).left_inv (path p t)).symm

theorem mfderivWithin_path_ne_zero (p : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (path p) (Icc 0 1) t ≠ 0 := fun h =>
  velocity_ne_zero p t ((mfderivWithin_path p ht).symm.trans (by rw [h]; rfl))

theorem path_zero_mem (p : ℕ) : path p 0 ∈ marked :=
  ⟨by simp [path, plane_zero], Or.inl (by simp [path, plane_one])⟩

theorem path_one_mem (p : ℕ) : path p 1 ∈ marked :=
  ⟨by simp [path, plane_zero], Or.inr (by simp [path, plane_one])⟩

/-- The arc as a curve of the marked half-plane. -/
def arc (p : ℕ) : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked :=
  ⟨(false, path p), by
    refine ⟨fun h => absurd h Bool.false_ne_true, fun _ t => ?_, ?_, ?_,
      fun _ => ⟨path_zero_mem p, path_one_mem p⟩, ?_⟩
    · simp [path, projIcc_val]
    · rw [PlaneMarkedCurve.domain_false]; exact contMDiffOn_path p
    · intro t ht
      rw [PlaneMarkedCurve.domain_false] at ht ⊢
      exact mfderivWithin_path_ne_zero p ht
    · rintro t (h | ht) hm
      · exact Bool.false_ne_true h
      · have h0 := hm.1
        rw [path_val p (Ioo_subset_Icc_self ht), plane_zero] at h0
        exact (mul_pos (pow_pos ht.1 _) (sub_pos.2 ht.2)).ne' h0⟩

theorem injOn_path (p : ℕ) : InjOn (path p) (Icc 0 1) := by
  intro t ht u hu h
  have := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h
  simpa [path_val p ht, path_val p hu, plane_one] using this

theorem outward_arc_zero (p : ℕ) : (arc p).outward 0 = velocity p 0 := by
  refine (if_neg zero_ne_one).trans ?_
  rw [show (arc p).loop = false from rfl, PlaneMarkedCurve.domain_false]
  exact mfderivWithin_path p (left_mem_Icc.2 zero_le_one)

theorem outward_arc_one (p : ℕ) : (arc p).outward 1 = -velocity p 1 := by
  refine (if_pos rfl).trans ?_
  rw [show (arc p).loop = false from rfl, PlaneMarkedCurve.domain_false]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => -v)
    (mfderivWithin_path p (right_mem_Icc.2 zero_le_one))

/-- The band over the arc, rising from the height `0` to the height `3`. -/
def tangle (p : ℕ) : MarkedTangle (𝓡∂ 2) marked :=
  arcTangle (isTangleParam_verticalArc (η := fun t => 3 * t) (r := 1) (fun i : Fin 0 => i.elim0)
    (contMDiffOn_path p) (fun _ ht => mfderivWithin_path_ne_zero p ht)
    (contDiff_const.mul contDiff_id).contDiffOn zero_lt_one (injOn_path p)
    (fun t ht => by
      rw [Manifold.HalfPlaneCollar.mem_boundary_iff, path_val p ht, plane_zero]
      have e : 1 - t = 0 ↔ t = 1 := ⟨fun h => by linarith, fun h => by linarith⟩
      simp [e])
    (path_zero_mem p) (path_one_mem p) fun _ => by norm_num) () ()

theorem coe_tangle (p : ℕ) : (tangle p).1.1 =
    verticalBand (path p) (fun t => 3 * t) 1 '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  simp [tangle, arcTangle, bandSystemSet, bandSet, arcBandSet, bandRect, iUnion_const]

/-- **Example.** The transverse arc is the diagram of its band. -/
theorem isSimpleDiagramTangle_arc :
    IsSimpleDiagramTangle (tangle 0) ![false] ![path 0] := by
  refine ⟨⟨![arc 0], fun i => ?_, ?_, ?_⟩, fun _ t => 3 * t, 1, one_pos, fun i => ⟨?_, ?_⟩, ?_⟩
  · fin_cases i
    exact ⟨rfl, rfl⟩
  · have : Finset.univ.val.map (![arc 0] : Fin 1 → _) = {arc 0} := by simp
    rw [this]
    exact Skein.SimpleMulticurveClassSanity.isSimpleMulticurve_singleton_of_injOn rfl (injOn_path 0)
  · intro i _ t ht
    fin_cases i
    rcases ht with rfl | rfl
    · simp [outward_arc_zero, velocity]
    · simp [outward_arc_one, velocity]
  · exact (contDiff_const.mul contDiff_id).contDiffOn
  · fin_cases i
    exact fun h => absurd h Bool.false_ne_true
  · rw [coe_tangle]
    ext q
    simp [PlaneMarkedCurve.domain_false]

/-- The band stands over no empty diagram. -/
theorem not_isSimpleDiagramTangle_empty :
    ¬ IsSimpleDiagramTangle (tangle 0) (Fin.elim0 : Fin 0 → Bool) fun i => Fin.elim0 i := by
  rintro ⟨-, η, r, -, -, hT⟩
  rw [coe_tangle, iUnion_of_empty, image_eq_empty] at hT
  exact (prod_nonempty_iff.2 ⟨nonempty_Icc.2 zero_le_one, nonempty_Icc.2 (by norm_num)⟩).ne_empty
    hT

/-- The arc taken twice is no simple diagram. -/
theorem not_isSimpleDiagramTangle_twice :
    ¬ IsSimpleDiagramTangle (tangle 0) ![false, false] ![path 0, path 0] := fun h =>
  absurd (injective_of_isSimpleDiagramTangle h (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- An arc tangent to the boundary at an end is no diagram of the kind. -/
theorem not_isSimpleDiagramTangle_tangent :
    ¬ IsSimpleDiagramTangle (tangle 1) ![false] ![path 1] := by
  rintro ⟨⟨c, hc, -, ho⟩, -⟩
  obtain rfl : c = ![arc 1] := funext fun i => by
    fin_cases i
    exact Subtype.ext (Prod.ext (hc 0).1 (hc 0).2)
  exact ho 0 rfl 0 (mem_insert 0 _) (by
    change ((arc 1).outward 0) 0 = 0
    simp [outward_arc_zero, velocity])

end Export.SimpleDiagramTangleSanity

end
