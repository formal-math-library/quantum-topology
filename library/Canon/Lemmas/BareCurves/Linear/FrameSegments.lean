/-
Frames of a threefold with the same last vectors.
-/
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.Manifold.FrameVectorHomotopy

/-!
# Frames with given last vectors

Positive frames of a threefold with the same last vectors are joined by a segment of such frames.

## Main results

* `BareCurves.exists_frame_smul`: the first vector may be multiplied by a positive number.
* `BareCurves.homotopicWith_of_frameVector_eq`: maps to frames with the same last vectors.
-/

open Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The first vector of a positive frame may be multiplied by a positive number. -/
theorem exists_frame_smul (i : M → X) (F : OrientedFrameBundle o) {c : ℝ} (hc : 0 < c) :
    ∃ F' : OrientedFrameBundle o, F'.1.1 = F.1.1 ∧
      frameVector (E := E) i F' 0 = c • frameVector i F 0 ∧
      ∀ k ≠ 0, frameVector (E := E) i F' k = frameVector i F k := by
  obtain ⟨⟨m, w⟩, b, hb, hw⟩ := F
  set e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) with he
  have hw' (k) : frameVector (E := E) i (⟨(m, w), b, hb, hw⟩ : OrientedFrameBundle o) k =
      threefoldDeriv i m (b (e.symm k)) :=
    congrArg (fun v : TangentBundle (𝓡 3) M => threefoldDeriv (E := E) i m v.2) (hw (e.symm k))
  refine ⟨⟨(m, fun k => ⟨m, b.unitsSMul (Function.update 1 (e.symm 0) (.mk0 c hc.ne')) k⟩), _, ?_,
    fun _ => rfl⟩, rfl, ?_, fun k hk => ?_⟩
  · rw [Basis.orientation_unitsSMul, Finset.prod_update_of_mem (Finset.mem_univ _)]
    refine (Module.Ray.units_smul_of_pos _ ?_ _).trans hb
    simpa using hc
  · refine Eq.trans ?_ ((map_smul (threefoldDeriv (E := E) i m) c _).trans
      (congrArg (c • ·) (hw' 0).symm))
    refine congrArg (threefoldDeriv (E := E) i m) ?_
    change (b.unitsSMul _ (e.symm 0) : TangentSpace (𝓡 3) m) = _
    rw [Basis.unitsSMul_apply, Function.update_self]
    rfl
  · refine Eq.trans (congrArg (threefoldDeriv (E := E) i m) ?_) (hw' k).symm
    change (b.unitsSMul _ (e.symm k) : TangentSpace (𝓡 3) m) = _
    rw [Basis.unitsSMul_apply, Function.update_of_ne (e.symm.injective.ne hk), Pi.one_apply,
      one_smul]

variable [IsManifold 𝓘(ℝ, E) ∞ X] {i : M → X}

/-- The vectors of frames depend continuously on them. -/
theorem continuous_frameVector (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) (k : Fin 3) :
    Continuous fun F : OrientedFrameBundle o =>
      (⟨i F.1.1, frameVector (E := E) i F k⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  have h1 := (hi.continuous_tangentMap (by simp)).comp ((continuous_apply
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm k)).comp (continuous_snd.comp
      (continuous_subtype_val (p := IsOrientedFrame o))))
  refine h1.congr fun F => ?_
  exact congrArg (tangentMap (𝓡 3) 𝓘(ℝ, E) i) (OrientedFrameBundle.totalSpaceMk_vec F _).symm

/-- Frames are determined by their vectors. -/
theorem frame_ext (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {A B : OrientedFrameBundle o}
    (h : i A.1.1 = i B.1.1) (hk : ∀ k, frameVector (E := E) i A k = frameVector i B k) : A = B :=
  Subtype.ext ((frame_eq hi A h hk).trans (frame_eq hi B rfl fun _ => rfl).symm)

/-- The first vectors of positive frames with given last vectors are a convex set. -/
theorem exists_frame_segment (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    {A B : OrientedFrameBundle o} (h : A.1.1 = B.1.1)
    (hk : ∀ k ≠ 0, frameVector (E := E) i A k = frameVector i B k) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ F : OrientedFrameBundle o, F.1.1 = A.1.1 ∧
      frameVector (E := E) i F 0 = (1 - t) • frameVector i A 0 + t • frameVector i B 0 ∧
      ∀ k ≠ 0, frameVector (E := E) i F k = frameVector i A k := by
  obtain ⟨⟨m, w⟩, b, hb, hw⟩ := A
  obtain ⟨⟨m', w'⟩, b', hb', hw'⟩ := B
  obtain rfl : m = m' := h
  set e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) with he
  have h1 (k) : frameVector (E := E) i (⟨(m, w), b, hb, hw⟩ : OrientedFrameBundle o) k =
      threefoldDeriv i m (b (e.symm k)) :=
    congrArg (fun v : TangentBundle (𝓡 3) M => threefoldDeriv (E := E) i m v.2) (hw (e.symm k))
  have h2 (k) : frameVector (E := E) i (⟨(m, w'), b', hb', hw'⟩ : OrientedFrameBundle o) k =
      threefoldDeriv i m (b' (e.symm k)) :=
    congrArg (fun v : TangentBundle (𝓡 3) M => threefoldDeriv (E := E) i m v.2) (hw' (e.symm k))
  obtain ⟨c, hc, hcb⟩ := b.exists_basis_update_segment b' (hb.trans hb'.symm) (e.symm 0)
    (fun k hk' => injective_threefoldDeriv hi m (by
      have h3 := hk (e k) fun h => hk' (by rw [← h, e.symm_apply_apply])
      rw [h1, h2, e.symm_apply_apply] at h3
      exact h3)) ht.1 ht.2
  have h3 (k) : frameVector (E := E) i (⟨(m, fun k => ⟨m, c k⟩), c, hc.trans hb, fun _ => rfl⟩ :
      OrientedFrameBundle o) k = threefoldDeriv i m (c (e.symm k)) := rfl
  refine ⟨⟨(m, fun k => ⟨m, c k⟩), c, hc.trans hb, fun _ => rfl⟩, rfl, ?_, fun k hk => ?_⟩
  · rw [h3, h1, h2, hcb, Function.update_self]
    exact (map_add (threefoldDeriv (E := E) i m) _ _).trans (congrArg₂ (· + ·)
      (map_smul (threefoldDeriv (E := E) i m) _ _) (map_smul (threefoldDeriv (E := E) i m) _ _))
  · rw [h3, h1, hcb, Function.update_of_ne (e.symm.injective.ne hk)]

/-- **Maps to frames with the same last vectors** are joined by maps to such frames. -/
theorem homotopicWith_of_frameVector_eq [FiniteDimensional ℝ E]
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {Y : Type*} [TopologicalSpace Y]
    {a b : C(Y, OrientedFrameBundle o)} (h : ∀ y, (a y).1.1 = (b y).1.1 ∧
      ∀ k ≠ 0, frameVector (E := E) i (a y) k = frameVector i (b y) k) :
    a.HomotopicWith b fun g => ∀ y, (g y).1.1 = (a y).1.1 ∧
      ∀ k ≠ 0, frameVector (E := E) i (g y) k = frameVector i (a y) k := by
  let w (k : Fin 3) (q : unitInterval × Y) : E := if k = 0 then
    (1 - (q.1 : ℝ)) • frameVector i (a q.2) 0 + (q.1 : ℝ) • frameVector i (b q.2) 0 else
      frameVector i (a q.2) k
  have ha (k) : Continuous fun q : unitInterval × Y =>
      (⟨i (a q.2).1.1, frameVector (E := E) i (a q.2) k⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    (continuous_frameVector hi.contMDiff k).comp (a.continuous.comp continuous_snd)
  have hb : Continuous fun q : unitInterval × Y =>
      (⟨i (a q.2).1.1, frameVector (E := E) i (b q.2) 0⟩ : TangentBundle 𝓘(ℝ, E) X) := by
    refine ((continuous_frameVector hi.contMDiff 0).comp (b.continuous.comp continuous_snd)).congr
      fun q => ?_
    exact congrArg (fun m => (⟨i m, frameVector (E := E) i (b q.2) 0⟩ : TangentBundle 𝓘(ℝ, E) X))
      (h q.2).1.symm
  obtain ⟨G, hG⟩ := exists_frameMap (o := o) hi (b := fun q : unitInterval × Y => i (a q.2).1.1)
    (w := w) (fun k => by
      by_cases hk : k = 0
      · simp only [w, if_pos hk]
        exact Bundle.continuous_totalSpace_smul_add_smul (F := E) (E := TangentSpace 𝓘(ℝ, E))
          (hi.contMDiff.continuous.comp (by fun_prop)) (by fun_prop) (by fun_prop) (ha 0) hb
      · simp only [w, if_neg hk]
        exact ha k) fun q => by
      obtain ⟨F, h1, h2, h3⟩ := exists_frame_segment hi (h q.2).1 (h q.2).2 q.1.2
      refine ⟨F, congrArg i h1, fun k => ?_⟩
      by_cases hk : k = 0
      · subst hk
        exact h2
      · simp only [w, if_neg hk]
        exact h3 k hk
  have hG' (t y) : (G (t, y)).1.1 = (a y).1.1 := hi.isEmbedding.injective (hG (t, y)).1
  refine ⟨⟨⟨G, fun y => frame_ext hi (hG (0, y)).1 fun k => ?_, fun y => frame_ext hi
    ((hG (1, y)).1.trans (congrArg i (h y).1)) fun k => ?_⟩, fun t y => ⟨hG' t y, fun k hk => ?_⟩⟩⟩
  · refine ((hG (0, y)).2 k).trans ?_
    by_cases hk : k = 0 <;> simp [w, hk]
  · refine ((hG (1, y)).2 k).trans ?_
    by_cases hk : k = 0
    · simp [w, hk]
    · simp [w, hk, (h y).2 k hk]
  · exact ((hG (t, y)).2 k).trans (if_neg hk)

end BareCurves
