/-
Coordinates of a power of a manifold around its diagonal.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.NormalChart
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi

/-!
# Coordinates around the diagonal of a power of a manifold

In a chart of `M` a point of `M^S` near the diagonal is given by one of its components and by the
differences of the others from it.

## Main results

* `Manifold.diagonalCoordinates`: these coordinates.
* `Manifold.isNormalAt_diagonal`: the diagonal is their zero section.
-/

open Set Filter ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A map to a finite product of manifolds is smooth at a point when its components are. -/
theorem contMDiffAt_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
    {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (H i) (M i)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X]
    [ChartedSpace G X] {n : WithTop ℕ∞} {f : X → ∀ i, M i} {x : X}
    (hf : ∀ i, ContMDiffAt J (I i) n (fun x => f x i) x) :
    ContMDiffAt J (ModelWithCorners.pi I) n f x := by
  rw [contMDiffAt_iff_target]
  refine ⟨continuousAt_pi.2 fun i => (hf i).continuousAt, ?_⟩
  have h : extChartAt (ModelWithCorners.pi I) (f x) ∘ f =
      fun y i => extChartAt (I i) (f x i) (f y i) := rfl
  rw [h]
  exact contMDiffAt_pi_space.2 fun i => (contMDiffAt_iff_target.1 (hf i)).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {S : Type*} [Fintype S] [DecidableEq S] {k : S} {d : ℕ}

/-- The differences of the components from the component at `k`, with given coordinates. -/
def offset (e : 𝔼 d ≃L[ℝ] ({i : S // i ≠ k} → E)) (v : 𝔼 d) (i : S) : E :=
  if h : i = k then 0 else e v ⟨i, h⟩

theorem contDiff_offset (e : 𝔼 d ≃L[ℝ] ({i : S // i ≠ k} → E)) (i : S) :
    ContDiff ℝ ∞ fun v => offset e v i := by
  by_cases h : i = k
  · simpa only [offset, dif_pos h] using contDiff_const
  · simp only [offset, dif_neg h]
    exact (contDiff_apply ℝ E _).comp e.contDiff

omit [I.Boundaryless] [IsManifold I ∞ M] [Fintype S] in
theorem add_offset_symm (c : M) (e : 𝔼 d ≃L[ℝ] ({i : S // i ≠ k} → E)) (x : S → M) (i : S) :
    extChartAt I c (x k) +
      offset e (e.symm fun i => extChartAt I c (x i) - extChartAt I c (x k)) i =
        extChartAt I c (x i) := by
  by_cases h : i = k
  · rw [offset, dif_pos h, add_zero, h]
  · rw [offset, dif_neg h, e.apply_symm_apply, add_sub_cancel]

variable (I) in
/-- **Coordinates around the diagonal** of the power `M^S`: a component and the differences of the
others from it in a chart of `M`. -/
def diagonalCoordinates (c : M) (e : 𝔼 d ≃L[ℝ] ({i : S // i ≠ k} → E)) :
    PartialDiffeomorph (normalModel I d) (ModelWithCorners.pi fun _ : S => I) (M × 𝔼 d) (S → M) ∞
    where
  toFun p i := (extChartAt I c).symm (extChartAt I c p.1 + offset e p.2 i)
  invFun x := (x k, e.symm fun i => extChartAt I c (x i) - extChartAt I c (x k))
  source := {p | p.1 ∈ (extChartAt I c).source ∧
    ∀ i, extChartAt I c p.1 + offset e p.2 i ∈ (extChartAt I c).target}
  target := {x | ∀ i, x i ∈ (extChartAt I c).source}
  map_source' p hp i := (extChartAt I c).map_target (hp.2 i)
  map_target' x hx := ⟨hx k, fun i =>
    mem_of_eq_of_mem (add_offset_symm c e x i) ((extChartAt I c).map_source (hx i))⟩
  left_inv' p hp := by
    have h0 : offset e p.2 k = 0 := dif_pos rfl
    have h1 : (extChartAt I c).symm (extChartAt I c p.1 + offset e p.2 k) = p.1 := by
      rw [h0, add_zero, (extChartAt I c).left_inv hp.1]
    refine Prod.ext h1 ((congrArg e.symm (funext fun i => ?_)).trans (e.symm_apply_apply p.2))
    show extChartAt I c ((extChartAt I c).symm (extChartAt I c p.1 + offset e p.2 i)) -
      extChartAt I c ((extChartAt I c).symm (extChartAt I c p.1 + offset e p.2 k)) = _
    rw [h1, (extChartAt I c).right_inv (hp.2 i), add_sub_cancel_left, offset, dif_neg i.2]
  right_inv' x hx := funext fun i =>
    (congrArg (extChartAt I c).symm (add_offset_symm c e x i)).trans
      ((extChartAt I c).left_inv (hx i))
  open_source := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    have h1 : ∀ i, ContinuousAt (fun p : M × 𝔼 d => extChartAt I c p.1 + offset e p.2 i) p :=
      fun i => ((continuousAt_extChartAt' hp.1).comp continuous_fst.continuousAt).add
        ((contDiff_offset e i).continuous.comp continuous_snd).continuousAt
    filter_upwards [continuous_fst.continuousAt ((isOpen_extChartAt_source c).mem_nhds hp.1),
      eventually_all.2 fun i => h1 i ((isOpen_extChartAt_target c).mem_nhds (hp.2 i))] with q hq hq'
    exact ⟨hq, hq'⟩
  open_target := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_extChartAt_source c).preimage (continuous_apply i)
  contMDiffOn_toFun p hp := by
    refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_pi fun i => ?_)
    have h1 : p.1 ∈ (chartAt H c).source := by
      rw [← extChartAt_source I]
      exact hp.1
    exact ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds (hp.2 i))).comp p
        (((contMDiffAt_extChartAt' h1).comp p contMDiffAt_fst).add
          ((contDiff_offset e i).contMDiff.contMDiffAt.comp p contMDiffAt_snd))
  contMDiffOn_invFun x hx := by
    have h1 : ∀ i, ContMDiffAt (ModelWithCorners.pi fun _ : S => I) 𝓘(ℝ, E) ∞
        (fun x : S → M => extChartAt I c (x i)) x := fun i => by
      have h2 : x i ∈ (chartAt H c).source := by
        rw [← extChartAt_source I]
        exact hx i
      exact (contMDiffAt_extChartAt' h2).comp x (contMDiff_pi_apply _ i x)
    exact ((contMDiff_pi_apply _ k x).prodMk (e.symm.contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_pi_space.2 fun i => (h1 i).sub (h1 k)))).contMDiffWithinAt

/-- The diagonal is the zero section of these coordinates. -/
theorem isNormalAt_diagonal {c y : M} (hy : y ∈ (extChartAt I c).source)
    (e : 𝔼 d ≃L[ℝ] ({i : S // i ≠ k} → E)) :
    IsNormalAt (ModelWithCorners.pi fun _ : S => I) I (fun (p : M) (_ : S) => p)
      (diagonalCoordinates I c e) y := by
  have h0 : ∀ i, offset e 0 i = 0 := fun i => by
    rw [offset]
    split_ifs
    exacts [rfl, congrFun (map_zero e) _]
  refine ⟨⟨diagonalCoordinates I c e, ⟨hy, fun i => ?_⟩, fun _ _ => rfl⟩, ?_⟩
  · rw [h0, add_zero]
    exact (extChartAt I c).map_source hy
  · filter_upwards [(isOpen_extChartAt_source c).mem_nhds hy] with z hz
    refine funext fun i => ?_
    show (extChartAt I c).symm (extChartAt I c z + offset e 0 i) = z
    rw [h0, add_zero, (extChartAt I c).left_inv hz]

end Manifold

end
