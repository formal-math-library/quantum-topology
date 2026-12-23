/-
The halves of the charts of a setting.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.Halves
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Setting

/-!
# The charts halve the stars

The halves of a cube and their common middle are cells, so in a setting their images in the charts
are manifolds with boundary, and the chart at a vertex halves its star.

## Main results

* `Canon.ShadowRow.IsSetting.isHalvedAt`: the chart at a vertex halves its star.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Canon.CraneYetter (sideSign)

namespace Canon.ShadowRow

/-- A half of the four-cube is a cell. -/
theorem isPLCell_halfCube (b : Bool) :
    ∃ R, IsPLCell 3 {p : Fin 4 → ℝ | p ∈ Icc (-1) 1 ∧ 0 ≤ sideSign b * p 3} R := by
  let c : Fin 4 → ℝ := ![1, 1, 1, sideSign b / 2]
  let a : (Fin 4 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
    (ContinuousLinearMap.pi fun i ↦
      c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ ![0, 0, 0, sideSign b / 2]
  refine ⟨_, a, ⟨isPiecewiseAffineOn_continuousAffineMap a _, InvOn.bijOn
    (f' := fun q ↦ ![q 0, q 1, q 2, 2 * sideSign b * q 3 - 1]) ⟨fun p _ ↦ ?_, fun q _ ↦ ?_⟩
      (fun p hp ↦ ?_) fun q hq ↦ ?_⟩, rfl⟩
  · funext i
    fin_cases i <;> cases b <;> simp [a, c, sideSign] <;> ring
  · funext i
    fin_cases i <;> cases b <;> simp [a, c, sideSign] <;> ring
  · have := fun i ↦ abs_le.1 (hp i)
    obtain ⟨⟨l0, r0⟩, ⟨l1, r1⟩, ⟨l2, r2⟩, ⟨l3, r3⟩⟩ := And.intro (this 0) (And.intro (this 1) (And.intro (this 2) (this 3)))
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> cases b <;> simp [a, c, sideSign] <;> linarith
    · fin_cases i <;> cases b <;> simp [a, c, sideSign] <;> linarith
    · cases b <;> simp [a, c, sideSign] <;> linarith
  · intro i
    rw [abs_le]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    have := h1 i
    have := h2 i
    cases b <;> fin_cases i <;> simp [sideSign] at * <;> grind

/-- The middle of the four-cube is a cell. -/
theorem isPLCell_middleCube :
    ∃ R, IsPLCell 2 {p : Fin 4 → ℝ | p ∈ Icc (-1) 1 ∧ p 3 = 0} R := by
  let a : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
    (ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0,
      ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2, 0]).toContinuousAffineMap
  refine ⟨_, a, ⟨isPiecewiseAffineOn_continuousAffineMap a _, InvOn.bijOn
    (f' := fun q ↦ ![q 0, q 1, q 2]) ⟨fun p _ ↦ ?_, fun q hq ↦ ?_⟩
      (fun p hp ↦ ?_) fun q hq ↦ ?_⟩, rfl⟩
  · funext i
    fin_cases i <;> simp [a]
  · funext i
    fin_cases i <;> simp [a, hq.2]
  · have := fun i ↦ abs_le.1 (hp i)
    simp [a, Pi.le_def, Fin.forall_fin_succ]
    grind
  · intro i
    rw [abs_le]
    obtain ⟨⟨h1, h2⟩, -⟩ := hq
    fin_cases i <;> simp
    exacts [⟨h1 0, h2 0⟩, ⟨h1 1, h2 1⟩, ⟨h1 2, h2 2⟩]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W K T : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {g : E → (Fin 4 → ℝ) → E}

/-- A full image of a cell spans a manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_restrict_image {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B R : Set F} {f : F → E} (hB : IsPLCell n B R)
    (hf : IsPiecewiseAffineOn f B) (hinj : InjOn f B) (hK : K.faces.Finite)
    (hfull : fullSet K (f '' B) = f '' B) :
    (restrict K (f '' B)).IsCombinatorialManifoldWithBoundary (n + 1) :=
  isCombinatorialManifoldWithBoundary_of_isPLCell
    (((space_restrict).trans hfull).symm ▸ hB.image ⟨hf, hinj.bijOn_image⟩)
    (hK.subset fun _ h ↦ h.1)

/-- **The chart at a vertex halves its star.** -/
theorem IsSetting.isHalvedAt (h : IsSetting oW X T K g) {v : E} (hv : v ∈ X) :
    IsHalvedAt K X (chartHalf g v) v := by
  have hg := (h.isPositiveCube v hv).1
  have hpa := HandleCalculus.Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg
  refine
    { manifold := h.isManifold
      notMem_boundary := fun hb ↦ disjoint_left.1 h.disjoint hv hb
      half := fun b ↦ ?_
      middle := ?_
      cover := fun t ht hvt ↦ ?_
      full := h.fullSet_chartHalf v hv
      mem_middle := fun t ht hvt u hut huX ↦ ?_
      card_le := h.card_le }
  · obtain ⟨R, hR⟩ := isPLCell_halfCube b
    exact isCombinatorialManifoldWithBoundary_restrict_image hR (hpa.mono fun p hp ↦ hp.1)
      (hg.1.mono fun p hp ↦ hp.1) h.isManifold.1 (h.fullSet_chartHalf v hv b)
  · obtain ⟨R, hR⟩ := isPLCell_middleCube
    rw [chartHalf_inter hg.1]
    exact isCombinatorialManifoldWithBoundary_restrict_image hR (hpa.mono fun p hp ↦ hp.1)
      (hg.1.mono fun p hp ↦ hp.1) h.isManifold.1 (h.fullSet_meet hv)
  · obtain ⟨b, hb⟩ := h.exists_half v hv t ht (subset_convexHull ℝ _ hvt)
    cases b
    exacts [.inr ((subset_convexHull ℝ _).trans hb), .inl ((subset_convexHull ℝ _).trans hb)]
  · obtain ⟨b, hb⟩ := h.exists_half v hv t ht (subset_convexHull ℝ _ hvt)
    rw [chartHalf_inter hg.1]
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hb (subset_convexHull ℝ _ hut)
    exact ⟨p, ⟨hp, h.eq_zero v hv p hp huX⟩, rfl⟩

end Canon.ShadowRow

end
