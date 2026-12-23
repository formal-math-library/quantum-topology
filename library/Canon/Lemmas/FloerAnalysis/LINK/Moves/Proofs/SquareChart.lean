/-
The open square of the torus of two angles and its charts on placed diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareShear
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedPair
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.MOV.Systems

/-!
# The square

The torus of two angles is the open unit square off its first horizontal and its first vertical
circle.  A diagram placed at the side of a node on whose frontier the torus diagrams are placed has
the square as a disc, and in it the grid circles are straight lines.

## Main results

* `FloerAnalysis.Link.squareChart`: the chart, a disc on the square.
* `FloerAnalysis.Link.squareChart_surjOn`: it covers the torus off the two circles.
* `FloerAnalysis.Link.exists_squareDisc`: the square on a placed diagram.
-/

open Set Function Metric Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

open Canon
open HeegaardFloer (AngleTorus)
open FloerAnalysis.Grid (gridAngle gridPoint horizontal vertical squareCentre torusDiagram)

/-- The open unit square. -/
abbrev unitSquare : Set ℂ := openRect 0 1 0 1

/-- The point of the torus of two angles with the coordinates of a point of the square. -/
def squareChart (z : ℂ) : AngleTorus :=
  HeegaardFloer.AngleTorus.proj ((2 * π : ℝ) • z)

/-- The chart in grid coordinates. -/
theorem squareChart_eq_gridPoint {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    squareChart z = gridPoint n (z.re * n, z.im * n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine Prod.ext ?_ ?_
  · show Circle.exp ((2 * π : ℝ) • z).re = Circle.exp (2 * π * (z.re * n) / n)
    rw [Complex.smul_re, smul_eq_mul]; congr 1; field_simp
  · show Circle.exp ((2 * π : ℝ) • z).im = Circle.exp (2 * π * (z.im * n) / n)
    rw [Complex.smul_im, smul_eq_mul]; congr 1; field_simp

/-- The centre of a square of a grid. -/
theorem squareChart_centre {n : ℕ} (i j : Fin n) :
    squareChart ⟨((i : ℝ) + 1 / 2) / n, ((j : ℝ) + 1 / 2) / n⟩ = squareCentre n i j := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  rw [squareChart_eq_gridPoint i.pos.ne', squareCentre]
  simp only [div_mul_cancel₀ _ hn]

/-- The square is open. -/
theorem isOpen_unitSquare : IsOpen unitSquare :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

/-- The square is convex. -/
theorem convex_unitSquare : Convex ℝ unitSquare :=
  ((convex_Ioo 0 1).linear_preimage reLm).inter ((convex_Ioo 0 1).linear_preimage imLm)

/-- On the square the coordinates are those of one period. -/
theorem squareChart_injOn : InjOn squareChart unitSquare := fun z hz w hw e => by
  rw [squareChart_eq_gridPoint one_ne_zero, squareChart_eq_gridPoint one_ne_zero] at e
  simp only [Nat.cast_one, mul_one] at e
  have h := Grid.gridPoint_injOn (n := 1)
    (show (z.re, z.im) ∈ Ico (0 : ℝ) ((1 : ℕ) : ℝ) ×ˢ Ico 0 ((1 : ℕ) : ℝ) by
      simpa using ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2.1.le, hz.2.2⟩)
    (show (w.re, w.im) ∈ Ico (0 : ℝ) ((1 : ℕ) : ℝ) ×ˢ Ico 0 ((1 : ℕ) : ℝ) by
      simpa using ⟨⟨hw.1.1.le, hw.1.2⟩, hw.2.1.le, hw.2.2⟩) e
  exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- **The square is a disc of the torus.** -/
theorem isDisc_squareChart : BP.IsDisc squareChart unitSquare := by
  have hs : ∀ z : ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) squareChart z
      ((2 * π : ℝ) • ContinuousLinearMap.id ℝ ℂ) := fun z => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => (2 * π : ℝ) • w) z
        ((2 * π : ℝ) • ContinuousLinearMap.id ℝ ℂ) :=
      (((2 * π : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z)).hasMFDerivAt
    have h2 := (Stab.hasMFDerivAt_proj ((2 * π : ℝ) • z)).2.comp z h1
    exact h2
  refine ⟨isOpen_unitSquare, fun z _ => ?_, squareChart_injOn, fun z _ => ?_⟩
  · exact ((Stab.hasMFDerivAt_proj ((2 * π : ℝ) • z)).1.comp z
      (contDiff_id.const_smul (2 * π : ℝ)).contMDiff.contMDiffAt).contMDiffWithinAt
  · rw [(hs z).mfderiv]
    show 0 < ((2 * π : ℝ) • ContinuousLinearMap.id ℝ ℂ).det
    rw [det_eq_im_conj_mul]
    simp

/-- The chart of the square misses a grid circle whose level it misses. -/
theorem squareChart_mem_horizontal_iff {n : ℕ} {j : Fin n} {z : ℂ} (hz : z ∈ unitSquare) :
    squareChart z ∈ range (horizontal n j) ↔ z.im * n = j := by
  rw [Grid.mem_range_horizontal, squareChart_eq_gridPoint j.pos.ne']
  refine ⟨fun h => Grid.gridAngle_injOn ⟨?_, ?_⟩ ⟨Nat.cast_nonneg _, Nat.cast_lt.2 j.2⟩ h,
    fun h => congrArg (gridAngle n) h⟩
  · exact mul_nonneg hz.2.1.le (Nat.cast_nonneg _)
  · exact mul_lt_of_lt_one_left (Nat.cast_pos.2 j.pos) hz.2.2

/-- The chart of the square on the vertical grid circles. -/
theorem squareChart_mem_vertical_iff {n : ℕ} {i : Fin n} {z : ℂ} (hz : z ∈ unitSquare) :
    squareChart z ∈ range (vertical n i) ↔ z.re * n = i := by
  rw [Grid.mem_range_vertical, squareChart_eq_gridPoint i.pos.ne']
  refine ⟨fun h => Grid.gridAngle_injOn ⟨?_, ?_⟩ ⟨Nat.cast_nonneg _, Nat.cast_lt.2 i.2⟩ h,
    fun h => congrArg (gridAngle n) h⟩
  · exact mul_nonneg hz.1.1.le (Nat.cast_nonneg _)
  · exact mul_lt_of_lt_one_left (Nat.cast_pos.2 i.pos) hz.1.2

/-- The square misses the first horizontal circle. -/
theorem squareChart_notMem_horizontal {z : ℂ} (hz : z ∈ unitSquare) :
    squareChart z ∉ range (horizontal 1 0) := fun h =>
  hz.2.1.ne' (by simpa using (squareChart_mem_horizontal_iff hz).1 h)

/-- The square misses the first vertical circle. -/
theorem squareChart_notMem_vertical {z : ℂ} (hz : z ∈ unitSquare) :
    squareChart z ∉ range (vertical 1 0) := fun h =>
  hz.1.1.ne' (by simpa using (squareChart_mem_vertical_iff hz).1 h)

/-- **The square is the torus off the first two circles.** -/
theorem squareChart_surjOn :
    SurjOn squareChart unitSquare (range (horizontal 1 0) ∪ range (vertical 1 0))ᶜ := by
  intro p hp
  obtain ⟨x, hx, hxp⟩ := Grid.exists_gridAngle_eq one_ne_zero p.1
  obtain ⟨y, hy, hyp⟩ := Grid.exists_gridAngle_eq one_ne_zero p.2
  rw [Nat.cast_one] at hx hy
  have hx0 : x ≠ 0 := fun e => hp (Or.inr (Grid.mem_range_vertical.2 (by
    rw [← hxp, e]; simp)))
  have hy0 : y ≠ 0 := fun e => hp (Or.inl (Grid.mem_range_horizontal.2 (by
    rw [← hyp, e]; simp)))
  refine ⟨⟨x, y⟩, ⟨⟨hx.1.lt_of_ne' hx0, hx.2⟩, hy.1.lt_of_ne' hy0, hy.2⟩, ?_⟩
  rw [squareChart_eq_gridPoint one_ne_zero]
  simp only [Nat.cast_one, mul_one]
  exact Prod.ext hxp hyp

/-- The first horizontal circle is a system of the torus. -/
theorem isSystem_horizontal : MOV.IsSystem ∅ (horizontal 1) where
  isSmoothEmbedding j := Grid.isSmoothEmbedding_of_velocity
    (Grid.isCurveFamily_horizontal.injective j) (HeegaardFloer.AngleTorus.contMDiff_fst _)
    (Grid.isCurveFamily_horizontal.velocity_ne_zero j)
  disjoint := Grid.pairwise_disjoint_horizontal
  disjoint_avoid _ := disjoint_empty _
  isPreconnected_compl := by
    have h : (⋃ i, range (horizontal 1 i))ᶜ =
        (univ : Set Circle) ×ˢ (gridAngle 1 '' Ioo 0 1) := by
      ext p
      simp only [mem_compl_iff, mem_iUnion, Grid.mem_range_horizontal, not_exists]
      constructor
      · intro h
        obtain ⟨y, hy, hyp⟩ := Grid.exists_gridAngle_eq one_ne_zero p.2
        rw [Nat.cast_one] at hy
        refine ⟨trivial, y, ⟨hy.1.lt_of_ne' fun e => h 0 ?_, hy.2⟩, hyp⟩
        rw [← hyp, e]; simp
      · rintro ⟨-, y, hy, hyp⟩ i
        rw [← hyp]
        exact Grid.gridAngle_ne_of_mem_Ioo (i := i) (k := i) (by simpa using hy)
    rw [h]
    exact isPreconnected_univ.prod
      (isPreconnected_Ioo.image _ Grid.continuous_gridAngle.continuousOn)

/-- **The square on a placed diagram.**  A diagram placed at the low side of a node on whose
frontier a torus diagram is placed by `ι₀` has the square as a disc, read by `ι₀` on the
manifold, and its surface is the torus. -/
theorem exists_squareDisc {M : Canon.ClosedOrientedManifold 3} {N : SplittingNode M}
    {D : PointedDiagram} {n : ℕ} {G : _root_.Grid.Diagram n} {hn : n ≠ 0}
    {K K₀ : Set M.carrier} {e : D.Surface → M.carrier} {ι₀ : AngleTorus → M.carrier}
    (h : MOV.IsPlaced D K N.middle.lowSide e)
    (h₀ : MOV.IsPlaced (torusDiagram G hn) K₀ N.middle.lowSide ι₀) :
    ∃ φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus,
      (∀ x, ι₀ (φ x) = e x) ∧ BP.IsDisc (φ.symm ∘ squareChart) unitSquare := by
  obtain ⟨φ, hφ, hι⟩ := MOV.exists_diffeomorph_of_isPlaced N h h₀
  exact ⟨φ, hι, isDisc_squareChart.isOpen,
    φ.symm.contMDiff.comp_contMDiffOn isDisc_squareChart.contMDiffOn,
    fun z hz w hw h' => squareChart_injOn hz hw (φ.symm.injective h'), fun z hz =>
      BP.det_mfderiv_comp_pos (isDisc_squareChart.mdifferentiableAt hz)
        (φ.symm.contMDiff.mdifferentiableAt (by simp))
        (isDisc_squareChart.det_pos z hz)
        (BP.det_mfderiv_symm_pos φ (fun x => hφ x (mem_univ x)) _)⟩

end FloerAnalysis.Link

end
