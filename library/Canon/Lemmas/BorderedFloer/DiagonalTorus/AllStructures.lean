/-
The counts of the diagonal diagram of the solid torus for every structure.
-/
import Canon.Lemmas.BorderedFloer.DiagonalTorus.Cells
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Points
import Canon.Lemmas.FurtherProofs.BorderedCells.CellCount

/-!
# The counts of the diagonal diagram for every structure

The conformal maps of the disc onto the two triangles of the diagonal diagram are holomorphic
parametrisations of the two cells.  So for every path of structures split near the puncture each
triangle carries exactly one curve, and all counts are those of the complex structure of the torus.

## Main results

* `BorderedFloer.DiagonalCells.isProvinciallyAdmissible`: the diagram is provincially admissible.
* `BorderedFloer.DiagonalCells.curveCount_eq`: all counts.
-/

open Set Metric HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer.AnalyticDiagramTest
open BorderedFloer.TriangleCurve BorderedFloer.DiagonalCounts
open FloerTheory.BorderedNice (Cell)
open scoped Real Manifold Topology

noncomputable section

namespace BorderedFloer.DiagonalCells

/-! ### Holomorphic parametrisations -/

/-- The composite of a holomorphic map of the disc with the projection of the plane. -/
theorem mdifferentiableOn_proj {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => proj (f z)) (ball 0 1) :=
  (FloerTheory.FingerTriangle.contMDiff_proj.mdifferentiable (by simp)).comp_mdifferentiableOn
    hf.mdifferentiableOn

/-- The upper triangle has a holomorphic parametrisation. -/
theorem isDiscParam_upperCell : upperCell.IsDiscParam upperCell.param :=
  ⟨upperCell.continuousOn, upperCell.injOn.bijOn_image,
    (upperCell.injOn.mono ball_subset_closedBall).bijOn_image,
    mdifferentiableOn_proj lift_spec.2.2.1⟩

/-- The lower triangle has a holomorphic parametrisation. -/
theorem isDiscParam_lowerCell : lowerCell.IsDiscParam lowerCell.param :=
  ⟨lowerCell.continuousOn, lowerCell.injOn.bijOn_image,
    (lowerCell.injOn.mono ball_subset_closedBall).bijOn_image,
    (mdifferentiableOn_proj lift_spec.2.2.1.neg).congr fun _ _ =>
      (turn_apply _).trans (Prod.ext (Circle.exp_neg _).symm (Circle.exp_neg _).symm)⟩

/-! ### Classes -/

/-- Functions on the regions that vanish at the basepoint and agree in the two triangles agree. -/
theorem eq_of_eq_points {n n' : diagonalTorus.Surface → ℤ}
    (hn : ∀ a ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet,
      ∀ b ∈ connectedComponentIn (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ a, n b = n a)
    (hn' : ∀ a ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet,
      ∀ b ∈ connectedComponentIn (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ a, n' b = n' a)
    (h0 : ∀ a ∈ diagonalTorus.baseRay, n a = 0) (h0' : ∀ a ∈ diagonalTorus.baseRay, n' a = 0)
    (h1 : n (proj upperPoint) = n' (proj upperPoint))
    (h2 : n (proj lowerPoint) = n' (proj lowerPoint)) {a : diagonalTorus.Surface}
    (ha : a ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet) : n a = n' a := by
  obtain ⟨z, rfl, h | h | h⟩ := exists_piece ha
  · rw [eq_on_piece hn (Or.inl rfl) h points_mem.1, eq_on_piece hn' (Or.inl rfl) h points_mem.1, h1]
  · rw [eq_zero_of_band hn h0 h, eq_zero_of_band hn' h0' h]
  · rw [eq_on_piece hn (Or.inr (Or.inr rfl)) h points_mem.2,
      eq_on_piece hn' (Or.inr (Or.inr rfl)) h points_mem.2, h2]

/-- The diagonal diagram is provincially admissible: both triangles touch the puncture. -/
theorem isProvinciallyAdmissible : diagonalTorus.IsProvinciallyAdmissible := by
  intro n hn h0 _ a ha
  have hr : ∀ a ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet,
      ∀ b ∈ connectedComponentIn (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ a, n b = n a :=
    fun a ha b hb => hn.1 a ⟨mem_univ _, ha⟩ b (by rwa [← compl_eq_univ_sdiff])
  obtain ⟨h1, -, h3⟩ := value_sector hr hn.2.1
  have hs : ∀ (j : Fin (4 * 1 + 1)) (t : ℝ), diagonalTorus.sectorPoint j =
      diagonalTorus.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) →
      n (diagonalTorus.endChart.symm
        (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) = 0 := fun j t e => by
    refine h0 _ ⟨diagonalTorus.endChart.map_target ?_, fun h =>
      diagonalTorus.sectorPoint_notMem j (e ▸ Or.inl h)⟩
    rw [diagonalTorus.endChart_spec.2.2.1, mem_ball_zero_iff, norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real]
    norm_num
  have hd : ∀ t t' : ℝ, t = t' → diagonalTorus.endChart.symm
      ((1 / 2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = diagonalTorus.endChart.symm
        (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t' : ℂ) * Complex.I)) := by
    rintro t _ rfl
    push_cast
    rfl
  refine eq_of_eq_points (n' := 0) hr (fun _ _ _ _ => rfl) hn.2.1 (fun _ _ => rfl)
    (h1.symm.trans (hs 1 _ (hd _ _ ?_))) (h3.symm.trans (hs 3 _ (hd _ _ ?_))) ha
  · change (-(π / 4) + -(3 * π / 4)) / 2 = _
    ring
  · change (-(5 * π / 4) + -(7 * π / 4)) / 2 = _
    ring

/-! ### Counts -/

variable {J : diagonalTorus.StructureFamily} {V : Set diagonalTorus.Surface}
  (hV : V ∈ 𝓝 diagonalTorus.puncture)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈ diagonalTorus.structuresSplitOver V)
include hV hJ

/-- A cell with one chord that carries a curve for the complex structure of the torus carries
exactly one curve for every structure. -/
theorem curveCount_eq_one {c : Fin 4 × Fin 4} {n : diagonalTorus.Surface → ℤ}
    {C : Cell diagonalTorus start finish [{c}] n} (hΦ : C.IsDiscParam C.param)
    (h0 : C.corner 0 = 0) {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {Pm Pp E : Set X} {u : X → diagonalTorus.Surface} {v : X → ℂ}
    (hc : diagonalTorus.IsEmbeddedCurve structureFamily start finish [{c}] Pm Pp E u v)
    (hn : diagonalTorus.IsDomain u n) : diagonalTorus.curveCount J start finish [{c}] = 1 := by
  have hF := structureFamily_mem univ
  have hpos := Boundedness.isPositiveDomain_of_isCurve hc hF hn
  obtain ⟨O, hO⟩ :=
    FurtherProofs.BorderedCells.exists_moduliSpace_eq_singleton_of_isDiscParam hΦ h0 hpos hJ
  rw [AnalyticBorderedDiagram.curveCount_eq_imageCount ⟨V, hV, hJ⟩,
    AnalyticBorderedDiagram.imageCount, show {O' | ∃ n', diagonalTorus.embeddedIndex start finish n'
      [{c}] = 1 ∧ O' ∈ diagonalTorus.imageModuliSpace J start finish n' [{c}]} = {O} from ?_,
    ncard_singleton, Nat.cast_one]
  refine Subset.antisymm ?_ fun O' h => ⟨n, C.index_eq, hO ▸ h⟩
  rintro _ ⟨n', -, _, ⟨X', _, _, Pm', Pp', E', u', v', hc', hn', rfl⟩, rfl⟩
  -- the chord determines the class
  have hpos' := Boundedness.isPositiveDomain_of_isCurve hc' hJ hn'
  obtain ⟨-, h1, h2⟩ := chordCounts_of_curve Filter.univ_mem hF hc hn
  obtain ⟨-, h1', h2'⟩ := chordCounts_of_curve hV hJ hc' hn'
  obtain ⟨B, hB, hBn⟩ := hn'.2
  refine hO.subset
    ⟨_, ⟨X', _, _, Pm', Pp', E', u', v', hc', ⟨hn.1, B, hB, fun a ha => ?_⟩, rfl⟩, rfl⟩
  rw [← hBn a ha, eq_of_eq_points hn.1 hn'.1 hpos.baseRay hpos'.baseRay (h1.symm.trans h1')
    (h2.symm.trans h2') fun h => ha (Or.inl h)]

open Classical in
/-- **All counts.**  The two short chords in the sectors of the triangles lead from the first
generator to the second, once each. -/
theorem curveCount_eq (x y : diagonalTorus.Generator) (ρs : List (Finset (Fin 4 × Fin 4))) :
    diagonalTorus.curveCount J x y ρs =
      if x = start ∧ y = finish ∧ (ρs = [{(0, 1)}] ∨ ρs = [{(2, 3)}]) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl | rfl⟩ := h
    · exact curveCount_eq_one hV hJ isDiscParam_upperCell (by simp [upperCell]) isCurve_triangle
        isDomain_triangle
    · exact curveCount_eq_one hV hJ isDiscParam_lowerCell (by simp [lowerCell])
        (isCurve_turn (Or.inl ⟨rfl, rfl⟩) isCurve_triangle) (isDomain_turn isDomain_triangle)
  · by_contra hne
    exact h (eq_of_curveCount_ne_zero hV hJ hne)

end BorderedFloer.DiagonalCells
