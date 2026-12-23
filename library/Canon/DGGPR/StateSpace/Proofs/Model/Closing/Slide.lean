/-
Slides between centred boundaries with the same colours.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Figures

/-!
# Slides between boundaries

Two boundaries on the centre line with the same colours and signs in the same order are joined by
straight slides in the plane of the centre line.  The value of the slides is the identity.

## Main definitions

* `FieldTheoryResults.DGGPR.slideCurve`: the curve of one point of a slide.
* `FieldTheoryResults.DGGPR.slideFigure`: the figure of a slide of a list of points to a list of places.

## Main results

* `FieldTheoryResults.DGGPR.exists_slideDiagram`: the diagram of a slide and its value.
* `FieldTheoryResults.DGGPR.slideCurve_mem`: the slide stays between its ends.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- The curve of a point that slides on the centre line. -/
def slideCurve (a b s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, (1 - smoothStep (1 / 3) (2 / 3) s) * a + smoothStep (1 / 3) (2 / 3) s * b, s)

theorem slideCurve_self (a : ℝ) : slideCurve a a = fun s => (1 / 2, a, s) := by
  funext s
  simp only [slideCurve, Prod.mk.injEq, true_and, and_true]
  ring

/-- A slide stays on the side of a bound on which its ends are. -/
theorem slideCurve_mem {a b m : ℝ} (ha : a ≤ m) (hb : b ≤ m) (s : ℝ) :
    (slideCurve a b s).1 = 1 / 2 ∧ (slideCurve a b s).2.1 ≤ m := by
  refine ⟨rfl, ?_⟩
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) s
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) s
  show (1 - _) * a + _ * b ≤ m
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha)]

variable {C : Type u} [Category.{v} C]

/-- The figure of points of the centre line that slide to new places. -/
def slideFigure {ι : Type*} (l : List ι) (a b : ι → ℝ) (c : ι → C × Bool) : Figure C :=
  ⨆ x ∈ l, curveFigure (slideCurve (a x) (b x)) (fun _ => (1, 0, 0)) (outward (c x).2) (c x).1

theorem snd_slideFigure {ι : Type*} (l : List ι) (a b : ι → ℝ) (c : ι → C × Bool) :
    (slideFigure l a b c).2 = ∅ := by
  simp [slideFigure, Prod.snd_iSup, curveFigure]

theorem exists_of_mem_slideFigure {ι : Type*} {l : List ι} {a b : ι → ℝ} {c : ι → C × Bool}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (slideFigure l a b c).1) :
    ∃ x ∈ l, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = slideCurve (a x) (b x) s := by
  simp only [slideFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
  obtain ⟨j, hj, s, hs, x, -, y, -, e, rfl⟩ := hz
  exact ⟨j, hj, s, hs, rfl⟩

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The slide between two boundaries.**  Centred boundaries with the same colours and signs
in the same order are joined by a diagram of slides, whose value is the identity of their
object. -/
theorem exists_slideDiagram (hθ : TensorCat.IsRibbon θ) {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred) {ι : Type*} {l : List ι} {a₀ b₀ : ι → ℝ} {c₀ : ι → C × Bool}
    (ha₀ : A.pointList = l.map fun x => ((1 / 2, a₀ x), (1, 0), c₀ x))
    (hb₀ : B.pointList = l.map fun x => ((1 / 2, b₀ x), (1, 0), c₀ x))
    (e : A.evalObj = B.evalObj) :
    ∃ D : Diagram A B, D.figure = slideFigure l a₀ b₀ c₀ ∧
      D.presentedVal hθ hA hB = eqToHom e := by
  set a := fun j => a₀ (l.get j)
  set b := fun j => b₀ (l.get j)
  set c := fun j => c₀ (l.get j)
  have ha : A.pointList = List.ofFn fun j => ((1 / 2, a j), (1, 0), c j) :=
    ha₀.trans (List.ext_getElem (by simp) (by simp [a, c]))
  have hb : B.pointList = List.ofFn fun j => ((1 / 2, b j), (1, 0), c j) :=
    hb₀.trans (List.ext_getElem (by simp) (by simp [b, c]))
  have hmem : ∀ {P : Boundary C} {q : Fin l.length → ℝ},
      P.pointList = List.ofFn (fun j => (((1 : ℝ) / 2, q j), ((1 : ℝ), (0 : ℝ)), c j)) →
      (∀ j, q j ∈ Ioo (0 : ℝ) 1) ∧ P.pts = range (fun j => ((1 / 2, q j), (1, 0), c j)) :=
    fun {P q} h => by
      have hiff : ∀ z, z ∈ P.pts ↔ ∃ j, ((1 / 2, q j), (1, 0), c j) = z := fun z => by
        rw [← P.mem_pointList, h, List.mem_ofFn]
      exact ⟨fun j => (P.mem_openSquare _ ((hiff _).2 ⟨j, rfl⟩)).2, Set.ext fun z => hiff z⟩
  have hmono : ∀ {P : Boundary C} (hP : P.IsCentred) {q : Fin l.length → ℝ},
      P.pointList = List.ofFn (fun j => (((1 : ℝ) / 2, q j), ((1 : ℝ), (0 : ℝ)), c j)) →
      StrictMono q := fun {P} hP {q} h i j hij => by
    have hl : P.pointList.length = l.length := by rw [h, List.length_ofFn]
    have hlt := hP.get_pointList_lt (i := i.cast hl.symm) (j := j.cast hl.symm) hij
    simpa [h] using hlt
  obtain ⟨ha', hApts⟩ := hmem ha
  obtain ⟨hb', hBpts⟩ := hmem hb
  have hsa := hmono hA ha
  have hsb := hmono hB hb
  set W := (Lanes.slide a b ha' hb' hsa.injective fun i j h => hsb (hsa.lt_iff_lt.1 h)).tracks
    (fun j => (c j).1) (fun j => (c j).2) with hW
  have h0 : A.pts = (W.boundary 0).pts := by
    simp only [hApts, MovingPoints.boundary, hW, Lanes.tracks, Lanes.slide_pos_zero]
  have h1 : B.pts = (W.boundary 1).pts := by
    simp only [hBpts, MovingPoints.boundary, hW, Lanes.tracks, Lanes.slide_pos_one]
  obtain rfl : A = W.boundary 0 := Boundary.eq_of_pts_eq h0
  obtain rfl : B = W.boundary 1 := Boundary.eq_of_pts_eq h1
  refine ⟨W.diagram, ?_, ?_⟩
  · rw [MovingPoints.figure_diagram, MovingPoints.figure_eq_iSup_curveFigure, slideFigure,
      ← DefectTQFT.HandlebodyModel.iSup_get]
    rfl
  · exact Lanes.presentedVal_slide hθ _ _ ha' hb' hsa.injective
      (fun i j h => hsb (hsa.lt_iff_lt.1 h))
      (by
        rw [ha, hb, List.map_ofFn, List.map_ofFn]
        exact congrArg List.ofFn (funext fun j => rfl))

end FieldTheoryResults.DGGPR

end
