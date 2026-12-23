/-
The drawing and the joints of two graphs along the middle surface of a glued bordism.
-/
import Canon.Lemmas.DGGPR.Operations.Gluing.Joint
import Canon.Lemmas.CGP.GluingExists.Drawing

/-!
# Seams

Two graphs coloured by a category in the pieces of a glued bordism have, along the middle
surface, germs at the marked points, a joined drawing and disjoint joints.

## Main definitions

* `DGGPR.Gluing.Seams`: these data.

## Main results

* `DGGPR.Gluing.exists_seams`: the data exist.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory Set Filter Manifold
open CGP (nearLevel)

noncomputable section

universe v u

namespace DGGPR.Gluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}
  {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
  {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier}

/-- **The seams of two graphs**: germs at the marked points of the middle surface on both sides,
the joined drawing, and a joint at each point. -/
structure Seams (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier)
    (P : CobordismGraph (S := R) (S' := S) W₁) (Q : CobordismGraph (S := S) (S' := T) W₂) where
  /-- The part of the collars which is redrawn. -/
  width : ℝ
  /-- The points on the top face of the first drawing. -/
  lowEnd : ↥S.marks → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool
  /-- The points on the bottom face of the second drawing. -/
  highEnd : ↥S.marks → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool
  /-- The joined drawing. -/
  drawing : Diagram P.bottom Q.top
  /-- The moving points. -/
  path : ↥S.marks → ℝ → ℝ × ℝ
  /-- Their framing vectors. -/
  frame : ↥S.marks → ℝ → ℝ × ℝ
  /-- Regions of space around the segments. -/
  region : ↥S.marks → Set (ℝ × ℝ × ℝ)
  /-- Neighbourhoods of the marked points. -/
  spot : ↥S.marks → Set S.surface.carrier
  lowNonempty : ↥S.marks → P.nhd.Nonempty
  highNonempty : ↥S.marks → Q.nhd.Nonempty
  /-- The germs below. -/
  lowGerm : ∀ i, FaceGerm W₁.outCollar P.nhd (P.chart (lowNonempty i)) true (lowEnd i) i.1
  /-- The germs above. -/
  highGerm : ∀ i, FaceGerm W₂.inCollar Q.nhd (Q.chart (highNonempty i)) false (highEnd i) i.1
  /-- The joints. -/
  joint : ∀ i, Joint j₁ j₂ (lowGerm i) (highGerm i) (path i) (frame i) width (region i) (spot i)
  width_pos : 0 < width
  range_lowEnd : range lowEnd = P.top.pts
  range_highEnd : range highEnd = Q.bottom.pts
  lowEnd_spec : ∀ i, (lowEnd i).2.2.1 = i.1.colour ∧ (lowEnd i).2.2.2 = i.1.positive
  highEnd_spec : ∀ i, (highEnd i).2.2.1 = i.1.colour ∧ (highEnd i).2.2.2 = i.1.positive
  good_lowGerm : ∀ i, IsGoodGerm P.diagram (lowGerm i) width
  good_highGerm : ∀ i, IsGoodGerm Q.diagram (highGerm i) width
  near_low : ∀ h, ∀ x ∈ P.diagram.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ width →
    P.chart h x = W₁.outCollar q → ∃ i : ↥S.marks, q.2 = i.1.pt
  near_high : ∀ h, ∀ x ∈ Q.diagram.support ∩ openCube, ∀ q, halfLineCoord q.1 ≤ width →
    Q.chart h x = W₂.inCollar q → ∃ i : ↥S.marks, q.2 = i.1.pt
  path_smooth : ∀ i, ContDiff ℝ ∞ (path i) ∧ ContDiff ℝ ∞ (frame i)
  path_low : ∀ i, ∀ t ≤ (1 / 4 : ℝ), path i t = (lowEnd i).1 ∧ frame i t = (lowEnd i).2.1
  path_high : ∀ i t, (1 / 2 : ℝ) ≤ t → path i t = (highEnd i).1 ∧ frame i t = (highEnd i).2.1
  figure_fst : drawing.figure.1 =
    ((fun z => (quarter z.1, quarter z.2.1, quarter z.2.2.1, z.2.2.2)) '' P.diagram.figure.1) ∪
      middleFigure path frame (fun i => (lowEnd i).2.2.1) (fun i => (lowEnd i).2.2.2) ∪
      ((fun z => (squeeze true z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) ''
        Q.diagram.figure.1)
  figure_snd : drawing.figure.2 = ((fun w => (quarter ∘ w.1, w.2)) '' P.diagram.figure.2) ∪
    ((fun w => (squeeze true ∘ w.1, w.2)) '' Q.diagram.figure.2)
  disjoint_region : Pairwise (Function.onFun Disjoint region)
  disjoint_spot : Pairwise (Function.onFun Disjoint spot)

/-- **Seams exist.** -/
theorem exists_seams (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (P : CobordismGraph (S := R) (S' := S) W₁) (Q : CobordismGraph (S := S) (S' := T) W₂) :
    Nonempty (Seams j₁ j₂ P Q) := by
  obtain ⟨ε₁, hε₁, a, ha, hai, has, hG, hnear⟩ := exists_topGerms P
  obtain ⟨ε₂, hε₂, a', ha', hai', has', hG', hnear'⟩ := exists_bottomGerms Q
  choose hP G hGgood using hG
  choose hQ G' hG'good using hG'
  have : Finite ↥S.marks := S.finite_marks.to_subtype
  obtain ⟨H, γ, ν, hsm, hsq, hdis, hlow, hhigh, hf₁, hf₂⟩ := P.diagram.exists_joined Q.diagram
    a a' ha ha' hai hai' (fun i => (has i).1.trans (has' i).1.symm)
    (fun i => (has i).2.trans (has' i).2.symm)
  let D : ↥S.marks → Set (ℝ × ℝ × ℝ) := fun i =>
    {x | ∀ j, j ≠ i → dist (x.1, x.2.1) (γ i x.2.2) < dist (x.1, x.2.1) (γ j x.2.2)}
  have hD : ∀ i, IsOpen (D i) := fun i => by
    simp only [D, ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
    have h1 := (hsm i).1.continuous
    have h2 := (hsm j).1.continuous
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hγD : ∀ i z, (((γ i z).1, (γ i z).2, z) : ℝ × ℝ × ℝ) ∈ D i := fun i z j hj => by
    show dist (γ i z) (γ i z) < dist (γ i z) (γ j z)
    rw [dist_self, dist_pos]
    exact fun e => hj (hdis i j z e).symm
  obtain ⟨U, hU, hUd⟩ := (S.finite_marks.image MarkedPoint.pt).t2_separation
  set ε := min ε₁ ε₂
  have hgood : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
      {A B : Boundary C} (D' : Diagram A B)
      {c : EuclideanHalfSpace 1 × S.surface.carrier → Y} {N : Set (ℝ × ℝ × ℝ)}
      {φ : ℝ × ℝ × ℝ → Y} {top : Bool} {b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
      {p : MarkedPoint C S.surface} (F : FaceGerm c N φ top b p) {e : ℝ},
      IsGoodGerm D' F e → ε ≤ e → IsGoodGerm D' F ε := by
    intro Y _ _ A B D' c N φ top b p F e ⟨⟨z, hz, hez⟩, h⟩ he
    exact ⟨⟨z, hz, he.trans_lt hez⟩, h⟩
  have hg₁ := fun i => hgood P.diagram (G i) (hGgood i) (min_le_left _ _)
  have hg₂ := fun i => hgood Q.diagram (G' i) (hG'good i) (min_le_right _ _)
  have hJ : ∀ i, Nonempty (Joint j₁ j₂ (G i) (G' i) (γ i) (ν i) ε (D i) (U i.1.pt)) := fun i =>
    exists_joint hg (lt_min hε₁ hε₂) (hg₁ i).1 (hg₂ i).1 (hsm i).1 (hsm i).2.1 (hsm i).2.2
      (hsq i) (hlow i) (hhigh i) (hD i) (hγD i) (hU _).2 (hU _).1
  exact ⟨{
    width := ε
    lowEnd := a
    highEnd := a'
    drawing := H
    path := γ
    frame := ν
    region := D
    spot := fun i => U i.1.pt
    lowNonempty := hP
    highNonempty := hQ
    lowGerm := G
    highGerm := G'
    joint := fun i => Classical.choice (hJ i)
    width_pos := lt_min hε₁ hε₂
    range_lowEnd := ha
    range_highEnd := ha'
    lowEnd_spec := has
    highEnd_spec := has'
    good_lowGerm := hg₁
    good_highGerm := hg₂
    near_low := fun h x hx q hq => hnear h x hx q (hq.trans (min_le_left _ _))
    near_high := fun h x hx q hq => hnear' h x hx q (hq.trans (min_le_right _ _))
    path_smooth := fun i => ⟨(hsm i).1, (hsm i).2.1⟩
    path_low := hlow
    path_high := hhigh
    figure_fst := hf₁
    figure_snd := hf₂
    disjoint_region := fun i j hij => Set.disjoint_left.2 fun x hi hj =>
      lt_asymm (hi j hij.symm) (hj i hij)
    disjoint_spot := fun i j hij => hUd (mem_image_of_mem _ i.2) (mem_image_of_mem _ j.2)
      fun e => hij (Subtype.ext (S.injOn_pt i.2 j.2 e)) }⟩

end DGGPR.Gluing

end
