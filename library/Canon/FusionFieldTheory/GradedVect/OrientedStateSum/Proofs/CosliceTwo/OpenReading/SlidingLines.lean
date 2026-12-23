/-
Slides of lines against joins of their values.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SlidingSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfacePaths

/-!
# Slides against joins

A path of lines which is still at its second vertex gives, read by a natural map to surfaces, a
path of families which slides the first vertex.  Suppose that the values of the lines are joined
by one family over the interval to values at which the path is constant, that the join at the
second vertex factors through the face of the lines, and that over the ends of the path it has
constant vertices.  Then the cell of the two vertices at the start of the path moved along the
join is the cell of the circle followed by that at its end moved along the join.

## Main results

* `FusionFieldTheory.CosliceTwo.slideSquare`: the square of a path against the interval.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_slideLoop`: **the loop of a slide of lines.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Square

variable {W : SSet.{0}} (x : Δ[1] ⟶ W)

/-- The square of a path against the interval. -/
def slideSquare : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] ⊗ W :=
  lift (snd _ _) (fst _ _ ≫ x)

/-- Along the slide the square is the path at an end of the interval. -/
theorem secondEdge_comp_slideSquare (k : Fin 2) :
    secondEdge k ≫ slideSquare x = x ≫ pathSpace.incl W k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [slideSquare, secondEdge, pathSpace.incl, SSet.comp_const]

/-- At an end of the slide the square is the interval at the end of the path. -/
theorem firstEdge_comp_slideSquare (j : Fin 2) :
    firstEdge j ≫ slideSquare x = lift (𝟙 _) (SSet.const (pathEnd x j)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [slideSquare, firstEdge]) ?_
  rw [CartesianMonoidalCategory.lift_snd, slideSquare, Category.assoc,
    CartesianMonoidalCategory.lift_snd, reassoc_of% (CartesianMonoidalCategory.lift_fst _ _)]
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (pathEnd_eq_of_comp_eq
    (x := x.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j)) (SSet.const_comp _ _)).symm)

end Square

namespace SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {L : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (φ : L ⟶ surfaces Z m z) {x : Δ[1] ⟶ L.obj (op ⦋1⦌)}
  {Q : RectangleMaps Y (Δ[1] ⊗ L.obj (op ⦋1⦌)) ⦋1⦌}
  (h₀ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
    pathSpace.incl _ 0 ≫ Q.map f g h = φ.app (op ⦋1⦌) ≫ surfaceRestrict Z m z f g h ≫
      V.valueMap (q := op (pairIndex a b)) (SimplexCategory.const b ⦋1⦌ 0))
  {D' : RectangleData (endsDomain Z m (totalPoint Z m z)) ⦋1⦌}
  (h₁ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
    x ≫ pathSpace.incl _ 1 ≫ Q.map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b ⦋1⦌ 0) f g h))

include h₀ in
/-- Over the square the values start at those of the slide. -/
theorem slideSquare_start {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (h : IsBelow f g) :
    secondEdge 0 ≫ (Q.precomp (slideSquare x)).map f g h =
      V.valuePath (surfacePath (x ≫ φ.app (op ⦋1⦌))) (SimplexCategory.const b ⦋1⦌ 0) f g h := by
  refine (reassoc_of% secondEdge_comp_slideSquare x 0) _ |>.trans ?_
  rw [h₀]
  simp only [valuePath, surfacePath, Category.assoc]

include h₁ in
/-- Over the square the values end at the shared family. -/
theorem slideSquare_end {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g) :
    secondEdge 1 ≫ (Q.precomp (slideSquare x)).map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b ⦋1⦌ 0) f g h) :=
  (reassoc_of% secondEdge_comp_slideSquare x 1) _ |>.trans (h₁ f g h)

variable {R : Fin 2 → RectangleMaps Y Δ[1] ⦋1⦌}
  (hQR : ∀ (j : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) (h : IsBelow f g),
    lift (𝟙 _) (SSet.const (pathEnd x j)) ≫ Q.map f g h = (R j).map f g h)

include hQR in
/-- At the ends of the slide the values are the joins at the ends of the path. -/
theorem slideSquare_sides (j : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (h : IsBelow f g) :
    firstEdge j ≫ (Q.precomp (slideSquare x)).map f g h = (R j).map f g h :=
  (reassoc_of% firstEdge_comp_slideSquare x j) _ |>.trans (hQR j f g h)

variable {μ : (⦋0⦌ ⟶ ⦋1⦌) → levelPoint (stepSpace Y) 0} (hR : ∀ j, (R j).HasVertices μ)

include h₀ h₁ hQR hR in
/-- **The loop of a slide of lines**: the cell at the start of the path moved along the join is
the cell of one circle followed by the cell at its end moved along the join. -/
theorem exists_slideLoop [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌))]
    {y : (L.obj (op ⦋0⦌)) _⦋0⦌} (hy : x ≫ L.map secondVertex.op = SSet.const y)
    (hQ : ∃ q : (Δ[1] : SSet.{0}) ⊗ L.obj (op ⦋0⦌) ⟶ Y.obj (op (pairIndex ⦋0⦌ ⦋0⦌)),
      Q.map secondVertex secondVertex (isBelow_self _) = Δ[1] ◁ L.map secondVertex.op ≫ q) :
    let P := surfacePath (x ≫ φ.app (op ⦋1⦌))
    ∃ (hfix : P.path secondVertex secondVertex (isBelow_self _) =
        SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _)))
      (S : V.SlidePins P),
      (∃ K : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌),
        SSet.ι₀ ≫ K = S.square ≫ ((stepSpace Y) _⦋0⦌).map firstVertex.op ∧
          pathSpace.incl Δ[1] 0 ▷ Δ[1] ≫ K =
            slideSquare x ≫ Q.map firstVertex firstVertex (isBelow_self _) ∧
          pathSpace.incl Δ[1] 1 ▷ Δ[1] ≫ K =
            SSet.const (degeneratePoint (op ⦋0⦌) (μ firstVertex)) ∧
          (∀ j : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ▷ Δ[1] ≫ K =
            CosliceTwo.vertexPaths V.head (R j) firstVertex firstVertex (isBelow_self _)) ∧
          SSet.ι₁ ≫ K =
            fst _ _ ≫ V.headPath D' firstVertex firstVertex firstVertex (isBelow_self _)) ∧
      ∀ {hW : IsMarked (pinnedMark (stepSpace Y))} {a b o : MarkedBicat hW}
      {fi : a ⟶ o} {fj : b ⟶ o} (ha : V.circleObj (P.at_ 0) 0 = a)
      (hb : V.circleObj (P.at_ 0) 1 = b) (ha' : V.circleObj (P.at_ 1) 0 = a)
      (hb' : V.circleObj (P.at_ 1) 1 = b) (hc : V.circleObj D' 0 = a) (hc' : V.circleObj D' 1 = b)
      (ho : V.lastObj (P.at_ 0) = o) (ho' : V.lastObj (P.at_ 1) = o)
      (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
      (hj : fj.edge = (V.circleArr (hW := hW) (P.at_ 0) 1 1 le_rfl).edge)
      (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge)
      (hj' : fj.edge = (V.circleArr (hW := hW) (P.at_ 1) 1 1 le_rfl).edge),
      V.surfaceHomAt (P.at_ 0) 0 1 (by decide) ha hb ho hi hj ≫
          Bicategory.whiskerRight (V.fixedHomAt (hR 0)
            (V.fixed_start (V.slideSquare_start φ h₀) (slideSquare_sides hQR) 0)
            (V.fixed_end (V.slideSquare_end h₁) (slideSquare_sides hQR) 0) 0 1 (by decide)
            ha hb hc hc') fj =
        S.circleLoop hfix hi hi' ≫
          (V.surfaceHomAt (P.at_ 1) 0 1 (by decide) ha' hb' ho' hi' hj' ≫
            Bicategory.whiskerRight (V.fixedHomAt (hR 1)
              (V.fixed_start (V.slideSquare_start φ h₀) (slideSquare_sides hQR) 1)
              (V.fixed_end (V.slideSquare_end h₁) (slideSquare_sides hQR) 1) 0 1 (by decide)
              ha' hb' hc hc') fj) := by
  intro P
  have hfix : P.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _)) :=
    surfacePath_vertex_of_still _ ((Category.assoc _ _ _).trans
      ((congrArg (x ≫ ·) (φ.naturality secondVertex.op).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hy).trans (SSet.const_comp _ _)))))
  obtain ⟨q, hq⟩ := hQ
  -- at the second vertex the square does not depend on the slide
  have hflat : (Q.precomp (slideSquare x)).map secondVertex secondVertex (isBelow_self _) =
      SSet.const (μ secondVertex) := by
    have e : slideSquare x ≫ (Δ[1] : SSet.{0}) ◁ L.map secondVertex.op =
        snd _ _ ≫ lift (𝟙 _) (SSet.const (pathEnd x 0)) ≫ Δ[1] ◁ L.map secondVertex.op := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [slideSquare]
      · have h₂ : (L.map secondVertex.op).app (op ⦋0⦌) (pathEnd x 0) = y :=
          (congrArg (fun t ↦ pathEnd t 0) hy).trans
            (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))
        simp [slideSquare, hy, h₂, SSet.comp_const, SSet.const_comp]
    change slideSquare x ≫ Q.map _ _ _ = _
    rw [hq, reassoc_of% e, ← hq]
    exact (congrArg (snd _ _ ≫ ·) ((hQR 0 _ _ _).trans (hR 0 secondVertex))).trans
      (SSet.comp_const _ _)
  obtain ⟨S, hK, hS⟩ := V.exists_slidePins hR (V.slideSquare_start φ h₀) (V.slideSquare_end h₁)
    (slideSquare_sides hQR) hfix hflat
  exact ⟨hfix, S, hK, hS⟩

end SquareValues

end FusionFieldTheory.CosliceTwo
