import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths

/-!
# Fibre products by fibrewise paths

For maps `f : X ⟶ V` and `g : U ⟶ V` over a base `B`, the fibre product by paths consists of a
point of `X`, a point of `U` and a path between their images in the fibre of `V`.  When `X`, `U`
and `V` are left fibrations it is again one, and it is the fibre product of the functors to
spaces that they classify, whereas the strict fibre product need not be.

## Main definitions

* `InfinityCat.pathFibreProduct f g`: the fibre product by paths, with its projections
  `pathFibreProduct.fst`, `pathFibreProduct.snd` and the homotopy between the two composites.
* `InfinityCat.pathFibreProduct.lift`: the map from a strict cone, with constant paths.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial SSet
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- The pair of images of a pair of points over the base. -/
def imagesOfPair : pullback X.hom U.hom ⟶ pullback V.hom V.hom :=
  pullback.lift (pullback.fst X.hom U.hom ≫ f.left) (pullback.snd X.hom U.hom ≫ g.left) <| by
    rw [Category.assoc, Category.assoc, Over.w f, Over.w g, pullback.condition]

/-- The *fibre product by paths* of `f : X ⟶ V` and `g : U ⟶ V` over `B`: the triples of a point
of `X`, a point of `U` over the same point of `B` and a path from the image of the first to the
image of the second that lies over the constant path at that point.

See more: standard notion (Lurie, Higher Topos Theory, A.2.4; homotopy pullback by a path object)
Convention: it models the fibre product of functors to spaces when X, U and V are left fibrations over B; the path runs from the image of the first point to that of the second. -/
def pathFibreProduct : Over B :=
  Over.mk (pullback.fst (imagesOfPair f g) (SSet.VerticalPath.ends V.hom) ≫
    pullback.fst X.hom U.hom ≫ X.hom)

namespace pathFibreProduct

/-- The first projection. -/
def fst : pathFibreProduct f g ⟶ X :=
  Over.homMk (pullback.fst _ _ ≫ pullback.fst X.hom U.hom) (Category.assoc _ _ _)

/-- The second projection. -/
def snd : pathFibreProduct f g ⟶ U :=
  Over.homMk (pullback.fst _ _ ≫ pullback.snd X.hom U.hom)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) pullback.condition.symm))

/-- The family of paths from the first composite to the second. -/
def homotopy : (pathFibreProduct f g).left ⊗ Δ[1] ⟶ V.left :=
  pullback.snd _ _ ▷ Δ[1] ≫ SSet.VerticalPath.ev _

variable {f g} in
/-- The map to the fibre product from a point with two images having the same image in `V`,
through the constant paths.  For `a`, `b` the identity it is the diagonal.

See more: standard notion (Lurie, Higher Topos Theory, A.2.4; homotopy pullback by a path object) -/
def lift {T : Over B} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    T ⟶ pathFibreProduct f g :=
  Over.homMk
    (pullback.lift (pullback.lift a.left b.left (by simp))
      ((a ≫ f).left ≫ SSet.VerticalPath.refl _) (by
        apply pullback.hom_ext
        · simp [imagesOfPair]
          erw [pullback.lift_fst, pullback.lift_fst_assoc]
        · rw [h]
          simp [imagesOfPair]
          erw [pullback.lift_snd, pullback.lift_snd_assoc]))
    (by
      change _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom = T.hom
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Over.w a])

/-- The fibre product by paths of left fibrations is a left fibration. -/
theorem leftFibrations_hom (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) : leftFibrations (pathFibreProduct f g).hom :=
  leftHornInclusions.{u}.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hV.leftFibrations_ends)
    (leftHornInclusions.{u}.rlp.comp_mem _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hU) hX)

end pathFibreProduct

end InfinityCat
