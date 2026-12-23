import Canon.HigherCat.ZeroTruncated
import Canon.HigherFusion.Ribbon.Calculus
import Canon.HigherFusion.Ribbon.FreeRibbon
import Canon.HigherFusion.Ribbon.Functors
import Canon.HigherFusion.Ribbon.Truncation
import Canon.Tangle.FramedRibbon

/-!
# The graphical calculus and the free ribbon (∞,1)-category: statements

Oriented framed tangles in space form a ribbon (∞,1)-category, it is the free one on the
positively oriented framed point, and its truncation is the free ribbon category, that of isotopy
classes of framed tangles.  Every rigid braided category carries the graphical calculus, and
every ordinary ribbon category is the truncation of a complete ribbon (∞,1)-category, and every
complete ribbon (∞,1)-category that is ordinary is a ribbon category.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

universe v u v' u'

namespace HigherFusion

/-- **The free ribbon (∞,1)-category on one generator is that of oriented framed tangles**
(Lurie, Example 4.4.14).

There are a flagged presentation `C` and a description `e` of it by oriented framed tangles in
space: weak equivalences to it from both presentations of the tangles, that on pictures with
their geometric structure and the triple simplicial space in which objects are configurations of
framed points, morphism spaces are spaces of tangles and composition is stacking, agreeing
through the comparison of `C`.  There are a ribbon (∞,1)-category `D` and a map `η` from `C` on
all pictures that exhibits `D` as the completion of `C`: `D` is the (∞,1)-category of oriented
framed tangles, and its ribbon structure is the geometric one.

`D` is free on one generator, the image of the positively oriented framed point: for every ribbon
(∞,1)-category `E`, evaluation at it is a weak homotopy equivalence from the space of ribbon
functors from `D` to `E` to the space of objects of `E`.

The truncation, which does not change under completion and is read on `C`, carries the braided
monoidal structure and the twist that `C` induces.  It is the free ribbon category on the class of
the positively oriented framed point, and some ribbon functor from the category of isotopy classes
of framed tangles that sends the generator to that class is an equivalence.  The isotopies of
those tangles keep the framings at the ends, the ends staying in order on their lines.

So the category of isotopy classes of framed tangles is the free ribbon category on its generator:
for every object of a ribbon category, in any universe, some ribbon functor sends the generator to
it up to isomorphism, and an isomorphism between the values of two ribbon functors at the
generator extends to exactly one monoidal natural isomorphism.

Ribbon (∞,1)-categories are the fixed points of an action of the rotations on rigid braided
monoidal (∞,1)-categories (Remark 4.4.10), and the last clause says that every one of these carries
this action.  Each is given by its double delooping `Y`: a triple Segal space that is 2-monoidal,
with adjoints, whose underlying simplicial space `Y_{1, 1, •}` is a complete Segal space
(Remark 4.4.6).  It carries the action through a graphical calculus: values on framed pictures,
whose frames the rotations turn, that extend the values of the category on cells, up to weak
equivalence, and are right Kan extended from them.

Catalogue: qt-cor-free-ribbon-category-on-one-generator-is-framed-tangles-in

First proved or stated (we believe): Shum (1994), Tortile tensor categories; Lurie (2009), On the classification of topological field theories [higher-categorical form, outline].
See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: ayala-francis-cobordism-hypothesis p.22
See more: ayala-francis-cobordism-hypothesis p.23

Convention: tangles in boxes for ℝ² × I form a flagged C, the category is its completion D (AF 3.15), τ≤1 read on C; positive normal trivialisations orient; i, j agree at standard intervals; every complete rigid braided Y has the rotation action of Remark 4.4.10 (a calculus); ribbon ones are fixed points. -/
theorem exists_free_ribbonCategory_orientedTangles :
    (∃ (C : RotatedPictureExtension) (e : C.TangleModel),
      C.IsFreeOn e.point ∧
      ∃ (_ : MonoidalCategory (BraidedTruncation C.Y))
        (_ : BraidedCategory (BraidedTruncation C.Y))
        (_ : RigidCategory (BraidedTruncation C.Y))
        (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
        Nonempty (C.FullTurnTwistComparisons θ) ∧
        IsFreeRibbonOn.{v, u} θ (C.objectClass e.point) ∧
        ∃ (F : TangleB.FT ⥤ BraidedTruncation C.Y) (_ : F.Braided),
          F.IsEquivalence ∧ TensorCat.IsRibbonFunctor F TangleB.FT.twist θ ∧
            Nonempty (F.obj ([false] : List Bool) ≅ C.objectClass e.point)) ∧
    IsFreeRibbonOn.{v', u'} TangleB.FT.twist ([false] : List Bool) ∧
    ∀ Y : NUpleSimplicialSpace.{0} 3, IsNFoldSegal Y → IsKMonoidal 2 0 Y →
      IsCompleteNFoldSegal ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)) → HasAdjoints Y →
      Nonempty (FramedPictureKanExtension Y) := by
  sorry

/-- **Rigid braided categories carry the graphical calculus.**

Every 2-monoidal complete triple Segal space `Y` with adjoints has a graphical calculus: a diagram
of Kan complexes on framed pictures whose restriction to the operators of cells is coherently
weakly equivalent to the values of `Y` and which is the homotopy right Kan extension of that
restriction.

The complete ribbon (∞,1)-categories include the ordinary ribbon categories: for every small
ribbon category `E` with twist `θ` there is a complete ribbon (∞,1)-category `D` with homotopy
discrete mapping spaces whose truncation, with the braided monoidal structure and the twist `φ`
that `D` induces, is equivalent to `E` by a braided functor that carries `θ` to `φ`.  Conversely,
when a complete ribbon (∞,1)-category `D` has homotopy discrete mapping spaces, what it induces on
its truncation is a ribbon structure in the usual sense.

Catalogue: qt-thm-w-step-rigid-braided-categories-carry-the-graphical-calculus

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: ayala-francis-cobordism-hypothesis p.16
Convention: mapping spaces are the spaces of arrows of the levels (1, 1, •) of the double delooping; small means in the lowest universe, where deloopings live; a fixed point is an extension of values on framed pictures to pictures with rotated frames, as in the definition of ribbon categories. -/
theorem graphicalCalculus_and_ordinary_ribbonCategories :
    (∀ Y : NUpleSimplicialSpace.{0} 3, IsKMonoidal 2 0 Y → HasAdjoints Y →
      Nonempty (FramedPictureKanExtension Y)) ∧
    (∀ (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
      (θ : 𝟭 E ≅ 𝟭 E), TensorCat.IsRibbon θ →
      ∃ (D : RibbonCategory),
        (∀ p q : NUpleSimplicialSpace.Obj ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)),
          IsHomotopicallyDiscrete (NUpleSimplicialSpace.homSpace
            ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)) p q).core) ∧
        ∃ (_ : MonoidalCategory (BraidedTruncation D.Y))
          (_ : BraidedCategory (BraidedTruncation D.Y))
          (_ : RigidCategory (BraidedTruncation D.Y))
          (φ : 𝟭 (BraidedTruncation D.Y) ≅ 𝟭 (BraidedTruncation D.Y))
          (F : E ⥤ BraidedTruncation D.Y) (_ : F.Braided),
          Nonempty (D.FullTurnTwistComparisons φ) ∧ F.IsEquivalence ∧
            TensorCat.IsRibbonFunctor F θ φ) ∧
    ∀ D : RibbonCategory,
      (∀ p q : NUpleSimplicialSpace.Obj ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)),
        IsHomotopicallyDiscrete (NUpleSimplicialSpace.homSpace
          ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)) p q).core) →
      ∃ (_ : MonoidalCategory (BraidedTruncation D.Y))
        (_ : BraidedCategory (BraidedTruncation D.Y))
        (_ : RigidCategory (BraidedTruncation D.Y))
        (φ : 𝟭 (BraidedTruncation D.Y) ≅ 𝟭 (BraidedTruncation D.Y)),
        Nonempty (D.FullTurnTwistComparisons φ) ∧ TensorCat.IsRibbon φ := by
  sorry

end HigherFusion
