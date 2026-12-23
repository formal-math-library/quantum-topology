import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf
import Canon.AlgebraicTopology.Quasicategory.RightFibration
import Canon.CategoryTheory.InfinityOne.Cat
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
/-!
# Limits in ∞-categories and base change of Kan extensions

Cones over a diagram `F` in an ∞-category form the slice over `F`. The file defines ∞-categories
with limits of a given shape, complete ∞-categories, functors that preserve limits, and the diagram
given by a family of objects.

The second part has the base change maps of left Kan extensions along a commutative square, and of
right Kan extensions of presheaves when they are restricted to a slice.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- The *slice over a diagram* `A/F` of `F : I ⟶ A`: the pullback of the slice
`Hom(I, A)/F ⟶ Hom(I, A)` along `c_I : A ⟶ Hom(I, A)`. Its vertices are the cones over `F`.
Defined for any simplicial set `A`; meaningful on quasi-categories.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.2.1.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-slice-over-a-diagram, ht-def-cone. -/
noncomputable abbrev diagramSlice {I A : SSet.{u}} (F : I ⟶ A) : SSet.{u} :=
  pullback (vertexSlice.π ((ihom I).obj A) (diagramVertex F)) (constDiagram I A)

/-- The projection `A/F ⟶ A`; on a cone `(a, λ)` it is the apex `a`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.2.1.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-slice-over-a-diagram, ht-def-cone. -/
noncomputable def diagramSlice.π {I A : SSet.{u}} (F : I ⟶ A) : diagramSlice F ⟶ A :=
  pullback.snd _ _

/-- The natural transformation `λ : c_I(a) ⟶ F` of a cone `(a, λ)`, a vertex of `A/F`: an edge of
`Hom(I, A)` with last vertex `F`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.2.1.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-def-cone. -/
noncomputable def diagramSlice.coneEdge {I A : SSet.{u}} {F : I ⟶ A}
    (c : (diagramSlice F) _⦋0⦌) : ((ihom I).obj A) _⦋1⦌ :=
  ((pullback.fst _ _ : diagramSlice F ⟶ _).app _ c).1

/-- An ∞-category `X` *has limits of type `K`*: every diagram `F : K ⟶ X` has a limit cone.
Defined for any simplicial set `X`; meaningful on quasi-categories. The colimit dual is
`SSet.HasFatColimitsOfShape`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 6.2.6.
See more: Lurie, Kerodon, Definition 7.1.1.14 (Tag 02JK); Variant 7.1.1.16 (Tag 0390); Riehl, Verity,
On the construction of limits and colimits in ∞-categories, arXiv:1808.09835, 5.2; Riehl, Verity,
Infinity category theory from scratch.
Catalogue: ht-def-i-indexed-co-limits-exist. -/
def HasFatLimitsOfShape (K X : SSet.{u}) : Prop :=
  ∀ F : K ⟶ X, ∃ c : (coneSpace F) _⦋0⦌, IsLimitCone c

/-- An ∞-category is *complete* (relative to the universe `w`) if it has limits of type `K` for
every `w`-small simplicial set `K`. Defined for any simplicial set `X`; meaningful on
quasi-categories. The cocomplete dual is `SSet.IsCocomplete`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 6.2.6.
See more: Lurie, Kerodon, Definition 7.1.1.14 (Tag 02JK); Variant 7.1.1.16 (Tag 0390); Riehl, Verity,
On the construction of limits and colimits in ∞-categories, arXiv:1808.09835, 5.2; Riehl, Verity,
Infinity category theory from scratch.
Catalogue: ht-def-complete-cocomplete-category. -/
def IsComplete.{w, v} (X : SSet.{v}) : Prop :=
  ∀ (K : SSet.{v}) (_ : ∀ n, Small.{w} (K.obj n)), HasFatLimitsOfShape K X

/-- A map `G : X ⟶ Y` *sends the cone `c` to a limit*: the image cone `G ∘ c`, with apex
`G(apex c)` and legs `G ∘ legs c`, is a limit cone over `p ≫ G` (dual to `SSet.MapsToColimit`).
Defined for any simplicial sets `X`, `Y`; meaningful on quasi-categories.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 6.2.14.
See more: Lurie, Kerodon, Definitions 7.1.3.1 (Tag 0392), 7.1.3.4 (Tag 02JW); Exercise 7.1.3.7 (Tag
02WC); Ramero, ∞-Categories and Homotopical Algebra, Definition 1.1.10.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.13, before Proposition 1.2.13.8; Lurie,
Kerodon, Exercise 7.1.3.7 (Tag 02WC).
Catalogue: ht-def-limit-preserving-functor. -/
def MapsToLimit {K X Y : SSet.{u}} (G : X ⟶ Y) {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) : Prop :=
  ∃ c' : (coneSpace (p ≫ G)) _⦋0⦌, coneApex c' = G.app _ (coneApex c) ∧
    coneLegs c' = ((ihom K).map ((ihom Δ[1]).map G)).app _ (coneLegs c) ∧ IsLimitCone c'

/-- `G : X ⟶ Y` *commutes with limits of type `K`*: the induced functor of cone ∞-categories
sends final objects (limit cones) to final objects. The colimit form is
`SSet.PreservesFatColimitsOfShapes {K} G`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 6.2.14.
See more: Lurie, Kerodon, Definitions 7.1.3.1 (Tag 0392), 7.1.3.4 (Tag 02JW); Exercise 7.1.3.7 (Tag
02WC); Ramero, ∞-Categories and Homotopical Algebra, Definition 1.1.10.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.13, before Proposition 1.2.13.8; Lurie,
Kerodon, Exercise 7.1.3.7 (Tag 02WC).
Catalogue: ht-def-limit-preserving-functor. -/
def PreservesFatLimitsOfShape (K : SSet.{u}) {X Y : SSet.{u}} (G : X ⟶ Y) : Prop :=
  ∀ (p : K ⟶ X) (c : (coneSpace p) _⦋0⦌), IsLimitCone c → MapsToLimit G c

/-- A family `x : ι → X _⦋0⦌` of objects seen as a functor from the discrete simplicial set
`∐_ι Δ⁰`; its product (coproduct) is a limit cone (colimit cocone) over it.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 6.5.4.
See more: Lurie, Kerodon, Remark 7.6.1.5 (Tag 03EE).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §2.3.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §4.4.1; Bauer, Characteristic classes in
topology, geometry, and algebra.
Catalogue: ht-def-product-and-coproduct-of-a-family-of-objects. -/
noncomputable def discreteDiagram {ι : Type u} {X : SSet.{u}} (x : ι → X _⦋0⦌) :
    ∐ (fun _ : ι ↦ (Δ[0] : SSet.{u})) ⟶ X :=
  Sigma.desc fun i ↦ yonedaEquiv.symm (x i)

/-- The *base change map* `q_! u^* ⟶ v^* p_!` of a commutative square `f ≫ p = q ≫ v`
(`f` is the usual `u : A' ⟶ A`), for left Kan extensions `p_!`, `q_!` into `C`: the mate of the
identification `p^* ≫ f^* = v^* ≫ q^*`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §6.4.2.
See more: Surlykke, Beck-Chevalley Fibrations, arXiv:2603.06776, Definition 2.9; Shulman, Framed
bicategories and monoidal fibrations, arXiv:0706.1286, Definition 13.21.
Catalogue: ht-con-base-change-map-for-kan-extensions-pushforwards. -/
noncomputable def leftBaseChange {A' A B' B : SSet.{u}} {f : A' ⟶ A} {q : A' ⟶ B'} {p : A ⟶ B}
    {v : B' ⟶ B} (w : f ≫ p = q ≫ v) (C : SSet.{u}) [Quasicategory C]
    (P : LeftKanExtension p C) (Q : LeftKanExtension q C) :
    (ObjectProperty.homMk (restrictAlong f C) :
      (⟨(ihom A).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨_, inferInstance⟩) ≫
        ObjectProperty.homMk Q.obj ⟶
      ObjectProperty.homMk P.obj ≫ (ObjectProperty.homMk (restrictAlong v C) :
        (⟨(ihom B).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom B').obj C, inferInstance⟩) :=
  (Bicategory.mateEquiv P.adj Q.adj).symm (eqToHom (by
    apply ObjectProperty.hom_ext
    change (pre p).app C ≫ (pre f).app C = (pre v).app C ≫ (pre q).app C
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, w]))

/-- The slice `A/b` of `f : A ⟶ B` at a vertex `b`: the pullback of `B/b ⟶ B` along `f`, with
projections `f/b : A/b ⟶ B/b` (`pullback.fst`) and `A/b ⟶ A` (`pullback.snd`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.4.7.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Lemma 4.4.6.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-and-its-base-change-map. -/
noncomputable abbrev sliceAlong {A B : SSet.{u}} (f : A ⟶ B) (b : B _⦋0⦌) : SSet.{u} :=
  pullback (vertexSlice.π B b) f

/-- The base change map (6.4.7.4) `f_*(F)/b ⟶ (f/b)_*(F/b)` for presheaves `F : A.op ⟶ C`, with
`F/b` the restriction of `F` along `(A/b).op ⟶ A.op`: the mate, for the right Kan extensions `f_*`
and `(f/b)_*`, of the identification of the two restrictions along the square (6.4.7.1).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 6.4.7.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Lemma 4.4.6.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-and-its-base-change-map. -/
noncomputable def sliceBaseChange {A B : SSet.{u}} (f : A ⟶ B) (b : B _⦋0⦌) (C : SSet.{u})
    [Quasicategory C] (U : RightKanExtension (opFunctor.map f) C)
    (U' : RightKanExtension (opFunctor.map (pullback.fst (vertexSlice.π B b) f)) C) :
    (ObjectProperty.homMk U.obj :
      (⟨(ihom A.op).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨_, inferInstance⟩) ≫
        ObjectProperty.homMk (restrictAlong (opFunctor.map (vertexSlice.π B b)) C) ⟶
      ObjectProperty.homMk (restrictAlong (opFunctor.map (pullback.snd (vertexSlice.π B b) f)) C) ≫
        (ObjectProperty.homMk U'.obj :
          (⟨(ihom (pullback (vertexSlice.π B b) f).op).obj C, inferInstance⟩ : QCat.{u}) ⟶
            ⟨(ihom (vertexSlice B b).op).obj C, inferInstance⟩) :=
  Bicategory.mateEquiv U.adj U'.adj (eqToHom (by
    apply ObjectProperty.hom_ext
    change (pre (opFunctor.map (vertexSlice.π B b))).app C ≫
        (pre (opFunctor.map (pullback.fst (vertexSlice.π B b) f))).app C =
      (pre (opFunctor.map f)).app C ≫ (pre (opFunctor.map (pullback.snd _ f))).app C
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, ← Functor.map_comp,
      ← Functor.map_comp, pullback.condition]))

end SSet
