import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.AlgebraicTopology.TQFT.Frobenius
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.LinearFunctor

open CategoryTheory Limits MonoidalCategory Set Topology CoordinateSpace ClosedOrientedManifold
  Manifold
open scoped Manifold ContDiff

noncomputable section

universe u v w

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

/-- `(A, tr)` is a commutative Frobenius algebra over the field `K`: `A` is a finite-dimensional
commutative `K`-algebra and the pairing `(a, b) ↦ tr (a b)` is non-degenerate.
See more: Lurie, On the classification of topological field theories, Definition 1.1.12.
See more: Juhász, Defining and classifying TQFTs via surgery, p. 30, prose.
Catalogue: qt-def-commutative-frobenius-algebra-2. -/
structure LinearMap.IsCommFrobenius (K : Type*) {A : Type*} [Field K] [CommRing A] [Algebra K A]
    (tr : A →ₗ[K] K) : Prop where
  finite : Module.Finite K A
  nondegenerate : ((LinearMap.mul K A).compr₂ tr).Nondegenerate

namespace CategoryTheory

/-- A functor `F` between `k`-linear categories is cocontinuous and `k`-linear: additive, `k`-linear
on hom-spaces (Mathlib's `Functor.Linear k F`) and preserving small colimits (equivalently, for
additive functors between cocomplete categories, direct sums and cokernels).
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
structure Functor.IsCocontinuousLinear (k : Type*) [Field k] {C : Type w} [Category.{v} C]
    {D : Type*} [Category.{v} D] [Preadditive C] [Preadditive D] [CategoryTheory.Linear k C]
    [CategoryTheory.Linear k D] (F : C ⥤ D) : Prop where
  [additive : F.Additive]
  linear : F.Linear k
  preservesColimits : PreservesColimits F

/-- A functor `F : C × D ⥤ E` is `k`-bilinear: each `F(c, -)` and each `F(-, d)` is cocontinuous
and `k`-linear (`F` itself need not be additive on `C × D`).
See more: Lurie, On the classification of topological field theories, Remark 1.2.7.
Catalogue: qt-def-k-bilinear-functor. -/
def Functor.IsBilinear (k : Type*) [Field k] {C D E : Type w} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] [Preadditive C] [Preadditive D] [Preadditive E] [CategoryTheory.Linear k C]
    [CategoryTheory.Linear k D] [CategoryTheory.Linear k E] (F : C × D ⥤ E) : Prop :=
  (∀ X : C, ((Functor.curry.obj F).obj X).IsCocontinuousLinear k) ∧
    ∀ Y : D, ((Functor.curry.obj F).flip.obj Y).IsCocontinuousLinear k

/-- `P : C × D ⥤ T` exhibits the cocomplete `k`-linear category `T` as the tensor product `C ⊠ D`:
`P` is `k`-bilinear, and for every cocomplete `k`-linear `E` precomposition with `P` identifies
cocontinuous `k`-linear functors `T ⥤ E` with `k`-bilinear functors `C × D ⥤ E` (essentially
surjective onto them, and bijective on natural transformations).
See more: Lurie, On the classification of topological field theories, Remark 1.2.7.
Catalogue: qt-def-k-bilinear-functor. -/
def Functor.IsTensorProduct (k : Type*) [Field k] {C D T : Type w} [Category.{v} C]
    [Category.{v} D] [Category.{v} T] [Preadditive C] [Preadditive D] [Preadditive T]
    [CategoryTheory.Linear k C] [CategoryTheory.Linear k D] [CategoryTheory.Linear k T]
    [HasColimits T] (P : C × D ⥤ T) : Prop :=
  P.IsBilinear k ∧
    (∀ (E : Type w) [Category.{v} E] [Preadditive E] [CategoryTheory.Linear k E] [HasColimits E]
      (G : C × D ⥤ E), G.IsBilinear k →
        ∃ G' : T ⥤ E, G'.IsCocontinuousLinear k ∧ Nonempty (P ⋙ G' ≅ G)) ∧
    ∀ (E : Type w) [Category.{v} E] [Preadditive E] [CategoryTheory.Linear k E] [HasColimits E]
      (G₁ G₂ : T ⥤ E), G₁.IsCocontinuousLinear k → G₂.IsCocontinuousLinear k →
        Function.Bijective fun α : G₁ ⟶ G₂ => Functor.whiskerLeft P α

/-- An object of `Vect₂(k)`: a cocomplete `k`-linear category (objects in `Type (v + 1)`, homs in
`Type v`, colimits of `v`-small diagrams).
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
structure Vect2 (k : Type u) [Field k] where
  /-- The underlying category. -/
  carrier : Type (v + 1)
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [hasColimits : HasColimits carrier]

attribute [instance] Vect2.category Vect2.preadditive Vect2.linear Vect2.hasColimits

namespace Vect2

variable {k : Type u} [Field k]

/-- A 1-morphism `C → D` of `Vect₂(k)`: a cocontinuous `k`-linear functor.
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
structure Hom (X Y : Vect2.{u, v} k) extends X.carrier ⥤ Y.carrier where
  isCocontinuousLinear : toFunctor.IsCocontinuousLinear k

/-- The hom-category `Map(C, D)` of `Vect₂(k)`: all natural transformations of the underlying
functors.
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
instance homCategory (X Y : Vect2.{u, v} k) : Category (Hom X Y) where
  Hom F G := F.toFunctor ⟶ G.toFunctor
  id F := 𝟙 F.toFunctor
  comp α β := α ≫ β

/-- Components of an identity 2-cell of `Vect₂(k)`.
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
@[simp]
theorem homCategory_id_app {X Y : Vect2.{u, v} k} (F : Hom X Y) (x : X.carrier) :
    NatTrans.app (F := F.toFunctor) (G := F.toFunctor) (𝟙 F) x = 𝟙 (F.obj x) :=
  rfl

/-- Components of a vertical composite of 2-cells of `Vect₂(k)`.
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
@[simp]
theorem homCategory_comp_app {X Y : Vect2.{u, v} k} {F G H : Hom X Y} (α : F ⟶ G) (β : G ⟶ H)
    (x : X.carrier) : NatTrans.app (F := F.toFunctor) (G := H.toFunctor) (α ≫ β) x =
      NatTrans.app (F := F.toFunctor) (G := G.toFunctor) α x ≫
        NatTrans.app (F := G.toFunctor) (G := H.toFunctor) β x :=
  rfl

/-- The identity 1-morphism `𝟭` of `Vect₂(k)`.
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
abbrev Hom.id (X : Vect2.{u, v} k) : Hom X X :=
  ⟨𝟭 X.carrier, { linear := inferInstance, preservesColimits := inferInstance }⟩

/-- The composite `F ⋙ G` of 1-morphisms of `Vect₂(k)`.
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
abbrev Hom.comp {X Y Z : Vect2.{u, v} k} (F : Hom X Y) (G : Hom Y Z) : Hom X Z :=
  ⟨F.toFunctor ⋙ G.toFunctor,
    haveI := F.2.additive; haveI := G.2.additive; haveI := F.2.linear; haveI := G.2.linear
    haveI := F.2.preservesColimits; haveI := G.2.preservesColimits
    { linear := inferInstance, preservesColimits := inferInstance }⟩

/-- The 1-category of `Vect₂(k)`: identities `𝟭`, composition `⋙`. It is the underlying
1-category of the strict 2-category of Example 1.2.4; the 2-morphisms (all natural
transformations) and the strictness are supplied by `homCategory`, `bicategory` and
`Bicategory.Strict`, and its identities and composition are, on the nose, those of `bicategory`
and of Mathlib's category of a strict bicategory. The example (pp. 9–10) describes `Vect₂(k)`,
whose objects are cocomplete `k`-linear categories, whose 1-morphisms are cocontinuous
`k`-linear functors and whose 2-morphisms are natural transformations.
The carriers read ⸤cocomplete⸥ as all small colimits (`HasColimits`) and ⸤cocontinuous⸥ as
preserving them (`PreservesColimits`); this agrees with the source's gloss in terms of direct
sums and cokernels: in a preadditive category, arbitrary direct sums together with cokernels give
all small colimits (a coequalizer is the cokernel of a difference), and an additive functor
preserving direct sums and cokernels preserves coproducts and coequalizers, hence all small
colimits (not proved here).
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
instance : Category (Vect2.{u, v} k) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

set_option backward.defeqAttrib.useBackward true in
/-- The strict 2-category `Vect₂(k)`: 2-cells natural transformations, whiskering that of
functors, associators and unitors identities.
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
instance bicategory : Bicategory (Vect2.{u, v} k) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  homCategory X Y := homCategory X Y
  whiskerLeft {_ _ _} F {_ _} α := Functor.whiskerLeft F.toFunctor α
  whiskerRight {_ _ _} _ _ α H := Functor.whiskerRight α H.toFunctor
  associator _ _ _ := Iso.refl _
  leftUnitor F := Iso.refl _
  rightUnitor F := Iso.refl _
  id_whiskerLeft _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Functor.id_obj, Functor.whiskerLeft_app, Iso.refl_hom,
      Iso.refl_inv, Category.id_comp, homCategory_comp_app, homCategory_id_app,
      Category.comp_id])
  comp_whiskerLeft _ _ _ _ _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Functor.whiskerLeft_app, Iso.refl_hom,
      Functor.whiskerLeft_twice, Iso.refl_inv, Category.id_comp, homCategory_comp_app,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Category.comp_id, homCategory_id_app])
  id_whiskerRight _ _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Functor.whiskerRight_app, homCategory_id_app,
      Functor.map_id])
  comp_whiskerRight _ _ _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Functor.whiskerRight_app, homCategory_comp_app,
      Functor.map_comp])
  whiskerRight_id _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Functor.id_obj, Functor.whiskerRight_app, Functor.id_map,
      Iso.refl_hom, Iso.refl_inv, Category.id_comp, homCategory_comp_app, homCategory_id_app,
      Category.comp_id])
  whiskerRight_comp _ _ _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Functor.whiskerRight_app, Functor.comp_map, Iso.refl_inv,
      Functor.whiskerRight_twice, Iso.refl_hom, Category.comp_id, homCategory_comp_app,
      homCategory_id_app, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp])
  whisker_assoc _ _ _ _ _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Iso.refl_hom, Iso.refl_inv, Category.id_comp, homCategory_comp_app, homCategory_id_app,
      Category.comp_id])
  whisker_exchange _ _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, homCategory_comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, NatTrans.naturality])
  pentagon _ _ _ _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Iso.refl_hom, Category.id_comp, homCategory_comp_app,
      Functor.whiskerRight_app, homCategory_id_app, Functor.map_id, Functor.whiskerLeft_app,
      Category.comp_id])
  triangle _ _ := NatTrans.ext (funext fun _ => by
    simp only [Functor.comp_obj, Functor.id_obj, Iso.refl_hom, Category.id_comp,
      Functor.whiskerLeft_app, homCategory_id_app, Functor.whiskerRight_app, Functor.map_id])

/-- `Vect₂(k)` is a strict 2-category.
See more: Lurie, On the classification of topological field theories, Example 1.2.4.
Catalogue: qt-con-the-strict-2-category-vect2-k-of-cocomplete-k-linear-categor. -/
instance : Bicategory.Strict (Vect2.{u, v} k) where

end Vect2

end CategoryTheory

/-- The reversed manifold `M̄`: the same manifold with the opposite orientation.
See more: Lurie, On the classification of topological field theories, Remark 1.1.7(c).
Catalogue: qt-def-coevaluation-map-duality. -/
def ClosedOrientedManifold.neg {n : ℕ} (M : ClosedOrientedManifold.{u} n) :
    ClosedOrientedManifold.{u} n where
  carrier := M
  orientation := M.orientation.neg

/-- `f : ∅ ⟶ M̄ ⊔ M` is the coevaluation `coev_M`: the class of the cylinder `M × [0, 1]` read as
a bordism from `∅` to `M̄ ⊔ M`, both ends outgoing, identified with `M̄` and `M` by the identity.
Stated through its dual (ends swapped, orientation reversed): `f*` is the class of a cobordism
`W : M̄ ⊔ M → ∅` with a diffeomorphism `M̄ × [0, 1] ≅ W` restricting to the inclusions `S.inl` on
`M̄ × 0` and `S.inr` on `M̄ × 1`. Duality of classes is involutive, so equivalently `f` itself is
the dual class `[W]*` of such a `W`.
`F` is a diffeomorphism of smooth manifolds only and is not asked to preserve orientation:
`M̄ × [0, 1]` carries no product orientation here. Informal argument (not formalized): every
component of `W` meets `F (M̄ × 0)`, which lies in the range of `W.inclIn`, so `W`'s boundary
clause there and the pins fix `W`'s orientation, and the class `f` is determined. The
orientation-preserving form for `F` is not formalized; it would need a `TangentOrientation (𝓑 n)`
on `M̄ × [0, 1]`.
See more: Lurie, On the classification of topological field theories, Remark 1.1.7(c).
Catalogue: qt-def-coevaluation-map-duality. -/
def ClosedOrientedManifold.DisjointUnionMonoidal.IsCoevaluation {n : ℕ}
    {C : OrientedBordismCategory.{u} n} (S : DisjointUnionMonoidal C)
    (M : ClosedOrientedManifold.{u} n)
    (f : CobordismClass (𝟙_ S.Cob) (S.monoidal.tensorObj M.neg M)) : Prop :=
  ∃ W : Cobordism (S.monoidal.tensorObj M.neg M) S.monoidal.tensorUnit, f.dual = W.toClass ∧
    ∃ F : Diffeomorph (𝓑 n) (𝓑 n) (M.neg × unitInterval) W.W ∞,
      ∀ y : M, F (y, 0) = W.inclIn (S.inl M.neg M y) ∧ F (y, 1) = W.inclIn (S.inr M.neg M y)
