import Canon.AlgebraicGeometry.IndCoh.BoundedCoherent
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.Stable.TStructure
import Canon.CategoryTheory.Presentable.DGCategory.TStructure
import Canon.CategoryTheory.Presentable.DGCategory.TStructure.Basic
import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.TStructure
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.CoCartesian
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Whiskering


universe w v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Limits Simplicial

set_option linter.checkUnivs false

namespace AlgebraicGeometry

/-- The diagram whose limit is `IndCoh*(S)`, for an eventually coconnective affine scheme `S`: the
categories `IndCoh(S₀)`, one for every map `S → S₀` to an affine scheme of finite type, and the
direct images between them.

It is given by a coCartesian fibration.  The fibre over `S → S₀` is `IndCoh(S₀)` with its t-structure,
and the transports are the direct images, which are continuous and t-exact.  The schemes enter only
through these categories: any diagram of cocomplete stable ∞-categories with t-structures compatible
with filtered colimits is allowed, and linearity over the ground field is left out.

See more: glc-ii-kac-moody-fle, §A.5.2, p. 244. -/
structure IndCohStarPresentation where
  /-- The ∞-category of the maps `S → S₀`. -/
  index : SSet.{u}
  /-- The pairs of a map `S → S₀` and an ind-coherent sheaf on `S₀`. -/
  sheaves : SSet.{u}
  /-- The map `S → S₀` of such a pair. -/
  proj : sheaves ⟶ index
  quasicategory_index : SSet.Quasicategory index
  isCoCartesianFibration : InfinityCat.IsCoCartesianFibration proj
  hasSmallColimits (i : index _⦋0⦌) :
    InfinityCat.HasSmallColimits.{w} (InfinityCat.fibre proj i : SSet.{u})
  /-- The pairs with a connective sheaf. -/
  connective : Set (sheaves _⦋0⦌)
  /-- The pairs with a coconnective sheaf. -/
  coconnective : Set (sheaves _⦋0⦌)
  isTStructure (i : index _⦋0⦌) : InfinityCat.IsTStructure (InfinityCat.fibre proj i : SSet.{u})
    {F | F.1 ∈ connective} {F | F.1 ∈ coconnective}
  isClosedUnderFilteredColimits (i : index _⦋0⦌) :
    InfinityCat.IsClosedUnderFilteredColimits.{w} (InfinityCat.fibre proj i : SSet.{u})
      {F | F.1 ∈ coconnective}
  exists_directImage {i j : index _⦋0⦌} (f : SSet.Edge i j) :
    ∃ F, InfinityCat.IsAssociatedFunctor proj f F ∧ SSet.PreservesSmallColimits.{w} F ∧
      InfinityCat.IsTExact F {F | F.1 ∈ connective} {F | F.1 ∈ coconnective}
        {F | F.1 ∈ connective} {F | F.1 ∈ coconnective}

namespace IndCohStarPresentation

variable (P : IndCohStarPresentation.{w, u})

/-- The ∞-category `IndCoh*(S)`, the limit of the categories `IndCoh(S₀)`: an object is a family of
ind-coherent sheaves on all the `S₀` that the direct images carry to each other, that is, a
coCartesian section.

See more: glc-ii-kac-moody-fle, formula (A.20), p. 244. -/
noncomputable def carrier : SSet.{u} :=
  InfinityCat.coCartesianSections P.proj (CartesianMonoidalCategory.fst P.index Δ[0])

/-- The direct image `f_* : IndCoh*(S) ⟶ IndCoh(S₀)` along `f : S → S₀`. -/
noncomputable def push (i : P.index _⦋0⦌) :
    P.carrier ⟶ (InfinityCat.fibre P.proj i : SSet.{u}) :=
  SSet.Subcomplex.lift (InfinityCat.coCartesianSectionsEval P.proj _ i)
    (InfinityCat.range_le_fibre P.proj _ _
      ((InfinityCat.coCartesianSectionsEval_comp P.proj _ i).trans
        (CartesianMonoidalCategory.lift_fst _ _)))

/-- The pair `C`, `D` is *the t-structure on `IndCoh*(S)`*: a t-structure for which the direct image
`f_* : IndCoh*(S) ⟶ IndCoh(S₀)` is t-exact for every map `f : S → S₀`.

See more: glc-ii-kac-moody-fle, §A.8.1, p. 249. -/
def IsTStructure (C D : Set (P.carrier _⦋0⦌)) : Prop :=
  InfinityCat.IsTStructure P.carrier C D ∧ ∀ i, InfinityCat.IsTExact (P.push i) C D
    {F | F.1 ∈ P.connective} {F | F.1 ∈ P.coconnective}

end IndCohStarPresentation

/-- Sheaves on the objects of `C`: for every `Z` a symmetric monoidal category `D(Z)`, and for every
`f : Z ⟶ W` a symmetric monoidal functor `f^*` with a right adjoint `f_*`.  The functors `f^*` form a
pseudofunctor.

For schemes `D(Z)` is the derived category of quasi-coherent sheaves, with the derived tensor product
and the derived functors `f^*` and `f_*`.  Base change and the projection formula hold only for some
maps, such as the flat ones, and are not part of the definition.

See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.1, p. 10. -/
structure SheafFormalism (C : Type u) [Category.{v} C] where
  /-- The sheaves on `Z`. -/
  D : C → Type u₁
  [cat (Z : C) : Category.{v₁} (D Z)]
  [monoidal (Z : C) : MonoidalCategory (D Z)]
  [symmetric (Z : C) : SymmetricCategory (D Z)]
  /-- The pull-back `f^*`. -/
  pull {Z W : C} (f : Z ⟶ W) : D W ⥤ D Z
  [braidedPull {Z W : C} (f : Z ⟶ W) : (pull f).Braided]
  /-- The push-forward `f_*`. -/
  push {Z W : C} (f : Z ⟶ W) : D Z ⥤ D W
  adj {Z W : C} (f : Z ⟶ W) : pull f ⊣ push f
  pullId (Z : C) : pull (𝟙 Z) ≅ 𝟭 (D Z)
  /-- The isomorphism `h^* ≅ f^* ∘ g^*` for `h = g ∘ f`. -/
  pullComp {Z W V : C} {f : Z ⟶ W} {g : W ⟶ V} {h : Z ⟶ V} (w : f ≫ g = h) :
    pull h ≅ pull g ⋙ pull f
  isMonoidal_pullId (Z : C) : NatTrans.IsMonoidal (pullId Z).hom
  isMonoidal_pullComp {Z W V : C} {f : Z ⟶ W} {g : W ⟶ V} {h : Z ⟶ V} (w : f ≫ g = h) :
    NatTrans.IsMonoidal (pullComp w).hom
  pullComp_id_comp {Z W : C} (f : Z ⟶ W) (A : D W) :
    (pullComp (Category.id_comp f)).hom.app A ≫ (pullId Z).hom.app ((pull f).obj A) = 𝟙 _
  pullComp_comp_id {Z W : C} (f : Z ⟶ W) (A : D W) :
    (pullComp (Category.comp_id f)).hom.app A ≫ (pull f).map ((pullId W).hom.app A) = 𝟙 _
  pullComp_assoc {Z W V U : C} {f : Z ⟶ W} {g : W ⟶ V} {h : V ⟶ U} {fg : Z ⟶ V} {gh : W ⟶ U}
    {k : Z ⟶ U} (w₁ : f ≫ g = fg) (w₂ : g ≫ h = gh) (w₃ : fg ≫ h = k) (w₄ : f ≫ gh = k) (A : D U) :
    (pullComp w₃).hom.app A ≫ (pullComp w₁).hom.app ((pull h).obj A) =
      (pullComp w₄).hom.app A ≫ (pull f).map ((pullComp w₂).hom.app A)

attribute [instance] SheafFormalism.cat

namespace SheafFormalism

section Tensor

variable {C : Type u} [Category.{v} C] (F : SheafFormalism.{v, u, v₁, u₁} C)

instance (Z : C) : MonoidalCategory (F.D Z) := F.monoidal Z

instance (Z : C) : SymmetricCategory (F.D Z) := F.symmetric Z

instance {Z W : C} (f : Z ⟶ W) : (F.pull f).Braided := F.braidedPull f

/-- The tensor product of sheaves on `Z`. -/
def tensor (Z : C) : F.D Z ⥤ F.D Z ⥤ F.D Z := MonoidalCategory.curriedTensor (F.D Z)

/-- The structure sheaf of `Z`. -/
def unit (Z : C) : F.D Z := MonoidalCategoryStruct.tensorUnit (F.D Z)

end Tensor

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (F : SheafFormalism.{v, u, v₁, u₁} C)
  {X S : C} (f : X ⟶ S)

noncomputable def pr₁₃ : pullback (pullback.snd f f) (pullback.fst f f) ⟶ pullback f f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst f f) (pullback.snd _ _ ≫ pullback.snd f f)
    (by simp only [Category.assoc, pullback.condition, pullback.condition_assoc])

noncomputable def convolution : F.D (pullback f f) ⥤ F.D (pullback f f) ⥤ F.D (pullback f f) :=
  F.pull (pullback.fst (pullback.snd f f) (pullback.fst f f)) ⋙ F.tensor _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (F.pull (pullback.snd (pullback.snd f f)
      (pullback.fst f f))) ⋙ (Functor.whiskeringRight _ _ _).obj (F.push (pr₁₃ f))

noncomputable def convolutionAction : F.D (pullback f f) ⥤ F.D X ⥤ F.D X :=
  F.tensor _ ⋙ (Functor.whiskeringLeft _ _ _).obj (F.pull (pullback.snd f f)) ⋙
    (Functor.whiskeringRight _ _ _).obj (F.push (pullback.fst f f))

end SheafFormalism

namespace DerivedGeometry

def cubeEdge {X : SSet.{u}} {k : ℕ} (q : SSet.cube.{u} k ⟶ X) {a b : Finset (Fin k)}
    (h : a ⊆ b) : X.Edge (q.app _ (nerveEquiv.symm ⟨a⟩)) (q.app _ (nerveEquiv.symm ⟨b⟩)) :=
  (nerve.edgeMk (homOfLE (show (⟨a⟩ : ULift.{u} (Finset (Fin k))) ≤ ⟨b⟩ from h))).map q

def upperFace (k : Fin 3) : ULift.{u} (Finset (Fin 2)) ⥤ ULift.{u} (Finset (Fin 3)) :=
  Monotone.functor (f := fun U ↦ ⟨insert k (U.down.map (Fin.revPerm.toEmbedding.trans
    k.succAboveEmb))⟩) fun _ _ h ↦ Finset.insert_subset_insert _ (Finset.map_subset_map.2 h)

def lowerFace : ULift.{u} (Finset (Fin 2)) ⥤ ULift.{u} (Finset (Fin 3)) :=
  Monotone.functor (f := fun U ↦ ⟨U.down.map Fin.castSuccEmb⟩) fun _ _ h ↦
    Finset.map_subset_map.2 h

end DerivedGeometry

structure DerivedGeometry (C : Type u) [Category.{v} C] where
  DSch : SSet.{max u v}
  quasicategory : DSch.Quasicategory
  incl : nerve C ⟶ DSch
  trunc : DSch ⟶ nerve C
  adj : Bicategory.Adjunction (ObjectProperty.homMk incl :
    (⟨nerve C, inferInstance⟩ : SSet.QCat) ⟶ ⟨DSch, quasicategory⟩) (ObjectProperty.homMk trunc)
  isIso_unit : IsIso adj.unit
  fiberSquare {x x' y : DSch _⦋0⦌} (e : DSch.Edge x y) (e' : DSch.Edge x' y) :
    SSet.cube 2 ⟶ DSch
  isCartesian_fiberSquare {x x' y : DSch _⦋0⦌} (e : DSch.Edge x y) (e' : DSch.Edge x' y) :
    SSet.IsCartesianCube (fiberSquare e e')
  fiberSquare_zero {x x' y : DSch _⦋0⦌} (e : DSch.Edge x y) (e' : DSch.Edge x' y) :
    (DerivedGeometry.cubeEdge (fiberSquare e e') (Finset.subset_univ {0})).edge = e.edge
  fiberSquare_one {x x' y : DSch _⦋0⦌} (e : DSch.Edge x y) (e' : DSch.Edge x' y) :
    (DerivedGeometry.cubeEdge (fiberSquare e e') (Finset.subset_univ {1})).edge = e'.edge
  tripleCube {x y : DSch _⦋0⦌} (e : DSch.Edge x y) : SSet.cube 3 ⟶ DSch
  tripleCube_face {x y : DSch _⦋0⦌} (e : DSch.Edge x y) (k : Fin 3) :
    nerveMap (DerivedGeometry.upperFace k) ≫ tripleCube e = fiberSquare e e
  isCartesian_tripleCube {x y : DSch _⦋0⦌} (e : DSch.Edge x y) :
    SSet.IsCartesianCube (nerveMap DerivedGeometry.lowerFace ≫ tripleCube e)
  qcoh : SheafFormalism.{max u v, max u v, v₂, u₂} ((SSet.truncation 2).obj DSch).HomotopyCategory
  [preadditive (Z : ((SSet.truncation 2).obj DSch).HomotopyCategory) : Preadditive (qcoh.D Z)]
  [hasZeroObject (Z : ((SSet.truncation 2).obj DSch).HomotopyCategory) :
    HasZeroObject (qcoh.D Z)]
  [hasShift (Z : ((SSet.truncation 2).obj DSch).HomotopyCategory) : HasShift (qcoh.D Z) ℤ]
  [shiftAdditive (Z : ((SSet.truncation 2).obj DSch).HomotopyCategory) (n : ℤ) :
    (shiftFunctor (qcoh.D Z) n).Additive]
  [pretriangulated (Z : ((SSet.truncation 2).obj DSch).HomotopyCategory) :
    Pretriangulated (qcoh.D Z)]
  [isTriangulated (Z : ((SSet.truncation 2).obj DSch).HomotopyCategory) :
    (ComplementaryLemmas.isBoundedPseudoCoherent.{v₂} (qcoh.D Z)).IsTriangulated]

attribute [instance] DerivedGeometry.preadditive DerivedGeometry.hasZeroObject
  DerivedGeometry.hasShift DerivedGeometry.shiftAdditive DerivedGeometry.pretriangulated
  DerivedGeometry.isTriangulated

namespace DerivedGeometry

variable {C : Type u} [Category.{v} C] (G : DerivedGeometry.{v, u, v₂, u₂} C)
  {X X' Y : C} (f : X ⟶ Y) (g : X' ⟶ Y)

abbrev Ho : Type (max u v) := ((SSet.truncation 2).obj G.DSch).HomotopyCategory

abbrev hoObj (z : G.DSch _⦋0⦌) : G.Ho := SSet.Truncated.HomotopyCategory.mk z

abbrev hoHom {z z' : G.DSch _⦋0⦌} (e : G.DSch.Edge z z') : G.hoObj z ⟶ G.hoObj z' :=
  SSet.Truncated.HomotopyCategory.homMk e.toTruncated

noncomputable def inclObj (X : C) : G.DSch _⦋0⦌ := G.incl.app _ (nerveEquiv.symm X)

noncomputable def inclEdge : G.DSch.Edge (G.inclObj X) (G.inclObj Y) := (nerve.edgeMk f).map G.incl

section Fiber

variable {x x' y : G.DSch _⦋0⦌} (e : G.DSch.Edge x y) (e' : G.DSch.Edge x' y)

noncomputable def fiberFst : G.DSch.Edge (SSet.cubeCorner (G.fiberSquare e e') ∅) x :=
  .mk (cubeEdge (G.fiberSquare e e') (Finset.empty_subset {0})).edge (SSet.Edge.src_eq _) (by
    rw [SSet.Edge.tgt_eq, ← SSet.Edge.src_eq (cubeEdge (G.fiberSquare e e')
      (Finset.subset_univ {0})), G.fiberSquare_zero, SSet.Edge.src_eq])

noncomputable def fiberSnd : G.DSch.Edge (SSet.cubeCorner (G.fiberSquare e e') ∅) x' :=
  .mk (cubeEdge (G.fiberSquare e e') (Finset.empty_subset {1})).edge (SSet.Edge.src_eq _) (by
    rw [SSet.Edge.tgt_eq, ← SSet.Edge.src_eq (cubeEdge (G.fiberSquare e e')
      (Finset.subset_univ {1})), G.fiberSquare_one, SSet.Edge.src_eq])

end Fiber

noncomputable def derivedFiberProduct : G.DSch _⦋0⦌ :=
  SSet.cubeCorner (G.fiberSquare (G.inclEdge f) (G.inclEdge g)) ∅

noncomputable def derivedFiberProduct.fst : G.DSch.Edge (G.derivedFiberProduct f g) (G.inclObj X) :=
  G.fiberFst (G.inclEdge f) (G.inclEdge g)

noncomputable def derivedFiberProduct.snd :
    G.DSch.Edge (G.derivedFiberProduct f g) (G.inclObj X') :=
  G.fiberSnd (G.inclEdge f) (G.inclEdge g)

/-- The coherent complexes on `Z`, those with bounded and coherent cohomology.  They are found in the
triangulated category `D(Z)` as the bounded objects that compact objects approximate.

See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.2, p. 12. -/
abbrev isCoh (Z : G.Ho) : ObjectProperty (G.qcoh.D Z) :=
  ComplementaryLemmas.isBoundedPseudoCoherent.{v₂} (G.qcoh.D Z)

abbrev DGCoh (Z : G.Ho) : Type u₂ := (G.isCoh Z).FullSubcategory

variable {S : C} (f : X ⟶ S)

noncomputable def triplePr (k : Fin 3) :
    G.DSch.Edge ((G.tripleCube (G.inclEdge f)).app _ (nerveEquiv.symm ⟨∅⟩))
      (G.derivedFiberProduct f f) :=
  .mk (cubeEdge (G.tripleCube (G.inclEdge f)) (Finset.empty_subset {k})).edge
    (SSet.Edge.src_eq _) (by
      rw [SSet.Edge.tgt_eq, derivedFiberProduct, ← G.tripleCube_face _ k]
      exact congrArg ((G.tripleCube (G.inclEdge f)).app _)
        (ComposableArrows.ext₀ (congrArg ULift.up (Finset.insert_empty (a := k)).symm)))

noncomputable def selfIntersectionConvolution :
    G.qcoh.D (G.hoObj (G.derivedFiberProduct f f)) ⥤ G.qcoh.D (G.hoObj (G.derivedFiberProduct f f))
      ⥤ G.qcoh.D (G.hoObj (G.derivedFiberProduct f f)) :=
  G.qcoh.pull (G.hoHom (G.triplePr f 2)) ⋙ G.qcoh.tensor _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (G.qcoh.pull (G.hoHom (G.triplePr f 0))) ⋙
      (Functor.whiskeringRight _ _ _).obj (G.qcoh.push (G.hoHom (G.triplePr f 1)))

noncomputable def selfIntersectionAction :
    G.qcoh.D (G.hoObj (G.derivedFiberProduct f f)) ⥤ G.qcoh.D (G.hoObj (G.inclObj X)) ⥤
      G.qcoh.D (G.hoObj (G.inclObj X)) :=
  G.qcoh.tensor _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (G.qcoh.pull (G.hoHom (derivedFiberProduct.snd G f f))) ⋙
      (Functor.whiskeringRight _ _ _).obj (G.qcoh.push (G.hoHom (derivedFiberProduct.fst G f f)))

end DerivedGeometry

structure HeckeConvolutionData where
  hecke : Type u
  heckeSq : Type u₁
  triple : Type u₂
  [heckeCat : Category.{v} hecke] [heckeSqCat : Category.{v₁} heckeSq]
  [tripleCat : Category.{v₂} triple]
  boxtimes : hecke ⥤ hecke ⥤ heckeSq
  diagPush : triple ⥤ heckeSq
  diagPull : heckeSq ⥤ triple
  adj : diagPull ⊣ diagPush
  multPush : triple ⥤ hecke

attribute [instance] HeckeConvolutionData.heckeCat HeckeConvolutionData.heckeSqCat
  HeckeConvolutionData.tripleCat

def HeckeConvolutionData.tensor (H : HeckeConvolutionData) :
    H.hecke ⥤ H.hecke ⥤ H.hecke :=
  H.boxtimes ⋙ (Functor.whiskeringRight _ _ _).obj (H.diagPull ⋙ H.multPush)

end AlgebraicGeometry

namespace ComplementaryLemmas

open AlgebraicGeometry

/-- The threefold products of the convolution `A ⋆ B = mult_* Δ^* (A ⊠ B)` of `H`.

The categories of `H` are those of sheaves on the Hecke stack `X ×_S X`, on its square and on
`X ×_S X ×_S X`. Here are added the sheaves on `X ×_S X ×_S X ×_S X` and on the two products of
`X ×_S X` with `X ×_S X ×_S X`, the external products into the latter, the push-forwards along
multiplication on one side, and the adjoint pairs of the diagonal maps. They are tied to the
convolution as follows: push-forward along multiplication commutes with external products; the two
ways to restrict an external product of three sheaves to the fourfold product agree; so do the two
ways to multiply out the fourfold product; and the diagonal pull-backs satisfy base change against
the push-forwards, that is, the base change maps which the adjunctions give are isomorphisms.

See more: glc-ii-kac-moody-fle, §E.6.4, p. 379. There all stacks carry a factorization structure over
the Ran space, which is left out here. -/
structure ThreefoldConvolution (H : HeckeConvolutionData.{v, u, v₁, u₁, v₂, u₂}) where
  /-- Sheaves on `X ×_S X ×_S X ×_S X`. -/
  quadruple : Type u₃
  /-- Sheaves on the product of `X ×_S X ×_S X` and `X ×_S X`. -/
  tripleHecke : Type u₃
  /-- Sheaves on the product of `X ×_S X` and `X ×_S X ×_S X`. -/
  heckeTriple : Type u₃
  [quadrupleCat : Category.{v₃} quadruple]
  [tripleHeckeCat : Category.{v₃} tripleHecke]
  [heckeTripleCat : Category.{v₃} heckeTriple]
  /-- The external product `T ⊠ C`. -/
  boxtimesLeft : H.triple ⥤ H.hecke ⥤ tripleHecke
  /-- The external product `A ⊠ T`. -/
  boxtimesRight : H.hecke ⥤ H.triple ⥤ heckeTriple
  /-- Push-forward along `mult × id`. -/
  multPushLeft : tripleHecke ⥤ H.heckeSq
  /-- Push-forward along `id × mult`. -/
  multPushRight : heckeTriple ⥤ H.heckeSq
  /-- `mult_* T ⊠ C ≅ (mult × id)_* (T ⊠ C)`. -/
  boxtimesMultLeft : H.multPush ⋙ H.boxtimes ≅
    boxtimesLeft ⋙ (Functor.whiskeringRight _ _ _).obj multPushLeft
  /-- `A ⊠ mult_* T ≅ (id × mult)_* (A ⊠ T)`. -/
  boxtimesMultRight : H.boxtimes ⋙ (Functor.whiskeringLeft _ _ _).obj H.multPush ≅
    boxtimesRight ⋙ (Functor.whiskeringRight _ _ _).obj multPushRight
  /-- Push-forward along `(x₀, x₁, x₂, x₃) ↦ ((x₀, x₁, x₂), (x₂, x₃))`. -/
  diagPushLeft : quadruple ⥤ tripleHecke
  /-- Push-forward along `(x₀, x₁, x₂, x₃) ↦ ((x₀, x₁), (x₁, x₂, x₃))`. -/
  diagPushRight : quadruple ⥤ heckeTriple
  /-- The left adjoint of `diagPushLeft`. -/
  diagPullLeft : tripleHecke ⥤ quadruple
  /-- The left adjoint of `diagPushRight`. -/
  diagPullRight : heckeTriple ⥤ quadruple
  adjLeft : diagPullLeft ⊣ diagPushLeft
  adjRight : diagPullRight ⊣ diagPushRight
  /-- The restrictions of `Δ^* (A ⊠ B) ⊠ C` and of `A ⊠ Δ^* (B ⊠ C)` to the fourfold product
  agree. -/
  diagPullBoxtimes :
    bifunctorComp₁₂ (H.boxtimes ⋙ (Functor.whiskeringRight _ _ _).obj H.diagPull)
        (boxtimesLeft ⋙ (Functor.whiskeringRight _ _ _).obj diagPullLeft) ≅
      bifunctorComp₂₃ (boxtimesRight ⋙ (Functor.whiskeringRight _ _ _).obj diagPullRight)
        (H.boxtimes ⋙ (Functor.whiskeringRight _ _ _).obj H.diagPull)
  /-- Push-forward along `(x₀, x₁, x₂, x₃) ↦ (x₀, x₂, x₃)`. -/
  multPushQuadLeft : quadruple ⥤ H.triple
  /-- Push-forward along `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₃)`. -/
  multPushQuadRight : quadruple ⥤ H.triple
  /-- Both ways to `(x₀, x₃)` have the same push-forward. -/
  multPushQuad : multPushQuadLeft ⋙ H.multPush ≅ multPushQuadRight ⋙ H.multPush
  /-- Both ways to `((x₀, x₂), (x₂, x₃))` have the same push-forward. -/
  pushLeft : diagPushLeft ⋙ multPushLeft ≅ multPushQuadLeft ⋙ H.diagPush
  /-- Both ways to `((x₀, x₁), (x₁, x₃))` have the same push-forward. -/
  pushRight : diagPushRight ⋙ multPushRight ≅ multPushQuadRight ⋙ H.diagPush
  /-- Base change for the square of `pushLeft`. -/
  isIso_mateLeft : IsIso ((mateEquiv adjLeft H.adj).symm (.mk _ _ _ _ pushLeft.hom)).natTrans
  /-- Base change for the square of `pushRight`. -/
  isIso_mateRight : IsIso ((mateEquiv adjRight H.adj).symm (.mk _ _ _ _ pushRight.hom)).natTrans

namespace ThreefoldConvolution

variable {H : HeckeConvolutionData.{v, u, v₁, u₁, v₂, u₂}}
  (T : ThreefoldConvolution.{v, u, v₁, u₁, v₂, u₂, v₃, u₃} H)

instance : Category.{v₃} T.quadruple := T.quadrupleCat

instance : Category.{v₃} T.tripleHecke := T.tripleHeckeCat

instance : Category.{v₃} T.heckeTriple := T.heckeTripleCat

/-- Base change for `mult × id`. -/
noncomputable def baseChangeLeft :
    T.multPushLeft ⋙ H.diagPull ≅ T.diagPullLeft ⋙ T.multPushQuadLeft :=
  have := T.isIso_mateLeft
  asIso ((mateEquiv T.adjLeft H.adj).symm (.mk _ _ _ _ T.pushLeft.hom)).natTrans

/-- Base change for `id × mult`. -/
noncomputable def baseChangeRight :
    T.multPushRight ⋙ H.diagPull ≅ T.diagPullRight ⋙ T.multPushQuadRight :=
  have := T.isIso_mateRight
  asIso ((mateEquiv T.adjRight H.adj).symm (.mk _ _ _ _ T.pushRight.hom)).natTrans

/-- The associativity isomorphism of the convolution, natural in three variables: both threefold
products are the push-forward of one sheaf on the fourfold product. -/
noncomputable def associator :
    bifunctorComp₁₂ H.tensor H.tensor ≅ bifunctorComp₂₃ H.tensor H.tensor :=
  (Functor.postcompose₃.obj (H.diagPull ⋙ H.multPush)).mapIso
      ((bifunctorComp₁₂Functor.obj (H.boxtimes ⋙
        (Functor.whiskeringRight _ _ _).obj H.diagPull)).mapIso T.boxtimesMultLeft) ≪≫
    (Functor.postcompose₃.mapIso (Functor.isoWhiskerRight T.baseChangeLeft H.multPush ≪≫
      Functor.isoWhiskerLeft T.diagPullLeft T.multPushQuad)).app
        (bifunctorComp₁₂ (H.boxtimes ⋙ (Functor.whiskeringRight _ _ _).obj H.diagPull)
          T.boxtimesLeft) ≪≫
    (Functor.postcompose₃.obj (T.multPushQuadRight ⋙ H.multPush)).mapIso T.diagPullBoxtimes ≪≫
    (Functor.postcompose₃.mapIso (Functor.isoWhiskerRight T.baseChangeRight H.multPush).symm).app
        (bifunctorComp₂₃ T.boxtimesRight (H.boxtimes ⋙
          (Functor.whiskeringRight _ _ _).obj H.diagPull)) ≪≫
    (Functor.postcompose₃.obj (H.diagPull ⋙ H.multPush)).mapIso
      ((bifunctorComp₂₃Functor.mapIso T.boxtimesMultRight.symm).app (H.boxtimes ⋙
        (Functor.whiskeringRight _ _ _).obj H.diagPull))

/-- The associativity isomorphism `(A ⋆ B) ⋆ C ≅ A ⋆ (B ⋆ C)`. -/
noncomputable def associatorApp (A B C : H.hecke) :
    (H.tensor.obj ((H.tensor.obj A).obj B)).obj C ≅
      (H.tensor.obj A).obj ((H.tensor.obj B).obj C) :=
  ((T.associator.app A).app B).app C

theorem associatorApp_naturality {A A' B B' C C' : H.hecke} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') :
    (H.tensor.map ((H.tensor.map f).app B)).app C ≫
        (H.tensor.map ((H.tensor.obj A').map g)).app C ≫
          (H.tensor.obj ((H.tensor.obj A').obj B')).map h ≫ (T.associatorApp A' B' C').hom =
      (T.associatorApp A B C).hom ≫ (H.tensor.map f).app ((H.tensor.obj B).obj C) ≫
        (H.tensor.obj A').map ((H.tensor.map g).app C) ≫
          (H.tensor.obj A').map ((H.tensor.obj B').map h) := by
  have h₁ : (H.tensor.map ((H.tensor.map f).app B)).app C ≫ (T.associatorApp A' B C).hom =
      (T.associatorApp A B C).hom ≫ (H.tensor.map f).app ((H.tensor.obj B).obj C) :=
    congr_app (congr_app (T.associator.hom.naturality f) B) C
  have h₂ : (H.tensor.map ((H.tensor.obj A').map g)).app C ≫ (T.associatorApp A' B' C).hom =
      (T.associatorApp A' B C).hom ≫ (H.tensor.obj A').map ((H.tensor.map g).app C) :=
    congr_app ((T.associator.hom.app A').naturality g) C
  have h₃ : (H.tensor.obj ((H.tensor.obj A').obj B')).map h ≫ (T.associatorApp A' B' C').hom =
      (T.associatorApp A' B' C).hom ≫ (H.tensor.obj A').map ((H.tensor.obj B').map h) :=
    ((T.associator.hom.app A').app B').naturality h
  rw [h₃, reassoc_of% h₂, reassoc_of% h₁]

end ThreefoldConvolution

end ComplementaryLemmas

namespace AlgebraicGeometry

/-- The convolution of `H` as a monoidal structure, with t-structures.

The categories of `H` are triangulated with t-structures, and external product, diagonal pull-back
and push-forward along multiplication are t-exact, so that the convolution is t-exact in both
variables. The threefold products make the convolution associative; it has a unit, and unit and
associativity isomorphisms satisfy the triangle and the pentagon identity. The monoidal category
that results is `ComplementaryLemmas.heckeMonoidalCategory`.

See more: glc-ii-kac-moody-fle, §E.6.3–E.6.4, pp. 378–379. The source has a monoidal structure on
factorization ∞-categories; here are the triangulated categories over one point of the Ran space,
and a monoidal structure on these. -/
class HeckeConvolutionData.TStructureData
    (H : HeckeConvolutionData.{v, u, v₁, u₁, v₂, u₂}) extends
    ComplementaryLemmas.ThreefoldConvolution.{v, u, v₁, u₁, v₂, u₂, v₃, u₃} H where
  [preadditiveHecke : Preadditive H.hecke]
  [hasZeroObjectHecke : HasZeroObject H.hecke]
  [hasShiftHecke : HasShift H.hecke ℤ]
  [shiftAdditiveHecke (n : ℤ) : (shiftFunctor H.hecke n).Additive]
  [pretriangulatedHecke : Pretriangulated H.hecke]
  [preadditiveHeckeSq : Preadditive H.heckeSq]
  [hasZeroObjectHeckeSq : HasZeroObject H.heckeSq]
  [hasShiftHeckeSq : HasShift H.heckeSq ℤ]
  [shiftAdditiveHeckeSq (n : ℤ) : (shiftFunctor H.heckeSq n).Additive]
  [pretriangulatedHeckeSq : Pretriangulated H.heckeSq]
  [preadditiveTriple : Preadditive H.triple]
  [hasZeroObjectTriple : HasZeroObject H.triple]
  [hasShiftTriple : HasShift H.triple ℤ]
  [shiftAdditiveTriple (n : ℤ) : (shiftFunctor H.triple n).Additive]
  [pretriangulatedTriple : Pretriangulated H.triple]
  [commShiftDiagPull : H.diagPull.CommShift ℤ]
  [commShiftMultPush : H.multPush.CommShift ℤ]
  tHecke : Triangulated.TStructure H.hecke
  tHeckeSq : Triangulated.TStructure H.heckeSq
  tTriple : Triangulated.TStructure H.triple
  boxtimes_le {A B : H.hecke} :
    tHecke.le 0 A → tHecke.le 0 B → tHeckeSq.le 0 ((H.boxtimes.obj A).obj B)
  boxtimes_ge {A B : H.hecke} :
    tHecke.ge 0 A → tHecke.ge 0 B → tHeckeSq.ge 0 ((H.boxtimes.obj A).obj B)
  isLeftTExact_diagPull : H.diagPull.IsLeftTExact tHeckeSq tTriple
  isRightTExact_diagPull : H.diagPull.IsRightTExact tHeckeSq tTriple
  isLeftTExact_multPush : H.multPush.IsLeftTExact tTriple tHecke
  isRightTExact_multPush : H.multPush.IsRightTExact tTriple tHecke
  unit : H.hecke
  leftUnitor : H.tensor.obj unit ≅ 𝟭 H.hecke
  rightUnitor : H.tensor.flip.obj unit ≅ 𝟭 H.hecke
  triangle (A B : H.hecke) :
    (toThreefoldConvolution.associatorApp A unit B).hom ≫
        (H.tensor.obj A).map (leftUnitor.hom.app B) =
      (H.tensor.map (rightUnitor.hom.app A)).app B
  pentagon (A B C D : H.hecke) :
    (H.tensor.map (toThreefoldConvolution.associatorApp A B C).hom).app D ≫
        (toThreefoldConvolution.associatorApp A ((H.tensor.obj B).obj C) D).hom ≫
          (H.tensor.obj A).map (toThreefoldConvolution.associatorApp B C D).hom =
      (toThreefoldConvolution.associatorApp ((H.tensor.obj A).obj B) C D).hom ≫
        (toThreefoldConvolution.associatorApp A B ((H.tensor.obj C).obj D)).hom

namespace HeckeConvolutionData.TStructureData

variable (H : HeckeConvolutionData.{v, u, v₁, u₁, v₂, u₂})
  [T : H.TStructureData.{v, u, v₁, u₁, v₂, u₂, v₃, u₃}]

instance : Preadditive H.hecke := T.preadditiveHecke
instance : HasZeroObject H.hecke := T.hasZeroObjectHecke
instance : HasShift H.hecke ℤ := T.hasShiftHecke
instance (n : ℤ) : (shiftFunctor H.hecke n).Additive := T.shiftAdditiveHecke n
instance : Pretriangulated H.hecke := T.pretriangulatedHecke
instance : Preadditive H.heckeSq := T.preadditiveHeckeSq
instance : HasZeroObject H.heckeSq := T.hasZeroObjectHeckeSq
instance : HasShift H.heckeSq ℤ := T.hasShiftHeckeSq
instance (n : ℤ) : (shiftFunctor H.heckeSq n).Additive := T.shiftAdditiveHeckeSq n
instance : Pretriangulated H.heckeSq := T.pretriangulatedHeckeSq
instance : Preadditive H.triple := T.preadditiveTriple
instance : HasZeroObject H.triple := T.hasZeroObjectTriple
instance : HasShift H.triple ℤ := T.hasShiftTriple
instance (n : ℤ) : (shiftFunctor H.triple n).Additive := T.shiftAdditiveTriple n
instance : Pretriangulated H.triple := T.pretriangulatedTriple
instance : H.diagPull.CommShift ℤ := T.commShiftDiagPull
instance : H.multPush.CommShift ℤ := T.commShiftMultPush

end HeckeConvolutionData.TStructureData

end AlgebraicGeometry

/-- The monoidal category of sheaves on the Hecke stack, with the convolution as tensor product.

See more: glc-ii-kac-moody-fle, §E.6.4, p. 379. -/
noncomputable abbrev ComplementaryLemmas.heckeMonoidalCategory
    (H : AlgebraicGeometry.HeckeConvolutionData.{v, u, v₁, u₁, v₂, u₂})
    [T : H.TStructureData.{v, u, v₁, u₁, v₂, u₂, v₃, u₃}] : MonoidalCategory H.hecke where
  tensorObj A B := (H.tensor.obj A).obj B
  whiskerLeft A _ _ f := (H.tensor.obj A).map f
  whiskerRight f B := (H.tensor.map f).app B
  tensorHom f g := (H.tensor.map f).app _ ≫ (H.tensor.obj _).map g
  tensorUnit := T.unit
  associator A B C := T.associatorApp A B C
  leftUnitor A := T.leftUnitor.app A
  rightUnitor A := T.rightUnitor.app A
  id_tensorHom_id := by simp
  tensorHom_comp_tensorHom := by simp
  associator_naturality f g h := by simpa using T.associatorApp_naturality f g h
  leftUnitor_naturality f := T.leftUnitor.hom.naturality f
  rightUnitor_naturality f := T.rightUnitor.hom.naturality f
  pentagon A B C D := T.pentagon A B C D
  triangle A B := T.triangle A B
