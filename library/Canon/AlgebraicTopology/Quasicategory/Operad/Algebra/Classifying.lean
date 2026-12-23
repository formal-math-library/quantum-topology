import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.AlgebraicTopology.Quasicategory.RightFibration

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

/-- `C^co`, the simplicial category `C` with the opposite mapping simplicial sets
`Hom_{C^co}(X, Y) = Hom_C(X, Y)ᵒᵖ`, through Mathlib's monoidal involution `SSet.opFunctor`.
See more: Lurie, Kerodon, Construction 2.3.5.1 (paths ordered by reverse inclusion).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
def Co (C : Type u) : Type u := C

namespace Co

variable (C : Type (u + 1)) [Category.{u} C] [SimplicialCategory C]

instance : Category.{u} (Co C) := inferInstanceAs (Category.{u} C)

instance : SimplicialCategory (Co C) where
  toEnrichedCategory := inferInstanceAs
    (EnrichedCategory SSet.{u} (TransportEnrichment opFunctor.{u} C))
  homEquiv {X Y} :=
    { toFun f := Functor.LaxMonoidal.ε opFunctor ≫ opFunctor.map (eHomEquiv SSet (C := C) f)
      invFun g := (eHomEquiv SSet (C := C)).symm (Functor.LaxMonoidal.ε opFunctor ≫
        opFunctor.map g ≫ opFunctorCompOpFunctorIso.hom.app _)
      left_inv f := by
        refine ((eHomEquiv SSet (C := C)).symm_apply_eq).2 ?_
        rfl
      right_inv g := by
        change _ ≫ opFunctor.map
          ((eHomEquiv SSet (C := C)) ((eHomEquiv SSet (C := C)).symm _)) = _
        erw [Equiv.apply_symm_apply]
        rfl }
  homEquiv_id X := by
    change _ ≫ opFunctor.map (eHomEquiv SSet (C := C) (𝟙 X)) = _
    erw [eHomEquiv_id]
    rfl
  homEquiv_comp {X Y Z} f g := by
    change _ ≫ opFunctor.map (eHomEquiv SSet (C := C) (f ≫ g)) = _
    erw [eHomEquiv_comp]
    rfl

end Co

/-- The homotopy coherent nerve is functorial in simplicial functors.
See more: Lurie, Kerodon, Construction 5.5.5.8 (the inclusion `QC ↪ QC^bicat`).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
def simplicialNerveMap {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    [SimplicialCategory C] [SimplicialCategory D] (F : EnrichedFunctor SSet.{u} C D) :
    SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := ↾fun σ => EnrichedFunctor.comp SSet σ F
  naturality _ _ _ := rfl

/-- An object `X` as a vertex of the homotopy coherent nerve.
See more: Lurie, Kerodon, Construction 5.5.5.8 (objects of `QC` and `QC^bicat` as vertices).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
def simplicialNerveVertex {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] (X : C) :
    SimplicialNerve C _⦋0⦌ where
  obj _ := X
  map _ _ := toUnit _ ≫ eId SSet.{u} X
  map_id _ := by
    rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    rw [comp_toUnit_assoc, ← tensorHom_comp_tensorHom,
      show toUnit _ ⊗ₘ toUnit _ = toUnit _ ≫ (λ_ (𝟙_ SSet.{u})).inv from
        CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _),
      Category.assoc, Category.assoc, MonoidalCategory.tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

/-- The inclusion `(ι_* qCat)^co → qCat^co` of cores into the full functor
quasicategories.
See more: Lurie, Kerodon, Construction 5.5.5.8 (the inclusion `QC ↪ QC^bicat`).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
def kanCoreCoInclusion : EnrichedFunctor SSet.{u} (Co QCat.KanCore.{u}) (Co QCat.{u}) where
  obj X := (X : QCat.{u})
  map X Y := opFunctor.map (coherentCore (SimplicialCategory.sHom (C := QCat.{u}) X Y)).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `QC^bicat = N^hc(qCat^co)` in Kerodon's orientation, the ∞-bicategory of
∞-categories, with mapping simplicial sets the whole `Fun(C, D)`.
See more: Lurie, Kerodon, Construction 5.5.5.8 (the ∞-bicategory of ∞-categories).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
abbrev bicatQuasicategories : SSet.{u + 1} := SimplicialNerve (Co QCat.{u})

/-- `Δ⁰` as a vertex of `QC^bicat`.
See more: Lurie, Kerodon, Construction 5.5.5.8 (`Δ⁰` as an object of `QC^bicat`).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
def bicatPointVertex : bicatQuasicategories.{u} _⦋0⦌ :=
  simplicialNerveVertex (C := Co QCat.{u}) QCat.point

/-- `Cat_∞` in Kerodon's orientation: the homotopy coherent nerve of `(ι_* qCat)^co`, whose
`2`-simplices carry an edge from the composite to the direct edge. A separate carrier from
`quasicategoryOfQuasicategories` (Mathlib's orientation), which it leaves unchanged.
See more: Lurie, Kerodon, Construction 5.5.5.8 (`QC`, with Kerodon's order of paths).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
abbrev catInftyK : SSet.{u + 1} := SimplicialNerve (Co QCat.KanCore.{u})

/-- The ∞-category `D` as a vertex of `Cat_∞` (Kerodon's orientation).
See more: Lurie, Kerodon, Example 5.5.5.12 (an object `C` of `QC`).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
def catVertex (D : QCat.KanCore.{u}) : catInftyK.{u} _⦋0⦌ :=
  simplicialNerveVertex (C := Co QCat.KanCore.{u}) D

/-- The universal family `Z = QC_Obj`: the pullback of the coslice `(QC^bicat)_{Δ⁰/} → QC^bicat`
along `Cat_∞ → QC^bicat`, both in Kerodon's orientation; its vertices are pairs `(D, d ∈ D)`,
its edges pairs `(F, α : F d → d')`.
See more: Lurie, Kerodon, Construction 5.5.5.8, Definition 5.5.5.10 and
Proposition 5.5.5.11(3).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
abbrev universalFamily : SSet.{u + 1} :=
  pullback (simplicialNerveMap kanCoreCoInclusion.{u}) (vertexCoslice.π bicatQuasicategories.{u}
    bicatPointVertex)

/-- The projection `V : Z → Cat_∞`, `(D, d) ↦ D`.
See more: Lurie, Kerodon, Proposition 5.5.5.11(2).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
abbrev universalFamily.proj : universalFamily.{u} ⟶ catInftyK.{u} :=
  pullback.fst _ _

/-- `χ : O → Cat_∞` *classifies* `q : E → O`: `E` is categorically equivalent over `O` to the
pullback `χ*Z` of the universal family.
See more: Lurie, Higher Topos Theory, Definition 3.3.2.2 (its coCartesian form, ⸤Dually⸥; with
Kerodon's universal family, Construction 5.5.5.8, in place of the unstraightening).
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
def IsClassifiedBy {E O : SSet.{u}} (q : E ⟶ O)
    (χ : uliftFunctor.{u + 1, u}.obj O ⟶ catInftyK.{u}) : Prop :=
  ∃ F : uliftFunctor.{u + 1, u}.obj E ⟶ pullback χ universalFamily.proj,
    F ≫ pullback.fst _ _ = uliftFunctor.map q ∧ IsCategoricalEquivalence F

/-- A functor `χ : O → Cat_∞` *classifies* the underlying map `C → O` of `p : C^⊗ → O^⊗`.
See more: Lurie, Higher Algebra, Remark 2.1.2.17.
See more: Lurie, Higher Topos Theory, Definition 3.3.2.2.
Catalogue: qt-con-the-classifying-functor-o-cat-of-an-o-monoidal-category. -/
def IsCatClassifyingFunctor {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O)
    (χ : uliftFunctor.{u + 1, u}.obj (underlyingCategory pO) ⟶
      catInftyK.{u}) : Prop :=
  IsClassifiedBy (operadUnderlyingMap pO p) χ

end SSet
