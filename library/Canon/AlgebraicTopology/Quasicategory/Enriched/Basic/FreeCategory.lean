import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {N V : SSet.{u}}

/-- The *free V-∞-category* functor `F : Graph∞(V)_S → Alg_{Δ_Sᵒᵖ}(V)`, left adjoint to `τ*`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 4.3.4.
Catalogue: ht-con-free-v-category-on-a-graph. -/
structure FreeEnrichedCategoryAdjunction (S : SSet.{u}) (q : V ⟶ deltaOpNerve.{u}) where
  qcGraphs : (enrichedGraphsOn S q).Quasicategory
  qcCategories : (enrichedCategoriesOn S q).Quasicategory
  /-- The free functor `F`. -/
  free : (⟨_, qcGraphs⟩ : QCat.{u}) ⟶ ⟨_, qcCategories⟩
  /-- The forgetful functor `U = τ*`. -/
  forget : (⟨_, qcCategories⟩ : QCat.{u}) ⟶ ⟨_, qcGraphs⟩
  forget_spec : forget.hom ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫
    relativeFunctorSpace.precomp (trivialGeneralizedOperadι _) pullback.condition q
  /-- The adjunction `F ⊣ U` in `QCat`. -/
  adj : Bicategory.Adjunction free forget

/-- Auxiliary: the left adjoint `single` of evaluation at `(a, b)` over ANY space `S` and any
vertices `a`, `b` (pinned as a map of simplicial sets into `V`, at every vertex `y` of
`(Δ_Sᵒᵖ)_triv` over `(a, b)`), with `τ_!`; `S`, `a`, `b` are not tied here. `Σ` is `SigmaFunctor`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.21
(auxiliary; the printed notion is `SSet.SigmaFunctor`).
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
structure SingleMorphismFunctor (S : SSet.{u}) (q : V ⟶ deltaOpNerve.{u}) (a b : S _⦋0⦌) where
  /-- `τ_!`. -/ free : FreeEnrichedCategoryAdjunction S q
  qcFibre : (fiber q (deltaOpVertex 1)).Quasicategory
  /-- Evaluation at `(a, b)`. -/
  eval : (⟨_, free.qcGraphs⟩ : QCat.{u}) ⟶ ⟨fiber q (deltaOpVertex 1), qcFibre⟩
  eval_spec (y : (trivialGeneralizedOperad (operatorsOnSpace S)) _⦋0⦌) :
    IsObjectPair ((trivialGeneralizedOperadι (operatorsOnSpace S)).app _ y) a b →
      eval.hom ≫ pullback.fst q (const (X := Δ[0]) (deltaOpVertex 1)) = Subcomplex.ι _ ≫
        relativeFunctorSpace.eval _ q y ≫ pullback.fst _ _
  /-- The left adjoint `single`. -/
  single : (⟨fiber q (deltaOpVertex 1), qcFibre⟩ : QCat.{u}) ⟶ ⟨_, free.qcGraphs⟩
  /-- The adjunction `single ⊣ eval` in `QCat`. -/
  adj : Bicategory.Adjunction single eval

/-- `Σ = τ_! ∘ single : V → Alg_{{a,b}}(V)` on the space of objects `S = {a, b}`: `S` is a set,
`a ≠ b`, and every vertex is `a` or `b`; `single` is left adjoint to evaluation at `(a, b)`.
The source's regime is `V` presentably monoidal; here `q` is any map to `Δᵒᵖ`, and the
quasicategories and adjunctions are data. Not claimed: that `single V` takes `(a, b)` to `V` and the
other pairs to an initial object.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.21.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
structure SigmaFunctor (S : SSet.{u}) (q : V ⟶ deltaOpNerve.{u}) (a b : S _⦋0⦌) extends
    SingleMorphismFunctor S q a b where
  /-- `S` is a set (discrete). -/
  isSetOfObjects : IsSetOfObjects S
  /-- The two objects are distinct. -/
  ne : a ≠ b
  /-- `S` has no vertex but `a` and `b`. -/
  eq_or_eq (x : S _⦋0⦌) : x = a ∨ x = b

/-- `Σ : V → Alg_{{a,b}}(V)`, the composite `single ≫ τ_!` in `QCat`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.21.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
def SigmaFunctor.sigma {S : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}} {a b : S _⦋0⦌}
    (F : SigmaFunctor S q a b) :
    (⟨fiber q (deltaOpVertex 1), F.qcFibre⟩ : QCat.{u}) ⟶ ⟨_, F.free.qcCategories⟩ :=
  F.single ≫ F.free.free

/-- `Σ : V → Algcat(V)` on objects: `ΣV` with its space of objects `{a, b}`, through the inclusion
of the fibre at `{a, b}`. Not claimed: `Σ` on morphisms (`Algcat(V)` is here a quiver only).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.21.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
def SigmaFunctor.sigmaObj {S : SSet.{u}} [S.KanComplex] {q : V ⟶ deltaOpNerve.{u}}
    {a b : S _⦋0⦌} (F : SigmaFunctor S q a b) (v : (fiber q (deltaOpVertex 1)) _⦋0⦌) :
    CategoricalAlgebraOnSpace q :=
  ⟨S, inferInstance, F.sigma.hom.app _ v⟩

/-- A *morphism* in a V-∞-category `C`: a V-functor `[1]_V → C`, `[1]_V = Σ(I_V)`, where the
space of objects `S` of `[1]_V` is the two-point set `{a, b}` (`a ≠ b`, discrete, no other vertex).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 5.1.3.
Catalogue: ht-def-morphism-hom-in-an-enriched-category. -/
structure CategoricalAlgebraOnSpace.Morphism {S : SSet.{u}} [S.KanComplex]
    {q : V ⟶ deltaOpNerve.{u}} {a b : S _⦋0⦌} (_hS : IsSetOfObjects S) (_hab : a ≠ b)
    (_hS₂ : ∀ x : S _⦋0⦌, x = a ∨ x = b) (F : SingleMorphismFunctor S q a b)
    (C : CategoricalAlgebraOnSpace q) where
  /-- `I_V`. -/ unit : (fiber q (deltaOpVertex 1)) _⦋0⦌
  isUnit : IsMonoidalUnit q ((pullback.fst q (const (X := Δ[0]) (deltaOpVertex 1))).app _ unit)
  /-- The V-functor. -/
  hom : (⟨S, inferInstance, (F.single ≫ F.free.free).hom.app _ unit⟩ :
    CategoricalAlgebraOnSpace q) ⟶ C

end SSet
