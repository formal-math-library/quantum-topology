import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Algebra
import Canon.AlgebraicTopology.SimplicialCategory.Computad

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {N V : SSet.{u}}

/-- `Δ_Sᵒᵖ`, the source of `operatorsOnSpace S`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 2.4.8.
Catalogue: ht-def-enrichment-in-a-generalized-non-symmetric-operad. -/
abbrev operatorsOn (S : SSet.{u}) : SSet.{u} :=
  relativeExponential (uliftFunctor.map (nerveMap (CategoryOfElements.π
    (forget SimplexCategory)).op) : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) :
      SSet.{u}) ⟶ deltaOpNerve.{u}) S

/-- `Alg_{Δ_Sᵒᵖ}(N)`: ∞-categories enriched in `ρ : N → Δᵒᵖ` with space of objects `S` (vertices).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 2.4.8.
Catalogue: ht-def-enrichment-in-a-generalized-non-symmetric-operad. -/
abbrev enrichedCategoriesOn (S : SSet.{u}) (ρ : N ⟶ deltaOpNerve.{u}) : SSet.{u} :=
  (planarOperadAlgebras (operatorsOnSpace S) ρ : SSet.{u})

/-- A *V-∞-category* (categorical algebra): a space `S` of objects and a `Δ_Sᵒᵖ`-algebra in `V`.
Here `ρ : N → Δᵒᵖ` is an arbitrary map to `Δᵒᵖ`: that `N` is monoidal (or a generalized
non-symmetric ∞-operad) is a regime, not assumed here; `MonoidalCategoricalAlgebra` carries it
(field `monoidal`). The algebra is a functor `Δ_Sᵒᵖ → N` over `Δᵒᵖ` carrying the coCartesian
edges over inert maps to coCartesian edges (Definition 2.4.2).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.5.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.2.
Catalogue: ht-def-v-enriched-category-2. -/
structure CategoricalAlgebraOnSpace (ρ : N ⟶ deltaOpNerve.{u}) where
  /-- The space of objects `S`. -/ obj : SSet.{u}
  kan : obj.KanComplex
  /-- The `Δ_Sᵒᵖ`-algebra. -/ alg : (enrichedCategoriesOn obj ρ) _⦋0⦌

/-- The functor `Δ_Sᵒᵖ → N` over `Δᵒᵖ` underlying a categorical algebra.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.4.5.
Catalogue: ht-def-v-enriched-category-2. -/
def CategoricalAlgebraOnSpace.toHom {ρ : N ⟶ deltaOpNerve.{u}} (C : CategoricalAlgebraOnSpace ρ) :
    operatorsOn C.obj ⟶ N :=
  relativeFunctorSpace.toHom C.alg.1

/-- `Δ_fᵒᵖ : Δ_Sᵒᵖ → Δ_Tᵒᵖ` over `Δᵒᵖ`, induced by `f : S → T`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 17, prose.
Catalogue: ht-con-alg-cat-n-the-category-of-categorical-algebras-space-of-obje. -/
def operatorsOnSpaceMap {S T : SSet.{u}} (f : S ⟶ T) : operatorsOn S ⟶ operatorsOn T where
  app _ := ↾fun x => ⟨(x.1.1, fun m g v => (x.1.2 m g v).map (f.app m)),
    fun m g v => by simp only [Option.isSome_map]; exact x.2.1 m g v, fun m m' θ g v s h => by
      cases hx : x.1.2 m g v with
      | none => simp only [hx, Option.map_none, reduceCtorEq] at h
      | some s₀ =>
        simp only [hx, Option.map_some, Option.some.injEq] at h
        subst h; dsimp only; rw [x.2.2 m m' θ g v s₀ hx]
        simp only [Option.map_some, NatTrans.naturality_apply]⟩
  naturality _ _ _ := rfl

/-- A *V-functor* `(S, C) → (T, D)`: `f : S → T` and a transformation `C → D ∘ Δ_fᵒᵖ` over `Δᵒᵖ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, p. 17, prose.
Catalogue: ht-con-alg-cat-n-the-category-of-categorical-algebras-space-of-obje. -/
structure CategoricalAlgebraOnSpace.Hom {ρ : N ⟶ deltaOpNerve.{u}}
    (C D : CategoricalAlgebraOnSpace ρ) where
  /-- The map of spaces of objects. -/ map : C.obj ⟶ D.obj
  /-- The transformation `C → f^*D`. -/ trans : operatorsOn C.obj ⊗ Δ[1] ⟶ N
  trans_zero : ι₀ ≫ trans = C.toHom
  trans_one : ι₁ ≫ trans = operatorsOnSpaceMap map ≫ D.toHom
  trans_over : trans ≫ ρ = fst _ _ ≫ operatorsOnSpace C.obj

/-- See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.1.
Catalogue: ht-def-category-of-categorical-algebras-algcat-v. -/
instance CategoricalAlgebraOnSpace.quiver (ρ : N ⟶ deltaOpNerve.{u}) :
    Quiver (CategoricalAlgebraOnSpace ρ) :=
  ⟨CategoricalAlgebraOnSpace.Hom⟩

/-- `Graph∞(V)_S = Algtriv(V)_{Δ_Sᵒᵖ}`: the V-graphs with space of objects `S`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.3.
Catalogue: ht-def-category-of-v-graphs-graph-v. -/
abbrev enrichedGraphsOn (S : SSet.{u}) (q : V ⟶ deltaOpNerve.{u}) : SSet.{u} :=
  (trivialAlgebras (operatorsOnSpace S) q : SSet.{u})

/-- An object of `Algcat,co`: a monoidal ∞-category `V^⊗ → Δᵒᵖ` and a categorical algebra in it.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.8.
Catalogue: ht-def-the-cocartesian-fibration-algcat-co-classifying-v-algcat-v. -/
structure MonoidalCategoricalAlgebra where
  /-- The monoidal ∞-category `V^⊗ → Δᵒᵖ`. -/ {total : SSet.{u}}
  proj : total ⟶ deltaOpNerve.{u}
  monoidal : IsPlanarInfinityOperad proj ∧ IsCocartesianFibration proj
  /-- The categorical algebra. -/ cat : CategoricalAlgebraOnSpace proj

/-- `C` is `[0]_V`: objects a point, every edge sent to a coCartesian edge (the unit algebra).
Stated for an arbitrary `q : V → Δᵒᵖ`; the source takes `V` monoidal, a regime not assumed here
(`MonoidalCategoricalAlgebra` carries it).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 5.1.1.
Catalogue: ht-def-object-of-an-enriched-category. -/
def CategoricalAlgebraOnSpace.IsUnit {q : V ⟶ deltaOpNerve.{u}}
    (C : CategoricalAlgebraOnSpace q) : Prop :=
  Nonempty (C.obj ≅ Δ[0]) ∧ ∀ e, IsCocartesianEdge q (C.toHom.app _ e)

/-- An *object* of a V-∞-category `C`: a V-functor `[0]_V → C`.
Stated for an arbitrary `q : V → Δᵒᵖ`; the source takes `V` monoidal, a regime not assumed here
(`MonoidalCategoricalAlgebra` carries it).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 5.1.1.
Catalogue: ht-def-object-of-an-enriched-category. -/
structure CategoricalAlgebraOnSpace.Object {q : V ⟶ deltaOpNerve.{u}}
    (C : CategoricalAlgebraOnSpace q) where
  /-- `[0]_V`. -/ unit : CategoricalAlgebraOnSpace q
  isUnit : unit.IsUnit
  /-- The V-functor. -/ hom : unit ⟶ C

/-- `x ∈ Δ_Sᵒᵖ` is the pair `(a, b)`: it lies over `[1]` with values `a`, `b` at `0, 1 ∈ [1]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.3.21.
Catalogue: ht-def-the-functor-v-algcat-v-representing-a-single-morphism. -/
def IsObjectPair {S : SSet.{u}} (x : (operatorsOn S) _⦋0⦌) (a b : S _⦋0⦌) : Prop :=
  x.1.1 = deltaOpVertex 1 ∧ ∀ i : Fin 2, x.1.2 (op ⦋0⦌) (𝟙 _) (ULift.up (ComposableArrows.mk₀
    (op (Sigma.mk (β := fun c : SimplexCategory => (forget SimplexCategory).obj c) ⦋1⦌ i)))) =
      some (if i = 0 then a else b)

/-- `I ∈ V` is a *unit*: the target of a coCartesian edge over `[0] → [1]` in `Δᵒᵖ`.
Stated for an arbitrary `q : V → Δᵒᵖ`; the source takes `V` presentably monoidal at Definition
5.1.3 (monoidal at 5.1.1), a regime not assumed here (`MonoidalCategoricalAlgebra` carries
monoidality only, not presentability).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 5.1.3.
Catalogue: ht-def-morphism-hom-in-an-enriched-category. -/
def IsMonoidalUnit (q : V ⟶ deltaOpNerve.{u}) (I : V _⦋0⦌) : Prop :=
  ∃ e : V _⦋1⦌, V.δ 0 e = I ∧ IsCocartesianEdge q e ∧
    q.app _ e = ULift.up (ComposableArrows.mk₁ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)

/-- `S` *is a set*: every simplex is degenerate on a vertex; such `C` are the ordinary V-categories.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Remark 4.3.10.
Catalogue: ht-con-ordinary-enriched-categories-and-ordinary-categories-as-a-su. -/
def IsSetOfObjects (S : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (x : S _⦋n⦌), ∃ y : S _⦋0⦌, S.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op y = x

end SSet
