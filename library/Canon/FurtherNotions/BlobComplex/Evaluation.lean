/-
Families of homeomorphisms of the unit interval acting by evaluation.
-/
import Canon.FurtherNotions.BlobComplex.HomeoActions

/-!
# Families of homeomorphisms of the interval act by evaluation

The chains on the homeomorphisms of the cylinder `Y × [0, 1]` act on its blob complex by an
evaluation map.  So a family of homeomorphisms of the unit interval acts on it as the product of `Y`
with this family.  If `Y` has a boundary, then these products move the side of the cylinder.  So the
homeomorphisms of the cylinder that act are those that agree with a product on the boundary.

## Main definitions

* `FurtherNotions.BlobComplex.cylinderHomeos Y`: the families of homeomorphisms of the cylinder that are
  products on the boundary.
* `FurtherNotions.BlobComplex.IsEvaluationMap U e`: the chains on these homeomorphisms act by `e`.
* `FurtherNotions.BlobComplex.IsProductFamily σ τ`: the family `τ` is the product of `Y` with `σ`.
* `FurtherNotions.BlobComplex.ActsByEvaluation U a`: the families of homeomorphisms of the interval act
  by `a` as their products with `Y` do.
-/

open CategoryTheory Function MonoidalCategory Simplicial Topology
open ChainFactorization PLBlob LocalRelations StatementNotions.ChainPairing FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace FurtherNotions.BlobComplex

variable {k : ℕ}

/-- The singular simplices of the space of homeomorphisms of the cylinder `Y × [0, 1]` that are
piecewise linear and **products on the boundary**: there each homeomorphism agrees with `Y × f`, for
a homeomorphism `f` of the interval.  So it fixes the points of the two ends, and moves those of the
side `∂Y × [0, 1]` as `f` moves the interval. -/
def cylinderHomeos (Y : Manifold k) : (TopCat.toSSet.obj
    (.of (HomeomorphSpace (Y.cylinder .unit) (Y.cylinder .unit)))).Subcomplex where
  obj j := {σ | IsPLFamily (fun t => ⇑(TopCat.toSSetObjEquiv _ j σ t).1.1) ∧
    ∀ t, ∃ f : OneBall.unit ⟶ .unit, ∀ x : (Y.cylinder .unit).boundary,
      (TopCat.toSSetObjEquiv _ j σ t).1.1 (Manifold.incl _ x) =
        Y.cylinderHomeo f (Manifold.incl _ x)}
  map _ _ hσ := ⟨hσ.1.comp_param (isPL_stdSimplex_map _), fun _ => hσ.2 _⟩

variable {Y : Manifold k}

/-- The homeomorphism at the parameter `t`, as a map. -/
def cylinderHomeos.eval {j : SimplexCategoryᵒᵖ} (τ : (cylinderHomeos Y).obj j)
    (t : stdSimplex ℝ (Fin (j.unop.len + 1))) : Y.cylinder .unit → Y.cylinder .unit :=
  (TopCat.toSSetObjEquiv _ j τ.1 t).1.1

/-- The family `τ` of homeomorphisms of the cylinder `Y × [0, 1]` is the **product** of `Y` with the
family `σ` of homeomorphisms of the unit interval. -/
def IsProductFamily {m : ℕ} (σ : (embeddings ∅) _⦋m⦌) (τ : (cylinderHomeos Y : SSet) _⦋m⦌) : Prop :=
  ∀ t, Surjective (σ.1 t) ∧ ∀ q,
    Y.cylinderProj _ (cylinderHomeos.eval τ t q) = Y.cylinderProj _ q ∧
      Y.cylinderHeight _ (cylinderHomeos.eval τ t q) = σ.1 t (Y.cylinderHeight _ q)

/-- The singular chains on the space of homeomorphisms of the cylinder `Y × [0, 1]` that are
products on the boundary. -/
def cylinderHomeoChains (K : Type w) [CommRing K] (Y : Manifold k) :
    ChainComplex (ModuleCat.{w} K) ℕ :=
  (SSet.uliftFunctor.{w}.obj (cylinderHomeos Y)).chainComplex (ModuleCat.of K K)

variable {K : Type w} [CommRing K] {S : SystemOfFields (k + 1)} (U : LocalRelations S K)
  {C : Set (S.Field (Y.cylinder .unit).boundary)}

/-- The chains on the homeomorphisms of the cylinder `Y × [0, 1]` act on its blob complex by the
**evaluation map** `e`: every single homeomorphism keeps the boundary condition `C`, and carries the
blobs, the field and the labels of a diagram along. -/
def IsEvaluationMap (e : cylinderHomeoChains K Y ⊗ U.blobComplex C ⟶ U.blobComplex C) : Prop :=
  ∀ (f : (Y.cylinder .unit).Homeo (Y.cylinder .unit)) (τ : (cylinderHomeos Y : SSet) _⦋0⦌),
    (∀ t, cylinderHomeos.eval τ t = f) →
      IsPushMap (.homeo f) ((λ_ _).inv ≫
        unitHom (simplexChain K ⟨τ⟩ : (cylinderHomeoChains K Y).X 0) ▷ _ ≫ e)

/-- The families of homeomorphisms of the unit interval **act by evaluation** on the blob complex of
the cylinder `Y × [0, 1]`: there is an evaluation map `e`, and each family of homeomorphisms of the
interval acts as `e` lets its product with `Y` act.  On these products all evaluation maps agree up
to homotopy. -/
def ActsByEvaluation (a : (embeddingChains K ∅).X ⊗ U.blobComplex C ⟶ U.blobComplex C) : Prop :=
  ∃ e, IsEvaluationMap (Y := Y) U e ∧
    ∀ {m q : ℕ} σ τ (_ : IsProductFamily (m := m) σ τ) (b : (U.blobComplex C).X q),
      pairing a rfl (simplexChain K ⟨σ⟩) b = pairing e rfl (simplexChain K ⟨τ⟩) b

end FurtherNotions.BlobComplex

end
