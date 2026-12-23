import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Pack
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterSegal

/-!
# The symmetric monoidal quasicategory of algebras of a shape

For a simplicial set over the multi-simplices in `r` directions, the shape, the sections of the
grids of a symmetric monoidal quasicategory over it which send inert edges to equivalences form a
symmetric monoidal quasicategory, with restriction functors along maps of shapes.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.shapeAlgebras`
* `Canon.SymmetricMonoidalQuasicategory.shapeRestrict`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace NerveSection

variable {I : Type} [SmallCategory I] {X X' : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}

/-- Restriction along a map over the base gives a map of spaces of sections. -/
def restrictSpace (φ : X' ⟶ X) : sectionSpace p F ⟶ sectionSpace (φ ≫ p) F where
  app _ := ↾fun t ↦ t.restrictBase φ

variable {E : Set (X _⦋1⦌)} {E' : Set (X' _⦋1⦌)}

/-- Restriction along a map carrying the inverted edges to inverted ones. -/
def invertingRestrict (φ : X' ⟶ X) (hφ : ∀ e ∈ E', φ.app _ e ∈ E) :
    (invertingPart p F E : SSet.{u}) ⟶ (invertingPart (φ ≫ p) F E' : SSet.{u}) :=
  SSet.Subcomplex.lift ((invertingPart p F E).ι ≫ restrictSpace φ) (by
    rintro m _ ⟨⟨t, ht⟩, rfl⟩
    exact mem_sectionPart_iff.2 fun b e he ↦ mem_sectionPart_iff.1 ht b _ (hφ e he))

theorem invertingMap_invertingRestrict (φ : X' ⟶ X) (hφ : ∀ e ∈ E', φ.app _ e ∈ E) (α : F ⟶ G) :
    invertingMap (p := p) E α ≫ invertingRestrict φ hφ =
      invertingRestrict φ hφ ≫ invertingMap E' α := rfl

end NerveSection

namespace SymmetricMonoidalQuasicategory

open NerveSection

variable (S : SymmetricMonoidalQuasicategory.{u}) {r : ℕ} {X X' X'' : SSet.{0}}

/-- The edges of a shape over inert maps. -/
def inertEdges (p : X ⟶ nerve (MultiSimplex r)ᵒᵖ) : Set (X _⦋1⦌) :=
  {e | MultiSimplex.inert r (chain p e).hom}

theorem app_mem_inertEdges (p : X ⟶ nerve (MultiSimplex r)ᵒᵖ) (φ : X' ⟶ X) {e : X' _⦋1⦌}
    (he : e ∈ inertEdges (φ ≫ p)) : φ.app _ e ∈ inertEdges p :=
  he

/-- The symmetric monoidal quasicategory of algebras of the shape `p` in `S`. -/
noncomputable def shapeAlgebras (p : X ⟶ nerve (MultiSimplex r)ᵒᵖ) :
    SymmetricMonoidalQuasicategory.{u} where
  diagram := sectionDiagram p (inertEdges p) (S.gridDiagram r)
  isQuasicategory j := quasicategory_sectionPart (F := (S.gridDiagram r).obj j)
    (fun _ ↦ S.isQuasicategory _) _
  segal m := isCategoricalEquivalence_lift_invertingMap (p := p) (inertEdges p)
    (fun β ↦ (S.gridDiagram r).map (SegalGamma.proj m β)) (fun _ ↦ S.isQuasicategory _)
    (fun _ ↦ S.isQuasicategory _) fun k ↦ S.segal_gridDiagram m k

/-- Restriction along a map of shapes. -/
noncomputable def shapeRestrict (p : X ⟶ nerve (MultiSimplex r)ᵒᵖ) (φ : X' ⟶ X) :
    (S.shapeAlgebras p).diagram ⟶ (S.shapeAlgebras (φ ≫ p)).diagram where
  app _ := invertingRestrict φ fun _ he ↦ app_mem_inertEdges p φ he
  naturality _ _ f := invertingMap_invertingRestrict φ _ ((S.gridDiagram r).map f)

end SymmetricMonoidalQuasicategory

end Canon
