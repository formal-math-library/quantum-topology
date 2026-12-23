/-
Families of maps to the part on given objects and 1-morphisms.
-/
import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Labelling
import Canon.TensorCat.TC.Presentation.CellPart

/-!
# Families of maps to the part on given objects and 1-morphisms

A natural family of maps from a diagram over finite pointed sets to a functor `A` on Segal's
category lands in the part of `A` on given objects and 1-morphisms when the images of the points
over `⟨1⟩`, at the multi-indices `(0, …, 0)` and `(1, 0, …, 0)`, are such objects and 1-morphisms.

* `ComparisonTheorems.TCPresentation.cellPartTrans`.
-/

universe v a

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace ComparisonTheorems.TCPresentation

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
  {P₀ : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ → Prop}
  {P₁ : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ → Prop}
  {S : Canon.GammaSpace.{a} n} (U : UTrans S (toGammaSpace A))

/-- The point that is cut out of the image of a simplex is the image of a point. -/
theorem part_app {p : Canon.SegalGamma × (Canon.MultiSimplex n)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ p.1.card (1 : ℕ)) {i : Fin n → SimplexCategory}
    (g : i ⟶ p.2.unop) (v : ⦋0⦌ ⟶ Δ.unop) (x : (S.obj p).obj Δ) :
    picardSubgroupoid.part A φ g v ((U.app p).app Δ x) =
      (U.app (Canon.SegalGamma.mk 1, op i)).app (op ⦋0⦌)
        ((S.map (X := p) (Y := (Canon.SegalGamma.mk 1, op i)) (toCanonGamma.map φ, g.op)).app _
          ((S.obj p).map v.op x)) := by
  refine Eq.trans ?_ (U.natural (j := p) (j' := (Canon.SegalGamma.mk 1, op i))
    (toCanonGamma.map φ, g.op) (op ⦋0⦌) _).symm
  have e : ((toGammaSpace A).map (X := p) (Y := (Canon.SegalGamma.mk 1, op i))
      (toCanonGamma.map φ, g.op)) = (A.map φ).app p.2 ≫ (A.obj (1 : ℕ)).map g.op :=
    congrArg (fun f : @Quiver.Hom SegalGamma _ p.1.card (1 : ℕ) =>
      (A.map f).app p.2 ≫ (A.obj (1 : ℕ)).map g.op) (fromCanonGamma_map_toCanonGamma φ)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) _).symm
  exact congrArg (fun z => ((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) (((A.map φ).app p.2).app _ z))
    ((U.app p).naturality v.op x).symm

variable (h₀ : ∀ x : (S.obj (Canon.SegalGamma.mk 1, op (zeroIndex n))) _⦋0⦌,
    P₀ ((U.app (Canon.SegalGamma.mk 1, op (zeroIndex n))).app (op ⦋0⦌) x))
  (h₁ : ∀ x : (S.obj (Canon.SegalGamma.mk 1, op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
    P₁ ((U.app (Canon.SegalGamma.mk 1, op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))).app
      (op ⦋0⦌) x))

/-- A natural family of maps whose objects and 1-morphisms have given properties, as a family of
maps to the part on these objects and 1-morphisms. -/
def cellPartTrans : UTrans S (toGammaSpace (cellPart A P₀ P₁)) where
  app p :=
    { app Δ x := ⟨(U.app p).app Δ x, fun φ v =>
        ⟨fun g => (congrArg P₀ (part_app U φ g v x)).mpr (h₀ _),
          fun g => (congrArg P₁ (part_app U φ g v x)).mpr (h₁ _)⟩⟩
      naturality f x := Subtype.ext ((U.app p).naturality f x) }
  natural f Δ x := Subtype.ext (U.natural f Δ x)

end ComparisonTheorems.TCPresentation
