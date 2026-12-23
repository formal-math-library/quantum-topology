/-
The diagrams of chains of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Reading
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.PointValues

/-!
# The diagrams of chains of algebras

The value of one chain of maps into the first power of the rows of a bicategory, as a diagram of
chains of 1-cells.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.cellShape`: the shape of the diagrams.
* `ComparisonTheorems.TCPresentation.cellDiagram`: the diagram of a chain.
* `ComparisonTheorems.TCPresentation.cellDiagram_map`: the diagram is natural in the multi-index.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial MonoidalCategory Opposite Published2.DuskinNerve
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

section Shape

variable (K : Fin (1 + 1 + 1) → SimplexCategory)

/-- The first entry of a multi-index as the multi-index of the algebras. -/
def firstIndex : (fun _ : Fin 1 => K 0) ≅ (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) :=
  Pi.isoMk fun i => eqToIso (congrArg K (by fin_cases i; rfl))

variable {K} in
/-- The first entry is natural in the multi-index. -/
theorem firstIndex_naturality {K' : Fin (1 + 1 + 1) → SimplexCategory} (w : K' ⟶ K) :
    (firstIndex K').hom ≫ (initFunctor 1).map ((takeFunctor (1 + 1) 1).map w) =
      (fun _ => w 0 : (fun _ : Fin 1 => K' 0) ⟶ fun _ => K 0) ≫ (firstIndex K).hom := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (Category.id_comp (w 0)).trans (Category.comp_id (w 0)).symm

/-- The product of the shape of the algebras and the simplex of the chains. -/
abbrev cellShape : SSet.{u} :=
  NDelta.over.{u} (fun _ : Fin 1 => K 0) ⊗ SSet.stdSimplex.{u}.obj (K 1)

variable {K} in
/-- The map between the shapes of a map of multi-indices. -/
abbrev cellShapeMap {K' : Fin (1 + 1 + 1) → SimplexCategory} (w : K' ⟶ K) :
    cellShape.{u} K' ⟶ cellShape K :=
  (NDelta.overFunctor.{u} 1).map (fun _ => w 0) ⊗ₘ SSet.stdSimplex.{u}.map (w 1)

/-- The shape among the domains of the values. -/
def cellIncl : cellShape.{u} K ≅ chainDomain 1 1 K :=
  (NDelta.overFunctor.{u} 1).mapIso (firstIndex K) ⊗ᵢ Iso.refl (SSet.stdSimplex.{u}.obj (K 1))

variable {K} in
/-- The inclusion is natural in the multi-index. -/
theorem cellIncl_naturality {K' : Fin (1 + 1 + 1) → SimplexCategory} (w : K' ⟶ K) :
    (cellIncl.{u} K').hom ≫ chainDomainMap w = cellShapeMap w ≫ (cellIncl K).hom := by
  refine (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
    (Eq.trans ?_ (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm)
  refine congrArg₂ (· ⊗ₘ ·) ?_ ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact ((NDelta.overFunctor.{u} 1).map_comp _ _).symm.trans ((congrArg _
    (firstIndex_naturality w)).trans ((NDelta.overFunctor.{u} 1).map_comp _ _))

end Shape

section Diagram

variable {B : Type v} [Bicategory.{w, w'} B] {K K' : Fin (1 + 1 + 1) → SimplexCategory}

/-- The diagram of a restriction of chains. -/
theorem homEquiv_symm_eq_reindex {L L' : SSet.{max v w w'}} {l m : SimplexCategory} {f : m ⟶ l}
    {c : L' ⟶ L} {φ : L ⟶ duskinNerve (Chains B l)} {ψ : L' ⟶ duskinNerve (Chains B m)}
    (h : ψ = c ≫ φ ≫ (chainNerve B).map f.op) : Diagram.homEquiv.symm ψ =
      Chains.reindex f ((Diagram.homEquiv.symm φ).comap c) := by
  obtain ⟨X, rfl⟩ := Diagram.homEquiv.surjective φ
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, h]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (homEquiv_comap c X)).symm.trans rfl)

/-- The diagram of the values of a point. -/
def cellDiagram (y : (((rowsAmbient (rows B) 1).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    Diagram (cellShape K) (Chains B (K 2)) :=
  Diagram.homEquiv.symm ((cellIncl K).hom ≫ pointValue y)

/-- The diagram is natural in the multi-index. -/
theorem cellDiagram_map (w : K' ⟶ K)
    (y : (((rowsAmbient (rows B) 1).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    cellDiagram ((((rowsAmbient (rows B) 1).obj (1 : ℕ)).map w.op).app _ y) =
      Chains.reindex (w 2) ((cellDiagram y).comap (cellShapeMap w)) := by
  let v : cellShape K ⟶ duskinNerve (Chains B (K 2)) := (cellIncl K).hom ≫ pointValue y
  have h : (cellIncl K').hom ≫ pointValue ((((rowsAmbient (rows B) 1).obj (1 : ℕ)).map
      w.op).app _ y) = cellShapeMap w ≫ v ≫ (chainNerve B).map (w 2).op := by
    refine (congrArg ((cellIncl K').hom ≫ ·) (pointValue_map w y)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cellIncl_naturality w)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
  exact homEquiv_symm_eq_reindex h

end Diagram

end ComparisonTheorems.TCPresentation
