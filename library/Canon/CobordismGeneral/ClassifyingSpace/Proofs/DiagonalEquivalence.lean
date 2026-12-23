import Canon.CobordismGeneral.ClassifyingSpace.Proofs.BisimplicialDiagonal
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Setting
import Canon.HigherCat.HomSpace

/-!
# The classifying diagonal of a levelwise weak equivalence

A map of `n`-uple simplicial spaces that is a weak equivalence at every level is a weak
equivalence on classifying diagonals: the diagonal lemma for bisimplicial sets, one direction
after the other.

## Main results

* `CobordismGeneral.isWeakEquivalence_classifyingDiagonalFunctor_map`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismGeneral

/-- Adding a first entry to a constant index gives the constant index. -/
def consConstIso (n : ℕ) :
    Functor.prod' (𝟭 SimplexCategory) (Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory) ⋙
        consFunctor n ≅
      Functor.pi' fun _ : Fin (n + 1) => 𝟭 SimplexCategory :=
  NatIso.ofComponents
    (fun a => Pi.isoMk (fun j => Fin.cases (Iso.refl a) (fun _ => Iso.refl a) j))
    (fun {a b} f => by
      funext j
      cases j using Fin.cases with
      | zero => exact (Category.comp_id f).trans (Category.id_comp f).symm
      | succ i => exact (Category.comp_id f).trans (Category.id_comp f).symm)

/-- The diagonal of the level in the first direction is the diagonal along the index with the
first entry added. -/
def diagonalCurryIso {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj
        ((Functor.prod' (𝟭 SimplexCategory) (Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory) ⋙
          consFunctor n).op ⋙ X) ≅
      BisSet.diagonal.obj (Functor.uncurry.obj (X.curry ⋙ classifyingDiagonalFunctor n)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {l l'} g => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (X.map ((consFunctor n).map (Prod.mkHom g.unop fun _ => g.unop)).op).app l ≫
        (X.obj _).map g =
      (X.map ((consFunctor n).map (Prod.mkHom g.unop fun _ => 𝟙 l.unop)).op).app l ≫
        (X.map ((consFunctor n).map (Prod.mkHom (𝟙 l'.unop) fun _ => g.unop)).op).app l ≫
          (X.obj _).map g
    have e : (Prod.mkHom g.unop fun _ => g.unop :
          ((l'.unop, fun _ => l'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
            (l.unop, fun _ => l.unop)) =
        (Prod.mkHom (𝟙 l'.unop) fun _ => g.unop :
          ((l'.unop, fun _ => l'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
            (l'.unop, fun _ => l.unop)) ≫
          Prod.mkHom g.unop fun _ => 𝟙 l.unop :=
      Prod.hom_ext (Category.id_comp _).symm (funext fun _ => (Category.comp_id _).symm)
    rw [e, Functor.map_comp, op_comp, X.map_comp, NatTrans.comp_app, Category.assoc]

/-- The classifying diagonal is computed one direction after the other. -/
def classifyingDiagonalSuccIso {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) :
    (classifyingDiagonalFunctor (n + 1)).obj X ≅
      BisSet.diagonal.obj (Functor.uncurry.obj (X.curry ⋙ classifyingDiagonalFunctor n)) :=
  Functor.isoWhiskerLeft (Functor.diag SimplexCategoryᵒᵖ)
      (Functor.uncurry.mapIso (Functor.isoWhiskerRight (NatIso.op (consConstIso n)) X)) ≪≫
    diagonalCurryIso X

/-- With no direction of composition the classifying diagonal is the one level. -/
def classifyingDiagonalZeroIso (X : NUpleSimplicialSpace.{u} 0) :
    (classifyingDiagonalFunctor 0).obj X ≅ X.obj (op (zeroIndex 0)) :=
  Functor.isoWhiskerLeft (Functor.diag SimplexCategoryᵒᵖ)
      (Functor.uncurry.mapIso (Functor.isoWhiskerRight
        (NatIso.op (NatIso.ofComponents
          (fun _ => Pi.isoMk (fun j => j.elim0)) (fun _ => funext fun j => j.elim0) :
            (Functor.const SimplexCategory).obj (zeroIndex 0) ≅
              Functor.pi' fun _ : Fin 0 => 𝟭 SimplexCategory)) X)) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun g => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      show (X.map (𝟙 _)).app _ ≫ (X.obj _).map g = (X.obj _).map g
      rw [X.map_id]
      exact Category.id_comp _

/-- A map of `n`-uple simplicial spaces that is a weak equivalence at every level is a weak
equivalence on classifying diagonals. -/
theorem isWeakEquivalence_classifyingDiagonalFunctor_map {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsWeakEquivalence ((classifyingDiagonalFunctor n).map f) := by
  induction n with
  | zero =>
    have e : (classifyingDiagonalFunctor 0).map f = (classifyingDiagonalZeroIso X).hom ≫
        f.app (op (zeroIndex 0)) ≫ (classifyingDiagonalZeroIso Y).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      ext l x
      exact congrArg (fun φ : X.obj _ ⟶ Y.obj _ => φ.app l x) (f.naturality _).symm
    rw [e]
    exact (isWeakEquivalence_of_isIso _).comp ((hf _).comp (isWeakEquivalence_of_isIso _))
  | succ n ih =>
    have h := isWeakEquivalence_diagonal_map
      (Functor.whiskerRight (curryMap f) (classifyingDiagonalFunctor n)) fun m =>
        ih ((curryMap f).app m) fun K => hf _
    have e : (classifyingDiagonalFunctor (n + 1)).map f =
        (classifyingDiagonalSuccIso X).hom ≫ BisSet.diagonal.map (Functor.uncurry.map
          (Functor.whiskerRight (curryMap f) (classifyingDiagonalFunctor n))) ≫
            (classifyingDiagonalSuccIso Y).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      ext l x
      exact congrArg (fun φ : X.obj _ ⟶ Y.obj _ => φ.app l x) (f.naturality _).symm
    rw [e]
    exact (isWeakEquivalence_of_isIso _).comp (h.comp (isWeakEquivalence_of_isIso _))

end CobordismGeneral
