import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Cotensor

/-!
# Loops in the shift of a symmetric spectrum

The levels of the spectrum of loops in the shift of a symmetric spectrum `E` are the loop spaces of
the levels of `E`, and the adjoint structure maps are a morphism from `E` to it.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.loopSpectrum`
* `ComplementaryLemmas.SymmetricSmash.loopIso`, `ComplementaryLemmas.SymmetricSmash.loopUnit`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {E : SSet.SymmetricSpectrum.{u}} {n : ℕ} {k k' : SimplexCategoryᵒᵖ}

variable (E) in
/-- The spectrum of loops in the shift of a symmetric spectrum. -/
abbrev loopSpectrum : SSet.SymmetricSpectrum.{u} :=
  cotensor 1 (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) E

/-- A letter that moves over one letter. -/
theorem turn_one (m : ℕ) : turn m 1 = swp m :=
  equiv_ext fun i => by
    have := i.isLt
    rw [turn_coe]
    induction i using Fin.lastCases with
    | last => rw [swp_last]; simp
    | cast i =>
      induction i using Fin.lastCases with
      | last => rw [swp_castSucc_last]; simp
      | cast i => rw [swp_castSucc_castSucc]; simp

variable (E) in
/-- The adjoint structure maps. -/
def loopUnit : E ⟶ loopSpectrum E :=
  homOf (fun n _ x => Cofamily.mk (fun θ t => st ((E.X n).map θ x) t)
      (fun θ η t => (map_st η _ t).trans (congrArg (fun z => st z ((Δ[1] : SSet.{u}).map η t))
        (Functor.map_comp_apply (E.X n) θ η x).symm))
      (fun _ _ ht => st_boundary _ ht))
    (fun n _ _ η x => coval_ext fun _ θ t => congrArg (fun z => st z t)
      (Functor.map_comp_apply (E.X n) η θ x))
    (fun _ _ => coval_ext fun _ θ t => (congrArg (fun z => st z t) (map_pt θ)).trans (st_pt t))
    (fun _ _ γ x => coval_ext fun _ θ t =>
      (congrArg (fun z => st z t) (map_mv γ θ x)).trans (st_mv γ _ t))
    (fun n _ x s => coval_ext fun _ θ t =>
      (congrArg (fun z => st z t) (map_st θ x s)).trans ((st_st _ _ t).trans
        (congrArg (fun e => mv e (st (st ((E.X n).map θ x) t) ((Δ[1] : SSet.{u}).map θ s)))
          (turn_one n).symm)))

variable (E) in
/-- The levels of the spectrum of loops. -/
def loopIso (n : ℕ) : (loopSpectrum E).X n ≅ loopLevel (E.X (n + 1)) (E.base (n + 1)) where
  hom :=
    { app _ := TypeCat.ofHom fun φ =>
        ⟨{ app _ := TypeCat.ofHom fun x => coval φ (SSet.stdSimplex.objEquiv x.1).op x.2
           naturality _ _ η := ConcreteCategory.hom_ext _ _ fun x =>
            (Cofamily.map φ (SSet.stdSimplex.objEquiv x.1).op η x.2).symm },
          NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
            coval_zero φ (SSet.stdSimplex.objEquiv x.1).op x.2.2)⟩
      naturality _ _ _ := rfl }
  inv :=
    { app _ := TypeCat.ofHom fun l => Cofamily.mk
        (fun {k'} θ t => l.1.app k' (SSet.stdSimplex.objEquiv.symm θ.unop, t))
        (fun _ η _ => map_app l.1 η _)
        (fun {k'} θ t ht => app_eq l.2 k' (SSet.stdSimplex.objEquiv.symm θ.unop, ⟨t, ht⟩))
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The morphism to the spectrum of loops consists of the adjoint structure maps. -/
theorem loopUnit_loopIso (n : ℕ) :
    Hom.app (loopUnit E) n ≫ (loopIso E n).hom = adjointStructureMap E n :=
  rfl

end ComplementaryLemmas.SymmetricSmash
