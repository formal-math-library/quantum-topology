import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Functors to the commutative algebras from families

A family of functors from the finite pointed sets to `O` that send inert maps to coCartesian edges
is a functor to the commutative algebras of `O`.

## Main results

* `ComplementaryLemmas.EquivariantNorm.ofFamily`: the functor.
* `ComplementaryLemmas.EquivariantNorm.uncurry_ofFamily`: its family is the given one.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits

noncomputable section

namespace ComplementaryLemmas.EquivariantNorm

variable {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}} {B : SSet.{u}}
  (K : finPointedNerve.{u} ⊗ B ⟶ O) (hK : K ≫ q = fst _ _)

/-- A family over the finite pointed sets as a functor to the functors over them. -/
def toFunctors : B ⟶ relativeFunctorSpace (𝟙 finPointedNerve.{u}) q :=
  pullback.lift (curry K) (stdSimplex.isTerminalObj₀.from B) (by
    rw [← curry_natural_right, hK, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
      ← curry_natural_left, whiskerLeft_fst_assoc, Category.comp_id])

theorem uncurry_toFunctors : uncurry (toFunctors K hK ≫ pullback.fst _ _) = K := by
  rw [toFunctors, pullback.lift_fst, uncurry_curry]

theorem toHom_toFunctors (b : B _⦋0⦌) : relativeFunctorSpace.toHom ((toFunctors K hK).app _ b) =
    lift (𝟙 _) (const b) ≫ K :=
  (homOfVertex_app (toFunctors K hK ≫ pullback.fst _ _) b).trans
    (congrArg (lift _ _ ≫ ·) (uncurry_toFunctors K hK))

variable (hK' : ∀ (b : B _⦋0⦌) (f : finPointedNerve.{u} _⦋1⦌), FinPointed.inert f.down.hom →
  IsCocartesianEdge q (K.app _ (f, B.σ 0 b)))

include hK' in
theorem range_toFunctors_le :
    Subcomplex.range (toFunctors K hK) ≤ operadAlgebras (𝟙 finPointedNerve.{u}) q := by
  refine le_sSup ?_
  rintro _ ⟨b, rfl⟩ f hf
  rw [toHom_toFunctors]
  have h : (lift (𝟙 _) (const b) ≫ K).app _ f = K.app _ (f, B.σ 0 b) :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => K.app _ (f, B.map θ.op b)) (Subsingleton.elim _ _)
  rw [h]
  refine ⟨?_, hK' b f hf.1⟩
  have h' : q.app _ (K.app _ (f, B.σ 0 b)) = f :=
    congrArg (fun φ : finPointedNerve.{u} ⊗ B ⟶ finPointedNerve.{u} => φ.app _ (f, B.σ 0 b)) hK
  rw [h']
  exact hf.1

/-- The functor to the commutative algebras of a family. -/
def ofFamily : B ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u}) :=
  Subcomplex.lift (toFunctors K hK) (range_toFunctors_le K hK hK')

theorem uncurry_ofFamily :
    uncurry (ofFamily K hK hK' ≫ (operadAlgebras _ q).ι ≫ pullback.fst _ _) = K :=
  uncurry_toFunctors K hK

end ComplementaryLemmas.EquivariantNorm
