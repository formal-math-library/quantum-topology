import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Transport of classifications along levelwise weak equivalences

A map of `Γ`-objects that is a weak homotopy equivalence at every level of every value induces
weak equivalences of the spaces of symmetric monoidal functors into a symmetric monoidal complete
target at every level.

## Main results

* `CobordismSingularities.Reduction.isWeakEquivalence_precomp_app`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Limits
open HigherCat

noncomputable section

namespace CobordismSingularities.Reduction

variable {n : ℕ} {A A' A'' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The levels of a symmetric monoidal complete target are Kan complexes. -/
theorem kanComplex_uncurry_obj {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
  (hC.2 d.1).2.1 d.2.unop

/-- The spaces of symmetric monoidal functors into a complete target are Kan complexes. -/
theorem kanComplex_symmMonoidalFun_obj {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((symmMonoidalFun A C).obj K) :=
  HigherCat.Bridge.kanComplex_coherentNat _ (kanComplex_uncurry_obj hC)

variable (f : A ⟶ A') {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **A map that is a weak equivalence at every level induces weak equivalences of the functor
spaces at every level.** -/
theorem isWeakEquivalence_precomp_app (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K))
    (hC : IsSymmetricMonoidalComplete C) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((symmMonoidalFun.precomp f C).app K) :=
  HigherCat.Bridge.isWeakEquivalence_precomp
    (fun d => (hf d.1 d.2).tensor_right
      ((CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj K.unop).obj d))
    (kanComplex_uncurry_obj hC)

/-- Such a map induces a weak equivalence of the spaces of objects of functors. -/
theorem isWeakEquivalence_precomp_core (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K))
    (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence ((symmMonoidalFun.precomp f C).app (op (zeroIndex n))) :=
  isWeakEquivalence_precomp_app f hf hC _

/-- Precomposition with a composite is the composite of the precompositions. -/
theorem precomp_comp (g : A' ⟶ A'') :
    symmMonoidalFun.precomp (f ≫ g) C =
      symmMonoidalFun.precomp g C ≫ symmMonoidalFun.precomp f C := by
  refine NatTrans.ext (funext fun K => ?_)
  show coherentNat.precomp _ _ = coherentNat.precomp _ _ ≫ coherentNat.precomp _ _
  rw [← coherentNat.precomp_comp, ← MonoidalCategory.comp_whiskerRight, ← Functor.map_comp]

section Pairs

variable {W X X' Y Z Z' : SSet.{0}}

/-- The projection from a product over an index with one element is an isomorphism. -/
theorem isIso_pi_π {ι : Type} [Unique ι] (F : ι → SSet.{0}) (i : ι) : IsIso (Pi.π F i) := by
  obtain rfl := Subsingleton.elim default i
  exact ⟨Pi.lift (fun j => eqToHom (congrArg F (Subsingleton.elim default j))),
    Pi.hom_ext _ _ fun j => by
      obtain rfl := Subsingleton.elim default j
      simp,
    by simp⟩

/-- The projection from a product over an index with one element is a weak equivalence. -/
theorem isWeakEquivalence_pi_π {ι : Type} [Unique ι] (F : ι → SSet.{0}) (i : ι) :
    IsWeakEquivalence (Pi.π F i) :=
  have := isIso_pi_π F i
  isWeakEquivalence_of_isIso _

end Pairs

end CobordismSingularities.Reduction
