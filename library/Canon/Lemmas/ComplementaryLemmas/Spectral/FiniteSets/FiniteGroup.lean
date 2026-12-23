import Canon.Lemmas.ComplementaryLemmas.Quasicategory.DiscreteGroup
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveMonoids
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Stacks
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Powers of finite abelian groups

This file treats, in the geometry of all finite sets, the powers of a finite abelian group, or of
any finite commutative monoid.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet ComplementaryLemmas.NerveMonoids

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets

instance : elements.{u}.Faithful := ⟨fun h => funext fun x => ConcreteCategory.congr_hom h x⟩

instance : elements.{u}.Full := ⟨fun f => ⟨fun x => f x, rfl⟩⟩

variable (A : Type u) [AddCommMonoid A] [Finite A]

/-- The families of `n` elements of `A`, counted. -/
def countFamilies (n : ℕ) : ULift.{u} (Fin (Nat.card (Fin n → A))) ≃ (Fin n → A) :=
  Equiv.ulift.trans (Finite.equivFin _).symm

/-- The powers of a finite commutative monoid, as finite sets. -/
def finitePowers : FinBasedSet.Skel ⥤ FiniteStack.{u} where
  obj n := ⟨Nat.card (Fin n → A)⟩
  map {m n} f x := (countFamilies A n).symm ((ComplementaryLemmas.powers A).map f (countFamilies A m x))
  map_id n := funext fun x => by
    rw [(ComplementaryLemmas.powers A).map_id]
    exact (countFamilies A n).symm_apply_apply x
  map_comp {l m n} f g := funext fun x => by
    rw [(ComplementaryLemmas.powers A).map_comp]
    exact congrArg (fun y => (countFamilies A n).symm ((ComplementaryLemmas.powers A).map g y))
      ((countFamilies A m).apply_symm_apply _).symm

/-- The elements of the powers are the families of elements. -/
def finitePowersElements : finitePowers A ⋙ elements ≅ ComplementaryLemmas.powers A :=
  NatIso.ofComponents (fun n => (countFamilies A n).toIso) fun {m n} f => by
    ext x
    exact (countFamilies A n).apply_symm_apply _

/-- The `n`-th power is the product of `n` copies of the first. -/
theorem nonempty_isLimit_finitePowers (n : ℕ) : Nonempty (IsLimit
    ((finitePowers A).mapCone (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))) := by
  obtain ⟨h⟩ := nonempty_isLimit_powers (A := A) n
  exact ⟨isLimitOfReflects elements (IsLimit.mapConeEquiv (finitePowersElements A).symm h)⟩

/-- The powers of a finite commutative monoid are a commutative monoid object of the nerve. -/
theorem isSegalCommMonoid_finitePowers : IsSegalCommMonoid (nerveOf (finitePowers A)) :=
  (isSegalCommMonoid_iff _).2 fun n => by
    rw [functorOf_nerveOf]
    exact nonempty_isLimit_finitePowers A n

end ComplementaryLemmas.Spectral.FiniteSets
