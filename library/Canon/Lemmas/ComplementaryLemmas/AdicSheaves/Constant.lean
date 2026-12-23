import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.EtaleRestriction
import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.QuotientSystem
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Constant adic sheaves on a scheme

Every finitely generated module `M` over a ring with an ideal `I` gives a constructible `I`-adic
sheaf on every scheme: the constant étale sheaves with values `M ⧸ Iⁿ⁺¹M`. On a non-empty scheme
this functor is faithful on modules that are `I`-adically separated.

## Main definitions

* `ComplementaryLemmas.AdicSheaves.constantAdicSheaf`: the constant adic sheaves.

## Main results

* `ComplementaryLemmas.AdicSheaves.injective_constantAdicSheaf_map`: the functor is faithful on separated
  modules.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.AdicSheaves

variable {R : Type u} [CommRing R] (X : Scheme.{u})

/-- The constant sheaf of a finitely generated module is locally constant. -/
theorem isLocallyConstantFinite_constantSheaf (M : ModuleCat.{u} R) [Module.Finite R M] :
    ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M).IsLocallyConstantFinite :=
  fun _ => ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ _ _ => ⟨M, inferInstance, ⟨Iso.refl _⟩⟩⟩

/-- The constant sheaves with values `M ⧸ Iⁿ⁺¹M` are a constructible adic system. -/
theorem constructibleAdicSystems_constantSheaf (I : Ideal R) (M : ModuleCat.{u} R)
    [Module.Finite R M] : Scheme.constructibleAdicSystems X I
      ((quotientSystem I).obj M ⋙ constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)) :=
  ⟨idealAdicSystems_constantSheaf I _ terminalIsTerminal _, fun n =>
    have : Module.Finite R (((quotientSystem I).obj M).obj (op n)) :=
      inferInstanceAs (Module.Finite R (M ⧸ (I ^ (n + 1) • ⊤ : Submodule R M)))
    isEtaleConstructible_of_isLocallyConstantFinite (isLocallyConstantFinite_constantSheaf X _)⟩

/-- The constant `I`-adic sheaves. -/
def constantAdicSheaf (I : Ideal R) :
    FGModuleCat.{u} R ⥤ Scheme.ConstructibleAdicSheaf X I :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ quotientSystem I ⋙
    (Functor.whiskeringRight _ _ _).obj (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)))
    fun M =>
      have : Module.Finite R M.obj := M.property
      constructibleAdicSystems_constantSheaf X I M.obj

instance : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).Additive :=
  have : ((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj
      (op (⊤_ X.Etale))).Additive := ⟨rfl⟩
  (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) terminalIsTerminal).left_adjoint_additive

instance (I : Ideal R) : (constantAdicSheaf X I).Additive where
  map_add {M N f g} := by
    have h (n : ℕᵒᵖ) : ((quotientSystem I).map (f.hom + g.hom)).app n =
        ((quotientSystem I).map f.hom).app n + ((quotientSystem I).map g.hom).app n :=
      ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ?_))
    exact (congrArg (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map (h n)).trans
      (Functor.map_add _)

/-- On a non-empty scheme linear maps into a separated module are determined by the maps of constant
adic sheaves. -/
theorem injective_constantAdicSheaf_map [Nonempty X] (I : Ideal R) {M N : FGModuleCat.{u} R}
    [IsHausdorff I N] : Function.Injective fun f : M ⟶ N => (constantAdicSheaf X I).map f := by
  intro f g h
  obtain ⟨x⟩ := ‹Nonempty X›
  let s := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩
  have := faithful_constantSheaf X.smallEtaleTopology (R := R) (Scheme.pointSmallEtale s)
    terminalIsTerminal
  have h' (n : ℕ) : ((quotientSystem I).map f.hom).app (op n) =
      ((quotientSystem I).map g.hom).app (op n) :=
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map_injective
      (congrArg (fun φ => φ.hom.app (op n)) h)
  ext x
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun n => SModEq.zero.2
    (Submodule.pow_smul_top_le I N n.le_succ ?_)
  have hx : (Submodule.Quotient.mk (f.hom x) : N ⧸ (I ^ (n + 1) • ⊤ : Submodule R N)) =
      Submodule.Quotient.mk (g.hom x) :=
    congrArg (fun φ => φ.hom (Submodule.Quotient.mk x)) (h' n)
  exact (Submodule.Quotient.eq _).1 hx

end ComplementaryLemmas.AdicSheaves
