import Canon.Lemmas.ComplementaryLemmas.EtaleAction.DegreeZero
import Canon.Lemmas.EtaleDuality.Basic
import Canon.Lemmas.EtaleDuality.Engine.HomModule
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules

/-!
# The sheaf of the maps from a finite ring to the units

Let `κ` be a commutative ring. The additive maps from `κ` to the units of a ring `R` are the ring
homomorphisms from the group ring of `κ` to `R`. So they form an étale sheaf on each scheme.

## Main definitions

* `EtaleDuality.unitFunctor κ`: the additive maps from `κ` to the units of rings.
* `EtaleDuality.unitSheaf κ X`: the étale sheaf on a scheme.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace EtaleDuality

variable (κ : Type u) [CommRing κ]

/-- The additive maps from a ring `κ` to the units of rings, as a functor. -/
def unitFunctor : CommRingCat.{u} ⥤ ModuleCat.{u} κ where
  obj R := .of κ (HomModule κ (Additive Rˣ))
  map f := ModuleCat.ofHom (HomModule.map κ (MonoidHom.toAdditive (Units.map (f.hom : _ →* _))))

/-- The additive maps from `κ` to the units of a ring `R` are the maps from the group ring of `κ` to
`R`. -/
def unitEquiv (R : Type u) [CommRing R] :
    HomModule κ (Additive Rˣ) ≃ (MonoidAlgebra ℤ (Multiplicative κ) →+* R) where
  toFun f := (MonoidAlgebra.lift ℤ R (Multiplicative κ)
    ((Units.coeHom R).comp (AddMonoidHom.toMultiplicativeLeft (f : κ →+ Additive Rˣ)))).toRingHom
  invFun g := MonoidHom.toAdditiveRight (MonoidHom.toHomUnits
    ((g : _ →* R).comp (MonoidAlgebra.of ℤ (Multiplicative κ))))
  left_inv _ := HomModule.ext fun _ ↦ Additive.toMul.injective (Units.ext
    ((MonoidHom.coe_toHomUnits _ _).trans (MonoidAlgebra.lift_of _ _)))
  right_inv _ := MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun _ ↦
    MonoidAlgebra.lift_of _ _)

theorem unitEquiv_map {R S : CommRingCat.{u}} (f : R ⟶ S) (x : HomModule κ (Additive Rˣ)) :
    unitEquiv κ S ((unitFunctor κ).map f x) = f.hom.comp (unitEquiv κ R x) :=
  MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun a ↦
    (MonoidAlgebra.lift_of _ _).trans (congrArg f.hom (MonoidAlgebra.lift_of
      ((Units.coeHom R).comp (AddMonoidHom.toMultiplicativeLeft (x : κ →+ Additive Rˣ))) a)).symm)

/-- The additive maps from `κ` to the units of the functions on a scheme are the morphisms to the
spectrum of the group ring of `κ`. -/
def unitIso : Scheme.Γ ⋙ unitFunctor κ ⋙ forget _ ≅
    yoneda.obj (Spec (.of (MonoidAlgebra ℤ (Multiplicative κ)))) :=
  NatIso.ofComponents (fun U ↦ Equiv.toIso ((unitEquiv κ Γ(U.unop, ⊤)).trans
    ((ConcreteCategory.homEquiv.symm.trans (opEquiv _ _).symm).trans
      (ΓSpec.adjunction.homEquiv U.unop (op (.of (MonoidAlgebra ℤ (Multiplicative κ))))))))
    fun {U V} f ↦ by
      ext x
      refine Eq.trans ?_ (ΓSpec.adjunction.homEquiv_naturality_left f.unop _)
      refine congrArg (ΓSpec.adjunction.homEquiv _ _) (Quiver.Hom.unop_inj (CommRingCat.hom_ext ?_))
      exact unitEquiv_map κ (Scheme.Γ.map f) x

variable (X : Scheme.{u})

/-- The additive maps from `κ` to the units satisfy the sheaf condition for étale covers. -/
theorem isSheaf_unitFunctor : Presheaf.IsSheaf X.smallEtaleTopology
    ((Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ unitFunctor κ) := by
  have : etaleTopology.{u}.Subcanonical := .of_le
    (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)
  refine WebsterWilliamson.isSheaf_of_isSheaf_forget
    ((isSheaf_iff_isSheaf_of_type _ _).1 ?_)
  exact (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (Etale.forget X ⋙ Over.forget X).op
    (unitIso κ))).2 ((Etale.forget X ⋙ Over.forget X).op_comp_isSheaf X.smallEtaleTopology
      etaleTopology ⟨_, (isSheaf_iff_isSheaf_of_type _ _).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩)

/-- The étale sheaf of the additive maps from `κ` to the units. -/
def unitSheaf : EtaleSheaf κ X := ⟨_, isSheaf_unitFunctor κ X⟩

end EtaleDuality
