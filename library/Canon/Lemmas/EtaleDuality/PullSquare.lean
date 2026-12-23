import Canon.Lemmas.Algebra.Homology.DerivedCategory.ConjugateComp
import Canon.Lemmas.CategoryTheory.UniversalArrowExchange
import Canon.Lemmas.EtaleDuality.BaseChange
import Canon.Lemmas.EtaleDuality.Tensor.Pull
import Canon.Lemmas.Homology.DerivedBaseChange

/-!
# Universal arrows to inverse images restrict

Consider a commutative square of schemes whose base change maps are isomorphisms. We show that the
inverse image of a universal arrow from a complex of étale sheaves to an inverse image is universal.

## Main results

* `EtaleDuality.EtaleComplex.pullComp_eq`: the isomorphism between the inverse image of complexes
  along a composition and the composition of the inverse images is the one of sheaves.
* `EtaleDuality.EtaleComplex.isUniversalArrowTo_map`: inverse images of universal arrows.
* `EtaleDuality.bijective_map_comp_squareIso`: the same in the unbounded derived category.
-/

universe u

open CategoryTheory AlgebraicGeometry StatementNotions.WebsterWilliamson

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {T T' V Y : Scheme.{u}} {j' : T' ⟶ T} {f : T ⟶ Y} {f' : T' ⟶ V}
  {j : V ⟶ Y}

/-- The isomorphism of the inverse images of sheaves along the two sides of a square is given by the
diagonal. -/
theorem EtaleSheaf.pullSquareIso_eq (w : j' ≫ f = f' ≫ j) :
    pullSquareIso κ w = (pullComp rfl).symm ≪≫ pullComp w :=
  Iso.ext (conjugateEquiv_symm_comp ((pullPushAdj κ f).comp (pullPushAdj κ j'))
    (pullPushAdj κ (f' ≫ j)) ((pullPushAdj κ j).comp (pullPushAdj κ f')) (pushComp w).hom
      (pushComp rfl).inv).symm

namespace EtaleComplex

/-- The inverse image of complexes along a composition is the composition of the inverse images as
for sheaves. -/
theorem pullComp_eq {k : T' ⟶ Y} (w : j' ≫ f = k) : pullComp (κ := κ) w =
    (derivedPlusCompIso (EtaleSheaf.pullComp (κ := κ) w).symm).symm :=
  (Equiv.symm_apply_eq _).2
    (conjugateIsoEquiv_derivedPlusCompIso (Equiv.apply_symm_apply _ _)).symm

/-- The isomorphism of the direct images of complexes along the two sides of a square is given by
the diagonal. -/
theorem pushSquareIso_eq {k : T' ⟶ Y} (w : j' ≫ f = k) (w' : f' ≫ j = k) :
    pushSquareIso (κ := κ) (w.trans w'.symm) = pushComp w ≪≫ (pushComp w').symm := by
  subst w'
  rfl

/-- The inverse image of a universal arrow is universal if the base change maps are isomorphisms. -/
theorem isUniversalArrowTo_map (w : j' ≫ f = f' ≫ j)
    [h : ∀ Z : EtaleComplex κ V, IsIso ((baseChange w.symm).app Z)] {K : EtaleComplex κ T}
    {P : EtaleComplex κ Y} {η : K ⟶ (pull κ f).obj P} (hη : (pull κ f).IsUniversalArrowTo η) :
    (pull κ f').IsUniversalArrowTo
      ((pull κ j').map η ≫ (pullComp w).inv.app P ≫ (pullComp rfl).hom.app P) := by
  let β : TwoSquare (push κ j) (pull κ f') (pull κ f) (push κ j') :=
    .mk _ _ _ _ (baseChange w.symm)
  have : ∀ Z, IsIso (β.app Z) := h
  have h₁ := hη.map_of_mate (pullPushAdj κ j) (pullPushAdj κ j') β
  have h₂ : (mateEquiv (pullPushAdj κ j) (pullPushAdj κ j')).symm β =
      .mk _ _ _ _ ((pullComp w).inv ≫ (pullComp rfl).hom) := by
    refine (iterated_mateEquiv_conjugateEquiv_symm _ _ _ _ _).trans
      (congrArg (TwoSquare.mk _ _ _ _) ?_)
    have h₀ : pushSquareIso (κ := κ) w.symm = pushComp rfl ≪≫ (pushComp w).symm :=
      pushSquareIso_eq rfl w
    change (conjugateEquiv ((pullPushAdj κ j).comp (pullPushAdj κ f'))
      ((pullPushAdj κ f).comp (pullPushAdj κ j'))).symm (pushSquareIso w.symm).hom = _
    rw [h₀]
    exact (conjugateEquiv_symm_comp ((pullPushAdj κ j).comp (pullPushAdj κ f'))
      (pullPushAdj κ (f' ≫ j)) ((pullPushAdj κ f).comp (pullPushAdj κ j')) (pushComp rfl).hom
        (pushComp w).inv).symm
  rw [h₂] at h₁
  exact h₁

end EtaleComplex

/-- The inverse image of a universal arrow is universal for bounded below complexes if the base
change maps are isomorphisms. -/
theorem bijective_map_comp_squareIso (w : j' ≫ f = f' ≫ j)
    [∀ Z : EtaleComplex κ V, IsIso ((EtaleComplex.baseChange w.symm).app Z)]
    {K : EtaleComplex κ T} {P : EtaleComplex κ Y} {η : K ⟶ (EtaleComplex.pull κ f).obj P}
    (hη : (EtaleComplex.pull κ f).IsUniversalArrowTo η) (Z : EtaleComplex κ V) :
    Function.Bijective fun φ : (EtaleSheaf.pull κ j).mapDerivedCategory.obj P.obj ⟶ Z.obj ↦
      ((EtaleSheaf.pull κ j').mapDerivedCategory.map η.hom ≫
        (DerivedTensor.squareIso (EtaleSheaf.pullSquareIso κ w).symm).hom.app P.obj) ≫
          (EtaleSheaf.pull κ f').mapDerivedCategory.map φ := by
  have h₁ : (EtaleSheaf.pullSquareIso κ w).symm ≪≫ (EtaleSheaf.pullComp rfl).symm =
      (EtaleSheaf.pullComp w).symm := by
    rw [EtaleSheaf.pullSquareIso_eq]
    simp
  have h₂ := EtaleComplex.isUniversalArrowTo_map w hη
  rw [EtaleComplex.pullComp_eq, EtaleComplex.pullComp_eq, ← h₁] at h₂
  exact DerivedTensor.bijective_map_comp_squareIso (EtaleSheaf.pullSquareIso κ w).symm
    (EtaleSheaf.pullComp rfl).symm h₂ Z

end EtaleDuality
