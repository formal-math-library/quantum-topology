import Canon.AlgebraicTopology.TQFT.FiniteGauge.ModularFunctor

open CategoryTheory PrincipalBundle DijkgraafWitten

noncomputable section

namespace ModularFunctorWidening.AuxiliaryInfiniteGroup

section Helpers

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- An equivariant homeomorphism of total spaces over the base is an isomorphism. -/
def isoOfHomeomorph {X : Type} [TopologicalSpace X] {P Q : PrincipalBundle.{0} Γ X}
    (φ : P.E ≃ₜ Q.E) (hproj : ∀ p, Q.proj (φ p) = P.proj p)
    (hsmul : ∀ (g : Γᵐᵒᵖ) p, φ (g • p) = g • φ p) : P ≅ Q where
  hom := Hom.mk ⟨φ, φ.continuous⟩ hproj hsmul
  inv := Hom.mk ⟨φ.symm, φ.symm.continuous⟩
    (fun q => (hproj (φ.symm q)).symm.trans (congrArg Q.proj (φ.apply_symm_apply q)))
    (fun g q => φ.injective (by
      change φ (φ.symm (g • q)) = φ (g • φ.symm q)
      rw [hsmul, φ.apply_symm_apply, φ.apply_symm_apply]))
  hom_inv_id := Hom.ext (ContinuousMap.ext fun p => φ.symm_apply_apply p)
  inv_hom_id := Hom.ext (ContinuousMap.ext fun q => φ.apply_symm_apply q)

/-- Principal bundles over an empty base are all isomorphic. -/
def isoOfIsEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] (P Q : PrincipalBundle.{0} Γ X) :
    P ≅ Q :=
  haveI : IsEmpty P.E := ⟨fun p => isEmptyElim (P.proj p)⟩
  haveI : IsEmpty Q.E := ⟨fun q => isEmptyElim (Q.proj q)⟩
  isoOfHomeomorph (Homeomorph.empty) (fun p => isEmptyElim p) (fun _ p => isEmptyElim p)

variable (Γ) in
/-- The principal bundle over an empty base with total space the base. -/
def ofIsEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] : PrincipalBundle.{0} Γ X :=
  letI : MulAction Γᵐᵒᵖ X :=
    { smul _ p := p
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  haveI : ContinuousSMul Γᵐᵒᵖ X := ⟨continuous_snd⟩
  { E := X
    proj := id
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun b => isEmptyElim b }

/-- Over an empty base, `BunΓ` has exactly one isomorphism class. -/
instance uniqueIsoClassesOfIsEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] :
    Unique (Quotient (isIsomorphicSetoid (Bun Γ X))) where
  default := Quotient.mk _ ⟨ofIsEmpty Γ X⟩
  uniq c := Quotient.inductionOn c fun P =>
    Quotient.sound ⟨asIso (⟨isoOfIsEmpty P.of (ofIsEmpty Γ X)⟩ : P ⟶ ⟨ofIsEmpty Γ X⟩)⟩

end Helpers

/-- The trivial metrized line `ℂ`. -/
def trivialLine : MetrizedLine.{0} where
  carrier := ℂ
  finrank_eq_one := Module.finrank_self ℂ

/-- The constant functor at the trivial line. -/
abbrev trivialLineFunctor (C : Type*) [Category C] : C ⥤ MetrizedLine.{0} :=
  (Functor.const C).obj trivialLine

/-- The assumption that the declaration drops, negated at the same instance: the gauge group `ℤ` is
not finite.
Catalogue: qt-con-auxiliary-1-1-dimensional-field-theory-from-the-2-1-dimensio. -/
theorem not_finite_multiplicative_int : ¬Finite (Multiplicative ℤ) :=
  not_finite_iff_infinite.2
    (Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective)

end ModularFunctorWidening.AuxiliaryInfiniteGroup
