import Canon.AlgebraicGeometry.FarguesFontaine.SpectralAction.WeilTensorFunctor

/-!
# Characters of the powers of a constant group functor

* `ComplementaryLemmas.LParameter.character χ`: the representation on `Λ` of the power `Γ^I` of a constant
  group functor through a homomorphism `χ` from `Γ^I` to `Λ`.
* `ComplementaryLemmas.LParameter.familyAct_character`: a family `g` acts by the scalar `χ(g)`.
* `ComplementaryLemmas.LParameter.characterUnit`: a character that is trivial on the diagonal gives a
  representation of `Γ^I` whose restriction to the diagonal is trivial.
-/

universe u

open CategoryTheory MonoidalCategory Published2.GroupFunctor TensorProduct

noncomputable section

namespace ComplementaryLemmas.LParameter

variable {Λ : Type u} [CommRing Λ] {Γ : Type u} [Group Γ] {I : Type}

/-- The representation on `Λ` of the power `Γ^I` of a constant group functor through a character. -/
def character (χ : (I → Γ) →* Λ) :
    FinRep (power ((Functor.const (CommAlgCat.{u} Λ)).obj (GrpCat.of Γ)) I) where
  obj := ⟨Λ, representationOfEnd
    (G := power ((Functor.const (CommAlgCat.{u} Λ)).obj (GrpCat.of Γ)) I)
    (fun A => ((Module.toModuleEnd A (S := A) (A ⊗[Λ] Λ)).toMonoidHom.comp
      (algebraMap Λ A).toMonoidHom).comp χ) fun {A B} h (g : I → Γ) v => by
        change algebraMap Λ B (χ g) • ((1 : B) ⊗ₜ[Λ] v) =
          h.hom.toLinearMap.rTensor Λ (algebraMap Λ A (χ g) • ((1 : A) ⊗ₜ[Λ] v))
        rw [smul_tmul', smul_tmul', LinearMap.rTensor_tmul, smul_eq_mul, smul_eq_mul, mul_one,
          mul_one, AlgHom.toLinearMap_apply, AlgHom.commutes]⟩
  property := ⟨(inferInstance : Module.Finite Λ Λ), (inferInstance : Module.Projective Λ Λ)⟩

theorem familyAct_character (χ : (I → Γ) →* Λ) (A : CommAlgCat.{u} Λ) (g : I → Γ) (v : A ⊗[Λ] Λ) :
    familyAct (character χ) A g v = algebraMap Λ A (χ g) • v :=
  rfl

/-- The trivial representation of `Γ` is the restriction to the diagonal of a character of `Γ^I`
that is trivial on the diagonal. -/
def characterUnit (χ : (I → Γ) →* Λ) (h : ∀ g : Γ, χ (fun _ => g) = 1) :
    𝟙_ (FinRep ((Functor.const (CommAlgCat.{u} Λ)).obj (GrpCat.of Γ))) ≅
      (FinRep.restrict (diagonal (𝟙 _) I)).obj (character χ) :=
  (finiteProjective _).isoMk (Rep.isoOfLinearEquiv (LinearEquiv.refl Λ Λ) fun A (g : Γ) =>
    comp_refl_baseChange (R := A) (V := Λ) (a := familyAct (character χ) A fun _ => g) (b := 1)
      (LinearMap.ext fun v => (congrArg (algebraMap Λ A · • v) (h g)).trans
        ((congrArg (· • v) (map_one (algebraMap Λ A))).trans (one_smul A v))))

end ComplementaryLemmas.LParameter
