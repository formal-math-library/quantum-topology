import Canon.AlgebraicTopology.Spectrum.Thom.Units.Setting.Adjoint

universe u v w w'

namespace CoordinateFree

open CategoryTheory Limits HomotopicalAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- A spectrum whose every level is a point is `(−1)`-connected. -/
theorem Spectrum.connective_of_subsingleton (X : Spectrum.{u, v} A)
    (hX : ∀ V, Subsingleton (X.obj.space V)) : Spectrum.connective A X := by
  intro n V h _
  have := hX V
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn'
  induction b using Quotient.inductionOn'
  exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)

/-- The identity of a `(−1)`-connected spectrum is a weak equivalence. -/
theorem Spectrum.connectiveWeakEquivalences_id
    (X : (Spectrum.connective.{u, v} A).FullSubcategory) :
    Spectrum.connectiveWeakEquivalences A (𝟙 X) := by
  intro V k x
  refine ⟨fun a b hab => ?_, fun b => ⟨b, ?_⟩⟩
  · induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    exact hab
  · induction b using Quotient.inductionOn'
    rfl

/-- The class of the point-set counit has the counit's universal property: every map
`Σ^∞_+Ω^∞X → R` in `ho(𝒜)` is `Σ^∞_+Ω^∞f` of its adjunct `f : X → gl₁R`, followed by the
comparison `Σ^∞_+Ω^∞gl₁R → sigmaInfty(gl₁R)` and the class of `ε`. -/
theorem AdjointUnitsSetting.homEquiv_symm_eq {𝒜 : Type w} [Category.{w'} 𝒜] [ModelCategory 𝒜]
    (𝒮 : AdjointUnitsSetting.{u, v} A 𝒜) {X : (Spectrum.connectiveWeakEquivalences A).Localization}
    (f : X ⟶ (Spectrum.connectiveWeakEquivalences A).Q.obj
      ⟨𝒮.gl1.obj (⊥_ 𝒜), 𝒮.gl1_connective _⟩) :
    (𝒮.adj.homEquiv X ((weakEquivalences 𝒜).Q.obj (⊥_ 𝒜))).symm f =
      𝒮.hoSigmaInfty.map f ≫ 𝒮.toSigmaInfty.app ⟨𝒮.gl1.obj (⊥_ 𝒜), 𝒮.gl1_connective _⟩ ≫
        (weakEquivalences 𝒜).Q.map 𝒮.counit := by
  rw [𝒮.counit_eq]
  exact 𝒮.adj.homEquiv_counit X ((weakEquivalences 𝒜).Q.obj (⊥_ 𝒜)) f

end CoordinateFree
