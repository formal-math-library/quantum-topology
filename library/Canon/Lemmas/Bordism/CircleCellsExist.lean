/-
The cells of the circle pseudomonoid exist in the bordism bicategory.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CircleWitnesses
import Canon.Lemmas.Bordism.MonoidalCells

/-!
# Cells of the circle exist

In the bordism bicategory of dimensions one, two and three, every pair of pants and every disc
with standard models, on the circle, are completed by 2-cells to cells of the circle: the
associator, the two unitors and the braiding are supplied by the diffeomorphisms of the axial
models.  The choice of the models and of the bordisms behind them does not matter for this.

## Main results

* `BordismB.BordismBicat.exists_isCircleCells`: the cells exist for every standard model.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace BordismB

variable {A' T T₁ T₂ T₃ : ClosedOrientedManifold 1} {W : BordismB T A'} {ι : W.carrier → ℂ}
  {σ : W.carrier → W.carrier} {E : ClosedOrientedManifold 1} {D : BordismB E A'}
  {κ : D.carrier → ℂ} {δ : D.carrier → D.carrier} {C : BordismB A' A'}

/-- The associator class, for manifolds that are only equal to disjoint unions of circles and
bordisms that are only equal to disjoint unions. -/
theorem exists_associator_class (hW : IsPantsModel W ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (hC : ∃ c, IsProduct C id c) (hT : T = A'.sum A') (h₁ : T₁ = T.sum A')
    (h₂ : T₂ = A'.sum T) {R : BordismB T₁ T₂}
    (hR : IsProductOver R (Equiv.sumAssoc A'.carrier A'.carrier A'.carrier)) {P : BordismB T₁ T}
    {il : W.carrier → P.carrier} {ir : C.carrier → P.carrier}
    (hP : HEq P (W.sum C) ∧ HEq il (Sum.inl : W.carrier → W.carrier ⊕ C.carrier) ∧
      HEq ir (Sum.inr : C.carrier → W.carrier ⊕ C.carrier))
    {Q : BordismB T₂ T} {kl : C.carrier → Q.carrier} {kr : W.carrier → Q.carrier}
    (hQ : HEq Q (C.sum W) ∧ HEq kl (Sum.inl : C.carrier → C.carrier ⊕ W.carrier) ∧
      HEq kr (Sum.inr : W.carrier → C.carrier ⊕ W.carrier))
    {X : BordismB T₁ A'} {i₁ : P.carrier → X.carrier} {i₂ : W.carrier → X.carrier}
    (hX : IsGluing P W X i₁ i₂) {Y : BordismB T₂ A'} {k₁ : Q.carrier → Y.carrier}
    {k₂ : W.carrier → Y.carrier} (hY : IsGluing Q W Y k₁ k₂) {Z : BordismB T₁ A'}
    {l₁ : R.carrier → Z.carrier} {l₂ : Y.carrier → Z.carrier} (hZ : IsGluing R Y Z l₁ l₂) :
    ∃ a : TwoBordism.Class X Z, a.IsAssociatorClass σ i₁ i₂ il ir l₁ l₂ k₁ k₂ kl kr := by
  obtain ⟨-, rfl, W₀, ι₀, hst, hWW, hιι⟩ := hW
  subst hT h₁ h₂
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨hP, hil, hir⟩ := hP
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hil
  obtain rfl := eq_of_heq hir
  obtain ⟨hQ, hkl, hkr⟩ := hQ
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hkl
  obtain rfl := eq_of_heq hkr
  obtain ⟨c, hc⟩ := hC
  obtain ⟨f, ca, hf, hRp⟩ := hR
  obtain rfl := eq_of_heq hf
  obtain ⟨a, τ, τ', h, hτ, hτ', -⟩ := exists_isEquivariant_associator hst hσ hc hRp hX hY hZ
  exact ⟨a, τ, τ', h, hτ, hτ'⟩

/-- The class of the left unitor. -/
theorem exists_leftUnitor_class (hW : IsPantsModel W ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (hD : IsDiscModel D κ) (hδ : ∀ p, κ (δ p) = conj (κ p))
    (hC : ∃ c, IsProduct C id c) (hT : T = A'.sum A') (h₁ : T₁ = E.sum A')
    {L : BordismB T₁ A'}
    (hL : IsProductOver L (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier A'.carrier))
    {P : BordismB T₁ T} {il : D.carrier → P.carrier} {ir : C.carrier → P.carrier}
    (hP : HEq P (D.sum C) ∧ HEq il (Sum.inl : D.carrier → D.carrier ⊕ C.carrier) ∧
      HEq ir (Sum.inr : C.carrier → D.carrier ⊕ C.carrier))
    {X : BordismB T₁ A'} {i₁ : P.carrier → X.carrier} {i₂ : W.carrier → X.carrier}
    (hX : IsGluing P W X i₁ i₂) :
    ∃ a : TwoBordism.Class X L, a.IsUnitorClass σ δ i₁ i₂ il ir := by
  obtain ⟨-, rfl, W₀, ι₀, hst, hWW, hιι⟩ := hW
  obtain ⟨rfl, -, D₀, κ₀, hsd, hDD, hκκ⟩ := hD
  subst hT h₁
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  obtain ⟨hP, hil, hir⟩ := hP
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hil
  obtain rfl := eq_of_heq hir
  obtain ⟨c, hc⟩ := hC
  obtain ⟨f, cl, hf, hLp⟩ := hL
  obtain rfl := eq_of_heq hf
  obtain ⟨a, τ, τ', h, hτ, hτ', -⟩ := exists_isEquivariant_leftUnitor hst hσ hsd hδ hc hLp hX
  exact ⟨a, τ, τ', h, hτ, hτ'⟩

/-- The class of the right unitor. -/
theorem exists_rightUnitor_class (hW : IsPantsModel W ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (hD : IsDiscModel D κ) (hδ : ∀ p, κ (δ p) = conj (κ p))
    (hC : ∃ c, IsProduct C id c) (hT : T = A'.sum A') (h₁ : T₁ = A'.sum E)
    {L : BordismB T₁ A'}
    (hL : IsProductOver L (Equiv.sumEmpty A'.carrier (ClosedOrientedManifold.empty 1).carrier))
    {P : BordismB T₁ T} {il : C.carrier → P.carrier} {ir : D.carrier → P.carrier}
    (hP : HEq P (C.sum D) ∧ HEq il (Sum.inl : C.carrier → C.carrier ⊕ D.carrier) ∧
      HEq ir (Sum.inr : D.carrier → C.carrier ⊕ D.carrier))
    {X : BordismB T₁ A'} {i₁ : P.carrier → X.carrier} {i₂ : W.carrier → X.carrier}
    (hX : IsGluing P W X i₁ i₂) :
    ∃ a : TwoBordism.Class X L, a.IsUnitorClass σ δ i₁ i₂ ir il := by
  obtain ⟨-, rfl, W₀, ι₀, hst, hWW, hιι⟩ := hW
  obtain ⟨rfl, -, D₀, κ₀, hsd, hDD, hκκ⟩ := hD
  subst hT h₁
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  obtain ⟨hP, hil, hir⟩ := hP
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hil
  obtain rfl := eq_of_heq hir
  obtain ⟨c, hc⟩ := hC
  obtain ⟨f, cl, hf, hLp⟩ := hL
  obtain rfl := eq_of_heq hf
  obtain ⟨a, τ, τ', h, hτ, hτ', -⟩ := exists_isEquivariant_rightUnitor hst hσ hsd hδ hc hLp hX
  exact ⟨a, τ, τ', h, hτ, hτ'⟩

/-- The class of the braiding. -/
theorem exists_braiding_class (hW : IsPantsModel W ι) (hT : T = A'.sum A') {B : BordismB T T}
    (hB : IsProductOver B (Equiv.sumComm A'.carrier A'.carrier)) {X : BordismB T A'}
    {j₁ : B.carrier → X.carrier} {j₂ : W.carrier → X.carrier} (hX : IsGluing B W X j₁ j₂) :
    ∃ (a : TwoBordism.Class W X) (f : T.carrier → T.carrier)
      (c : (Set.Icc (0 : ℝ) 1 × T.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ B.carrier)
      (ψ : W.carrier → X.carrier), IsProduct B f c ∧ a.IsMappingCylinder ψ ∧
        IsLegExchange ι W.inCollar f (fun p => j₁ (c p)) j₂ ψ := by
  obtain ⟨-, rfl, W₀, ι₀, hst, hWW, hιι⟩ := hW
  subst hT
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨f, cb, hf, hBp⟩ := hB
  obtain rfl := eq_of_heq hf
  obtain ⟨a, ψ, ha, hl⟩ := exists_isLegExchange hst hBp hX
  exact ⟨a, _, cb, ψ, hBp, ha, hl⟩

/-- The reflection of a standard model of a pair of pants. -/
theorem IsPantsModel.exists_reflection (hW : IsPantsModel W ι) :
    ∃ σ : W.carrier → W.carrier, ∀ p, ι (σ p) = conj (ι p) := by
  obtain ⟨hT, rfl, W₀, ι₀, hst, hWW, hιι⟩ := hW
  subst hT
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  exact hst.isAxialModel.exists_reflection

/-- The reflection of a standard model of a disc. -/
theorem IsDiscModel.exists_reflection (hD : IsDiscModel D κ) :
    ∃ δ : D.carrier → D.carrier, ∀ p, κ (δ p) = conj (κ p) := by
  obtain ⟨rfl, rfl, D₀, κ₀, hsd, hDD, hκκ⟩ := hD
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  exact (hsd.isAxialModel (fun y => isEmptyElim y) (fun y => isEmptyElim y) 0).exists_reflection

namespace BordismBicat

/-- **The cells of the circle exist**: in the bordism bicategory every pair of pants `m` and disc
`u` with standard models and every Dehn twist of the identity are completed by an associator,
two unitors and a braiding to cells of the circle. -/
theorem exists_isCircleCells {A : (BordismBicat 1).carrier}
    {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A} {ι : m.carrier → ℂ}
    (hm : IsPantsModel m ι) {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A}
    {κ : u.carrier → ℂ} (hu : IsDiscModel u κ) {θ : 𝟙 A ⟶ 𝟙 A}
    (hθ : θ.IsDehnTwist) :
    ∃ α l r β, (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α l r β θ := by
  obtain ⟨σ, hσ⟩ := hm.exists_reflection
  obtain ⟨δ, hδ⟩ := hu.exists_reflection
  obtain ⟨a, ha⟩ := exists_associator_class hm hσ ((BordismBicat.monoidalCells 1).hom_id A)
    ((BordismBicat.monoidalCells 1).obj_tensor A A) ((BordismBicat.monoidalCells 1).obj_tensor _ A)
        ((BordismBicat.monoidalCells 1).obj_tensor A _)
        ((BordismBicat.monoidalCells 1).hom_assoc A A A).1
    ((BordismBicat.monoidalCells 1).hom_tensor m (𝟙 A))
        ((BordismBicat.monoidalCells 1).hom_tensor (𝟙 A) m)
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.tensorHom m (𝟙 A)) m)
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.tensorHom (𝟙 A) m) m)
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.assocApp A A A)
      ((BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m))
  obtain ⟨b, hb⟩ := exists_leftUnitor_class hm hσ hu hδ ((BordismBicat.monoidalCells 1).hom_id A)
    ((BordismBicat.monoidalCells 1).obj_tensor A A) ((BordismBicat.monoidalCells 1).obj_tensor _ A)
        ((BordismBicat.monoidalCells 1).hom_leftUnitor A).1
        ((BordismBicat.monoidalCells 1).hom_tensor u (𝟙 A))
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.tensorHom u (𝟙 A)) m)
  obtain ⟨e, he⟩ := exists_rightUnitor_class hm hσ hu hδ ((BordismBicat.monoidalCells 1).hom_id A)
    ((BordismBicat.monoidalCells 1).obj_tensor A A) ((BordismBicat.monoidalCells 1).obj_tensor A _)
        ((BordismBicat.monoidalCells 1).hom_rightUnitor A).1
        ((BordismBicat.monoidalCells 1).hom_tensor (𝟙 A) u)
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.tensorHom (𝟙 A) u) m)
  obtain ⟨g, f, c, ψ, hf, hg, hψ⟩ := exists_braiding_class hm
      ((BordismBicat.monoidalCells 1).obj_tensor A A)
    ((BordismBicat.monoidalCells 1).hom_braiding A A).1
        ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).symmetric.braiding.bApp A A) m)
  exact ⟨a, b, e, g, hm, hu, σ, δ, hσ, hδ, ha, hb, he, ⟨f, c, ψ, hf, hg, hψ⟩, hθ⟩

end BordismBicat

end BordismB
