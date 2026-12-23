import Canon.Bridge.Proofs.DrinfeldCategory.Coherence

/-!
# The functor to weight representations is braided

With the Drinfeld category of twice the Casimir tensor on the formal representations and that of
twice the form on weight representations, the functor between them is braided monoidal.

## Main results

* `Bridge.FormalRep.IsGroupMatch.nonempty_braided_toWeightFunctor`
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup
open scoped MonoidalCategory TensorProduct Matrix.Norms.L2Operator

namespace Bridge.FormalRep

attribute [local instance 100] LieRing.ofAssociativeRing

section Core

variable {C E : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [Category E]
  [MonoidalCategory E] [BraidedCategory E]

/-- A functor with comparison isomorphisms that carry every operation of one braided monoidal
category to the other is braided. -/
theorem nonempty_braided (F : C ⥤ E) (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (ε : 𝟙_ E ≅ F.obj (𝟙_ C))
    (hleft : ∀ (U : C) {V W : C} (f : V ⟶ W),
      F.map (U ◁ f) = (μ U V).inv ≫ (F.obj U ◁ F.map f) ≫ (μ U W).hom)
    (hright : ∀ {V W : C} (f : V ⟶ W) (U : C),
      F.map (f ▷ U) = (μ V U).inv ≫ (F.map f ▷ F.obj U) ≫ (μ W U).hom)
    (hassoc : ∀ U V W : C, F.map (α_ U V W).hom =
      ((μ (U ⊗ V) W).inv ≫ ((μ U V).inv ▷ F.obj W)) ≫ (α_ _ _ _).hom ≫
        (F.obj U ◁ (μ V W).hom) ≫ (μ U (V ⊗ W)).hom)
    (hlu : ∀ V : C, F.map (λ_ V).hom =
      ((μ (𝟙_ C) V).inv ≫ (ε.inv ▷ F.obj V)) ≫ (λ_ (F.obj V)).hom)
    (hru : ∀ V : C, F.map (ρ_ V).hom =
      ((μ V (𝟙_ C)).inv ≫ (F.obj V ◁ ε.inv)) ≫ (ρ_ (F.obj V)).hom)
    (hbraid : ∀ V W : C, F.map (β_ V W).hom = (μ V W).inv ≫ (β_ _ _).hom ≫ (μ W V).hom) :
    Nonempty F.Braided :=
  let core : F.CoreMonoidal :=
    { εIso := ε
      μIso := μ
      μIso_hom_natural_left := fun _ _ => by simp [hright]
      μIso_hom_natural_right := fun _ _ => by simp [hleft]
      associativity := fun _ _ _ => by simp [hassoc]
      left_unitality := fun _ => by simp [hlu]
      right_unitality := fun _ => by simp [hru] }
  ⟨{ core.toMonoidal with
      braided := fun V W => by
        change (μ V W).hom ≫ F.map _ = _ ≫ (μ W V).hom
        simp [hbraid] }⟩

end Core

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {I : Type} [DecidableEq I] {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- **The functor is braided.** For the Drinfeld category of twice the Casimir tensor and that of
twice the form, the functor from formal representations to weight representations is braided. -/
theorem IsGroupMatch.nonempty_braided_toWeightFunctor (h : IsGroupMatch G T κ R B φ Ψ)
    (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X))
    (M' : MonoidalCategory (IsFormalRep G).FullSubcategory)
    (b' : @BraidedCategory (IsFormalRep G).FullSubcategory _ M')
    (hD : @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _
      (2 • LieAlgebra.casimirTensor κ)
      (LieAlgebra.kzAssociator (lieAlgebra G) (2 • LieAlgebra.casimirTensor κ)) M' b')
    (M : MonoidalCategory (Canon.WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)))
    (b : @BraidedCategory (Canon.WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) _ M)
    (hM : Canon.WeightRepresentation.IsDrinfeldCategory ((2 : ℂ) • B)
      Canon.FiniteType.kzSeries M b) :
    Nonempty (@Functor.Braided _ _ M' b' _ _ M b (h.toWeightFunctor hw)) := by
  obtain ⟨hΦ, _, _, hs', hb'⟩ := hD
  obtain ⟨-, α, c, hs, hb, hα, hc⟩ := hM
  have e2 : (2 : ℕ) • LieAlgebra.casimirTensor κ = (2 : ℂ) • LieAlgebra.casimirTensor κ :=
    (Nat.cast_smul_eq_nsmul ℂ 2 _).symm
  have ht := hΦ.symmInvariant.2
  rw [e2] at hs' hb' ht
  obtain @⟨S', g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀⟩ := M'
  cases hs'
  obtain @⟨S, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀⟩ := M
  cases hs
  let _ : MonoidalCategory (IsFormalRep G).FullSubcategory :=
    @MonoidalCategory.mk _ _ (TopologicallyFreeLieModule.IsDrinfeldCategory.monoidalStruct (isFormalRep_unit G)
      (isFormalRep_tensorObj G)
      (LieAlgebra.kzAssociator (lieAlgebra G) ((2 : ℂ) • LieAlgebra.casimirTensor κ)))
      g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀
  let _ : BraidedCategory (IsFormalRep G).FullSubcategory := b'
  let _ : MonoidalCategory (Canon.WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) :=
    @MonoidalCategory.mk _ _ (Canon.WeightRepresentation.tensorStruct R 1 α)
      k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀
  let _ : BraidedCategory (Canon.WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) := b
  exact nonempty_braided (h.toWeightFunctor hw) (h.tensorIso hw) (h.unitIso hw)
    (fun U _ _ f => h.map_lTensorHom hw U f) (fun f U => h.map_rTensorHom hw f U)
    (fun U V W => h.map_associator hw two_ne_zero ht U V W _ (hα _ _ _))
    (h.map_leftUnitor hw) (h.map_rightUnitor hw)
    (fun V W => (congrArg (h.toWeightFunctor hw).map (eq_of_heq (hb' V W))).trans
      ((h.map_braiding hw two_ne_zero ht V W _ (hc _ _)).trans
        (congrArg (fun u => (h.tensorIso hw V W).inv ≫ u ≫ (h.tensorIso hw W V).hom)
          (congrArg Iso.hom (eq_of_heq (hb ((h.toWeightFunctor hw).obj V)
            ((h.toWeightFunctor hw).obj W)))).symm)))

end Bridge.FormalRep

end
