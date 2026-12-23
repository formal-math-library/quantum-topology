import Canon.AlgebraicTopology.FactorizationHomology.HarishChandra
import Canon.Lemmas.ComplementaryLemmas.CoendAlgebra.HalfBraiding
import Canon.Lemmas.Checks.CoendAlgebra.FieldGoal
import Canon.Lemmas.CoendAlgebra.CrossedCharacter

/-!
# Tests for the field goal transform of the coend algebra

In a closed braided category the transform exists and is unique, and the coend algebra is
commutative along it. The crossed sets of a group are an example in which the braiding is not
symmetric.
-/

namespace ComplementaryLemmas.HarishChandraSanity

open CategoryTheory MonoidalCategory BraidedCategory MonObj

variable {C : Type*} [Category C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C] (F : CoendAlgebra C)

/-- The condition on `τ_V` is that it be the library's field goal on every component. -/
theorem isTauTransform_iff_fieldGoal (V : C) (τ : V ⊗ F.X ⟶ F.X ⊗ V) :
    F.IsTauTransform V τ ↔
      ∀ (X : C) [HasRightDual X], V ◁ F.ι X ≫ τ = fieldGoal V X ≫ F.ι X ▷ V := by
  simp only [CoendAlgebra.IsTauTransform, fieldGoal, Category.assoc]

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **In a closed braided category the field goal transform exists.** -/
theorem nonempty_tauTransform : Nonempty F.TauTransform := by
  obtain ⟨b, hb, -⟩ := CoendHalfBraiding.existsUnique_halfBraiding F
  exact ⟨⟨b, fun V => (isTauTransform_iff_fieldGoal F V _).2 (hb V),
    CoendHalfBraiding.one_central hb, CoendHalfBraiding.mul_central hb⟩⟩

/-- In a closed braided category there is only one field goal transform. -/
theorem subsingleton_tauTransform : Subsingleton F.TauTransform := by
  refine ⟨fun τ σ => ?_⟩
  have h := (CoendHalfBraiding.existsUnique_halfBraiding F).unique
    (fun V => (isTauTransform_iff_fieldGoal F V _).1 (τ.isTau V))
    (fun V => (isTauTransform_iff_fieldGoal F V _).1 (σ.isTau V))
  cases τ
  cases σ
  cases h
  rfl

/-- The coend algebra is commutative along the transform: the second of two factors may pass to the
left of the first. -/
theorem inv_comp_mul (τ : F.TauTransform) : (τ.halfBraiding.β F.X).inv ≫ μ[F.X] = μ[F.X] := by
  refine F.whiskerLeft_hom_ext F.X fun V _ => ?_
  rw [reassoc_of% (isTauTransform_iff_fieldGoal F F.X _).1 (τ.isTau F.X) V]
  have h : F.X ◁ (F.ι V ≫ 𝟙 F.X) ≫ μ[F.X] =
      fieldGoal F.X V ≫ (F.ι V ≫ 𝟙 F.X) ▷ F.X ≫ μ[F.X] :=
    (Checks.CoendCommutative.isQuantumMomentMap_id F).2.2 V
  rw [Category.comp_id] at h
  exact h.symm

end Braided

/-- The crossed sets of a group have a field goal transform. -/
theorem nonempty_tauTransform_crossed {G : Type} [Group G] :
    Nonempty (MomentMapModels.crossedCoend G).TauTransform :=
  nonempty_tauTransform _

/-- The braiding of the crossed sets of a group with an element `s ≠ 1` is not symmetric. -/
theorem crossed_not_symmetric {G : Type} [Group G] {s : G} (hs : s ≠ 1) :
    (β_ (CrossedRel.orbit s) (CrossedRel.orbit 1)).hom ≫ (β_ _ _).hom ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (fun f => CrossedRel.Hom.rel f ((1, 1) : G × G) ((1, 1) : G × G)) h
  exact hs (by simpa [CrossedRel.rel_comp, CrossedRel.rel_braiding_hom] using h')

/-- In a symmetric category the transform at `V` is the braiding of `V` with the coend. -/
theorem isTauTransform_braiding [SymmetricCategory C] (F : CoendAlgebra C) (V : C) :
    F.IsTauTransform V (β_ V F.X).hom := fun X _ => by
  rw [braiding_naturality_right, braiding_tensor_right_hom,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding]
  simp only [Category.assoc]

end ComplementaryLemmas.HarishChandraSanity
