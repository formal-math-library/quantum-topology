import Canon.Lemmas.AGS.CoendExistence
import Canon.Lemmas.AGS.LinkPairing
import Canon.Lemmas.AGS.ModuliEndomorphisms

/-!
# The part of the loop algebra on which the holonomy around the cilium is trivial

In a modular category the loop algebra of the standard graph of genus `g` has a monodromy of the
loop around the cilium, whose quantum characters cut out the algebra of endomorphisms of the
maps from the unit object to the `g`-th tensor power of the coend.

## Main results

* `AGS.coevaluation_comp_twist_sq`: the twist undoes the double braiding on a coevaluation.
* `AGS.exists_boundary_cornerAlgebra`: the boundary monodromy and the algebra that it cuts out.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat

universe w v u v'

namespace AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The square of the twist undoes the double braiding of an object with its dual on the
coevaluation. -/
theorem coevaluation_comp_twist_sq {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (V : C) :
    η_ V (Vᘁ : C) ≫ (θ.hom.app V ≫ θ.hom.app V) ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
      (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C) := by
  obtain ⟨t, ht⟩ : ∃ t : V ⟶ V, t = θ.hom.app V := ⟨θ.hom.app V, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : (Vᘁ : C) ⟶ (Vᘁ : C), t' = θ.hom.app (Vᘁ : C) := ⟨_, rfl⟩
  suffices key : η_ V (Vᘁ : C) ≫ (t ≫ t) ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
      (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C) by
    subst ht
    exact key
  have hn : η_ V (Vᘁ : C) ≫ θ.hom.app (V ⊗ (Vᘁ : C)) = η_ V (Vᘁ : C) := by
    have e := θ.hom.naturality (η_ V (Vᘁ : C))
    simp only [Functor.id_map] at e
    refine e.trans ?_
    rw [h.1.app_unit]
    exact Category.id_comp _
  rw [h.1] at hn
  have hd : rightAdjointMate t = t' := by
    subst ht ht'
    exact h.2 V
  have hc : η_ V (Vᘁ : C) ≫ V ◁ t' = η_ V (Vᘁ : C) ≫ t ▷ (Vᘁ : C) := by
    rw [← hd, coevaluation_comp_rightAdjointMate]
  have hn' : η_ V (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫ (β_ (Vᘁ : C) V).hom ≫
      V ◁ t' ≫ t ▷ (Vᘁ : C) = η_ V (Vᘁ : C) := by
    subst ht ht'
    rw [tensorHom_def'] at hn
    exact hn
  rw [comp_whiskerRight, Category.assoc, ← reassoc_of% hc]
  conv_rhs => rw [← hn']
  simp only [braiding_naturality_left_assoc, braiding_naturality_right_assoc,
    braiding_naturality_right]

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]

/-- The loop around the cilium in a modular category, its quantum characters and the part of the
invariant elements on which its holonomy is trivial. -/
theorem exists_boundary_cornerAlgebra {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) (F : CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (g : ℕ) {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍]
    (ψ : (𝟙_ C ⟶ GluingPattern.tensorPow F.X g) ≃ₗ[k] 𝕍) :
    ∃ M : Monodromy (graphAlgebra F g).X, IsBoundaryMonodromy κ F g 0 M ∧
      (∀ (a : TensorCat.SimpleClass C) x,
        invariantMul (quantumCharacter κ M a.out) x =
          invariantMul x (quantumCharacter κ M a.out)) ∧
      (∀ a b : TensorCat.SimpleClass C,
        invariantMul (quantumCharacter κ M a.out) (quantumCharacter κ M b.out) =
          ∑ᶠ c : TensorCat.SimpleClass C,
            (fusionCoeff k a.out b.out c.out : k) • quantumCharacter κ M c.out) ∧
      (∀ a : TensorCat.SimpleClass C,
        invariantMul (quantumCharacter κ M a.out) (flatnessProjection k κ M) =
          ribbonScalarDim k θ a.out • flatnessProjection k κ M) ∧
      IsCornerAlgebra k (flatnessProjection k κ M) (Module.End k 𝕍) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e, he⟩ := exists_biproduct_iso_coend k F
  obtain ⟨φ, hφ⟩ := exists_handleFamily F (t := fun V => θ.hom.app V ≫ θ.hom.app V)
    (coevaluation_comp_twist_sq h.1.2)
    (fun loop ω hloop hω => bijective_linkPairing h F e he loop ω hloop hω) g
  obtain ⟨act, M, hM, hmul, -, hfaith, hop⟩ := exists_boundaryAction F h.1.2 hφ
  have hch : ∀ V : C, quantumCharacter κ (Monodromy.scale κ (-1) M) V = quantumTrace θ M V :=
    fun V => by
      rw [quantumCharacter_eq_quantumTrace hκ, Monodromy.scale_scale, add_neg_cancel,
        Monodromy.scale_zero]
  have hflat : flatnessProjection k κ (Monodromy.scale κ (-1) M) = traceProjection k θ M := by
    rw [flatnessProjection_eq_traceProjection k hκ, Monodromy.scale_scale, add_neg_cancel,
      Monodromy.scale_zero]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := moduliAlgebra_of_doubleBraidingAction h hmul hfaith M hop ψ
  refine ⟨Monodromy.scale κ (-1) M, hM κ hκ, fun a x => ?_, fun a b => ?_, fun a => ?_, ?_⟩
  · rw [hch]; exact h₁ a x
  · simp only [hch]; exact h₂ a b
  · rw [hch, hflat]; exact h₃ a
  · rw [hflat]; exact h₄

end AGS
