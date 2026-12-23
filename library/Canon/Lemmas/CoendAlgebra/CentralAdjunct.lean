/-
Quantum moment maps and central maps of presheaves on pairs.
-/
import Canon.Lemmas.CoendAlgebra.InvariantProduct

/-!
# Quantum moment maps are the maps of algebras with a central adjunct

Let `T : (c, d) ↦ c ⊗ d` be the tensor product of a rigid braided category `C`.  Its right adjoint
takes `Z` to the presheaf `T^R Z = ((c, d) ↦ Hom(c ⊗ d, Z))` on pairs of objects.  The coend algebra
is `F = T (T^R 1)`: maps `F ⟶ Z` are the same as maps `T^R 1 ⟶ T^R Z`.

For an algebra `A` the elements of `T^R A` have a product, and pairs are braided by the braiding of
`C` in the first slot and by its inverse in the second.  A map of algebras `F ⟶ A` is a quantum
moment map exactly when its adjunct `T^R 1 ⟶ T^R A` is central.

Gunningham, Jordan, Safronov, *The finiteness conjecture for skein modules*, Definition 1.29.

## Main results

* `CategoryTheory.BraidedCategory.CoendAlgebra.adjunctEquiv`: the maps out of the coend algebra.
* `CategoryTheory.BraidedCategory.CoendAlgebra.isQuantumMomentMap_iff_isCentral`: the moment maps.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Opposite

noncomputable section

namespace CategoryTheory.BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The value `T^R Z` of the right adjoint of the tensor product: the presheaf
`(c, d) ↦ Hom(c ⊗ d, Z)` on pairs of objects. -/
abbrev tensorRestriction (Z : C) : (C × C)ᵒᵖ ⥤ Type v :=
  (tensor C).op ⋙ yoneda.obj Z

/-- Maps from `c` to the dual of `d` are pairings of `c` and `d`. -/
def pairingEquiv (c d : C) [HasRightDual d] : (c ⟶ (dᘁ : C)) ≃ (c ⊗ d ⟶ 𝟙_ C) :=
  ((λ_ (dᘁ : C)).symm.homToEquiv).trans (tensorRightHomEquiv c d (dᘁ : C) (𝟙_ C)).symm

theorem pairingEquiv_apply {c d : C} [HasRightDual d] (k : c ⟶ (dᘁ : C)) :
    pairingEquiv c d k = k ▷ d ≫ ε_ d (dᘁ : C) :=
  (Equiv.symm_apply_eq _).2 (tensorRightHomEquiv_whiskerRight_comp_evaluation k).symm

/-- A change of the objects in a pairing. -/
theorem tensorHom_pairingEquiv {c c' d d' : C} [HasRightDual d] [HasRightDual d'] (g : c ⟶ c')
    (h : d ⟶ d') (k : c' ⟶ (d'ᘁ : C)) :
    (g ⊗ₘ h) ≫ pairingEquiv c' d' k = pairingEquiv c d (g ≫ k ≫ rightAdjointMate h) := by
  rw [pairingEquiv_apply, pairingEquiv_apply, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, tensorHom_def, Category.assoc, whisker_exchange_assoc]

/-- A map of presheaves `T^R 1 ⟶ T^R A` into an algebra is *central*: the product of each element of
`T^R A` with each value is the product in the other order, after the braiding of the pairs. -/
def IsCentralRestriction [BraidedCategory C] {A : C} [MonObj A]
    (θ : tensorRestriction (𝟙_ C) ⟶ tensorRestriction A) : Prop :=
  ∀ (a b c d : C) (φ : a ⊗ b ⟶ A) (ψ : c ⊗ d ⟶ 𝟙_ C),
    tensorδ a b c d ≫ (φ ⊗ₘ θ.app (op (c, d)) ψ) ≫ μ[A] =
      ((β_ a c).hom ⊗ₘ (β_ d b).inv) ≫ tensorδ c d a b ≫ (θ.app (op (c, d)) ψ ⊗ₘ φ) ≫ μ[A]

namespace CoendAlgebra

variable [BraidedCategory C] [RightRigidCategory C] (F : CoendAlgebra C)

/-- The map of presheaves `T^R 1 ⟶ T^R Z` that belongs to a map `F ⟶ Z`. -/
def adjunct {Z : C} (f : F.X ⟶ Z) : tensorRestriction (𝟙_ C) ⟶ tensorRestriction Z where
  app p := ↾fun ψ => (pairingEquiv p.unop.1 p.unop.2).symm ψ ▷ p.unop.2 ≫ F.ι p.unop.2 ≫ f
  naturality p q g := by
    ext ψ
    obtain ⟨k, rfl⟩ := (pairingEquiv p.unop.1 p.unop.2).surjective ψ
    have h : (pairingEquiv q.unop.1 q.unop.2).symm
        ((g.unop.1 ⊗ₘ g.unop.2) ≫ pairingEquiv p.unop.1 p.unop.2 k) =
          g.unop.1 ≫ k ≫ rightAdjointMate g.unop.2 := by
      rw [tensorHom_pairingEquiv, Equiv.symm_apply_apply]
    show (pairingEquiv q.unop.1 q.unop.2).symm
        ((g.unop.1 ⊗ₘ g.unop.2) ≫ pairingEquiv p.unop.1 p.unop.2 k) ▷ q.unop.2 ≫
          F.ι q.unop.2 ≫ f = (g.unop.1 ⊗ₘ g.unop.2) ≫
            (pairingEquiv p.unop.1 p.unop.2).symm (pairingEquiv p.unop.1 p.unop.2 k) ▷ p.unop.2 ≫
              F.ι p.unop.2 ≫ f
    rw [h, Equiv.symm_apply_apply, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      reassoc_of% F.dinatural _ _ g.unop.2, tensorHom_def, Category.assoc, whisker_exchange_assoc]

theorem adjunct_pairingEquiv {Z : C} (f : F.X ⟶ Z) {c d : C} (k : c ⟶ (dᘁ : C)) :
    (F.adjunct f).app (op (c, d)) (pairingEquiv c d k) = k ▷ d ≫ F.ι d ≫ f :=
  congrArg (fun l => l ▷ d ≫ F.ι d ≫ f) (Equiv.symm_apply_apply _ k)

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A map of presheaves on an element that comes from another pair. -/
theorem restriction_naturality {Z Z' : C} (θ : tensorRestriction Z ⟶ tensorRestriction Z')
    {c c' d d' : C} (g : c ⟶ c') (h : d ⟶ d') (ψ : c' ⊗ d' ⟶ Z) :
    θ.app (op (c, d)) ((g ⊗ₘ h) ≫ ψ) = (g ⊗ₘ h) ≫ θ.app (op (c', d')) ψ :=
  ConcreteCategory.congr_hom (θ.naturality (Prod.mkHom g h : (c, d) ⟶ (c', d')).op) ψ

/-- **The coend algebra is `T (T^R 1)`**: maps `F ⟶ Z` are the same as maps `T^R 1 ⟶ T^R Z`. -/
def adjunctEquiv (Z : C) : (F.X ⟶ Z) ≃ (tensorRestriction (𝟙_ C) ⟶ tensorRestriction Z) :=
  Equiv.ofBijective F.adjunct <| by
    refine ⟨fun f f' h => ?_, fun θ => ?_⟩
    · have hX : ∀ X : C, F.ι X ≫ f = F.ι X ≫ f' := fun X => by
        have h' := congrArg (fun θ => θ.app (op ((Xᘁ : C), X)) (pairingEquiv _ X (𝟙 _))) h
        simpa only [adjunct_pairingEquiv, id_whiskerRight, Category.id_comp] using h'
      obtain ⟨m, -, hm⟩ := F.universal Z (fun X _ => F.ι X ≫ f) fun V W _ _ g => by
        rw [reassoc_of% F.dinatural V W g]
      refine (hm f fun _ _ => rfl).trans (hm f' fun X I => ?_).symm
      have e := @CoendAlgebra.dinatural C _ _ _ F X X (RightRigidCategory.rightDual X) I (𝟙 X)
      rw [whiskerLeft_id, Category.id_comp] at e
      rw [← e, Category.assoc, Category.assoc, hX]
    · obtain ⟨f, hf, -⟩ := F.universal Z (fun X _ => θ.app (op ((Xᘁ : C), X)) (ε_ X (Xᘁ : C)))
        fun V W _ _ g => by
          have h₁ := restriction_naturality θ (rightAdjointMate g) (𝟙 V) (ε_ V (Vᘁ : C))
          have h₂ := restriction_naturality θ (𝟙 (Wᘁ : C)) g (ε_ W (Wᘁ : C))
          rw [tensorHom_id] at h₁
          rw [id_tensorHom] at h₂
          rw [← h₁, ← h₂, rightAdjointMate_comp_evaluation]
      refine ⟨f, ?_⟩
      ext p ψ
      obtain ⟨k, rfl⟩ := (pairingEquiv p.unop.1 p.unop.2).surjective ψ
      refine (F.adjunct_pairingEquiv f k).trans ?_
      have h := restriction_naturality θ k (𝟙 p.unop.2) (ε_ p.unop.2 (p.unop.2ᘁ : C))
      rw [tensorHom_id, ← pairingEquiv_apply, ← hf] at h
      exact h.symm

omit [RightRigidCategory C] in
/-- The braiding of pairs, between the product and the coproduct of pairs, is the field goal. -/
theorem tensorμ_braiding_tensorδ (a b d : C) [HasRightDual d] :
    tensorμ a b (dᘁ : C) d ≫ ((β_ a (dᘁ : C)).hom ⊗ₘ (β_ d b).inv) ≫ tensorδ (dᘁ : C) d a b =
      fieldGoal (a ⊗ b) d := by
  simp only [fieldGoal, tensorμ, tensorδ, tensorHom_def, braiding_tensor_left_hom,
    braiding_tensor_right_inv]
  monoidal

/-- The value of the adjunct on an evaluation. -/
theorem adjunct_evaluation {Z : C} (f : F.X ⟶ Z) (X : C) [I : HasRightDual X] :
    (F.adjunct f).app (op ((Xᘁ : C), X)) (ε_ X (Xᘁ : C)) = F.ι X ≫ f := by
  have e := @CoendAlgebra.dinatural C _ _ _ F X X (RightRigidCategory.rightDual X) I (𝟙 X)
  have h := @rightAdjointMate_comp_evaluation C _ _ X X (RightRigidCategory.rightDual X) I (𝟙 X)
  rw [whiskerLeft_id, Category.id_comp] at e h
  rw [← e, ← h, Category.assoc, ← F.adjunct_pairingEquiv]
  exact congrArg _ (@pairingEquiv_apply C _ _ _ X (RightRigidCategory.rightDual X) _).symm

omit [RightRigidCategory C] in
/-- The central equation on an evaluation is the equation of a moment map. -/
theorem central_iff {A : C} [MonObj A] (μA : F.X ⟶ A) {a b : C} (φ : a ⊗ b ⟶ A) (d : C)
    [HasRightDual d] :
    tensorδ a b (dᘁ : C) d ≫ (φ ⊗ₘ F.ι d ≫ μA) ≫ μ[A] =
        ((β_ a (dᘁ : C)).hom ⊗ₘ (β_ d b).inv) ≫ tensorδ (dᘁ : C) d a b ≫
          (F.ι d ≫ μA ⊗ₘ φ) ≫ μ[A] ↔
      φ ▷ ((dᘁ : C) ⊗ d) ≫ A ◁ (F.ι d ≫ μA) ≫ μ[A] =
        φ ▷ ((dᘁ : C) ⊗ d) ≫ fieldGoal A d ≫ (F.ι d ≫ μA) ▷ A ≫ μ[A] := by
  have : IsIso (tensorμ a b (dᘁ : C) d) := ⟨_, tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
  rw [← cancel_epi (tensorμ a b (dᘁ : C) d), reassoc_of% tensorμ_tensorδ a b (dᘁ : C) d,
    reassoc_of% tensorμ_braiding_tensorδ a b d, reassoc_of% fieldGoal_natural φ d,
    tensorHom_def, tensorHom_def', Category.assoc, Category.assoc]

/-- **Quantum moment maps are the maps of algebras with a central adjunct.** -/
theorem isQuantumMomentMap_iff_isCentral {A : C} [MonObj A] (μA : F.X ⟶ A) :
    F.IsQuantumMomentMap μA ↔ (F.one ≫ μA = η[A] ∧ F.mul ≫ μA = (μA ⊗ₘ μA) ≫ μ[A]) ∧
      IsCentralRestriction (F.adjunctEquiv A μA) := by
  rw [IsQuantumMomentMap, ← and_assoc]
  refine and_congr_right fun _ => ⟨fun h a b c d φ ψ => ?_, fun h X _ => ?_⟩
  · obtain ⟨k, rfl⟩ := (pairingEquiv c d).surjective ψ
    have h' := (F.central_iff μA φ d).2 (by rw [h d])
    have e : (F.adjunctEquiv A μA).app (op (c, d)) (pairingEquiv c d k) = k ▷ d ≫ F.ι d ≫ μA :=
      F.adjunct_pairingEquiv μA k
    have n₁ : (a ◁ k) ▷ (b ⊗ d) ≫ tensorδ a b (dᘁ : C) d = tensorδ a b c d ≫ (a ⊗ b) ◁ k ▷ d := by
      have n := tensorμ_natural_right a b k (𝟙 d)
      rw [tensorHom_id, whiskerLeft_id, tensorHom_id] at n
      have := congrArg (tensorδ a b c d ≫ · ≫ tensorδ a b (dᘁ : C) d) n
      simpa using this.symm
    have n₂ : (k ▷ a) ▷ (d ⊗ b) ≫ tensorδ (dᘁ : C) d a b = tensorδ c d a b ≫ k ▷ d ▷ (a ⊗ b) := by
      have n := tensorμ_natural_left k (𝟙 d) a b
      rw [tensorHom_id, id_whiskerRight, tensorHom_id] at n
      have := congrArg (tensorδ c d a b ≫ · ≫ tensorδ (dᘁ : C) d a b) n
      simpa using this.symm
    have n₃ : (a ◁ k) ▷ (b ⊗ d) ≫ ((β_ a (dᘁ : C)).hom ⊗ₘ (β_ d b).inv) =
        ((β_ a c).hom ⊗ₘ (β_ d b).inv) ≫ (k ▷ a) ▷ (d ⊗ b) := by
      rw [whiskerRight_comp_tensorHom, braiding_naturality_right, tensorHom_comp_whiskerRight]
    have h'' := congrArg ((a ◁ k) ▷ (b ⊗ d) ≫ ·) h'
    simp only [reassoc_of% n₁, reassoc_of% n₃, reassoc_of% n₂, whiskerLeft_comp_tensorHom_assoc,
      whiskerRight_comp_tensorHom_assoc] at h''
    rwa [e]
  · have h' := h A (𝟙_ C) (Xᘁ : C) X (ρ_ A).hom (ε_ X (Xᘁ : C))
    have e : (F.adjunctEquiv A μA).app (op ((Xᘁ : C), X)) (ε_ X (Xᘁ : C)) = F.ι X ≫ μA :=
      F.adjunct_evaluation μA X
    rw [e, central_iff] at h'
    exact (cancel_epi _).1 h'

end CoendAlgebra

end CategoryTheory.BraidedCategory
