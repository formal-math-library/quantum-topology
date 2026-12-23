import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The coend algebra of a closed braided category

If tensoring with each object of a braided category is a left adjoint, as in a monoidal closed
category, then the tensor product preserves the coend `F = ∫^V V* ⊗ V` in each variable. So the legs `ι_W ⊗ ι_V` of `F ⊗ F` are jointly epimorphic, and families of maps out
of `(W* ⊗ W) ⊗ (V* ⊗ V)` that are dinatural in `W` and in `V` descend to `F ⊗ F`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The braid in the product of the coend algebra, followed by a map. -/
theorem coendBraid_comp {a b c d X : C} (f : (c ⊗ a) ⊗ (b ⊗ d) ⟶ X) :
    coendBraid a b c d ≫ f = (α_ (a ⊗ b) c d).inv ≫ (β_ (a ⊗ b) c).hom ▷ d ≫
      (α_ c (a ⊗ b) d).hom ≫ c ◁ (α_ a b d).hom ≫ (α_ c a (b ⊗ d)).inv ≫ f := by
  simp only [coendBraid, Category.assoc]

/-- The inverse `tensorδ` of the interchange map `tensorμ` is natural in its four objects. -/
theorem tensorδ_natural {a b c d a' b' c' d' : C} (f₁ : a ⟶ a') (f₂ : b ⟶ b')
    (g₁ : c ⟶ c') (g₂ : d ⟶ d') :
    ((g₁ ⊗ₘ f₁) ⊗ₘ (g₂ ⊗ₘ f₂)) ≫ tensorδ c' d' a' b' =
      tensorδ c d a b ≫ ((g₁ ⊗ₘ g₂) ⊗ₘ (f₁ ⊗ₘ f₂)) := by
  calc _ = tensorδ c d a b ≫ tensorμ c d a b ≫ ((g₁ ⊗ₘ f₁) ⊗ₘ (g₂ ⊗ₘ f₂)) ≫
        tensorδ c' d' a' b' := by rw [tensorδ_tensorμ_assoc]
    _ = _ := by rw [← tensorμ_natural_assoc, tensorμ_tensorδ, Category.comp_id]

/-- For a universal dinatural family of maps out of the objects `V* ⊗ V` to `X`, the pairs of its
members detect maps out of `X ⊗ X` if tensoring with each object is a left adjoint. -/
theorem tensor_ext_of_universal [∀ Y : C, (tensorLeft Y).IsLeftAdjoint] {X : C}
    (ι : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ X)
    (huniv : ∀ (M : C) (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
      ∃! h : X ⟶ M, ∀ (V : C) [HasRightDual V], ι V ≫ h = g V)
    (hdin : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W)
    {M : C} {f g : X ⊗ X ⟶ M}
    (h : ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (ι V ⊗ₘ ι W) ≫ f = (ι V ⊗ₘ ι W) ≫ g) : f = g := by
  have h₁ : ∀ {N : C} {a b : X ⟶ N}, (∀ (V : C) [HasRightDual V], ι V ≫ a = ι V ≫ b) → a = b :=
    fun {N a b} hab => (huniv N (fun V _ => ι V ≫ a) fun V W _ _ u => by
      rw [← Category.assoc, hdin, Category.assoc]).unique (fun _ _ => rfl) fun V _ => (hab V).symm
  have hl : ∀ (Y : C) {N : C} {a b : Y ⊗ X ⟶ N},
      (∀ (V : C) [HasRightDual V], Y ◁ ι V ≫ a = Y ◁ ι V ≫ b) → a = b := fun Y N a b hab => by
    let adj := Adjunction.ofIsLeftAdjoint (tensorLeft Y)
    apply (adj.homEquiv X N).injective
    refine h₁ fun V _ => ?_
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    exact congrArg (adj.homEquiv _ N) (hab V)
  rw [← cancel_epi (β_ X X).hom]
  refine hl X fun W _ => ?_
  rw [braiding_naturality_right_assoc, braiding_naturality_right_assoc]
  congr 1
  refine hl _ fun V _ => ?_
  simpa only [tensorHom_def', Category.assoc] using h W V

namespace CoendAlgebra

variable (A : CoendAlgebra C)

/-- Maps out of the coend algebra are determined by their restrictions along the legs `ι_V`. -/
theorem hom_ext {M : C} {f g : A.X ⟶ M}
    (h : ∀ (V : C) [HasRightDual V], A.ι V ≫ f = A.ι V ≫ g) : f = g := by
  obtain ⟨_, _, huniq⟩ := A.universal M (fun V _ => A.ι V ≫ f)
    (fun V W _ _ u => by rw [← Category.assoc, A.dinatural, Category.assoc])
  exact (huniq f (fun V _ => rfl)).trans (huniq g (fun V _ => (h V).symm)).symm

/-- A dinatural family of maps out of the objects `V* ⊗ V` descends to the coend algebra. -/
theorem exists_desc {M : C} (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M)
    (hg : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) :
    ∃ h : A.X ⟶ M, ∀ (V : C) [HasRightDual V], A.ι V ≫ h = g V :=
  (A.universal M g hg).exists

section Closed

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- In a closed category, maps out of `Y ⊗ F` are determined by their restrictions along
`Y ◁ ι_V`. -/
theorem whiskerLeft_hom_ext (Y : C) {M : C} {f g : Y ⊗ A.X ⟶ M}
    (h : ∀ (V : C) [HasRightDual V], Y ◁ A.ι V ≫ f = Y ◁ A.ι V ≫ g) : f = g := by
  let adj := Adjunction.ofIsLeftAdjoint (tensorLeft Y)
  apply (adj.homEquiv A.X M).injective
  refine A.hom_ext fun V _ => ?_
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  exact congrArg (adj.homEquiv _ M) (h V)

/-- In a closed braided category, maps out of `F ⊗ Y` are determined by their restrictions along
`ι_V ▷ Y`. -/
theorem whiskerRight_hom_ext (Y : C) {M : C} {f g : A.X ⊗ Y ⟶ M}
    (h : ∀ (V : C) [HasRightDual V], A.ι V ▷ Y ≫ f = A.ι V ▷ Y ≫ g) : f = g := by
  rw [← cancel_epi (β_ Y A.X).hom]
  refine A.whiskerLeft_hom_ext Y fun V _ => ?_
  rw [braiding_naturality_right_assoc, braiding_naturality_right_assoc, h V]

/-- In a closed braided category, maps out of `F ⊗ F` are determined by their restrictions along
the legs `ι_W ⊗ ι_V`. -/
theorem tensor_hom_ext {M : C} {f g : A.X ⊗ A.X ⟶ M}
    (h : ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (A.ι W ⊗ₘ A.ι V) ≫ f = (A.ι W ⊗ₘ A.ι V) ≫ g) : f = g := by
  refine A.whiskerRight_hom_ext A.X fun W _ => A.whiskerLeft_hom_ext _ fun V _ => ?_
  simpa only [tensorHom_def', Category.assoc] using h V W

/-- In a closed category, a family of maps out of `Y ⊗ (V* ⊗ V)` dinatural in `V` descends to
`Y ⊗ F`. -/
theorem exists_desc_whiskerLeft (Y : C) {M : C}
    (g : ∀ (V : C) [HasRightDual V], Y ⊗ (Vᘁ ⊗ V) ⟶ M)
    (hg : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      Y ◁ (rightAdjointMate f ▷ V) ≫ g V = Y ◁ (Wᘁ ◁ f) ≫ g W) :
    ∃ h : Y ⊗ A.X ⟶ M, ∀ (V : C) [HasRightDual V], Y ◁ A.ι V ≫ h = g V := by
  let adj := Adjunction.ofIsLeftAdjoint (tensorLeft Y)
  obtain ⟨k, hk⟩ := A.exists_desc (fun V _ => adj.homEquiv _ M (g V)) (fun V W _ _ f => by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    exact congrArg (adj.homEquiv _ M) (hg V W f))
  refine ⟨(adj.homEquiv _ M).symm k, fun V _ => ?_⟩
  exact ((adj.homEquiv_naturality_left_symm (A.ι V) k).symm.trans
    (congrArg (adj.homEquiv _ M).symm (hk V))).trans ((adj.homEquiv _ M).symm_apply_apply (g V))

/-- In a closed braided category, a family of maps out of `(V* ⊗ V) ⊗ Y` dinatural in `V`
descends to `F ⊗ Y`. -/
theorem exists_desc_whiskerRight (Y : C) {M : C}
    (g : ∀ (V : C) [HasRightDual V], (Vᘁ ⊗ V) ⊗ Y ⟶ M)
    (hg : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      (rightAdjointMate f ▷ V) ▷ Y ≫ g V = (Wᘁ ◁ f) ▷ Y ≫ g W) :
    ∃ h : A.X ⊗ Y ⟶ M, ∀ (V : C) [HasRightDual V], A.ι V ▷ Y ≫ h = g V := by
  obtain ⟨k, hk⟩ := A.exists_desc_whiskerLeft Y (fun V _ => (β_ (Vᘁ ⊗ V) Y).inv ≫ g V)
    (fun V W _ _ f => by
      rw [braiding_inv_naturality_right_assoc, braiding_inv_naturality_right_assoc, hg])
  refine ⟨(β_ A.X Y).hom ≫ k, fun V _ => ?_⟩
  rw [braiding_naturality_left_assoc, hk, Iso.hom_inv_id_assoc]

/-- In a closed braided category, a family of maps out of `(W* ⊗ W) ⊗ (V* ⊗ V)` dinatural in `W`
and in `V` descends to `F ⊗ F`. -/
theorem exists_desc_tensor {M : C}
    (g : ∀ (W V : C) [HasRightDual W] [HasRightDual V], (Wᘁ ⊗ W) ⊗ (Vᘁ ⊗ V) ⟶ M)
    (hgW : ∀ (W W' V : C) [HasRightDual W] [HasRightDual W'] [HasRightDual V] (f : W ⟶ W'),
      (rightAdjointMate f ▷ W) ▷ (Vᘁ ⊗ V) ≫ g W V = (W'ᘁ ◁ f) ▷ (Vᘁ ⊗ V) ≫ g W' V)
    (hgV : ∀ (W V V' : C) [HasRightDual W] [HasRightDual V] [HasRightDual V'] (f : V ⟶ V'),
      (Wᘁ ⊗ W) ◁ (rightAdjointMate f ▷ V) ≫ g W V = (Wᘁ ⊗ W) ◁ (V'ᘁ ◁ f) ≫ g W V') :
    ∃ h : A.X ⊗ A.X ⟶ M, ∀ (W V : C) [HasRightDual W] [HasRightDual V],
      (A.ι W ⊗ₘ A.ι V) ≫ h = g W V := by
  have key : ∀ (W : C) [HasRightDual W], ∃ h : (Wᘁ ⊗ W) ⊗ A.X ⟶ M,
      ∀ (V : C) [HasRightDual V], (Wᘁ ⊗ W) ◁ A.ι V ≫ h = g W V := fun W _ =>
    A.exists_desc_whiskerLeft (Wᘁ ⊗ W) (fun V _ => g W V) (fun V V' _ _ f => hgV W V V' f)
  obtain ⟨h, hh⟩ := A.exists_desc_whiskerRight A.X (fun W _ => (key W).choose)
    (fun W W' _ _ f => A.whiskerLeft_hom_ext _ fun V _ => by
      rw [whisker_exchange_assoc, whisker_exchange_assoc, (key W).choose_spec V,
        (key W').choose_spec V, hgW])
  refine ⟨h, fun W V _ _ => ?_⟩
  rw [tensorHom_def', Category.assoc, hh W, (key W).choose_spec V]

/-- `F ⊗ F` is presented by the legs `ι_W ⊗ ι_V`: a family of maps out of
`(W* ⊗ W) ⊗ (V* ⊗ V)` that is dinatural in `W` and in `V` factors through them by exactly one map
out of `F ⊗ F`. -/
theorem existsUnique_desc_tensor {M : C}
    (g : ∀ (W V : C) [HasRightDual W] [HasRightDual V], (Wᘁ ⊗ W) ⊗ (Vᘁ ⊗ V) ⟶ M)
    (hgW : ∀ (W W' V : C) [HasRightDual W] [HasRightDual W'] [HasRightDual V] (f : W ⟶ W'),
      (rightAdjointMate f ▷ W) ▷ (Vᘁ ⊗ V) ≫ g W V = (W'ᘁ ◁ f) ▷ (Vᘁ ⊗ V) ≫ g W' V)
    (hgV : ∀ (W V V' : C) [HasRightDual W] [HasRightDual V] [HasRightDual V'] (f : V ⟶ V'),
      (Wᘁ ⊗ W) ◁ (rightAdjointMate f ▷ V) ≫ g W V = (Wᘁ ⊗ W) ◁ (V'ᘁ ◁ f) ≫ g W V') :
    ∃! h : A.X ⊗ A.X ⟶ M, ∀ (W V : C) [HasRightDual W] [HasRightDual V],
      (A.ι W ⊗ₘ A.ι V) ≫ h = g W V := by
  obtain ⟨h, hh⟩ := A.exists_desc_tensor g hgW hgV
  exact ⟨h, hh, fun h' hh' => A.tensor_hom_ext fun V W _ _ => (hh' W V).trans (hh W V).symm⟩

end Closed

end CoendAlgebra

end CategoryTheory.BraidedCategory
