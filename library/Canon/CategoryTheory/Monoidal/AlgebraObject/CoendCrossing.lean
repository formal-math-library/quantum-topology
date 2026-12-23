import Canon.Lemmas.CoendAlgebra.Closed

/-!
# Crossing morphisms of the coend algebra

For the coend algebra `F = ∫^V V* ⊗ V` of a braided category, the linked and the nested crossing
are the automorphisms of `F ⊗ F` induced by braids of the four strands `W*, W, V*, V` through the
presentation of `F ⊗ F` by the legs `ι_W ⊗ ι_V`, which holds as soon as tensoring with each
object is a left adjoint. The unlinked crossing is the braiding `β_ F F` itself.

## Main definitions

* `CoendAlgebra.linkedCrossing`, `CoendAlgebra.nestedCrossing`: the two induced automorphisms.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The linked braid of four strands, `(a ⊗ b) ⊗ (c ⊗ d) ≅ (c ⊗ d) ⊗ (a ⊗ b)`: first `b`
crosses `c` by `β_ b c`, then `a` crosses `c` and `b` crosses `d` by `β_ a c` and `β_ b d`, and at
last `a` crosses `d` by the inverse braiding `(β_ d a)⁻¹`. -/
def linkedBraid (a b c d : C) : (a ⊗ b) ⊗ (c ⊗ d) ≅ (c ⊗ d) ⊗ (a ⊗ b) where
  hom := tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ b d).hom) ≫ tensorδ c d a b
  inv := tensorμ c d a b ≫ ((β_ a c).inv ⊗ₘ (β_ b d).inv) ≫ tensorδ a b c d
  hom_inv_id := by
    simp only [Category.assoc, tensorδ_tensorμ_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id, tensorHom_id, id_whiskerRight, Category.id_comp, tensorμ_tensorδ]
  inv_hom_id := by
    simp only [Category.assoc, tensorδ_tensorμ_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp, tensorμ_tensorδ]

/-- The nested braid of four strands, `(a ⊗ b) ⊗ (c ⊗ d) ≅ (c ⊗ d) ⊗ (a ⊗ b)`: the pair
`a ⊗ b` crosses `c` by `β_ (a ⊗ b) c` and then `d` by the inverse braiding `(β_ d (a ⊗ b))⁻¹`. -/
def nestedBraid (a b c d : C) : (a ⊗ b) ⊗ (c ⊗ d) ≅ (c ⊗ d) ⊗ (a ⊗ b) :=
  (α_ (a ⊗ b) c d).symm ≪≫ whiskerRightIso (β_ (a ⊗ b) c) d ≪≫ α_ c (a ⊗ b) d ≪≫
    whiskerLeftIso c (β_ d (a ⊗ b)).symm ≪≫ (α_ c d (a ⊗ b)).symm

/-- A family of maps `(a ⊗ b) ⊗ (c ⊗ d) ⟶ (c ⊗ d) ⊗ (a ⊗ b)` is natural in the four
objects. -/
def IsNaturalBraid (k : ∀ a b c d : C, (a ⊗ b) ⊗ (c ⊗ d) ⟶ (c ⊗ d) ⊗ (a ⊗ b)) : Prop :=
  ∀ ⦃a b c d a' b' c' d' : C⦄ (f₁ : a ⟶ a') (f₂ : b ⟶ b') (g₁ : c ⟶ c') (g₂ : d ⟶ d'),
    ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫ k a' b' c' d' = k a b c d ≫ ((g₁ ⊗ₘ g₂) ⊗ₘ (f₁ ⊗ₘ f₂))

omit [BraidedCategory C] in
/-- The inverses of a natural family of isomorphisms of four strands form a natural family. -/
theorem IsNaturalBraid.inv {k : ∀ a b c d : C, (a ⊗ b) ⊗ (c ⊗ d) ≅ (c ⊗ d) ⊗ (a ⊗ b)}
    (hk : IsNaturalBraid fun a b c d => (k a b c d).hom) :
    IsNaturalBraid fun a b c d => (k c d a b).inv := fun a b c d a' b' c' d' f₁ f₂ g₁ g₂ => by
  rw [Iso.comp_inv_eq, Category.assoc, hk g₁ g₂ f₁ f₂, Iso.inv_hom_id_assoc]

/-- The linked braid is natural in its four strands. -/
theorem isNaturalBraid_linkedBraid :
    IsNaturalBraid fun a b c d : C => (linkedBraid a b c d).hom :=
  fun a b c d a' b' c' d' f₁ f₂ g₁ g₂ => by
  simp only [linkedBraid, Category.assoc]
  rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, braiding_naturality,
    braiding_naturality, ← tensorHom_comp_tensorHom_assoc, tensorδ_natural]

/-- The nested braid is natural in its four strands. -/
theorem isNaturalBraid_nestedBraid :
    IsNaturalBraid fun a b c d : C => (nestedBraid a b c d).hom :=
  fun a b c d a' b' c' d' f₁ f₂ g₁ g₂ => by
  generalize f₁ ⊗ₘ f₂ = f
  simp only [nestedBraid, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  have h1 : ((f ⊗ₘ g₁) ⊗ₘ g₂) ≫ (β_ (a' ⊗ b') c').hom ▷ d' =
      (β_ (a ⊗ b) c).hom ▷ d ≫ ((g₁ ⊗ₘ f) ⊗ₘ g₂) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      braiding_naturality, Category.comp_id, Category.id_comp]
  have h2 : (g₁ ⊗ₘ (f ⊗ₘ g₂)) ≫ c' ◁ (β_ d' (a' ⊗ b')).inv =
      c ◁ (β_ d (a ⊗ b)).inv ≫ (g₁ ⊗ₘ (g₂ ⊗ₘ f)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      braiding_inv_naturality, Category.comp_id, Category.id_comp]
  rw [associator_inv_naturality_assoc, reassoc_of% h1, associator_naturality_assoc,
    reassoc_of% h2, associator_inv_naturality]

namespace CoendAlgebra

variable (A : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The map of `F ⊗ F` induced by a natural family `k` of maps of four strands: its
restriction along `ι_W ⊗ ι_V` is `k` at `W*, W, V*, V`, followed by `ι_V ⊗ ι_W`. -/
noncomputable def descBraid (k : ∀ a b c d : C, (a ⊗ b) ⊗ (c ⊗ d) ⟶ (c ⊗ d) ⊗ (a ⊗ b))
    (hk : IsNaturalBraid k) : A.X ⊗ A.X ⟶ A.X ⊗ A.X :=
  (A.existsUnique_desc_tensor
    (fun W V _ _ => k (Wᘁ) W (Vᘁ) V ≫ (A.ι V ⊗ₘ A.ι W))
    (fun W W' V _ _ _ f => by
      have e1 : (rightAdjointMate f ▷ W) ▷ (Vᘁ ⊗ V) =
          ((rightAdjointMate f ⊗ₘ 𝟙 W) ⊗ₘ (𝟙 (Vᘁ) ⊗ₘ 𝟙 V)) := by simp
      have e2 : (W'ᘁ ◁ f) ▷ (Vᘁ ⊗ V) = ((𝟙 (W'ᘁ) ⊗ₘ f) ⊗ₘ (𝟙 (Vᘁ) ⊗ₘ 𝟙 V)) := by simp
      rw [e1, e2, reassoc_of% hk, reassoc_of% hk, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom]
      simp only [tensorHom_id, id_tensorHom, id_whiskerRight, Category.id_comp]
      rw [A.dinatural])
    (fun W V V' _ _ _ f => by
      have e1 : (Wᘁ ⊗ W) ◁ (rightAdjointMate f ▷ V) =
          ((𝟙 (Wᘁ) ⊗ₘ 𝟙 W) ⊗ₘ (rightAdjointMate f ⊗ₘ 𝟙 V)) := by simp
      have e2 : (Wᘁ ⊗ W) ◁ (V'ᘁ ◁ f) = ((𝟙 (Wᘁ) ⊗ₘ 𝟙 W) ⊗ₘ (𝟙 (V'ᘁ) ⊗ₘ f)) := by simp
      rw [e1, e2, reassoc_of% hk, reassoc_of% hk, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom]
      simp only [tensorHom_id, id_tensorHom, id_whiskerRight, Category.id_comp]
      rw [A.dinatural])).exists.choose

/-- The restrictions of `descBraid` along the legs. -/
theorem ι_descBraid (k : ∀ a b c d : C, (a ⊗ b) ⊗ (c ⊗ d) ⟶ (c ⊗ d) ⊗ (a ⊗ b))
    (hk : IsNaturalBraid k) (W V : C) [HasRightDual W] [HasRightDual V] :
    (A.ι W ⊗ₘ A.ι V) ≫ A.descBraid k hk = k (Wᘁ) W (Vᘁ) V ≫ (A.ι V ⊗ₘ A.ι W) := by
  unfold descBraid
  generalize_proofs h
  exact h.choose_spec W V

/-- The automorphism of `F ⊗ F` induced by a natural family of isomorphisms of four
strands; its inverse is induced by the inverse family. -/
noncomputable def crossingOfBraid
    (k : ∀ a b c d : C, (a ⊗ b) ⊗ (c ⊗ d) ≅ (c ⊗ d) ⊗ (a ⊗ b))
    (hk : IsNaturalBraid fun a b c d => (k a b c d).hom) : A.X ⊗ A.X ≅ A.X ⊗ A.X where
  hom := A.descBraid _ hk
  inv := A.descBraid _ hk.inv
  hom_inv_id := A.tensor_hom_ext fun V W _ _ => by
    rw [reassoc_of% A.ι_descBraid _ hk W V, A.ι_descBraid _ hk.inv V W, Iso.hom_inv_id_assoc,
      Category.comp_id]
  inv_hom_id := A.tensor_hom_ext fun V W _ _ => by
    rw [reassoc_of% A.ι_descBraid _ hk.inv W V, A.ι_descBraid _ hk V W, Iso.inv_hom_id_assoc,
      Category.comp_id]

/-- The linked crossing `L : F_A ⊗ F_A ≅ F_A ⊗ F_A` of the coend algebra `F_A = ∫^V V* ⊗ V`: the
morphism induced on the colimit `F_A ⊗ F_A` of the objects `(W* ⊗ W) ⊗ (V* ⊗ V)` by the braid
`(W* ⊗ W) ⊗ (V* ⊗ V) ⟶ (V* ⊗ V) ⊗ (W* ⊗ W)` in which `W` crosses `V*`, then `W*` crosses `V*`
and `W` crosses `V`, all by the braiding `σ`, and then `W*` crosses `V` by `σ⁻¹`; that is
`(id ⊗ σ ⊗ id)⁻¹ ∘ (σ ⊗ σ) ∘ (id ⊗ σ ⊗ id)`, followed by `ι_V ⊗ ι_W`.
See more: bzbj-integrating-quantum-groups p.36; bzbj-integrating-quantum-groups p.39
Convention: stated where tensoring with each object is a left adjoint, which gives the colimit presentation of `F_A ⊗ F_A` of Remark 5.9; in the source's setting (locally presentable, `⊗` cocontinuous) this holds. -/
noncomputable def linkedCrossing : A.X ⊗ A.X ≅ A.X ⊗ A.X :=
  A.crossingOfBraid linkedBraid isNaturalBraid_linkedBraid

/-- The nested crossing `N : F_A ⊗ F_A ≅ F_A ⊗ F_A` of the coend algebra `F_A = ∫^V V* ⊗ V`: the
morphism induced on the colimit `F_A ⊗ F_A` of the objects `(W* ⊗ W) ⊗ (V* ⊗ V)` by the braid
`(W* ⊗ W) ⊗ (V* ⊗ V) ⟶ (V* ⊗ V) ⊗ (W* ⊗ W)` in which the pair `W* ⊗ W` of the inner handle
crosses the first end `V*` of the outer handle by the braiding `σ` and then the second end `V` by
`σ⁻¹`, followed by `ι_V ⊗ ι_W`: it is the cross relation `J₁₂⁻¹ J₂₁` of two nested handles.

See more: bzbj-integrating-quantum-groups p.36; bzbj-integrating-quantum-groups p.37; bzbj-integrating-quantum-groups p.39; bzbj-integrating-quantum-groups p.52
Convention: `C = N` of Def. 5.11 goes `F⁽ʲ⁾⊗F⁽ⁱ⁾ → F⁽ⁱ⁾⊗F⁽ʲ⁾`, so the first factor is the inner handle; `N⁻¹` has the limit (7.2) `r^{12,34} − 2t₁₃ − 2t₁₄` (proved), while (7.1), as we read and formalise it, gives `−2t₂₃ − 2t₂₄`, which differs from this limit by the exchange of strands 1, 2. `X ⊗ -` left adjoints (so in the source). -/
noncomputable def nestedCrossing : A.X ⊗ A.X ≅ A.X ⊗ A.X :=
  A.crossingOfBraid nestedBraid isNaturalBraid_nestedBraid

end CoendAlgebra

end CategoryTheory.BraidedCategory
