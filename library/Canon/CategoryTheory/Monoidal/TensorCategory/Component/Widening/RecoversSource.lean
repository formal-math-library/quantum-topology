import Canon.CategoryTheory.Monoidal.TensorCategory.Component.Sanity

universe v u
namespace CategoryTheory.MonoidalCategory.ComponentSanity
open _root_.CategoryTheory.Limits

/-- In a multiring category over an algebraically closed field, for a primitive idempotent `p` of
`End(𝟙)`, `unitComponent p` is EGNO's `1_i`, the image of `p` as the abelian category reads it
(the kernel of the cokernel of `p`, over the same inclusion into `𝟙`), a summand of `𝟙` split by
`p` (`ι ≫ π = 𝟙`, `π ≫ ι = p`), and nonzero.
The hypotheses are those of the source (EGNO, §4.3); the multiring and field hypotheses are
carried, not used: the proof needs only that `C` is abelian and `p` a nonzero idempotent.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.3, unnumbered, prose (immediately
  after Theorem 4.3.1), pdf p. 86.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem unitComponent_of_isPrimitiveIdempotentElem (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultiringCategory k C]
    (p : End (𝟙_ C)) (hp : IsPrimitiveIdempotentElem p) :
    (∃ e : unitComponent (p : 𝟙_ C ⟶ 𝟙_ C) ≅ Abelian.image (p : 𝟙_ C ⟶ 𝟙_ C),
      e.hom ≫ kernel.ι (cokernel.π (p : 𝟙_ C ⟶ 𝟙_ C)) = image.ι (p : 𝟙_ C ⟶ 𝟙_ C)) ∧
    image.ι (p : 𝟙_ C ⟶ 𝟙_ C) ≫ factorThruImage (p : 𝟙_ C ⟶ 𝟙_ C) = 𝟙 _ ∧
    factorThruImage (p : 𝟙_ C ⟶ 𝟙_ C) ≫ image.ι (p : 𝟙_ C ⟶ 𝟙_ C) = p ∧
    ¬IsZero (unitComponent (p : 𝟙_ C ⟶ 𝟙_ C)) := by
  refine ⟨⟨(Abelian.imageIsoImage (p : 𝟙_ C ⟶ 𝟙_ C)).symm, ?_⟩,
    ι_π hp.isIdempotentElem.eq, image.fac _, not_isZero_unitComponent hp.ne_zero⟩
  rw [Iso.symm_hom, Iso.inv_comp_eq, Abelian.imageIsoImage_hom_comp_image_ι]

/-- An example outside the setting of the source: on the unit of `ℚ`-vector spaces `2 • 𝟙` is
not idempotent, yet `unitComponent (2 • 𝟙)` still means its image, the whole unit (the inclusion
is an isomorphism; the object is nonzero), and `2 • 𝟙` does not act on it as the identity, so
the idempotent hypothesis of `whiskerRight_unitComponent` is not idle.
Outside the source: `ModuleCat ℚ` is not a multiring category (not locally finite), `ℚ` is not
algebraically closed, and `2 • 𝟙` is no primitive idempotent; the source defines no `1_i` there;
the Lean gives the image of the endomorphism.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §4.3, unnumbered, prose (immediately
  after Theorem 4.3.1), pdf p. 86.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem unitComponent_two_smul_rat :
    ¬IsIdempotentElem (M := End (𝟙_ (ModuleCat.{0} ℚ))) ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ∧
      IsIso (image.ι ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))) ∧
      ¬IsZero (unitComponent ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))) ∧
      ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ▷ 𝟙_ (ModuleCat.{0} ℚ) ≠ 𝟙 _ ∧
      ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ▷
        unitComponent ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≠ 𝟙 _ := by
  generalize hp : (2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = p
  have ev : ∀ x : ℚ, p.hom x = 2 * x := by
    subst hp
    intro x
    simp
  have hiso : IsIso p := ⟨⟨(2⁻¹ : ℚ) • 𝟙 _, by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp [ev], by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp [ev]⟩⟩
  have hι : IsIso (image.ι p) := by
    have : Epi (image.ι p) := epi_of_epi_fac (image.fac p)
    exact isIso_of_mono_of_epi _
  have hne : p ▷ 𝟙_ (ModuleCat.{0} ℚ) ≠ 𝟙 _ := fun h => by
    have h2 := rightUnitor_naturality p
    rw [h, Category.id_comp] at h2
    have h3 : p = 𝟙 _ := (cancel_epi (ρ_ _).hom).1 (h2.symm.trans (Category.comp_id _).symm)
    have h4 := ev 1
    rw [h3] at h4
    norm_num at h4
  refine ⟨fun h => ?_, hι, not_isZero_unitComponent ?_, hne,
    fun h => hne (whiskerRight_eq_id_of_iso p (asIso (image.ι p)) h)⟩
  · have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => f.hom (1 : ℚ))
      h.eq
    simp only [End.mul_def, ModuleCat.hom_comp, LinearMap.comp_apply, ev] at h1
    have h1' : (2 : ℚ) * (2 * 1) = 2 * 1 := h1
    norm_num at h1'
  · intro h
    have h4 := ev 1
    rw [h] at h4
    have h5 : (0 : ℚ) = 2 * 1 := h4
    norm_num at h5

/-- Both directions: in a multiring category over an algebraically closed field, for
primitive idempotents `p`, `q` of `End(𝟙)`, `X` lies in `componentSubcategory p q` iff it is
isomorphic to `1_p ⊗ Y ⊗ 1_q` for some `Y` (EGNO's `C_ij := 1_i ⊗ C ⊗ 1_j`, read with the other
bracketing, which the source ignores), iff `(1_p ⊗ X) ⊗ 1_q ≅ X`.
The hypotheses are the source's own (EGNO Remark 4.3.4 sets up a multiring category over an
algebraically closed field with `End(𝟙)` split by primitive idempotents, `1_i` being the image
of the primitive idempotent `p_i`). The multiring and field
hypotheses are carried, not used: the proof needs only that `C` is abelian and `p`, `q`
idempotent.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.3.5, pdf p. 86.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem componentSubcategory_of_isPrimitiveIdempotentElem (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultiringCategory k C]
    (p q : End (𝟙_ C)) (hp : IsPrimitiveIdempotentElem p) (hq : IsPrimitiveIdempotentElem q)
    (X : C) :
    (componentSubcategory (p : 𝟙_ C ⟶ 𝟙_ C) q X ↔ ∃ Y : C,
      Nonempty (X ≅ unitComponent (p : 𝟙_ C ⟶ 𝟙_ C) ⊗ Y ⊗ unitComponent (q : 𝟙_ C ⟶ 𝟙_ C))) ∧
    (componentSubcategory (p : 𝟙_ C ⟶ 𝟙_ C) q X ↔
      Nonempty ((unitComponent (p : 𝟙_ C ⟶ 𝟙_ C) ⊗ X) ⊗ unitComponent (q : 𝟙_ C ⟶ 𝟙_ C) ≅ X)) := by
  have hpp : (p : 𝟙_ C ⟶ 𝟙_ C) ≫ p = p := hp.isIdempotentElem.eq
  have hqq : (q : 𝟙_ C ⟶ 𝟙_ C) ≫ q = q := hq.isIdempotentElem.eq
  refine ⟨⟨fun ⟨Y, ⟨e⟩⟩ => ⟨Y, ⟨e.symm ≪≫ α_ _ _ _⟩⟩,
    fun ⟨Y, ⟨e⟩⟩ => ⟨Y, ⟨α_ _ _ _ ≪≫ e.symm⟩⟩⟩, fun h => ?_, fun ⟨e⟩ => ⟨X, ⟨e⟩⟩⟩
  obtain ⟨h1, h2⟩ := (componentSubcategory_iff hpp hqq X).1 h
  exact ⟨rightIso hqq (unitComponent (p : 𝟙_ C ⟶ 𝟙_ C) ⊗ X) (by simp [h2]) ≪≫ leftIso hpp X h1⟩

/-- Example outside the source's setting: on `ℚ`-vector spaces, for the non-idempotent `2 • 𝟙`,
`componentSubcategory (2 • 𝟙) (2 • 𝟙)` still means the objects isomorphic to
`(1_p ⊗ Y) ⊗ 1_p`, here every object (`1_p` is the whole unit), while the idempotent
characterisation of `componentSubcategory_iff` fails at the unit object.
Outside the source: `ModuleCat ℚ` is not a multiring category (not locally finite), `ℚ` is not
algebraically closed, and `2 • 𝟙` is no primitive idempotent; the source defines no `C_ij`
there, while the Lean definition gives the essential image of
`Y ↦ (1_p ⊗ Y) ⊗ 1_p`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.3.5, pdf p. 86.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem componentSubcategory_two_smul_rat :
    (∀ X : ModuleCat.{0} ℚ, componentSubcategory ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))
      ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) X) ∧
    ¬(componentSubcategory ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))
        ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) (𝟙_ (ModuleCat.{0} ℚ)) ↔
      ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ▷ 𝟙_ (ModuleCat.{0} ℚ) = 𝟙 _ ∧
        𝟙_ (ModuleCat.{0} ℚ) ◁ ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) = 𝟙 _) := by
  obtain ⟨-, hι, -, hne, -⟩ := unitComponent_two_smul_rat
  have hmem : ∀ X : ModuleCat.{0} ℚ, componentSubcategory ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))
      ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) X := fun X =>
    ⟨X, ⟨tensorIso (tensorIso (asIso (image.ι _)) (Iso.refl X)) (asIso (image.ι _)) ≪≫
      ρ_ _ ≪≫ λ_ X⟩⟩
  exact ⟨hmem, fun h => hne (h.1 (hmem _)).1⟩

end CategoryTheory.MonoidalCategory.ComponentSanity
