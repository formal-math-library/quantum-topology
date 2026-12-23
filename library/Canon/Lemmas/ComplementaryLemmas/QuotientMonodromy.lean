import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.Lemmas.TensorCat.PivotalRotation
import Canon.Lemmas.TensorCat.TwistIntegral
import Canon.Topology.MappingClassGroup.QuantumRepresentation.QuotientMonodromy

/-!
# The monodromies of a quotient of the coend

Let `f` be a quotient of the coend `F = ∫ L ⊗ L∨` to which the monodromies of `F` project.  They are
determined by this, and the right monodromy `Ω^r_{f,Y}` acts on the morphisms `𝟙 ⟶ f ⊗ Y` as the
inverse twist of `Y`.

## Main results

* `ComplementaryLemmas.IsQuotientMonodromy.unique`, `ComplementaryLemmas.IsQuotientRightMonodromy.unique`
* `ComplementaryLemmas.IsQuotientRightMonodromy.comp_twist`
* `ComplementaryLemmas.isQuotientMonodromy_id`, `ComplementaryLemmas.isQuotientRightMonodromy_id`: the coend as a
  quotient of itself.
-/

universe u v u' v'

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

namespace ComplementaryLemmas

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {f : C} {p : ∀ L : C, L ⊗ (ᘁL : C) ⟶ f}

omit [BraidedCategory C] in
/-- On a morphism `𝟙 ⟶ L ⊗ Z` the twists of `L` and of `Z` agree. -/
theorem comp_whiskerLeft_twist {t : ∀ X : C, X ⟶ X}
    (hn : ∀ ⦃X Y : C⦄ (g : X ⟶ Y), g ≫ t Y = t X ≫ g)
    (hr : ∀ X : C, rightAdjointMate (t X) = t (Xᘁ : C)) {L Z : C} (g : 𝟙_ C ⟶ L ⊗ Z) :
    g ≫ L ◁ t Z = g ≫ t L ▷ Z := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (Lᘁ : C)) g
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hn,
    MonoidalCategory.whiskerLeft_comp, ← hr, coevaluation_comp_rightAdjointMate_assoc,
    whisker_exchange]

/-- The monodromy on the morphisms from the unit that factor through one leg. -/
private theorem comp_leg_monodromy {t t' : ∀ X : C, X ⟶ X}
    (hn : ∀ ⦃X Y : C⦄ (g : X ⟶ Y), g ≫ t Y = t X ≫ g) (ht : ∀ X, t X ≫ t' X = 𝟙 X)
    (hr : ∀ X : C, rightAdjointMate (t X) = t (Xᘁ : C))
    (hl : ∀ X : C, leftAdjointMate (t X) = t (ᘁX : C))
    (h2 : ∀ X Y : C, t (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (t X ⊗ₘ t Y))
    (hp : ∀ ⦃A B : C⦄ (g : A ⟶ B), g ▷ (ᘁB : C) ≫ p B = A ◁ (ᘁg) ≫ p A) {L Y : C}
    (g : 𝟙_ C ⟶ L ⊗ ((ᘁL : C) ⊗ Y)) :
    g ≫ L ◁ ((ᘁL : C) ◁ t Y ≫ (β_ (ᘁL : C) Y).hom ≫ (β_ Y (ᘁL : C)).hom) ≫
        (α_ L (ᘁL : C) Y).inv ≫ p L ▷ Y = g ≫ (α_ L (ᘁL : C) Y).inv ≫ p L ▷ Y := by
  have h3 : (ᘁL : C) ◁ t Y ≫ (β_ (ᘁL : C) Y).hom ≫ (β_ Y (ᘁL : C)).hom =
      t ((ᘁL : C) ⊗ Y) ≫ t' (ᘁL : C) ▷ Y := by
    rw [h2, MonoidalCategory.tensorHom_def', doubleBraiding_naturality_snd]
    simp only [Category.assoc, ← comp_whiskerRight, ht]
    simp
  have h4 : t L ▷ (ᘁL : C) ≫ L ◁ t' (ᘁL : C) ≫ p L = p L := by
    rw [← whisker_exchange_assoc, hp, hl, ← MonoidalCategory.whiskerLeft_comp_assoc, hn, ht]
    simp
  have h5 : t L ▷ ((ᘁL : C) ⊗ Y) ≫ L ◁ t' (ᘁL : C) ▷ Y ≫ (α_ L (ᘁL : C) Y).inv ≫ p L ▷ Y =
      (α_ L (ᘁL : C) Y).inv ≫ p L ▷ Y := by
    conv_rhs => rw [← h4]
    monoidal
  rw [h3, MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc g,
    comp_whiskerLeft_twist hn hr g, Category.assoc, h5]

omit [BraidedCategory C] in
/-- The legs with another factor on the right determine the morphisms out of `f ⊗ Y`. -/
private theorem hom_ext_whiskerRight
    (hext : ∀ ⦃Z : C⦄ (a b : f ⟶ Z), (∀ L, p L ≫ a = p L ≫ b) → a = b) {Y Z : C}
    {a b : f ⊗ Y ⟶ Z} (h : ∀ L, p L ▷ Y ≫ a = p L ▷ Y ≫ b) : a = b := by
  apply (tensorRightHomEquiv f Y (Yᘁ : C) Z).injective
  refine hext _ _ fun L => (tensorRightHomEquiv _ Y (Yᘁ : C) Z).symm.injective ?_
  rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]

omit [BraidedCategory C] in
/-- The duals of the legs determine the morphisms `𝟙 ⟶ f ⊗ f∨`. -/
private theorem hom_ext_whiskerLeft_mate
    (hext : ∀ ⦃Z : C⦄ (a b : f ⟶ Z), (∀ L, p L ≫ a = p L ≫ b) → a = b)
    {a b : 𝟙_ C ⟶ f ⊗ (fᘁ : C)}
    (h : ∀ M : C, a ≫ f ◁ rightAdjointMate (p M) = b ≫ f ◁ rightAdjointMate (p M)) : a = b := by
  have e : ∀ (c : 𝟙_ C ⟶ f ⊗ (fᘁ : C)) (M : C), p M ≫ (λ_ f).inv ≫ c ▷ f ≫
      (α_ f (fᘁ : C) f).hom ≫ f ◁ ε_ f (fᘁ : C) = (λ_ _).inv ≫
        (c ≫ f ◁ rightAdjointMate (p M)) ▷ _ ≫ (α_ f _ _).hom ≫
        f ◁ ε_ (M ⊗ (ᘁM : C)) ((M ⊗ (ᘁM : C))ᘁ : C) := fun c M => by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      rightAdjointMate_comp_evaluation, associator_naturality_right_assoc,
      MonoidalCategory.whiskerLeft_comp]
  have e' : (λ_ f).inv ≫ a ▷ f ≫ (α_ f (fᘁ : C) f).hom ≫ f ◁ ε_ f (fᘁ : C) =
      (λ_ f).inv ≫ b ▷ f ≫ (α_ f (fᘁ : C) f).hom ≫ f ◁ ε_ f (fᘁ : C) :=
    hext _ _ fun M => by rw [e, e, h]
  apply (tensorRightHomEquiv (𝟙_ C) f (fᘁ : C) f).symm.injective
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  rw [cancel_epi] at e'
  rw [reassoc_of% e']

/-- **The right monodromy on points.**  If `f` has jointly epimorphic dinatural legs `p_L` and
`Ω_Y` winds the second strand of every leg round `Y`, then `Ω_Y` is the inverse twist of `Y` on the
morphisms `𝟙 ⟶ f ⊗ Y`. -/
theorem comp_twist_comp_legMonodromy (hθ : IsRibbon θ)
    (hp : ∀ ⦃A B : C⦄ (g : A ⟶ B), g ▷ (ᘁB : C) ≫ p B = A ◁ (ᘁg) ≫ p A)
    (hext : ∀ ⦃Z : C⦄ (a b : f ⟶ Z), (∀ L, p L ≫ a = p L ≫ b) → a = b)
    {R : ∀ Y : C, f ⊗ Y ⟶ f ⊗ Y}
    (hR : ∀ L Y : C, p L ▷ Y ≫ R Y = ((α_ L (ᘁL : C) Y).hom ≫
      L ◁ ((β_ (ᘁL : C) Y).hom ≫ (β_ Y (ᘁL : C)).hom) ≫ (α_ L (ᘁL : C) Y).inv) ≫ p L ▷ Y)
    {Y : C} (v : 𝟙_ C ⟶ f ⊗ Y) : v ≫ f ◁ θ.hom.app Y ≫ R Y = v := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.inv.app X := ⟨_, rfl⟩
  have hn : ∀ ⦃X Y : C⦄ (g : X ⟶ Y), g ≫ t Y = t X ≫ g := fun X Y g => by
    subst ht; exact θ.hom.naturality g
  have h1 : ∀ X, t X ≫ t' X = 𝟙 X := fun X => by subst ht ht'; exact θ.hom_inv_id_app X
  have h2 : ∀ X Y : C, t (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (t X ⊗ₘ t Y) := fun X Y => by
    subst ht; exact hθ.1 X Y
  have hr : ∀ X : C, rightAdjointMate (t X) = t (Xᘁ : C) := fun X => by subst ht; exact hθ.2 X
  have hl : ∀ X : C, leftAdjointMate (t X) = t (ᘁX : C) := fun X => by
    subst ht; exact hθ.leftAdjointMate_app X
  have hnat : ∀ {Y Z : C} (g : Y ⟶ Z), f ◁ g ≫ R Z = R Y ≫ f ◁ g := fun {Y Z} g =>
    hom_ext_whiskerRight hext fun L => by
      rw [← whisker_exchange_assoc, hR, reassoc_of% hR L Y, ← whisker_exchange]
      simp only [Category.assoc]
      rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        doubleBraiding_naturality_snd, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc]
  have key : ∀ {Y Z : C} (w : 𝟙_ C ⟶ f ⊗ Y) (g : Y ⟶ Z),
      (w ≫ f ◁ g) ≫ f ◁ t Z ≫ R Z = (w ≫ f ◁ t Y ≫ R Y) ≫ f ◁ g := fun {Y Z} w g => by
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hn, MonoidalCategory.whiskerLeft_comp_assoc,
      hnat]
  suffices h : η_ f (fᘁ : C) ≫ f ◁ t _ ≫ R _ = η_ f (fᘁ : C) by
    obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := (fᘁ : C)) v
    subst ht
    rw [key, h]
  refine hom_ext_whiskerLeft_mate hext fun M => ?_
  have h3 : ∀ {W : C} (g : 𝟙_ C ⟶ (M ⊗ (ᘁM : C)) ⊗ W),
      g ≫ p M ▷ W ≫ f ◁ t W ≫ R W = g ≫ p M ▷ W := fun {W} g => by
    have h4 := comp_leg_monodromy hn h1 hr hl h2 hp (g ≫ (α_ M (ᘁM : C) W).hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at h4
    rw [← whisker_exchange_assoc, hR]
    simp only [Category.assoc, associator_naturality_right_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h4]
  have h6 := coevaluation_comp_rightAdjointMate (p M)
  rw [← key, h6, Category.assoc, h3]

end Legs

section Quotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {ι : C ⥤ D}
  [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {f : C} {π : F ⟶ ι.obj f}

/-- The image of an object of `C` has a dual, so tensoring with it on the right preserves
epimorphisms. -/
theorem epi_whiskerRight {A B : D} (g : A ⟶ B) [Epi g] (X : C) : Epi (g ▷ ι.obj X) :=
  letI := BraidedCategory.exactPairing_swap (ᘁX : C) X
  letI := Functor.Monoidal.mapExactPairing ι X (ᘁX : C)
  have := Functor.preservesEpimorphisms_of_adjunction
    (tensorRightAdjunction (ι.obj X) (ι.obj (ᘁX : C)))
  inferInstanceAs (Epi ((tensorRight (ι.obj X)).map g))

omit [BraidedCategory C] in
/-- The image of an object of `C` has a dual, so tensoring with it on the left preserves
epimorphisms. -/
theorem epi_whiskerLeft {A B : D} (g : A ⟶ B) [Epi g] (X : C) : Epi (ι.obj X ◁ g) :=
  letI := Functor.Monoidal.mapExactPairing ι (ᘁX : C) X
  have := Functor.preservesEpimorphisms_of_adjunction
    (tensorLeftAdjunction (ι.obj (ᘁX : C)) (ι.obj X))
  inferInstanceAs (Epi ((tensorLeft (ι.obj X)).map g))

/-- The projection of both factors of `F ⊗ F` to the quotient is an epimorphism. -/
theorem epi_tensorHom (hF : IsDualCoend ι F i) [Epi π] : Epi (π ⊗ₘ π) := by
  refine ⟨fun a b h => ?_⟩
  have := epi_whiskerRight (ι := ι) π f
  rw [← cancel_epi (π ▷ ι.obj f)]
  refine (hF.whiskerRight f).hom_ext fun L => ?_
  change i L ▷ ι.obj f ≫ π ▷ ι.obj f ≫ a = i L ▷ ι.obj f ≫ π ▷ ι.obj f ≫ b
  have := epi_whiskerLeft (ι := ι) π (L ⊗ (ᘁL : C))
  rw [← cancel_epi (ι.obj (L ⊗ (ᘁL : C)) ◁ π), whisker_exchange_assoc (i L) π,
    whisker_exchange_assoc (i L) π]
  rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc] at h
  rw [h]

omit [BraidedCategory C] [LeftRigidCategory C] in
/-- An automorphism of `A ⊗ B` is determined by the one of `ι A ⊗ ι B` that it induces. -/
theorem onTensor_injective [ι.Faithful] {A B : C} {s t : A ⊗ B ⟶ A ⊗ B}
    (h : onTensor ι s = onTensor ι t) : s = t := by
  refine ι.map_injective ?_
  rw [onTensor, onTensor, cancel_epi] at h
  exact (cancel_mono _).1 h

/-- **The monodromy of the quotient is unique.** -/
theorem IsQuotientMonodromy.unique [ι.Faithful] {Ω Ω₁ : f ⊗ f ≅ f ⊗ f}
    (h : IsQuotientMonodromy ι i π Ω) (h₁ : IsQuotientMonodromy ι i π Ω₁) : Ω = Ω₁ := by
  obtain ⟨_, Ω', hΩ', e⟩ := h
  obtain ⟨-, Ω₁', hΩ₁', e₁⟩ := h₁
  obtain rfl : Ω' = Ω₁' := hΩ'.2.1 _ _ fun L M => (hΩ'.2.2 L M).trans (hΩ₁'.2.2 L M).symm
  have := epi_tensorHom hΩ'.1 (π := π)
  exact Iso.ext (onTensor_injective ((cancel_epi _).1 (e.symm.trans e₁)))

/-- **The right monodromy of the quotient is unique.** -/
theorem IsQuotientRightMonodromy.unique [ι.Faithful] {X : C} {Ω Ω₁ : f ⊗ X ≅ f ⊗ X}
    (h : IsQuotientRightMonodromy ι i π X Ω) (h₁ : IsQuotientRightMonodromy ι i π X Ω₁) :
    Ω = Ω₁ := by
  obtain ⟨_, Ω', hΩ', e⟩ := h
  obtain ⟨-, Ω₁', hΩ₁', e₁⟩ := h₁
  obtain rfl : Ω' = Ω₁' := (hΩ'.1.whiskerRight X).hom_ext fun L =>
    (hΩ'.2 L).trans (hΩ₁'.2 L).symm
  have := epi_whiskerRight (ι := ι) π X
  exact Iso.ext (onTensor_injective ((cancel_epi _).1 (e.symm.trans e₁)))

/-- An object that braids trivially with all others has trivial right monodromy. -/
theorem IsQuotientRightMonodromy.eq_refl [ι.Faithful] {X : C} {Ω : f ⊗ X ≅ f ⊗ X}
    (h : IsQuotientRightMonodromy ι i π X Ω)
    (hX : ∀ L : C, (β_ L X).hom ≫ (β_ X L).hom = 𝟙 (L ⊗ X)) : Ω = Iso.refl _ := by
  refine h.unique ?_
  obtain ⟨hπ, Ω', hΩ', -⟩ := h
  exact ⟨hπ, 𝟙 _, ⟨hΩ'.1, fun L => by simp [onTensor, hX]⟩, by simp [onTensor]⟩

/-- In a symmetric category the monodromy of the quotient is trivial. -/
theorem IsQuotientMonodromy.eq_refl [ι.Faithful] {Ω : f ⊗ f ≅ f ⊗ f}
    (h : IsQuotientMonodromy ι i π Ω)
    (hC : ∀ L M : C, (β_ L M).hom ≫ (β_ M L).hom = 𝟙 (L ⊗ M)) : Ω = Iso.refl _ := by
  refine h.unique ?_
  obtain ⟨hπ, Ω', hΩ', -⟩ := h
  exact ⟨hπ, 𝟙 _, ⟨hΩ'.1, hΩ'.2.1, fun L M => by simp [onTensor, hC]⟩, by simp [onTensor]⟩

/-- The right monodromy of the quotient on a leg `p : L ⊗ L∨ ⟶ f`: the strand `L∨` winds round
`X`, and the strand `L` is left alone. -/
theorem IsQuotientRightMonodromy.leg_comp [ι.Faithful] {X : C} {Ω : f ⊗ X ≅ f ⊗ X}
    (h : IsQuotientRightMonodromy ι i π X Ω) {L : C} {p : L ⊗ (ᘁL : C) ⟶ f}
    (hp : ι.map p = i L ≫ π) :
    p ▷ X ≫ Ω.hom = ((α_ L (ᘁL : C) X).hom ≫ L ◁ ((β_ (ᘁL : C) X).hom ≫ (β_ X (ᘁL : C)).hom) ≫
      (α_ L (ᘁL : C) X).inv) ≫ p ▷ X := by
  obtain ⟨-, Ω', hΩ', e⟩ := h
  refine ι.map_injective ((cancel_epi (μ ι _ X)).1 ?_)
  rw [ι.map_comp, ι.map_comp, ← μ_natural_left_assoc, hp, comp_whiskerRight, Category.assoc]
  have e1 : π ▷ ι.obj X ≫ μ ι f X ≫ ι.map Ω.hom = Ω' ≫ π ▷ ι.obj X ≫ μ ι f X := by
    rw [reassoc_of% e]
    simp [onTensor]
  rw [e1, reassoc_of% hΩ'.2 L, ← comp_whiskerRight_assoc, ← hp, μ_natural_left]
  simp [onTensor]

end Quotient

section Full

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {f : C} {π : F ⟶ ι.obj f}

/-- **The right monodromy of the quotient on points.**  On the morphisms `𝟙 ⟶ f ⊗ Y` it is the
inverse twist of `Y`. -/
theorem IsQuotientRightMonodromy.comp_twist [ι.Full] [ι.Faithful] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) {Ω : ∀ X : C, f ⊗ X ≅ f ⊗ X}
    (hΩ : ∀ X, IsQuotientRightMonodromy ι i π X (Ω X)) {Y : C} (v : 𝟙_ C ⟶ f ⊗ Y) :
    v ≫ f ◁ θ.hom.app Y ≫ (Ω Y).hom = v := by
  obtain ⟨_, _, hF, -⟩ := hΩ Y
  have hp : ∀ L : C, ι.map (ι.preimage (i L ≫ π)) = i L ≫ π := fun L => ι.map_preimage _
  refine comp_twist_comp_legMonodromy (p := fun L => ι.preimage (i L ≫ π)) hθ
    (fun A B g => ι.map_injective ?_) (fun Z a b h => ι.map_injective ?_)
    (fun L Y => (hΩ Y).leg_comp (hp L)) v
  · rw [ι.map_comp, ι.map_comp, hp, hp, reassoc_of% hF.1.1 g]
  · rw [← cancel_epi π]
    refine hF.1.hom_ext fun L => ?_
    have := congrArg ι.map (h L)
    simpa [hp] using this

end Full

section Coend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The monodromy of the coend as a quotient of itself is the official one. -/
theorem isQuotientMonodromy_id {Ω : F ⊗ F ≅ F ⊗ F} :
    IsQuotientMonodromy (𝟭 C) i (𝟙 F) Ω ↔ IsCoendMonodromy (𝟭 C) F i Ω.hom := by
  have h : onTensor (𝟭 C) Ω.hom = Ω.hom := by simp [onTensor]
  refine ⟨fun ⟨_, Ω', hΩ', e⟩ => ?_, fun hΩ => ⟨inferInstance, Ω.hom, hΩ, ?_⟩⟩
  · rw [h] at e
    have : Ω' = Ω.hom := by simpa using e
    rwa [← this]
  · rw [h]
    simp

/-- The right monodromy of the coend as a quotient of itself is the official one. -/
theorem isQuotientRightMonodromy_id {X : C} {Ω : F ⊗ X ≅ F ⊗ X} :
    IsQuotientRightMonodromy (𝟭 C) i (𝟙 F) X Ω ↔ IsRightMonodromy (𝟭 C) F i X Ω.hom := by
  have h : onTensor (𝟭 C) Ω.hom = Ω.hom := by simp [onTensor]
  refine ⟨fun ⟨_, Ω', hΩ', e⟩ => ?_, fun hΩ => ⟨inferInstance, Ω.hom, hΩ, ?_⟩⟩
  · rw [h] at e
    have : Ω' = Ω.hom := by simpa using e
    rwa [← this]
  · rw [h]
    simp

end Coend

end ComplementaryLemmas
