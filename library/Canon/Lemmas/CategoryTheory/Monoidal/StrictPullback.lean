import Canon.Lemmas.CategoryTheory.Monoidal.Convolution

/-!
# Strict pullback functors

Symmetric monoidal pullback functors for which the pullback along a composite is equal to the
composite of the pullbacks.

## Main definitions and results

* `CategoryTheory.TensorPullback.ofStrict`: strict pullback functors.
* `CategoryTheory.TensorPullback.along`: restriction to the values of a functor.
* `CategoryTheory.TensorPullback.IsStrict`: pullbacks along composites are identifications.
* `CategoryTheory.TensorPullback.IsStrict.keepsUniversal`: arrows that stay universal.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.TensorPullback

open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]

section

variable (map : ∀ {A B : S}, (A ⟶ B) → (𝒜 B ⥤ 𝒜 A)) [∀ {A B : S} (f : A ⟶ B), (map f).Braided]
  (map_comp : ∀ {A B C : S} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}, f ≫ g = h →
    map g ⋙ map f = map h)
  (isMonoidal : ∀ {A B C : S} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h),
    NatTrans.IsMonoidal (eqToHom (map_comp w)))
  (isEquivalence_id : ∀ A : S, (map (𝟙 A)).IsEquivalence)

/-- Strict pullback functors.  The identifications for composites are given by their equation and
do not unfold. -/
def ofStrict : TensorPullback 𝒜 where
  map := map
  comp w := (exists_eq (a' := eqToIso (map_comp w))).choose
  isMonoidal_comp w := by simpa using isMonoidal w
  comp_assoc w₁ w₂ w₃ w₄ c := by simp [eqToHom_map]
  isEquivalence_id := isEquivalence_id

/-- Pullbacks along composites are identifications of objects. -/
def IsStrict (F : TensorPullback 𝒜) : Prop :=
  ∀ ⦃A B C : S⦄ ⦃f : A ⟶ B⦄ ⦃g : B ⟶ C⦄ ⦃h : A ⟶ C⦄ (w : f ≫ g = h) (c : 𝒜 C),
    ∃ e, (F.comp w).hom.app c = eqToHom e

theorem isStrict_ofStrict : (ofStrict map map_comp isMonoidal isEquivalence_id).IsStrict :=
  fun _ _ _ _ _ _ w c => ⟨congrArg (fun F => F.obj c) (map_comp w), by
    simp [ofStrict, eqToHom_app]⟩

end

variable {F : TensorPullback 𝒜}

section Along

variable (F) {J : Type*} [Category* J] (G : J ⥤ S)

/-- Restriction of pullback functors along a functor. -/
def along : TensorPullback fun A => 𝒜 (G.obj A) where
  map f := F.map (G.map f)
  comp w := F.comp ((G.map_comp _ _).symm.trans (congrArg G.map w))
  comp_assoc w₁ w₂ w₃ w₄ := F.comp_assoc _ _ _ _
  isEquivalence_id A := by
    rw [G.map_id]
    exact F.isEquivalence_id _

variable {F} in
theorem IsStrict.along (hF : F.IsStrict) : (F.along G).IsStrict :=
  fun _ _ _ _ _ _ _ _ => hF _ _

end Along

/-- For strict pullbacks the comparison along a square is an identification. -/
theorem IsStrict.exists_square (hF : F.IsStrict) {A B C D : S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {l : C ⟶ D} (w : g ≫ l = f ≫ h) (c : 𝒜 D) :
    ∃ e, (F.comp rfl).hom.app c ≫ (F.comp w).inv.app c = eqToHom e := by
  obtain ⟨e, he⟩ := hF (f := f) (g := h) rfl c
  obtain ⟨e', he'⟩ := hF w c
  have h' : (F.comp w).inv.app c = eqToHom e'.symm := by
    rw [← cancel_epi ((F.comp w).hom.app c), Iso.hom_inv_id_app, he']
    exact (eqToHom_trans e' e'.symm).symm
  exact ⟨e.trans e'.symm, by rw [he, h']; exact eqToHom_trans e e'.symm⟩

/-- For strict pullbacks an arrow stays universal if it does so up to the identification of
objects. -/
theorem IsStrict.keepsUniversal [CartesianMonoidalCategory S] (hF : F.IsStrict) {A U : S}
    {d : A ⟶ U} {c : 𝒜 A} {c' : 𝒜 U} {a : c ⟶ (F.map d).obj c'}
    (h : ∀ (B : S) (K : 𝒜 (U ⊗ B)) (e : (F.map (fst A B)).obj ((F.map d).obj c') =
      (F.map (d ▷ B)).obj ((F.map (fst U B)).obj c')), (F.map (d ▷ B)).IsUniversalArrowTo
        (((F.map (fst A B)).map a ≫ eqToHom e) ▷ (F.map (d ▷ B)).obj K ≫ μ (F.map (d ▷ B)) _ K)) :
    F.KeepsUniversal a := fun B K => by
  obtain ⟨e, he⟩ := hF.exists_square (whiskerRight_fst d B) c'
  rw [he]
  exact h B K _

end CategoryTheory.TensorPullback

end
