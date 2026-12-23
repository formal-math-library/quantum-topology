import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

universe w v u

namespace CategoryTheory.Bicategory

open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M]
  {S : TensorAssociator M} {π : Pentagonator S} {U : TensorUnit S} {ν : TwoUnitors U}

/-- In a Gray monoid the inverse adjoint equivalences `l•`, `r•` of the unitors have identity
pseudonaturality cells: for every 1-cell `f : A ⟶ A'` the cells of `U.leftUnitor.inv` and
`U.rightUnitor.inv` at `f` are identities. Proof sketch: the counit `l• ≫ ℓ ≅ 1` is a
modification whose components are identities; its modification law, with `ℓ`, its
pseudonaturality cells and the structure cells of the strict 2-category all identities, leaves
the cell of `l•` whiskered by the identity component of `ℓ` equal to an identity; the same for
`r`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.26.
Catalogue: qt-def-semistrict-monoidal-2-category-gray-monoid. -/
theorem IsGrayMonoid.unitorInvNat (hG : IsGrayMonoid S π ν) :
    (∀ {A A' : M} (f : A ⟶ A'), ∃ e, U.leftUnitor.inv.naturality f = eqToIso e) ∧
      ∀ {A A' : M} (f : A ⟶ A'), ∃ e, U.rightUnitor.inv.naturality f = eqToIso e := by
  have comp {a b : M} {g h k : a ⟶ b} {X : g ⟶ h} {Y : h ⟶ k} :
      (∃ e, X = eqToHom e) → (∃ e, Y = eqToHom e) → ∃ e, X ≫ Y = eqToHom e := by
    rintro ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e.trans e', eqToHom_trans e e'⟩
  have wl {a b c : M} (g : a ⟶ b) {h k : b ⟶ c} {X : h ⟶ k} :
      (∃ e, X = eqToHom e) → ∃ e, g ◁ X = eqToHom e := by
    rintro ⟨e, rfl⟩
    exact ⟨_, whiskerLeft_eqToHom g e⟩
  have wr {a b c : M} {g h : a ⟶ b} {X : g ⟶ h} (k : b ⟶ c) :
      (∃ e, X = eqToHom e) → ∃ e, X ▷ k = eqToHom e := by
    rintro ⟨e, rfl⟩
    exact ⟨_, eqToHom_whiskerRight e k⟩
  have conj {a b : M} {g h k l : a ⟶ b} {X : g ⟶ h} {Z : h ⟶ k} {Y : k ⟶ l} :
      (∃ e, X = eqToHom e) → (∃ e, Y = eqToHom e) → (∃ e, X ≫ Z ≫ Y = eqToHom e) →
      ∃ e, Z = eqToHom e := by
    rintro ⟨p, rfl⟩ ⟨q, rfl⟩ ⟨r, hr⟩
    subst p q
    exact ⟨r, by simpa using hr⟩
  have al {a b c d : M} (g : a ⟶ b) (h : b ⟶ c) (k : c ⟶ d) :
      (∃ e, (α_ g h k).hom = eqToHom e) ∧ ∃ e, (α_ g h k).inv = eqToHom e := by
    rw [Bicategory.Strict.associator_eqToIso]
    exact ⟨⟨Bicategory.Strict.assoc g h k, rfl⟩, ⟨(Bicategory.Strict.assoc g h k).symm, rfl⟩⟩
  have ru {a b : M} (g : a ⟶ b) :
      (∃ e, (ρ_ g).hom = eqToHom e) ∧ ∃ e, (ρ_ g).inv = eqToHom e := by
    rw [Bicategory.Strict.rightUnitor_eqToIso]
    exact ⟨⟨Bicategory.Strict.comp_id g, rfl⟩, ⟨(Bicategory.Strict.comp_id g).symm, rfl⟩⟩
  have lu {a b : M} (g : a ⟶ b) :
      (∃ e, (λ_ g).hom = eqToHom e) ∧ ∃ e, (λ_ g).inv = eqToHom e := by
    rw [Bicategory.Strict.leftUnitor_eqToIso]
    exact ⟨⟨Bicategory.Strict.id_comp g, rfl⟩, ⟨(Bicategory.Strict.id_comp g).symm, rfl⟩⟩
  have cancel {a b c : M} {g g' : a ⟶ b} {X : g ⟶ g'} {k : b ⟶ c} :
      (∃ h : b = c, k = eqToHom h) → (∃ e, X ▷ k = eqToHom e) → ∃ e, X = eqToHom e := by
    rintro ⟨h, rfl⟩ ⟨e, he⟩
    subst h
    exact conj (ru g).1 (ru g').2 ⟨e, by rw [← whiskerRight_id]; exact he⟩
  have conj2 {a b : M} {g h k l m : a ⟶ b} {X : g ⟶ h} {Z : h ⟶ k} {R : k ⟶ l} {Y : l ⟶ m} :
      (∃ e, X = eqToHom e) → (∃ e, R = eqToHom e) → (∃ e, Y = eqToHom e) →
      (∃ e, (X ≫ Z ≫ R) ≫ Y = eqToHom e) → ∃ e, Z = eqToHom e := by
    rintro hX hR hY ⟨e, he⟩
    exact conj hX (comp hR hY) ⟨e, by simpa only [Category.assoc] using he⟩
  have key {F : M ⥤ᵖ M} (Q : Bicategory.Equivalence F (Pseudofunctor.id M))
      (happ : ∀ A, ∃ h : F.obj A = A, Q.hom.app A = eqToHom h)
      (hnat : ∀ {A A' : M} (f : A ⟶ A'), ∃ e, Q.hom.naturality f = eqToIso e)
      (hcounit : ∀ A, ∃ e, Q.counit.hom.as.app A = eqToHom e) {A A' : M} (f : A ⟶ A') :
      ∃ e, Q.inv.naturality f = eqToIso e := by
    have H := Q.counit.hom.as.naturality f
    simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom] at H
    obtain ⟨e₁, he₁⟩ := comp (wl ((Pseudofunctor.id M).map f) (hcounit A'))
      (comp (ru ((Pseudofunctor.id M).map f)).1 (lu ((Pseudofunctor.id M).map f)).2)
    obtain ⟨e₀, he₀⟩ := hnat f
    obtain ⟨e, he⟩ := cancel (happ A') (conj2 (al _ _ _).2
      (comp (al _ _ _).1 (comp (wl _ ⟨e₀, congrArg Iso.hom he₀⟩) (al _ _ _).2))
      (wr _ (hcounit A)) ⟨e₁, H.symm.trans he₁⟩)
    exact ⟨e, Iso.ext he⟩
  exact ⟨key U.leftUnitor (fun A => ⟨_, hG.lApp A⟩) hG.lNat hG.lCounit,
    key U.rightUnitor (fun A => ⟨_, hG.rApp A⟩) hG.rNat hG.rCounit⟩

/-- In a Gray monoid the inverse `l•` of the left unitor has identity pseudonaturality cells:
for every 1-cell `f : A ⟶ A'` the cell `U.leftUnitor.inv.naturality f` is an identity.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.26.
Catalogue: qt-def-semistrict-monoidal-2-category-gray-monoid. -/
theorem IsGrayMonoid.lInvNat (hG : IsGrayMonoid S π ν) {A A' : M} (f : A ⟶ A') :
    ∃ e, U.leftUnitor.inv.naturality f = eqToIso e :=
  hG.unitorInvNat.1 f

/-- In a Gray monoid the inverse `r•` of the right unitor has identity pseudonaturality cells:
for every 1-cell `f : A ⟶ A'` the cell `U.rightUnitor.inv.naturality f` is an identity.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.26.
Catalogue: qt-def-semistrict-monoidal-2-category-gray-monoid. -/
theorem IsGrayMonoid.rInvNat (hG : IsGrayMonoid S π ν) {A A' : M} (f : A ⟶ A') :
    ∃ e, U.rightUnitor.inv.naturality f = eqToIso e :=
  hG.unitorInvNat.2 f

/-- The data of a Gray monoid satisfy the axioms of a monoidal bicategory that Definition 2.26
presupposes: the associahedron axiom (SM1) and the unit axioms (SM2.i), (SM2.ii) in the form of
the fields of `MonoidalBicategory`. The pentagonator components, the 2-unitors, the
pseudonaturality cells of the associator, the unit cells `𝟙 ⊗ 𝟙 ≅ 𝟙` of the tensor, the
tensorator cells that the pastings use (each has an identity later-first or earlier-second leg,
so is an identity by cubicality) and the structure cells of the strict 2-category are all
identities, hence both sides of each equation are identities between the same 1-cells and agree.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.26.
Catalogue: qt-def-semistrict-monoidal-2-category-gray-monoid. -/
theorem IsGrayMonoid.monoidalAxioms (hG : IsGrayMonoid S π ν) :
    π.Associahedron ∧ ν.UnitPrism₂ π ∧ ν.UnitPrism₃ π := by
  have comp {a b : M} {g h k : a ⟶ b} {X : g ⟶ h} {Y : h ⟶ k} :
      (∃ e, X = eqToHom e) → (∃ e, Y = eqToHom e) → ∃ e, X ≫ Y = eqToHom e := by
    rintro ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e.trans e', eqToHom_trans e e'⟩
  have wl {a b c : M} (g : a ⟶ b) {h k : b ⟶ c} {X : h ⟶ k} :
      (∃ e, X = eqToHom e) → ∃ e, g ◁ X = eqToHom e := by
    rintro ⟨e, rfl⟩
    exact ⟨_, whiskerLeft_eqToHom g e⟩
  have wr {a b c : M} {g h : a ⟶ b} {X : g ⟶ h} (k : b ⟶ c) :
      (∃ e, X = eqToHom e) → ∃ e, X ▷ k = eqToHom e := by
    rintro ⟨e, rfl⟩
    exact ⟨_, eqToHom_whiskerRight e k⟩
  have idP {a b : M} (g : a ⟶ b) : ∃ e, 𝟙 g = eqToHom e := ⟨rfl, (eqToHom_refl _ _).symm⟩
  have isoP {a b : M} {g h : a ⟶ b} (i : g ≅ h) :
      (∃ e, i = eqToIso e) → (∃ e, i.hom = eqToHom e) ∧ ∃ e, i.inv = eqToHom e := by
    rintro ⟨e, rfl⟩
    exact ⟨⟨e, rfl⟩, ⟨e.symm, rfl⟩⟩
  have m2 {a a' b b' : M} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {X : f ⟶ f'} {Y : g ⟶ g'} :
      (∃ e, X = eqToHom e) → (∃ e, Y = eqToHom e) →
      ∃ e, S.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (X ×ₘ Y) = eqToHom e := by
    rintro ⟨e, rfl⟩ ⟨e', rfl⟩
    subst e e'
    exact ⟨rfl, S.tensor.map₂_id _⟩
  have cub2 {a a' a'' b b' b'' : M} (f : a ⟶ a') (g₁ : b ⟶ b') (k : a' ⟶ a'') (g₂ : b' ⟶ b'') :
      (∃ h, k = eqToHom h) → (∃ e, (S.tensor.mapComp (f ×ₘ g₁) (k ×ₘ g₂)).hom = eqToHom e) ∧
        ∃ e, (S.tensor.mapComp (f ×ₘ g₁) (k ×ₘ g₂)).inv = eqToHom e := by
    rintro ⟨h, rfl⟩
    subst h
    exact isoP _ (hG.isCubical.2.1 f g₁ g₂)
  have cub3 {a a' a'' b b' b'' : M} (f₁ : a ⟶ a') (k : b ⟶ b') (f₂ : a' ⟶ a'') (g : b' ⟶ b'') :
      (∃ h, k = eqToHom h) → (∃ e, (S.tensor.mapComp (f₁ ×ₘ k) (f₂ ×ₘ g)).hom = eqToHom e) ∧
        ∃ e, (S.tensor.mapComp (f₁ ×ₘ k) (f₂ ×ₘ g)).inv = eqToHom e := by
    rintro ⟨h, rfl⟩
    subst h
    exact isoP _ (hG.isCubical.2.2 f₁ f₂ g)
  have same {a b : M} {g h : a ⟶ b} (X Y : g ⟶ h) :
      (∃ e, X = eqToHom e) → (∃ e, Y = eqToHom e) → X = Y := by
    rintro ⟨e, rfl⟩ ⟨e', rfl⟩
    rfl
  refine ⟨fun A B C D E => ?_, fun A C D => ?_, fun A A' D => ?_⟩ <;>
  · simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, TensorAssociator.tensorIso3, tensorator,
      TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso, Iso.prod_hom, Iso.prod_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
    apply same <;>
      repeat' (first
        | exact idP _
        | exact (isoP _ (hG.pentagonator _ _ _ _)).1
        | exact (isoP _ (hG.assocNat _ _ _)).1
        | exact (isoP _ (hG.assocNat _ _ _)).2
        | exact (isoP _ (hG.isCubical.1 _)).1
        | exact (isoP _ (hG.isCubical.1 _)).2
        | exact (isoP _ (hG.leftApp _ _)).1
        | exact (isoP _ (hG.leftApp _ _)).2
        | exact (isoP _ (hG.middleApp _ _)).1
        | exact (isoP _ (hG.middleApp _ _)).2
        | exact (isoP _ (hG.rightApp _ _)).1
        | exact (isoP _ (hG.rightApp _ _)).2
        | exact (isoP _ ⟨_, Bicategory.Strict.associator_eqToIso _ _ _⟩).1
        | exact (isoP _ ⟨_, Bicategory.Strict.associator_eqToIso _ _ _⟩).2
        | exact (isoP _ ⟨_, Bicategory.Strict.leftUnitor_eqToIso _⟩).1
        | exact (isoP _ ⟨_, Bicategory.Strict.leftUnitor_eqToIso _⟩).2
        | exact (isoP _ ⟨_, Bicategory.Strict.rightUnitor_eqToIso _⟩).1
        | exact (isoP _ ⟨_, Bicategory.Strict.rightUnitor_eqToIso _⟩).2
        | (refine (cub2 _ _ _ _ ?_).1; first
            | exact ⟨rfl, rfl⟩ | exact ⟨rfl, Bicategory.Strict.id_comp _⟩)
        | (refine (cub2 _ _ _ _ ?_).2; first
            | exact ⟨rfl, rfl⟩ | exact ⟨rfl, Bicategory.Strict.id_comp _⟩)
        | (refine (cub3 _ _ _ _ ?_).1; exact ⟨rfl, rfl⟩)
        | (refine (cub3 _ _ _ _ ?_).2; exact ⟨rfl, rfl⟩)
        | apply comp
        | apply wl
        | apply wr
        | apply m2)

/-- The pentagonator of a Gray monoid satisfies the associahedron axiom (SM1): the monoidal
bicategory of Definition 2.26 needs no hypothesis `π.Associahedron` beside `IsGrayMonoid`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.26.
Catalogue: qt-def-semistrict-monoidal-2-category-gray-monoid. -/
theorem IsGrayMonoid.associahedron (hG : IsGrayMonoid S π ν) : π.Associahedron :=
  hG.monoidalAxioms.1

/-- The 2-unitors of a Gray monoid satisfy the unit axiom (SM2.i), `TwoUnitors.UnitPrism₂`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.26.
Catalogue: qt-def-semistrict-monoidal-2-category-gray-monoid. -/
theorem IsGrayMonoid.unitPrism₂ (hG : IsGrayMonoid S π ν) : ν.UnitPrism₂ π :=
  hG.monoidalAxioms.2.1

/-- The 2-unitors of a Gray monoid satisfy the unit axiom (SM2.ii), `TwoUnitors.UnitPrism₃`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.26.
Catalogue: qt-def-semistrict-monoidal-2-category-gray-monoid. -/
theorem IsGrayMonoid.unitPrism₃ (hG : IsGrayMonoid S π ν) : ν.UnitPrism₃ π :=
  hG.monoidalAxioms.2.2

end CategoryTheory.Bicategory
