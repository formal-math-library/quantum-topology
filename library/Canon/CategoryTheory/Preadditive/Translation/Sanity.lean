import Canon.CategoryTheory.Preadditive.Translation
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Homology.HomotopyCategory

universe v u

namespace CategoryTheory.Endofunctor.Coalgebra

open Limits

section Helpers

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The differential object `(X, 0)` for the identity translation. -/
abbrev trivialDiff (X : A) : Coalgebra (𝟭 A) := ⟨X, 0⟩

/-- An `A`-morphism as a morphism of differential objects with zero differential. -/
abbrev trivialDiffHom {X Y : A} (f : X ⟶ Y) : trivialDiff X ⟶ trivialDiff Y :=
  ⟨f, by change (0 : X ⟶ X) ≫ f = f ≫ 0; simp⟩

/-- The zero morphism of differential objects for the identity translation. -/
abbrev zeroHom (X Y : Coalgebra (𝟭 A)) : X ⟶ Y :=
  ⟨0, by change X.str ≫ (0 : X.V ⟶ Y.V) = 0 ≫ Y.str; simp⟩

/-- The contractible differential object `P ⊞ P` with differential `(p, q) ↦ (q, 0)`
for the identity translation. -/
noncomputable abbrev contractible [HasBinaryBiproducts A] (P : A) : Coalgebra (𝟭 A) :=
  ⟨P ⊞ P, biprod.snd ≫ biprod.inl⟩

end Helpers

/-- Test (of the redirect target `qt-def-additive-functor`): the identity functor on an
additive category is additive.

Catalogue: ht-def-additive-functor-2. -/
theorem functor_id_additive {A : Type u} [Category.{v} A] [Preadditive A] : (𝟭 A).Additive :=
  inferInstance

/-- Non-instance of `d ∘ d = 0`: the differential object `(ℤ, id)` for the identity translation
on abelian groups has `(T d) ∘ d ≠ 0`, so differential objects are not required to be complexes.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem exists_str_comp_map_str_ne_zero :
    ∃ X : Coalgebra (𝟭 AddCommGrpCat.{0}), X.str ≫ (𝟭 _).map X.str ≠ 0 := by
  refine ⟨⟨AddCommGrpCat.of ℤ, 𝟙 _⟩, fun h => ?_⟩
  have h1 := congrArg (fun φ => φ.hom (1 : ℤ)) h
  simp at h1

section IdentityTranslation

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- With zero differentials and the identity translation, two morphisms are homotopic exactly
when they are equal.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem homotopic_trivialDiffHom_iff {X Y : A} (f g : X ⟶ Y) :
    Homotopic (trivialDiffHom f) (trivialDiffHom g) ↔ f = g := by
  constructor
  · rintro ⟨s⟩
    let t : X ⟶ Y := s.hom
    have h : t ≫ (0 : Y ⟶ Y) + (0 : X ⟶ X) ≫ t = f - g := s.comm
    rw [comp_zero, zero_comp, add_zero] at h
    exact sub_eq_zero.mp h.symm
  · rintro rfl
    refine ⟨⟨0, ?_⟩⟩
    change (0 : X ⟶ Y) ≫ (0 : Y ⟶ Y) + (0 : X ⟶ X) ≫ (0 : X ⟶ Y) = f - f
    simp

/-- The contractible object `P ⊞ P` (differential `(p, q) ↦ (q, 0)`, identity translation) has
identity homotopic to zero, via `s = (p, q) ↦ (0, p)`: `d s + s d = 1`.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem homotopic_id_zero_contractible [HasBinaryBiproducts A] (P : A) :
    Homotopic (𝟙 (contractible P)) (zeroHom _ _) := by
  refine ⟨⟨biprod.fst ≫ biprod.inr, ?_⟩⟩
  let i₁ : P ⟶ P ⊞ P := biprod.inl
  let i₂ : P ⟶ P ⊞ P := biprod.inr
  let p₁ : P ⊞ P ⟶ P := biprod.fst
  let p₂ : P ⊞ P ⟶ P := biprod.snd
  change (p₁ ≫ i₂) ≫ (p₂ ≫ i₁) + (p₂ ≫ i₁) ≫ (p₁ ≫ i₂) = 𝟙 (P ⊞ P) - 0
  simp only [i₁, i₂, p₁, p₂, Category.assoc, biprod.inr_snd_assoc, biprod.inl_fst_assoc,
    sub_zero]
  exact biprod.total

/-- With zero differentials and the identity translation, a homotopy equivalence is an
isomorphism (both composites must be homotopic to identities).

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem isIso_of_isHomotopyEquivalence_trivialDiffHom {X Y : A} (f : X ⟶ Y)
    (hf : IsHomotopyEquivalence (trivialDiffHom f)) : IsIso f := by
  obtain ⟨g, ⟨s₁⟩, ⟨s₂⟩⟩ := hf
  let t₁ : X ⟶ X := s₁.hom
  let t₂ : Y ⟶ Y := s₂.hom
  let g' : Y ⟶ X := g.f
  have h₁ : t₁ ≫ (0 : X ⟶ X) + (0 : X ⟶ X) ≫ t₁ = f ≫ g' - 𝟙 X := s₁.comm
  have h₂ : t₂ ≫ (0 : Y ⟶ Y) + (0 : Y ⟶ Y) ≫ t₂ = g' ≫ f - 𝟙 Y := s₂.comm
  rw [comp_zero, zero_comp, add_zero] at h₁ h₂
  exact ⟨⟨g', sub_eq_zero.mp h₁.symm, sub_eq_zero.mp h₂.symm⟩⟩

/-- With zero differentials and the identity translation, the inclusion `X ⟶ X ⊞ Y` is a
cofibration (complement `Y`).

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem isCofibration_trivialDiffHom_inl [HasBinaryBiproducts A] (X Y : A) :
    IsCofibration (trivialDiffHom (biprod.inl : X ⟶ X ⊞ Y)) := by
  refine ⟨Y, biprod.inr, ?_⟩
  change IsIso (biprod.desc (biprod.inl : X ⟶ X ⊞ Y) biprod.inr)
  rw [show biprod.desc (biprod.inl : X ⟶ X ⊞ Y) biprod.inr = 𝟙 (X ⊞ Y) by
    apply biprod.hom_ext' <;> simp]
  infer_instance

/-- The mapping cone of the identity of a differential object (identity translation) is
contractible: its identity is homotopic to zero via `s = (x', x) ↦ (0, x')`.

Catalogue: ht-con-shift-and-mapping-cone-of-differential-objects. -/
theorem homotopic_id_zero_mappingCone_id [HasBinaryBiproducts A] (X : Coalgebra (𝟭 A)) :
    Homotopic (𝟙 (mappingCone (𝟙 X))) (zeroHom _ _) := by
  refine ⟨⟨biprod.fst ≫ biprod.inr, ?_⟩⟩
  let d : X.V ⟶ X.V := X.str
  let i₁ : X.V ⟶ X.V ⊞ X.V := biprod.inl
  let i₂ : X.V ⟶ X.V ⊞ X.V := biprod.inr
  let s : X.V ⊞ X.V ⟶ X.V ⊞ X.V := biprod.fst ≫ i₂
  let D : X.V ⊞ X.V ⟶ X.V ⊞ X.V := biprod.desc (d ≫ i₁) (𝟙 X.V ≫ i₁ - d ≫ i₂)
  change s ≫ D + D ≫ s = 𝟙 (X.V ⊞ X.V) - 0
  apply biprod.hom_ext' <;>
    simp [s, D, d, i₁, i₂, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp]

end IdentityTranslation

/-- For additive `T`, the shift passes to homotopy classes (Schwede E.IV.10 (3)): a homotopy
`s` from `f` to `g` gives the homotopy `-T s` from `f[1]` to `g[1]`.

Catalogue: ht-con-shift-and-mapping-cone-of-differential-objects. -/
theorem homotopic_shift_map {A : Type u} [Category.{v} A] [Preadditive A] {T : A ⥤ A}
    [T.Additive] {X Y : Coalgebra T} {f g : X ⟶ Y} (h : Homotopic f g) :
    Homotopic ((shift T).map f) ((shift T).map g) := by
  obtain ⟨s⟩ := h
  refine ⟨⟨-T.map s.hom, ?_⟩⟩
  change (-T.map s.hom) ≫ (-T.map Y.str) + T.map (-T.map X.str) ≫ T.map (-T.map s.hom) =
    T.map (T.map f.f) - T.map (T.map g.f)
  rw [Functor.map_neg, Functor.map_neg, Preadditive.neg_comp_neg, Preadditive.neg_comp_neg,
    ← T.map_comp, ← T.map_comp, ← T.map_add, s.comm, T.map_sub]

section General

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A] {T : A ⥤ A}

/-- A cofibration of differential objects has a split-monomorphic underlying morphism.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem IsCofibration.isSplitMono {X Y : Coalgebra T} {f : X ⟶ Y} (hf : IsCofibration f) :
    IsSplitMono f.f := by
  obtain ⟨C, g, hiso⟩ := hf
  refine IsSplitMono.mk' ⟨inv (biprod.desc f.f g) ≫ biprod.fst, ?_⟩
  calc f.f ≫ inv (biprod.desc f.f g) ≫ biprod.fst
      = (biprod.inl ≫ biprod.desc f.f g) ≫ inv (biprod.desc f.f g) ≫ biprod.fst := by
        rw [biprod.inl_desc]
    _ = 𝟙 _ := by rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_fst]

/-- The inclusion `X' ⟶ X' ⊞ T X` underlies a morphism of differential objects into the mapping
cone of `f : X ⟶ X'`.

Catalogue: ht-con-shift-and-mapping-cone-of-differential-objects. -/
theorem str_comp_map_inl_mappingCone {X Y : Coalgebra T} (f : X ⟶ Y) :
    Y.str ≫ T.map (biprod.inl : Y.V ⟶ Y.V ⊞ T.obj X.V) =
      (biprod.inl : Y.V ⟶ Y.V ⊞ T.obj X.V) ≫ (mappingCone f).str :=
  (biprod.inl_desc _ _).symm

/-- For additive `T`, the projection `X' ⊞ T X ⟶ T X` underlies a morphism of differential
objects from the mapping cone of `f : X ⟶ X'` to the shift `X[1] = (T X, -T d)`.

Catalogue: ht-con-shift-and-mapping-cone-of-differential-objects. -/
theorem mappingCone_str_comp_map_snd [T.Additive] {X Y : Coalgebra T} (f : X ⟶ Y) :
    (mappingCone f).str ≫ T.map (biprod.snd : Y.V ⊞ T.obj X.V ⟶ T.obj X.V) =
      (biprod.snd : Y.V ⊞ T.obj X.V ⟶ T.obj X.V) ≫ ((shift T).obj X).str := by
  have h₁ : T.map (biprod.inl : Y.V ⟶ Y.V ⊞ T.obj X.V) ≫ T.map biprod.snd = 0 := by
    rw [← T.map_comp, biprod.inl_snd, T.map_zero]
  have h₂ : T.map (biprod.inr : T.obj X.V ⟶ Y.V ⊞ T.obj X.V) ≫ T.map biprod.snd = 𝟙 _ := by
    rw [← T.map_comp, biprod.inr_snd, T.map_id]
  apply biprod.hom_ext' <;>
    simp [mappingCone, Preadditive.sub_comp, h₁, h₂]

end General

/-- Multiplication by `2` on `ℤ` is a monomorphism of abelian groups with zero differentials
(identity translation) that is not a cofibration: it has no retraction.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem not_isCofibration_two :
    ¬ IsCofibration (trivialDiffHom
      (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (2 : ℤ)) :
        AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ)) := by
  intro h
  obtain ⟨⟨⟨r, hr⟩⟩⟩ := h.isSplitMono
  have h1 := congrArg (fun φ => φ.hom (1 : ℤ)) hr
  let φ : ℤ →+ ℤ := r.hom
  have h2 : φ 2 = 1 := by simpa using h1
  have h3 : φ 2 = φ 1 + φ 1 := by rw [← map_add, one_add_one_eq_two]
  omega

open ZeroObject in
/-- A homotopy equivalence that is not an isomorphism (identity translation on abelian groups):
the map from the contractible object `ℤ ⊞ ℤ` (differential `(p, q) ↦ (q, 0)`) to the zero
differential object, with inverse the zero map; its underlying morphism is not invertible.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem isHomotopyEquivalence_contractible_toZero :
    IsHomotopyEquivalence
        (zeroHom (contractible (AddCommGrpCat.of ℤ)) (trivialDiff (0 : AddCommGrpCat.{0}))) ∧
      ¬ IsIso (zeroHom (contractible (AddCommGrpCat.of ℤ))
        (trivialDiff (0 : AddCommGrpCat.{0}))).f := by
  let P := AddCommGrpCat.of ℤ
  refine ⟨⟨zeroHom _ _, ⟨⟨-(biprod.fst ≫ biprod.inr), ?_⟩⟩, ⟨⟨0, ?_⟩⟩⟩, fun h => ?_⟩
  · let i₁ : P ⟶ P ⊞ P := biprod.inl
    let i₂ : P ⟶ P ⊞ P := biprod.inr
    let p₁ : P ⊞ P ⟶ P := biprod.fst
    let p₂ : P ⊞ P ⟶ P := biprod.snd
    change (-(p₁ ≫ i₂)) ≫ (p₂ ≫ i₁) + (p₂ ≫ i₁) ≫ (-(p₁ ≫ i₂)) =
      (0 : P ⊞ P ⟶ 0) ≫ (0 : 0 ⟶ P ⊞ P) - 𝟙 (P ⊞ P)
    simp only [i₁, i₂, p₁, p₂, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
      biprod.inr_snd_assoc, biprod.inl_fst_assoc, zero_comp, zero_sub, ← neg_add, biprod.total]
  · exact (isZero_zero _).eq_of_src _ _
  · have hz : 𝟙 (P ⊞ P) = 0 := ((isIsoZeroEquiv (P ⊞ P) (0 : AddCommGrpCat.{0})) h).1
    have h1 := congrArg (fun φ => φ.hom (1 : ℤ))
      (show (𝟙 P : P ⟶ P) = 0 by
        rw [← biprod.inl_fst (X := P) (Y := P), ← Category.id_comp biprod.fst, hz,
          zero_comp, comp_zero])
    simp [P] at h1

/-- Inhabitant of `Homotopy`: the contracting homotopy `s = (p, q) ↦ (0, p)` from the identity to
the zero morphism of the contractible differential object `ℤ ⊞ ℤ` with differential
`(p, q) ↦ (q, 0)`, in abelian groups with the identity translation (Schwede, Symmetric spectra,
Exercise E.IV.10): `d s + s d = 1 - 0`.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
noncomputable def contrHomotopy_prepWitness :
    Homotopy (𝟙 (contractible (AddCommGrpCat.of ℤ))) (zeroHom _ _) where
  hom := biprod.fst ≫ biprod.inr
  comm := by
    let P := AddCommGrpCat.of ℤ
    let i₁ : P ⟶ P ⊞ P := biprod.inl
    let i₂ : P ⟶ P ⊞ P := biprod.inr
    let p₁ : P ⊞ P ⟶ P := biprod.fst
    let p₂ : P ⊞ P ⟶ P := biprod.snd
    change (p₁ ≫ i₂) ≫ (p₂ ≫ i₁) + (p₂ ≫ i₁) ≫ (p₁ ≫ i₂) = 𝟙 (P ⊞ P) - 0
    simp only [i₁, i₂, p₁, p₂, Category.assoc, biprod.inr_snd_assoc, biprod.inl_fst_assoc,
      sub_zero]
    exact biprod.total

/-- The inhabitant `contrHomotopy_prepWitness` is not the zero homotopy: it sends `(1, 0)` to
`(0, 1)`.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem contrHomotopy_prepWitness_hom_ne_zero :
    contrHomotopy_prepWitness.hom ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ => biprod.inl ≫ φ ≫ biprod.snd) h
  simp only [contrHomotopy_prepWitness, Functor.id_obj, Category.assoc,
    biprod.inr_snd, Category.comp_id, biprod.inl_fst, zero_comp, comp_zero] at h1
  have h2 := congrArg (fun φ => φ.hom (1 : ℤ)) h1
  simp at h2

/-- Agreement: Mathlib's `Functor.Additive` is the source's additive functor, a
functor between preadditive categories whose action on each morphism group is additive,
`F (f + g) = F f + F g`.

Catalogue: ht-def-additive-functor-2. -/
theorem functor_additive_iff_map_add {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) :
    Functor.Additive F ↔ ∀ {X Y : C} (f g : X ⟶ Y), F.map (f + g) = F.map f + F.map g :=
  ⟨fun _ _ _ _ _ => F.map_add, fun h => ⟨fun {_ _ f g} => h f g⟩⟩

/-- Agreement: Mathlib's `HomotopyCategory A (ComplexShape.up ℤ)` is the source's
homotopy category `K(A)`: every object is (the image of) a complex, every morphism is the class
of a chain map, and two chain maps have the same class exactly when they are chain homotopic.

Catalogue: ht-def-homotopy-category-of-chain-complexes-2. -/
theorem homotopyCategory_agreement {A : Type u} [Category.{v} A] [Preadditive A] :
    (∀ X : HomotopyCategory A (ComplexShape.up ℤ),
      ∃ K : CochainComplex A ℤ, (HomotopyCategory.quotient A _).obj K = X) ∧
    ∀ {K L : CochainComplex A ℤ},
      (∀ φ : (HomotopyCategory.quotient A _).obj K ⟶ (HomotopyCategory.quotient A _).obj L,
        ∃ f : K ⟶ L, (HomotopyCategory.quotient A _).map f = φ) ∧
      ∀ f g : K ⟶ L, (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f =
        (HomotopyCategory.quotient A _).map g ↔ Nonempty (_root_.Homotopy f g) :=
  ⟨HomotopyCategory.quotient_obj_surjective, fun {_ _} =>
    ⟨fun φ => (HomotopyCategory.quotient A _).map_surjective φ, fun f g =>
      ⟨fun h => ⟨HomotopyCategory.homotopyOfEq f g h⟩,
        fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy f g h⟩⟩⟩

/-- Separating example: the constant translation at `ℤ` on abelian groups is not additive (it sends
the zero endomorphism of `ℤ` to the identity). So the differential object `(ℤ, 0)` for this
translation, whose identity is not homotopic to itself when the translation may be any
endofunctor, is shut out of homotopies, which take the translation additive.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem not_additive_const_int :
    ¬ ((Functor.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)).Additive := by
  intro h
  have h0 := ((Functor.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)).map_zero
    (AddCommGrpCat.of ℤ) (AddCommGrpCat.of ℤ)
  have h1 := congrArg (fun φ => φ.hom (1 : ℤ)) h0
  simp at h1

#check_failure (fun X : Endofunctor.Coalgebra ((Functor.const AddCommGrpCat.{0}).obj
  (AddCommGrpCat.of ℤ)) => Homotopic (𝟙 X) (𝟙 X))

/-- Reflexivity of homotopy (Schwede E.IV.10 (2)): for an additive translation, every morphism of
differential objects is homotopic to itself by the zero homotopy. For a non-additive (constant)
translation this fails.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem homotopic_refl {A : Type u} [Category.{v} A] [Preadditive A] {T : A ⥤ A} [T.Additive]
    {X Y : Coalgebra T} (f : X ⟶ Y) : Homotopic f f :=
  ⟨⟨0, by simp⟩⟩

/-- Homotopy is an equivalence relation on the morphisms between two differential objects for an
additive translation (Schwede E.IV.10 (2)): the zero homotopy, the negative `-s` and the sum
`s₁ + s₂` of homotopies.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem homotopic_equivalence {A : Type u} [Category.{v} A] [Preadditive A] {T : A ⥤ A}
    [T.Additive] (X Y : Coalgebra T) :
    _root_.Equivalence (fun f g : X ⟶ Y => Homotopic f g) := by
  refine ⟨fun f => homotopic_refl f, ?_, ?_⟩
  · rintro f g ⟨s⟩
    refine ⟨⟨-s.hom, ?_⟩⟩
    rw [T.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, ← neg_add, s.comm, neg_sub]
  · rintro f g h ⟨s₁⟩ ⟨s₂⟩
    refine ⟨⟨s₁.hom + s₂.hom, ?_⟩⟩
    rw [T.map_add, Preadditive.add_comp, Preadditive.comp_add, add_add_add_comm, s₁.comm,
      s₂.comm, sub_add_sub_cancel]

/-- A sound, non-degenerate instance of homotopy with an additive translation: the identity of
the contractible differential object `ℤ ⊞ ℤ` (differential `(p, q) ↦ (q, 0)`, identity
translation) is homotopic to zero, by a homotopy that is not zero.

Catalogue: ht-def-differential-object-in-an-additive-category-with-translation. -/
theorem homotopic_id_zero_contractible_int :
    Homotopic (𝟙 (contractible (AddCommGrpCat.of ℤ))) (zeroHom _ _) :=
  ⟨contrHomotopy_prepWitness⟩

end CategoryTheory.Endofunctor.Coalgebra

