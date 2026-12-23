import Canon.CategoryTheory.Preadditive.GroupCompletion
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Data.Int.Cast.Lemmas

universe v u

open CategoryTheory Limits SemiadditiveOfBinaryBiproducts

namespace CategoryTheory

section General

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Agreement: a category with a zero object, finite products and binary biproducts is
pre-additive in Schwede's sense. -/
theorem isSemiadditive_of_hasBinaryBiproducts [HasZeroObject C] [HasFiniteProducts C]
    [HasBinaryBiproducts C] : IsSemiadditive C where
  hasZeroObject := inferInstance
  bijective_precomp_inl_inr A B X := by
    have hl : prod.lift (𝟙 A) (0 : A ⟶ B) ≫ (biprod.isoProd A B).inv = biprod.inl := by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.isoProd_inv, biprod.lift_fst, biprod.inl_fst]
        exact prod.lift_fst _ _
      · rw [Category.assoc, biprod.isoProd_inv, biprod.lift_snd, biprod.inl_snd]
        exact prod.lift_snd _ _
    have hr : prod.lift (0 : B ⟶ A) (𝟙 B) ≫ (biprod.isoProd A B).inv = biprod.inr := by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.isoProd_inv, biprod.lift_fst, biprod.inr_fst]
        exact prod.lift_fst _ _
      · rw [Category.assoc, biprod.isoProd_inv, biprod.lift_snd, biprod.inr_snd]
        exact prod.lift_snd _ _
    have hl' : biprod.inl ≫ (biprod.isoProd A B).hom = prod.lift (𝟙 A) 0 := by
      rw [← hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hr' : biprod.inr ≫ (biprod.isoProd A B).hom = prod.lift 0 (𝟙 B) := by
      rw [← hr, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ⟨fun f g h ↦ ?_, ?_⟩
    · have h₁ : prod.lift (𝟙 A) 0 ≫ f = prod.lift (𝟙 A) 0 ≫ g := congrArg _root_.Prod.fst h
      have h₂ : prod.lift 0 (𝟙 B) ≫ f = prod.lift 0 (𝟙 B) ≫ g := congrArg _root_.Prod.snd h
      have : (biprod.isoProd A B).hom ≫ f = (biprod.isoProd A B).hom ≫ g := by
        apply biprod.hom_ext'
        · exact ((reassoc_of% hl') f).trans (h₁.trans ((reassoc_of% hl') g).symm)
        · exact ((reassoc_of% hr') f).trans (h₂.trans ((reassoc_of% hr') g).symm)
      simpa only [Iso.inv_hom_id_assoc] using congrArg ((biprod.isoProd A B).inv ≫ ·) this
    · rintro ⟨a, b⟩
      refine ⟨(biprod.isoProd A B).inv ≫ biprod.desc a b, ?_⟩
      exact _root_.Prod.ext (((reassoc_of% hl) (biprod.desc a b)).trans (biprod.inl_desc a b))
        (((reassoc_of% hr) (biprod.desc a b)).trans (biprod.inr_desc a b))

/-- Characterisation: in a pre-additive category the product `A × B`, with the projections and
`i₁ = (𝟙, 0)`, `i₂ = (0, 𝟙)`, is a binary biproduct; so Mathlib's biproduct addition applies. -/
theorem IsSemiadditive.hasBinaryBiproducts [HasFiniteProducts C] (h : IsSemiadditive C) :
    HasBinaryBiproducts C where
  has_binary_biproduct A B := by
    let e : ∀ T : C, (A ⨯ B ⟶ T) ≃ (A ⟶ T) × (B ⟶ T) := fun T ↦
      Equiv.ofBijective _ (h.bijective_precomp_inl_inr A B T)
    exact HasBinaryBiproduct.mk
      { bicone :=
          { pt := A ⨯ B, fst := prod.fst, snd := prod.snd
            inl := prod.lift (𝟙 A) 0, inr := prod.lift 0 (𝟙 B)
            inl_fst := prod.lift_fst _ _, inl_snd := prod.lift_snd _ _
            inr_fst := prod.lift_fst _ _, inr_snd := prod.lift_snd _ _ }
        isBilimit :=
          { isLimit := BinaryFan.IsLimit.mk _ (fun f g ↦ prod.lift f g)
              (fun f g ↦ prod.lift_fst f g) (fun f g ↦ prod.lift_snd f g)
              (fun f g m h₁ h₂ ↦ prod.hom_ext (by rw [prod.lift_fst]; exact h₁)
                (by rw [prod.lift_snd]; exact h₂))
            isColimit := BinaryCofan.IsColimit.mk _ (fun f g ↦ (e _).symm (f, g))
              (fun f g ↦ congrArg _root_.Prod.fst ((e _).apply_symm_apply (f, g)))
              (fun f g ↦ congrArg _root_.Prod.snd ((e _).apply_symm_apply (f, g)))
              (fun f g m h₁ h₂ ↦ (e _).eq_symm_apply.mpr (_root_.Prod.ext h₁ h₂)) } }

variable [HasBinaryBiproducts C]

/-- The biproduct addition computed through any limit bicone. -/
theorem rightAdd_eq_of_isLimit {X Y : C} (b : BinaryBicone X X) (hb : IsLimit b.toCone)
    (f g : X ⟶ Y) (l : X ⟶ b.pt) (hl₁ : l ≫ b.fst = 𝟙 X) (hl₂ : l ≫ b.snd = 𝟙 X)
    (d : b.pt ⟶ Y) (hd₁ : b.inl ≫ d = f) (hd₂ : b.inr ≫ d = g) :
    rightAdd X Y f g = l ≫ d := by
  obtain ⟨φ, hφ₁', hφ₂'⟩ : ∃ φ : X ⊞ X ⟶ b.pt, φ ≫ b.fst = biprod.fst ∧ φ ≫ b.snd = biprod.snd :=
    let l := BinaryFan.IsLimit.lift' hb (biprod.fst : X ⊞ X ⟶ X) biprod.snd
    ⟨l.1, l.2.1, l.2.2⟩
  have hlφ : biprod.lift (𝟙 X) (𝟙 X) ≫ φ = l := BinaryFan.IsLimit.hom_ext hb
    (show (biprod.lift (𝟙 X) (𝟙 X) ≫ φ) ≫ b.fst = l ≫ b.fst by
      rw [Category.assoc, hφ₁', hl₁, biprod.lift_fst])
    (show (biprod.lift (𝟙 X) (𝟙 X) ≫ φ) ≫ b.snd = l ≫ b.snd by
      rw [Category.assoc, hφ₂', hl₂, biprod.lift_snd])
  have hinl : biprod.inl ≫ φ = b.inl := BinaryFan.IsLimit.hom_ext hb
    (show (biprod.inl ≫ φ) ≫ b.fst = b.inl ≫ b.fst by
      rw [Category.assoc, hφ₁', biprod.inl_fst, b.inl_fst])
    (show (biprod.inl ≫ φ) ≫ b.snd = b.inl ≫ b.snd by
      rw [Category.assoc, hφ₂', biprod.inl_snd, b.inl_snd])
  have hinr : biprod.inr ≫ φ = b.inr := BinaryFan.IsLimit.hom_ext hb
    (show (biprod.inr ≫ φ) ≫ b.fst = b.inr ≫ b.fst by
      rw [Category.assoc, hφ₁', biprod.inr_fst, b.inr_fst])
    (show (biprod.inr ≫ φ) ≫ b.snd = b.inr ≫ b.snd by
      rw [Category.assoc, hφ₂', biprod.inr_snd, b.inr_snd])
  have hdesc : φ ≫ d = biprod.desc f g := biprod.hom_ext' _ _
    (by rw [← Category.assoc, hinl, hd₁, biprod.inl_desc])
    (by rw [← Category.assoc, hinr, hd₂, biprod.inr_desc])
  rw [rightAdd, ← hdesc, ← Category.assoc, hlφ]

section

attribute [local instance] addCommMonoidHomOfHasBinaryBiproducts

/-- Invertibility in the biproduct hom-monoid. -/
theorem isAddUnit_iff_rightAdd {X Y : C} (a : X ⟶ Y) :
    IsAddUnit a ↔ ∃ b, rightAdd X Y a b = 0 :=
  isAddUnit_iff_exists_neg

end

end General

section AbelianMonoids

/-- The zero homomorphisms make `AddCommMonCat` a category with zero morphisms. -/
instance : HasZeroMorphisms AddCommMonCat.{0} where
  zero _ _ := ⟨AddCommMonCat.ofHom 0⟩
  comp_zero _ _ := AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
  zero_comp _ _ _ f := AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ map_zero f.hom)

/-- The trivial monoid is a zero object of `AddCommMonCat`. -/
instance : HasZeroObject AddCommMonCat.{0} :=
  ⟨⟨AddCommMonCat.of PUnit,
    ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ AddCommMonCat.hom_ext (AddMonoidHom.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero]; rfl)⟩⟩,
     fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦
        Subsingleton.elim _ _)⟩⟩⟩⟩⟩

/-- The bicone `M × N` in `AddCommMonCat`. -/
def monBicone (M N : AddCommMonCat.{0}) : BinaryBicone M N where
  pt := AddCommMonCat.of (M × N)
  fst := AddCommMonCat.ofHom (AddMonoidHom.fst M N)
  snd := AddCommMonCat.ofHom (AddMonoidHom.snd M N)
  inl := AddCommMonCat.ofHom (AddMonoidHom.inl M N)
  inr := AddCommMonCat.ofHom (AddMonoidHom.inr M N)
  inl_fst := AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
  inl_snd := AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
  inr_fst := AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
  inr_snd := AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)

/-- `M × N` is a binary biproduct in `AddCommMonCat`. -/
def monBiconeIsBilimit (M N : AddCommMonCat.{0}) : (monBicone M N).IsBilimit where
  isLimit := BinaryFan.IsLimit.mk _ (fun f g ↦ AddCommMonCat.ofHom (f.hom.prod g.hom))
    (fun _ _ ↦ AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))
    (fun _ _ ↦ AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))
    (fun _ _ _ h₁ h₂ ↦ AddCommMonCat.hom_ext (AddMonoidHom.ext fun x ↦ _root_.Prod.ext
      (DFunLike.congr_fun (congrArg AddCommMonCat.Hom.hom h₁) x)
      (DFunLike.congr_fun (congrArg AddCommMonCat.Hom.hom h₂) x)))
  isColimit := BinaryCofan.IsColimit.mk _ (fun f g ↦ AddCommMonCat.ofHom (f.hom.coprod g.hom))
    (fun f g ↦ AddCommMonCat.hom_ext (AddMonoidHom.coprod_comp_inl f.hom g.hom))
    (fun f g ↦ AddCommMonCat.hom_ext (AddMonoidHom.coprod_comp_inr f.hom g.hom))
    (fun _ _ m h₁ h₂ ↦ AddCommMonCat.hom_ext ((AddMonoidHom.coprod_unique m.hom).symm.trans
      (congrArg₂ AddMonoidHom.coprod (congrArg AddCommMonCat.Hom.hom h₁)
        (congrArg AddCommMonCat.Hom.hom h₂))))

instance : HasBinaryBiproducts AddCommMonCat.{0} :=
  ⟨fun M N ↦ HasBinaryBiproduct.mk ⟨monBicone M N, monBiconeIsBilimit M N⟩⟩

instance : HasFiniteProducts AddCommMonCat.{0} :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Test (Example 2.5.6): the category of abelian monoids is pre-additive. -/
theorem isSemiadditive_addCommMonCat : IsSemiadditive AddCommMonCat.{0} :=
  isSemiadditive_of_hasBinaryBiproducts

/-- Test (Example 2.5.6): in abelian monoids, the addition of morphisms `(a ⊥ b) ∘ Δ` is the
pointwise sum of homomorphisms. -/
theorem rightAdd_hom_apply {M N : AddCommMonCat.{0}} (f g : M ⟶ N) (x : M) :
    (rightAdd M N f g).hom x = f.hom x + g.hom x := by
  rw [rightAdd_eq_of_isLimit (monBicone M M) (monBiconeIsBilimit M M).isLimit f g
    (AddCommMonCat.ofHom ((AddMonoidHom.id M).prod (AddMonoidHom.id M)))
    (AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))
    (AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))
    (AddCommMonCat.ofHom (f.hom.coprod g.hom))
    (AddCommMonCat.hom_ext (AddMonoidHom.coprod_comp_inl f.hom g.hom))
    (AddCommMonCat.hom_ext (AddMonoidHom.coprod_comp_inr f.hom g.hom))]
  rfl

/-- Invertibility in the biproduct hom-monoid of abelian monoids is pointwise. -/
theorem exists_rightAdd_eq_zero_iff {M N : AddCommMonCat.{0}} (a : M ⟶ N) :
    (∃ b, rightAdd M N a b = 0) ↔ ∃ b : M ⟶ N, ∀ x, a.hom x + b.hom x = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun x ↦ ?_⟩
    have := DFunLike.congr_fun (congrArg AddCommMonCat.Hom.hom hb) x
    rw [rightAdd_hom_apply] at this
    exact this
  · rintro ⟨b, hb⟩
    exact ⟨b, AddCommMonCat.hom_ext (AddMonoidHom.ext fun x ↦ by
      rw [rightAdd_hom_apply]; exact hb x)⟩

/-- Test (Example 2.5.6): an abelian group is a group-like abelian monoid. -/
theorem isGroupLike_of_addCommGroup (A : Type) [AddCommGroup A] :
    IsGroupLike (AddCommMonCat.of A) :=
  (isAddUnit_iff_rightAdd _).2 <| (exists_rightAdd_eq_zero_iff _).2
    ⟨AddCommMonCat.ofHom (-AddMonoidHom.id A), fun x ↦ add_neg_cancel x⟩

/-- Test (Example 2.5.6): every element of a group-like abelian monoid is invertible. -/
theorem IsGroupLike.isAddUnit {M : AddCommMonCat.{0}} (h : IsGroupLike M) (m : M) :
    IsAddUnit m := by
  obtain ⟨b, hb⟩ := (exists_rightAdd_eq_zero_iff _).1 ((isAddUnit_iff_rightAdd _).1 h)
  exact IsAddUnit.of_add_eq_zero (b.hom m) (hb m)

/-- Non-instance: the abelian monoid `ℕ` is not group-like. -/
theorem not_isGroupLike_nat : ¬ IsGroupLike (AddCommMonCat.of ℕ) := fun h ↦ by
  obtain ⟨b, hb⟩ := (exists_rightAdd_eq_zero_iff _).1 ((isAddUnit_iff_rightAdd _).1 h)
  exact one_ne_zero (Nat.isAddUnit_iff.1 (IsAddUnit.of_add_eq_zero (b.hom 1) (hb (1 : ℕ))))

/-- The inclusion `ℕ → ℤ`, the Grothendieck group of `ℕ`. -/
def natCastHom : AddCommMonCat.of ℕ ⟶ AddCommMonCat.of ℤ :=
  AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ)

/-- The inclusion `ℕ → ℤ` is invertible in the monoid of homomorphisms `ℕ → ℤ`. -/
theorem exists_rightAdd_natCastHom : ∃ b, rightAdd _ _ natCastHom b = 0 :=
  (exists_rightAdd_eq_zero_iff _).2
    ⟨natCastHom ≫ AddCommMonCat.ofHom (-AddMonoidHom.id ℤ), fun x ↦ add_neg_cancel (x : ℤ)⟩

/-- Test (Example 2.5.6): the Grothendieck group map `ℕ → ℤ` is a group completion. -/
theorem isGroupCompletion_natCastHom : IsGroupCompletion natCastHom where
  injective T f g h := by
    have h1 : f.hom 1 = g.hom 1 := DFunLike.congr_fun (congrArg AddCommMonCat.Hom.hom h) (1 : ℕ)
    exact AddCommMonCat.hom_ext (AddMonoidHom.ext_int h1)
  range_eq T := by
    ext a
    simp only [Set.mem_range, Set.mem_ofPred_eq, isAddUnit_iff_rightAdd,
      exists_rightAdd_eq_zero_iff]
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨natCastHom ≫ AddCommMonCat.ofHom (-AddMonoidHom.id ℤ) ≫ f, fun x ↦ ?_⟩
      show f.hom (x : ℤ) + f.hom (-(x : ℤ)) = 0
      rw [← map_add, add_neg_cancel, map_zero]
    · rintro ⟨b, hb⟩
      let u : AddUnits T := ⟨a.hom 1, b.hom 1, hb 1, (add_comm _ _).trans (hb 1)⟩
      refine ⟨AddCommMonCat.ofHom ((AddUnits.coeHom T).comp (zmultiplesHom (AddUnits T) u)),
        AddCommMonCat.hom_ext (AddMonoidHom.ext fun n ↦ ?_)⟩
      show (((n : ℤ) • u : AddUnits T) : T) = a.hom n
      rw [natCast_zsmul, AddUnits.val_nsmul_eq_nsmul_val]
      show n • a.hom 1 = a.hom n
      rw [← map_nsmul]
      congr 1
      simp

/-- Non-instance: the map `0 → ℤ` is not a group completion (restriction to `0` is not
injective), although its image condition holds. -/
theorem not_isGroupCompletion_fromZero :
    ¬ IsGroupCompletion (0 : AddCommMonCat.of PUnit ⟶ AddCommMonCat.of ℤ) := fun h ↦ by
  have h1 : 𝟙 (AddCommMonCat.of ℤ) = 0 := h.injective _ (by simp)
  have h2 : (1 : ℤ) = 0 := DFunLike.congr_fun (congrArg AddCommMonCat.Hom.hom h1) (1 : ℤ)
  exact absurd h2 one_ne_zero

/-- Non-instance: the map `ℕ → 0` is not a group completion (the invertible map `ℕ → ℤ` does not
factor through `0`), although restriction along it is injective. -/
theorem not_isGroupCompletion_toZero :
    ¬ IsGroupCompletion (0 : AddCommMonCat.of ℕ ⟶ AddCommMonCat.of PUnit) := fun h ↦ by
  obtain ⟨f, hf⟩ : natCastHom ∈ Set.range (fun f : AddCommMonCat.of PUnit ⟶ AddCommMonCat.of ℤ ↦
      (0 : AddCommMonCat.of ℕ ⟶ AddCommMonCat.of PUnit) ≫ f) := by
    rw [h.range_eq]
    exact (isAddUnit_iff_rightAdd _).2 exists_rightAdd_natCastHom
  simp only [zero_comp] at hf
  have h0 : (0 : ℤ) = 1 := DFunLike.congr_fun (congrArg AddCommMonCat.Hom.hom hf) (1 : ℕ)
  exact absurd h0.symm one_ne_zero

/-- The inclusion `A× → A` of the invertible elements of an abelian monoid. -/
def addUnitsCoeHom (A : Type) [AddCommMonoid A] :
    AddCommMonCat.of (AddUnits A) ⟶ AddCommMonCat.of A :=
  AddCommMonCat.ofHom (AddUnits.coeHom A)

/-- Example 2.5.6: for an abelian monoid `A`, the inclusion `addUnitsCoeHom A` of the subgroup
of invertible elements into `A` is a unit morphism. -/
theorem isUnitMorphism_addUnitsCoeHom (A : Type) [AddCommMonoid A] :
    IsUnitMorphism (addUnitsCoeHom A) where
  injective T f g h := AddCommMonCat.hom_ext (AddMonoidHom.ext fun t ↦
    AddUnits.ext (DFunLike.congr_fun (congrArg AddCommMonCat.Hom.hom h) t))
  range_eq T := by
    ext a
    simp only [Set.mem_range, Set.mem_ofPred_eq, isAddUnit_iff_rightAdd,
      exists_rightAdd_eq_zero_iff]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f ≫ AddCommMonCat.ofHom (-AddMonoidHom.id _) ≫ addUnitsCoeHom A,
        fun t ↦ AddUnits.add_neg (f.hom t)⟩
    · rintro ⟨b, hb⟩
      let v : T →+ AddUnits A :=
        { toFun := fun t ↦ ⟨a.hom t, b.hom t, hb t, (add_comm _ _).trans (hb t)⟩
          map_zero' := AddUnits.ext (map_zero a.hom)
          map_add' := fun s t ↦ AddUnits.ext (map_add a.hom s t) }
      exact ⟨AddCommMonCat.ofHom v, AddCommMonCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)⟩

/-- Non-instance: the identity of `ℕ` is not a unit morphism (`𝟙 ℕ` is not invertible in the
monoid of endomorphisms of `ℕ`). -/
theorem not_isUnitMorphism_id_nat : ¬ IsUnitMorphism (𝟙 (AddCommMonCat.of ℕ)) := fun h ↦ by
  have hmem : 𝟙 (AddCommMonCat.of ℕ) ∈
      Set.range (fun f : AddCommMonCat.of ℕ ⟶ AddCommMonCat.of ℕ ↦ f ≫ 𝟙 _) :=
    ⟨𝟙 _, Category.comp_id _⟩
  rw [h.range_eq] at hmem
  obtain ⟨b, hb⟩ := (exists_rightAdd_eq_zero_iff _).1 ((isAddUnit_iff_rightAdd _).1 hmem)
  exact one_ne_zero (Nat.isAddUnit_iff.1 (IsAddUnit.of_add_eq_zero (b.hom 1) (hb (1 : ℕ))))

/-- Witness: the inclusion of the invertible elements `ℤ × 0 → ℤ × ℕ` of the abelian monoid
`ℤ × ℕ` is a unit morphism in `AddCommMonCat`; it is neither trivial nor an isomorphism
(Schwede, Global homotopy theory, Example 2.5.6).
Catalogue: ht-def-units-of-a-monoid-like-object. -/
theorem isUnitMorphism_intProdNat_prepWitness :
    IsUnitMorphism (addUnitsCoeHom (ℤ × ℕ)) :=
  isUnitMorphism_addUnitsCoeHom (ℤ × ℕ)

end AbelianMonoids

section Agreement

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteProducts C]
  [HasBinaryBiproducts C]

/-- Agreement (Construction 2.5.1): in a pre-additive category, Mathlib's biproduct addition
`rightAdd A X a b` is Schwede's `a + b = (a ⊥ b) ∘ Δ`, where `Δ = (𝟙 A, 𝟙 A) : A → A × A`
is the diagonal and `a ⊥ b : A × A → X` is the unique morphism with `(a ⊥ b) i₁ = a` and
`(a ⊥ b) i₂ = b`, `i₁ = (𝟙, 0)`, `i₂ = (0, 𝟙)`.
Catalogue: ht-con-addition-of-morphisms-in-a-pre-additive-category. -/
theorem rightAdd_mathlib_agreement (h : IsSemiadditive C) {A X : C} (a b : A ⟶ X) :
    rightAdd A X a b = prod.lift (𝟙 A) (𝟙 A) ≫
      (Equiv.ofBijective _ (h.bijective_precomp_inl_inr A A X)).symm (a, b) :=
  rightAdd_eq_of_isLimit
    { pt := A ⨯ A, fst := prod.fst, snd := prod.snd
      inl := prod.lift (𝟙 A) 0, inr := prod.lift 0 (𝟙 A)
      inl_fst := prod.lift_fst _ _, inl_snd := prod.lift_snd _ _
      inr_fst := prod.lift_fst _ _, inr_snd := prod.lift_snd _ _ }
    (BinaryFan.IsLimit.mk _ (fun f g ↦ prod.lift f g)
      (fun f g ↦ prod.lift_fst f g) (fun f g ↦ prod.lift_snd f g)
      (fun f g m h₁ h₂ ↦ prod.hom_ext (by rw [prod.lift_fst]; exact h₁)
        (by rw [prod.lift_snd]; exact h₂)))
    a b _ (prod.lift_fst _ _) (prod.lift_snd _ _) _
    (congrArg _root_.Prod.fst
      ((Equiv.ofBijective _ (h.bijective_precomp_inl_inr A A X)).apply_symm_apply (a, b)))
    (congrArg _root_.Prod.snd
      ((Equiv.ofBijective _ (h.bijective_precomp_inl_inr A A X)).apply_symm_apply (a, b)))

end Agreement

end CategoryTheory
