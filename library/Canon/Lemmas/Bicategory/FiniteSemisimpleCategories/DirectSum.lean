/-
Products of finite semisimple categories are their direct sums.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.HomCategory
import Canon.Lemmas.DeligneMonoidal.ZeroCategory

/-!
# Direct sums of finite semisimple categories

The product of two finite semisimple categories over an algebraically closed field is finite
semisimple and is their direct sum in the bicategory of finite semisimple categories, and the
zero category is a zero object there.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.hasFiniteDirectSums`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type w} [Field k]

/-- The product of two linear categories is preadditive coordinatewise. -/
@[reducible]
def prodPreadditive (C D : FinSemisimpleLinCat.{w, v, u} k) :
    Preadditive (C.carrier × D.carrier) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

attribute [local instance] prodPreadditive

/-- The product of two linear categories is linear coordinatewise. -/
@[reducible]
def prodLinear (C D : FinSemisimpleLinCat.{w, v, u} k) : Linear k (C.carrier × D.carrier) where
  homModule X Y := inferInstanceAs (Module k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

attribute [local instance] prodLinear

open ZeroObject in
/-- The product of two finite semisimple categories over an algebraically closed field is finite
semisimple. -/
theorem isFiniteSemisimpleCategory_prod [IsAlgClosed k] (C D : FinSemisimpleLinCat.{w, v, u} k) :
    IsFiniteSemisimpleCategory (C.carrier × D.carrier) k := by
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  have : HasZeroObject D := hasZeroObject_of_hasFiniteBiproducts D
  have : HasFiniteBiproducts (C.carrier × D.carrier) := ⟨fun n => ⟨fun F => HasBiproduct.mk
    ⟨{  pt := (⨁ fun j => (F j).1, ⨁ fun j => (F j).2)
        π := fun j => (biproduct.π _ j, biproduct.π _ j)
        ι := fun j => (biproduct.ι (fun j => (F j).1) j, biproduct.ι (fun j => (F j).2) j)
        ι_π := fun j j' => by
          by_cases h : j = j'
          · subst h
            rw [dif_pos rfl]
            exact Prod.ext (biproduct.ι_π_self _ _) (biproduct.ι_π_self _ _)
          · rw [dif_neg h]
            exact Prod.ext (biproduct.ι_π_ne _ h) (biproduct.ι_π_ne _ h) },
      isBilimitOfTotal _ (Prod.ext (Prod.fst_sum.trans biproduct.total)
        (Prod.snd_sum.trans biproduct.total))⟩⟩⟩
  have : IsIdempotentComplete (C.carrier × D.carrier) := ⟨fun X e he => by
    obtain ⟨Z, i, p, h, h'⟩ := IsIdempotentComplete.idempotents_split X.1 e.1
      (congrArg (fun t : X ⟶ X => t.1) he)
    obtain ⟨W, j, q, g, g'⟩ := IsIdempotentComplete.idempotents_split X.2 e.2
      (congrArg (fun t : X ⟶ X => t.2) he)
    exact ⟨(Z, W), (i, j), (p, q), Prod.ext h g, Prod.ext h' g'⟩⟩
  obtain ⟨I, _, X, oX, hX0, -, hdX⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  obtain ⟨J, _, Y, oY, hY0, -, hdY⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := D) k
  refine isFiniteSemisimpleCategory_of_regular k (fun {A B} f => ?_) (fun A B => ?_)
    (Sum.elim (fun i => (X i, (0 : D))) fun j => ((0 : C), Y j)) fun A hA => ?_
  · obtain ⟨g, hg⟩ := IsFiniteSemisimpleCategory.exists_regular (C := C) k f.1
    obtain ⟨g', hg'⟩ := IsFiniteSemisimpleCategory.exists_regular (C := D) k f.2
    exact ⟨(g, g'), Prod.ext hg hg'⟩
  · have : Module.Finite k (A.1 ⟶ B.1) := IsFiniteSemisimpleCategory.finiteDimensional_hom _ _
    have : Module.Finite k (A.2 ⟶ B.2) := IsFiniteSemisimpleCategory.finiteDimensional_hom _ _
    exact inferInstanceAs (Module.Finite k ((A.1 ⟶ B.1) × (A.2 ⟶ B.2)))
  · obtain ⟨d⟩ := hdX A.1
    obtain ⟨d'⟩ := hdY A.2
    by_cases h : ∃ a, d.ι a ≠ 0
    · obtain ⟨a, ha⟩ := h
      exact ⟨.inl (d.idx a), (d.ι a, 0), fun h => ha (congrArg (fun t : _ ⟶ A => t.1) h)⟩
    by_cases h' : ∃ a, d'.ι a ≠ 0
    · obtain ⟨a, ha⟩ := h'
      exact ⟨.inr (d'.idx a), (0, d'.ι a), fun h => ha (congrArg (fun t : _ ⟶ A => t.2) h)⟩
    push Not at h h'
    refine absurd (Prod.ext ?_ ?_) hA
    · exact d.total.symm.trans (Finset.sum_eq_zero fun a _ => by rw [h, comp_zero])
    · exact d'.total.symm.trans (Finset.sum_eq_zero fun a _ => by rw [h', comp_zero])

/-- The product of two finite semisimple categories, as a finite semisimple category. -/
abbrev prod [IsAlgClosed k] (C D : FinSemisimpleLinCat.{w, v, u} k) :
    FinSemisimpleLinCat.{w, v, u} k :=
  { carrier := C.carrier × D.carrier
    homFinite := ⟨(isFiniteSemisimpleCategory_prod C D).finiteDimensional_hom⟩
    finiteSemisimple := isFiniteSemisimpleCategory_prod C D }

/-- The categories of linear functors have finite biproducts and whiskering is additive. -/
theorem isLocallyAdditive [IsAlgClosed k] :
    IsLocallyAdditive (FinSemisimpleLinCat.{w, v, u} k) where
  homBiproducts C D := hasFiniteBiproducts_hom C D
  whiskerLeft_add := (locallyLinear k).whiskerLeft_add
  add_whiskerRight := (locallyLinear k).add_whiskerRight

/-- A linear functor all whose values are zero objects is a zero 1-morphism. -/
theorem isZero_of_forall_isZero {C D : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ D)
    (h : ∀ X, IsZero (F.functor.obj X)) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2 (hom₂_ext fun X => (h X).eq_of_src _ _)

section

variable [IsAlgClosed k] (C D : FinSemisimpleLinCat.{w, v, u} k)

attribute [local instance] HasZeroObject.zero'

/-- The inclusion `X ↦ (X, 0)` of the first factor. -/
noncomputable def inl : C ⟶ prod C D :=
  haveI : HasZeroObject D := hasZeroObject_of_hasFiniteBiproducts D
  { functor :=
      { obj := fun X => (X, (0 : D))
        map := fun f => (f, 0)
        map_id := fun _ => Prod.ext rfl ((isZero_zero D).eq_of_src _ _)
        map_comp := fun _ _ => Prod.ext rfl ((isZero_zero D).eq_of_src _ _) }
    additive := ⟨Prod.ext rfl ((isZero_zero D).eq_of_src _ _)⟩
    linear := ⟨fun _ _ => Prod.ext rfl ((isZero_zero D).eq_of_src _ _)⟩ }

/-- The inclusion `Y ↦ (0, Y)` of the second factor. -/
noncomputable def inr : D ⟶ prod C D :=
  haveI : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  { functor :=
      { obj := fun Y => ((0 : C), Y)
        map := fun f => (0, f)
        map_id := fun _ => Prod.ext ((isZero_zero C).eq_of_src _ _) rfl
        map_comp := fun _ _ => Prod.ext ((isZero_zero C).eq_of_src _ _) rfl }
    additive := ⟨Prod.ext ((isZero_zero C).eq_of_src _ _) rfl⟩
    linear := ⟨fun _ _ => Prod.ext ((isZero_zero C).eq_of_src _ _) rfl⟩ }

/-- The projection to the first factor. -/
def fst : prod C D ⟶ C where
  functor := CategoryTheory.Prod.fst C.carrier D.carrier
  additive := ⟨rfl⟩
  linear := ⟨fun _ _ => rfl⟩

/-- The projection to the second factor. -/
def snd : prod C D ⟶ D where
  functor := CategoryTheory.Prod.snd C.carrier D.carrier
  additive := ⟨rfl⟩
  linear := ⟨fun _ _ => rfl⟩

/-- The identity functor of the product between the two composites of a projection and an
inclusion. -/
noncomputable def idBicone : BinaryBicone (fst C D ≫ inl C D) (snd C D ≫ inr C D) :=
  haveI : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  haveI : HasZeroObject D := hasZeroObject_of_hasFiniteBiproducts D
  { pt := 𝟙 (prod C D)
    fst := ofNatTrans
      { app := fun X => ((𝟙 X.1, 0) : X ⟶ (X.1, (0 : D)))
        naturality := fun _ _ _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (comp_zero.trans zero_comp.symm) }
    snd := ofNatTrans
      { app := fun X => ((0, 𝟙 X.2) : X ⟶ ((0 : C), X.2))
        naturality := fun _ _ _ => Prod.ext (comp_zero.trans zero_comp.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
    inl := ofNatTrans
      { app := fun X => ((𝟙 X.1, 0) : (X.1, (0 : D)) ⟶ X)
        naturality := fun _ _ _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (zero_comp.trans zero_comp.symm) }
    inr := ofNatTrans
      { app := fun X => ((0, 𝟙 X.2) : ((0 : C), X.2) ⟶ X)
        naturality := fun _ _ _ => Prod.ext (zero_comp.trans zero_comp.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
    inl_fst := hom₂_ext fun _ => Prod.ext (Category.comp_id _) ((isZero_zero _).eq_of_src _ _)
    inl_snd := hom₂_ext fun _ => Prod.ext comp_zero zero_comp
    inr_fst := hom₂_ext fun _ => Prod.ext zero_comp comp_zero
    inr_snd := hom₂_ext fun _ => Prod.ext ((isZero_zero _).eq_of_src _ _) (Category.comp_id _) }

/-- The product is a direct sum in the bicategory of finite semisimple categories. -/
noncomputable def binaryDirectSum : BinaryDirectSum C D :=
  haveI : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  haveI : HasZeroObject D := hasZeroObject_of_hasFiniteBiproducts D
  { pt := prod C D
    ι₁ := inl C D
    ι₂ := inr C D
    π₁ := fst C D
    π₂ := snd C D
    ιπ₁ := Hom.isoMk (Iso.refl _)
    ιπ₂ := Hom.isoMk (Iso.refl _)
    isZero_ι₁_π₂ := isZero_of_forall_isZero _ fun _ => isZero_zero _
    isZero_ι₂_π₁ := isZero_of_forall_isZero _ fun _ => isZero_zero _
    bicone := idBicone C D
    isBilimit := isBinaryBilimitOfTotal _ (hom₂_ext fun X => by
      refine Prod.ext ?_ ?_
      · change 𝟙 X.1 ≫ 𝟙 X.1 + (0 : X.1 ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ X.1) = 𝟙 X.1
        rw [Category.comp_id, comp_zero, add_zero]
      · change (0 : X.2 ⟶ (0 : D)) ≫ (0 : (0 : D) ⟶ X.2) + 𝟙 X.2 ≫ 𝟙 X.2 = 𝟙 X.2
        rw [Category.comp_id, comp_zero, zero_add])
    biconeIso := Iso.refl _ }

end

/-- The bicategory of finite semisimple categories over an algebraically closed field has a zero
object and direct sums. -/
theorem hasFiniteDirectSums [IsAlgClosed k] :
    HasFiniteDirectSums (FinSemisimpleLinCat.{w, v, u} k) where
  toIsLocallyAdditive := isLocallyAdditive
  exists_isZero := ⟨zeroCategory k, isZero_of_forall_isZero _ fun _ =>
    (IsZero.iff_id_eq_zero (C := TensorCat.ZeroCat.{v, u}) _).2
      (Subsingleton.elim (α := PUnit.{v + 1}) _ _)⟩
  nonempty_binaryDirectSum C D := ⟨binaryDirectSum C D⟩

end CategoryTheory.FinSemisimpleLinCat
