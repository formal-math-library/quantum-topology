import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.GeneratedTensor

/-!
# Morphisms which are composites of circle operations in charts

Objects isomorphic to lists of circles have charts. Morphisms which are composites of circle
operations in given charts compose, tensor, and include exchanges of a circle with lists of circles.

## Main definitions

* `CobordismLow.FramedFrobenius.IsGeneratedIn`: composites of operations in given charts.

## Main results

* `CobordismLow.FramedFrobenius.IsGeneratedIn.tensor`: they are closed under tensor products.
* `CobordismLow.FramedFrobenius.IsGeneratedIn.past`: a circle passes a list of circles.
-/

open CategoryTheory MonoidalCategory Canon

namespace CobordismLow.FramedFrobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C)

/-- The morphism is a composite of circle operations in the two charts. -/
def IsGeneratedIn {X Y : C} {ps qs : List ℤ} (i : X ≅ F.legsObj ps) (j : Y ≅ F.legsObj qs)
    (f : X ⟶ Y) : Prop :=
  F.Generated ps qs (i.inv ≫ f ≫ j.hom)

variable {F}

/-- A morphism which is an identity in the charts. -/
theorem IsGeneratedIn.of_hom_eq {X Y : C} {ps : List ℤ} {i : X ≅ F.legsObj ps}
    {j : Y ≅ F.legsObj ps} {f : X ⟶ Y} (h : f ≫ j.hom = i.hom) : F.IsGeneratedIn i j f := by
  change F.Generated _ _ _
  rw [h, Iso.inv_hom_id]
  exact .swaps (.refl ps)

/-- An equal morphism. -/
theorem IsGeneratedIn.of_eq {X Y : C} {ps qs : List ℤ} {i : X ≅ F.legsObj ps}
    {j : Y ≅ F.legsObj qs} {f g : X ⟶ Y} (h : F.IsGeneratedIn i j g) (e : f = g) :
    F.IsGeneratedIn i j f :=
  e ▸ h

/-- Composites through any chart of the middle object. -/
theorem IsGeneratedIn.comp {X Y Z : C} {ps qs rs : List ℤ} {i : X ≅ F.legsObj ps}
    {j : Y ≅ F.legsObj qs} {k : Z ≅ F.legsObj rs} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : F.IsGeneratedIn i j f) (hg : F.IsGeneratedIn j k g) : F.IsGeneratedIn i k (f ≫ g) := by
  change F.Generated _ _ _
  simpa using Generated.comp hf hg

/-- A further circle in front. -/
theorem IsGeneratedIn.lift {X Y A : C} {ps qs : List ℤ} {p : ℤ} {i : X ≅ F.legsObj ps}
    {j : Y ≅ F.legsObj qs} (c : A ≅ F.X p) {f : X ⟶ Y} (h : F.IsGeneratedIn i j f) :
    F.IsGeneratedIn (ps := p :: ps) (qs := p :: qs) (c ⊗ᵢ i) (c ⊗ᵢ j) (A ◁ f) := by
  change F.Generated _ _ _
  convert Generated.lift p h using 1
  simp [← id_tensorHom]

/-- Tensor products. -/
theorem IsGeneratedIn.tensor {X Y X' Y' : C} {ps qs ps' qs' : List ℤ} {i : X ≅ F.legsObj ps}
    {j : Y ≅ F.legsObj qs} {i' : X' ≅ F.legsObj ps'} {j' : Y' ≅ F.legsObj qs'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (h : F.IsGeneratedIn i j f) (h' : F.IsGeneratedIn i' j' f') :
    F.IsGeneratedIn ((i ⊗ᵢ i') ≪≫ F.legsAppend ps ps') ((j ⊗ᵢ j') ≪≫ F.legsAppend qs qs')
      (f ⊗ₘ f') := by
  change F.Generated _ _ _
  convert (Generated.append_left ps h').comp (Generated.append_right h qs') using 1
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_hom, tensorIso_inv, Category.assoc,
    tensorHom_comp_tensorHom_assoc]
  rw [tensorHom_def']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The first two circles change places. -/
theorem IsGeneratedIn.head {A B X : C} {p q : ℤ} {ps : List ℤ} (a : A ≅ F.X p) (b : B ≅ F.X q)
    (i : X ≅ F.legsObj ps) :
    F.IsGeneratedIn (ps := p :: q :: ps) (qs := q :: p :: ps) (a ⊗ᵢ (b ⊗ᵢ i)) (b ⊗ᵢ (a ⊗ᵢ i))
      (tensorCrossing A B X) := by
  change F.Generated _ _ _
  convert Generated.swaps (Swaps.head (F := F) p q ps) using 1
  rw [Iso.inv_comp_eq]
  exact (tensorCrossing_naturality a.hom b.hom i.hom).symm

/-- Regrouping a circle with two lists of circles. -/
theorem IsGeneratedIn.assoc {A X Y : C} {p : ℤ} {as bs : List ℤ} (c : A ≅ F.X p)
    (i : X ≅ F.legsObj as) (j : Y ≅ F.legsObj bs) :
    F.IsGeneratedIn (ps := p :: (as ++ bs)) (qs := p :: (as ++ bs))
        (c ⊗ᵢ ((i ⊗ᵢ j) ≪≫ F.legsAppend as bs)) (((c ⊗ᵢ i) ⊗ᵢ j) ≪≫ F.legsAppend (p :: as) bs)
        (α_ A X Y).inv ∧
      F.IsGeneratedIn (ps := p :: (as ++ bs)) (qs := p :: (as ++ bs))
        (((c ⊗ᵢ i) ⊗ᵢ j) ≪≫ F.legsAppend (p :: as) bs) (c ⊗ᵢ ((i ⊗ᵢ j) ≪≫ F.legsAppend as bs))
        (α_ A X Y).hom := by
  refine ⟨.of_hom_eq ?_, .of_hom_eq ?_⟩ <;> simp [legsAppend, ← id_tensorHom]

/-- Regrouping no circles. -/
theorem IsGeneratedIn.empty (j : 𝟙_ C ≅ F.legsObj []) (hj : j.hom = 𝟙 _) :
    F.IsGeneratedIn (ps := []) (qs := []) (Iso.refl (𝟙_ C))
        ((Iso.refl (𝟙_ C) ⊗ᵢ j) ≪≫ F.legsAppend [] []) (λ_ (𝟙_ C)).inv ∧
      F.IsGeneratedIn (ps := []) (qs := []) ((Iso.refl (𝟙_ C) ⊗ᵢ j) ≪≫ F.legsAppend [] [])
        (Iso.refl (𝟙_ C)) (λ_ (𝟙_ C)).hom := by
  refine ⟨.of_hom_eq ?_, .of_hom_eq ?_⟩ <;> simp [legsAppend, legsObj, hj]

/-- A circle in front of the second list is moved behind it, where that list is read backwards. -/
theorem IsGeneratedIn.behind {A X Y : C} {p : ℤ} {as bs : List ℤ} (c : A ≅ F.X p)
    (i : X ≅ F.legsObj as) {j : Y ≅ F.legsObj bs} (j' : Y ⊗ A ≅ F.legsObj (p :: bs))
    (hj : j'.hom = (β_ Y A).hom ≫ (c.hom ⊗ₘ j.hom)) :
    F.IsGeneratedIn (ps := as ++ p :: bs) (qs := as ++ p :: bs)
        ((i ⊗ᵢ (c ⊗ᵢ j)) ≪≫ F.legsAppend as (p :: bs))
        ((i ⊗ᵢ j') ≪≫ F.legsAppend as (p :: bs)) (X ◁ (β_ A Y).hom) ∧
      F.IsGeneratedIn (ps := as ++ p :: bs) (qs := as ++ p :: bs)
        ((i ⊗ᵢ j') ≪≫ F.legsAppend as (p :: bs))
        ((i ⊗ᵢ (c ⊗ᵢ j)) ≪≫ F.legsAppend as (p :: bs)) (X ◁ (β_ Y A).hom) := by
  refine ⟨.of_hom_eq ?_, .of_hom_eq ?_⟩ <;>
    simp only [Iso.trans_hom, tensorIso_hom, legsObj] <;>
    rw [whiskerLeft_comp_tensorHom_assoc, hj]
  rw [SymmetricCategory.symmetry_assoc]

/-- A circle and a list of circles change places. -/
theorem swaps_past (p : ℤ) : ∀ as bs : List ℤ,
    F.Swaps (p :: (as ++ bs)) (as ++ p :: bs) (F.X p ◁ (F.legsAppend as bs).inv ≫
      tensorCrossing (F.X p) (F.legsObj as) (F.legsObj bs) ≫ (F.legsAppend as (p :: bs)).hom) ∧
    F.Swaps (as ++ p :: bs) (p :: (as ++ bs)) ((F.legsAppend as (p :: bs)).inv ≫
      tensorCrossing (F.legsObj as) (F.X p) (F.legsObj bs) ≫ F.X p ◁ (F.legsAppend as bs).hom)
  | [], bs => by
    have e : F.X p ◁ (λ_ (F.legsObj bs)).inv ≫ tensorCrossing (F.X p) (𝟙_ C) (F.legsObj bs) ≫
        (λ_ (F.X p ⊗ F.legsObj bs)).hom = 𝟙 _ := by
      rw [reassoc_of% tensorCrossing_unit_middle, Iso.inv_hom_id]
    refine ⟨?_, ?_⟩
    · exact e.symm ▸ Swaps.refl _
    · have e' : (λ_ (F.X p ⊗ F.legsObj bs)).inv ≫ tensorCrossing (𝟙_ C) (F.X p) (F.legsObj bs) ≫
          F.X p ◁ (λ_ (F.legsObj bs)).hom = 𝟙 _ := by
        rw [← tensorCrossing_unit_middle, Category.assoc, tensorCrossing_tensorCrossing_assoc,
          ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
      exact e'.symm ▸ Swaps.refl _
  | a :: as, bs => by
    obtain ⟨h, h'⟩ := swaps_past p as bs
    have t := tensorCrossing_tensor_middle (F.X p) (F.X a) (F.legsObj as) (F.legsObj bs)
    have t' := tensorCrossing_tensor_left (F.X a) (F.legsObj as) (F.X p) (F.legsObj bs)
    constructor
    · have e : F.X p ◁ (F.legsAppend (a :: as) bs).inv ≫
          tensorCrossing (F.X p) (F.legsObj (a :: as)) (F.legsObj bs) ≫
            (F.legsAppend (a :: as) (p :: bs)).hom =
          tensorCrossing (F.X p) (F.X a) (F.legsObj (as ++ bs)) ≫
            F.X a ◁ (F.X p ◁ (F.legsAppend as bs).inv ≫
              tensorCrossing (F.X p) (F.legsObj as) (F.legsObj bs) ≫
                (F.legsAppend as (p :: bs)).hom) := by
        simp only [legsAppend, legsObj, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
          whiskerLeftIso_hom, List.cons_append, whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% t, ← whiskerLeft_comp_assoc (F.X p) (α_ _ _ _).inv, Iso.inv_hom_id,
          whiskerLeft_id, Category.id_comp, whiskerLeft_tensorCrossing_assoc]
        rfl
      exact e ▸ (Swaps.head p a (as ++ bs)).comp (h.lift a)
    · have e : (F.legsAppend (a :: as) (p :: bs)).inv ≫
          tensorCrossing (F.legsObj (a :: as)) (F.X p) (F.legsObj bs) ≫
            F.X p ◁ (F.legsAppend (a :: as) bs).hom =
          F.X a ◁ ((F.legsAppend as (p :: bs)).inv ≫
            tensorCrossing (F.legsObj as) (F.X p) (F.legsObj bs) ≫
              F.X p ◁ (F.legsAppend as bs).hom) ≫
            tensorCrossing (F.X a) (F.X p) (F.legsObj (as ++ bs)) := by
        simp only [legsAppend, legsObj, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
          whiskerLeftIso_hom, List.cons_append, whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% t', ← whiskerLeft_comp_assoc (F.X p) (α_ _ _ _).inv, Iso.inv_hom_id,
          whiskerLeft_id, Category.id_comp, whiskerLeft_tensorCrossing]
      exact e ▸ (h'.lift a).comp (Swaps.head a p (as ++ bs))

/-- A circle passes a list of circles, either way. -/
theorem IsGeneratedIn.past {A X Y : C} {p : ℤ} {as bs : List ℤ} (c : A ≅ F.X p)
    (i : X ≅ F.legsObj as) (j : Y ≅ F.legsObj bs) :
    F.IsGeneratedIn (ps := p :: (as ++ bs)) (qs := as ++ p :: bs)
        (c ⊗ᵢ ((i ⊗ᵢ j) ≪≫ F.legsAppend as bs)) ((i ⊗ᵢ (c ⊗ᵢ j)) ≪≫ F.legsAppend as (p :: bs))
        (tensorCrossing A X Y) ∧
      F.IsGeneratedIn (ps := as ++ p :: bs) (qs := p :: (as ++ bs))
        ((i ⊗ᵢ (c ⊗ᵢ j)) ≪≫ F.legsAppend as (p :: bs)) (c ⊗ᵢ ((i ⊗ᵢ j) ≪≫ F.legsAppend as bs))
        (tensorCrossing X A Y) := by
  obtain ⟨h, h'⟩ := swaps_past (F := F) p as bs
  have n := tensorCrossing_naturality c.hom i.hom j.hom
  have n' := tensorCrossing_naturality i.hom c.hom j.hom
  constructor <;> change F.Generated _ _ _
  · convert Generated.swaps h using 1
    rw [Iso.inv_comp_eq]
    simp only [Iso.trans_hom, tensorIso_hom]
    rw [← Category.assoc, ← n]
    simp [← id_tensorHom]
  · convert Generated.swaps h' using 1
    rw [Iso.inv_comp_eq]
    simp only [Iso.trans_hom, tensorIso_hom]
    rw [← id_tensorHom (F.X p), Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, n']
    rw [Category.assoc, id_tensorHom, tensorHom_comp_whiskerLeft]

end CobordismLow.FramedFrobenius
