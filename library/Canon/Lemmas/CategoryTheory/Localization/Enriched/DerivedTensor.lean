import Canon.CategoryTheory.Localization.Enriched.Basic
import Mathlib.CategoryTheory.Localization.StructuredArrow

/-!
# Products of maps out of the unit of a homotopy category

Let `γ : V ⥤ Ho` be a localization of a closed symmetric monoidal homotopical category at its weak
equivalences. Two maps `γ𝟙 ⟶ γB` and `γ𝟙 ⟶ γA` have a product `γ𝟙 ⟶ γ(B ⊗ A)`, formed with the
derived tensor product. It is natural, unital and associative.

## Main results

* `AdditionalLemmas.DerivedTensor.unitProd`: the product.
* `AdditionalLemmas.DerivedTensor.unitProd_id_left`, `AdditionalLemmas.DerivedTensor.unitProd_id_right`,
  `AdditionalLemmas.DerivedTensor.unitProd_assoc`: its laws.
-/

open CategoryTheory MonoidalCategory HomotopicalAlgebra ClosedSymmetricMonoidalHomotopicalCategory

universe u₁ v₁ u₂ v₂

namespace AdditionalLemmas.DerivedTensor

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [HomotopicalCategory V] [ClosedSymmetricMonoidalHomotopicalCategory V]
  {Ho : Type u₂} [Category.{v₂} Ho] (L : V ⥤ Ho) [L.IsLocalization (weakEquivalences V)]

/-- The map `γA ⊗ᴸ γB ⟶ γ(A ⊗ B)`. -/
noncomputable abbrev laxμ (A B : V) :
    ((derivedTensor L).obj (L.obj A)).obj (L.obj B) ⟶ L.obj (A ⊗ B) :=
  ((localizationLaxμ L).app A).app B

/-- `laxμ` is natural in the first factor. -/
theorem map_app_laxμ {A A' : V} (a : A ⟶ A') (B : V) :
    ((derivedTensor L).map (L.map a)).app (L.obj B) ≫ laxμ L A' B = laxμ L A B ≫ L.map (a ▷ B) :=
  NatTrans.congr_app ((localizationLaxμ L).naturality a) B

/-- `laxμ` is natural in the second factor. -/
theorem obj_map_laxμ (A : V) {B B' : V} (b : B ⟶ B') :
    ((derivedTensor L).obj (L.obj A)).map (L.map b) ≫ laxμ L A B' = laxμ L A B ≫ L.map (A ◁ b) :=
  ((localizationLaxμ L).app A).naturality b

omit [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V]
  [ClosedSymmetricMonoidalHomotopicalCategory V] in
/-- The localization inverts weak equivalences. -/
theorem isIso_map {A B : V} {f : A ⟶ B} (hf : weakEquivalences V f) : IsIso (L.map f) :=
  Localization.inverts L (weakEquivalences V) f hf

/-- Tensoring the deformation `Q𝟙 ⟶ 𝟙` with a cofibrant object gives a map that the localization
inverts. -/
theorem isIso_map_ι_whiskerRight {A : V} (hA : cofibrantObjects A) :
    IsIso (L.map ((leftDeformation (V := V)).ι.app (𝟙_ V) ▷ A)) := by
  have := isIso_map L (weakEquivalence_unit_tensor hA)
  rw [L.map_comp] at this
  exact IsIso.of_isIso_comp_right _ (L.map (λ_ A).hom)

/-- Tensoring with a cofibrant object keeps the weak equivalences between cofibrant ones. -/
theorem isIso_map_whiskerRight {X Y A : V} {w : X ⟶ Y} (hw : weakEquivalences V w)
    (hX : cofibrantObjects X) (hY : cofibrantObjects Y) (hA : cofibrantObjects A) :
    IsIso (L.map (w ▷ A)) := by
  simpa using isIso_map L (isHomotopicalOn_tensor w (𝟙 A) hX hY hA hA hw
    (MorphismProperty.id_mem _ _))

/-- The map `γ𝟙 ⊗ᴸ γ𝟙 ⟶ γ(𝟙 ⊗ 𝟙)` is an isomorphism. -/
instance isIso_laxμ_unit : IsIso (laxμ L (𝟙_ V) (𝟙_ V)) := by
  have h : IsIso (L.map (𝟙_ V ◁ (leftDeformation (V := V)).ι.app (𝟙_ V))) := by
    have := isIso_map L ((leftDeformation (V := V)).weakEquivalence_ι_app (𝟙_ V))
    rw [id_whiskerLeft, L.map_comp, L.map_comp]
    infer_instance
  exact IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' (isIso_map_ι_whiskerRight L (isCofibrantObjects (V := V) (𝟙_ V))) h)

/-- The product `γ𝟙 ⟶ γ(B ⊗ A)` of two maps `γ𝟙 ⟶ γB` and `γ𝟙 ⟶ γA`. -/
noncomputable def unitProd {A B : V} (g : L.obj (𝟙_ V) ⟶ L.obj B) (f : L.obj (𝟙_ V) ⟶ L.obj A) :
    L.obj (𝟙_ V) ⟶ L.obj (B ⊗ A) :=
  inv (laxμ L (𝟙_ V) (𝟙_ V) ≫ L.map (λ_ _).hom) ≫ ((derivedTensor L).map g).app _ ≫
    ((derivedTensor L).obj _).map f ≫ laxμ L B A

/-- The product is natural in the first factor. -/
theorem unitProd_comp_map_left {A B B' : V} (g : L.obj (𝟙_ V) ⟶ L.obj B) (b : B ⟶ B')
    (f : L.obj (𝟙_ V) ⟶ L.obj A) :
    unitProd L (g ≫ L.map b) f = unitProd L g f ≫ L.map (b ▷ A) := by
  simp only [unitProd, Category.assoc, Functor.map_comp, NatTrans.comp_app]
  rw [← NatTrans.naturality_assoc, map_app_laxμ]

/-- The product is natural in the second factor. -/
theorem unitProd_comp_map_right {A A' B : V} (g : L.obj (𝟙_ V) ⟶ L.obj B)
    (f : L.obj (𝟙_ V) ⟶ L.obj A) (a : A ⟶ A') :
    unitProd L g (f ≫ L.map a) = unitProd L g f ≫ L.map (B ◁ a) := by
  simp only [unitProd, Category.assoc, Functor.map_comp]
  rw [obj_map_laxμ]

/-- The product of two identities is the unitor. -/
theorem unitProd_id_id : unitProd L (𝟙 (L.obj (𝟙_ V))) (𝟙 _) = L.map (λ_ _).inv := by
  have : inv (L.map (λ_ (𝟙_ V)).hom) = L.map (λ_ (𝟙_ V)).inv :=
    IsIso.inv_eq_of_hom_inv_id (by rw [← L.map_comp, Iso.hom_inv_id, L.map_id])
  simp [unitProd, this]

/-- The product of two maps that come from `V` comes from their tensor product. -/
theorem unitProd_map_map {A B : V} (b : 𝟙_ V ⟶ B) (a : 𝟙_ V ⟶ A) :
    unitProd L (L.map b) (L.map a) = L.map ((λ_ _).inv ≫ (b ⊗ₘ a)) := by
  rw [← Category.id_comp (L.map b), ← Category.id_comp (L.map a), unitProd_comp_map_left,
    unitProd_comp_map_right, unitProd_id_id, ← L.map_comp, ← L.map_comp, tensorHom_def',
    Category.assoc]

omit [SymmetricCategory V] [MonoidalClosed V] [ClosedSymmetricMonoidalHomotopicalCategory V] in
/-- Induction over the maps out of the unit in the homotopy category: they arise from the identity
by composing with maps of `V` and with inverses of weak equivalences. -/
theorem hom_induction {P : ∀ {X : V}, (L.obj (𝟙_ V) ⟶ L.obj X) → Prop} (id : P (𝟙 _))
    (comp : ∀ {X Y : V} (a : X ⟶ Y) (f : L.obj (𝟙_ V) ⟶ L.obj X), P f → P (f ≫ L.map a))
    (of_comp : ∀ {X Y : V} (w : X ⟶ Y) (f : L.obj (𝟙_ V) ⟶ L.obj X), weakEquivalences V w →
      P (f ≫ L.map w) → P f) {X : V} (f : L.obj (𝟙_ V) ⟶ L.obj X) : P f :=
  Localization.induction_structuredArrow L (weakEquivalences V) (fun f => P f.hom) id
    (fun _ _ => comp) (fun _ _ w hw f hf => of_comp w _ hw (by simpa using hf)) (.mk f)

/-- The identity of the unit is a left unit of the product. -/
theorem unitProd_id_left {A : V} (f : L.obj (𝟙_ V) ⟶ L.obj A) :
    unitProd L (𝟙 _) f = f ≫ L.map (λ_ A).inv := by
  have h {X Y : V} (a : X ⟶ Y) (f : L.obj (𝟙_ V) ⟶ L.obj X) :
      (f ≫ L.map a) ≫ L.map (λ_ Y).inv = (f ≫ L.map (λ_ X).inv) ≫ L.map (𝟙_ V ◁ a) := by
    rw [Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, leftUnitor_inv_naturality]
  induction f using hom_induction with
  | id => rw [unitProd_id_id, Category.id_comp]
  | comp a f hf => rw [unitProd_comp_map_right, hf, h]
  | of_comp w f hw hf =>
    have := isIso_map L hw
    have : IsIso (L.map (𝟙_ V ◁ w)) := by
      rw [id_whiskerLeft, L.map_comp, L.map_comp]
      infer_instance
    rwa [unitProd_comp_map_right, h, cancel_mono] at hf

/-- The identity of the unit is a right unit of the product. -/
theorem unitProd_id_right {A : V} (f : L.obj (𝟙_ V) ⟶ L.obj A) :
    unitProd L f (𝟙 _) = f ≫ L.map (ρ_ A).inv := by
  have h {X Y : V} (a : X ⟶ Y) (f : L.obj (𝟙_ V) ⟶ L.obj X) :
      (f ≫ L.map a) ≫ L.map (ρ_ Y).inv = (f ≫ L.map (ρ_ X).inv) ≫ L.map (a ▷ 𝟙_ V) := by
    rw [Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, rightUnitor_inv_naturality]
  induction f using hom_induction with
  | id => rw [unitProd_id_id, Category.id_comp, unitors_inv_equal]
  | comp a f hf => rw [unitProd_comp_map_left, hf, h]
  | of_comp w f hw hf =>
    have := isIso_map L hw
    have : IsIso (L.map (w ▷ 𝟙_ V)) := by
      rw [whiskerRight_id, L.map_comp, L.map_comp]
      infer_instance
    rwa [unitProd_comp_map_left, h, cancel_mono] at hf

/-- The associativity of the product at three maps. -/
def IsAssoc {A B C : V} (h : L.obj (𝟙_ V) ⟶ L.obj C) (g : L.obj (𝟙_ V) ⟶ L.obj B)
    (f : L.obj (𝟙_ V) ⟶ L.obj A) : Prop :=
  unitProd L (unitProd L h g) f ≫ L.map (α_ C B A).hom = unitProd L h (unitProd L g f)

variable {L}

section

variable {A B C : V} {h : L.obj (𝟙_ V) ⟶ L.obj C} {g : L.obj (𝟙_ V) ⟶ L.obj B}
  {f : L.obj (𝟙_ V) ⟶ L.obj A}

/-- The associativity after a map of the first factor. -/
theorem isAssoc_comp_iff {C' : V} (c : C ⟶ C') : IsAssoc L (h ≫ L.map c) g f ↔
    (unitProd L (unitProd L h g) f ≫ L.map (α_ C B A).hom) ≫ L.map (c ▷ (B ⊗ A)) =
      unitProd L h (unitProd L g f) ≫ L.map (c ▷ (B ⊗ A)) := by
  rw [IsAssoc, unitProd_comp_map_left, unitProd_comp_map_left, unitProd_comp_map_left,
    Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, associator_naturality_left]

/-- Associativity is kept by maps of the first factor. -/
theorem IsAssoc.comp (H : IsAssoc L h g f) {C' : V} (c : C ⟶ C') :
    IsAssoc L (h ≫ L.map c) g f := by
  rw [isAssoc_comp_iff, H]

/-- Associativity can be tested after a map of the first factor that stays invertible. -/
theorem IsAssoc.of_comp {C' : V} (c : C ⟶ C') [IsIso (L.map (c ▷ (B ⊗ A)))]
    (H : IsAssoc L (h ≫ L.map c) g f) : IsAssoc L h g f := by
  rwa [isAssoc_comp_iff, cancel_mono] at H

/-- Associativity is kept by maps of the second factor. -/
theorem IsAssoc.comp₂ (H : IsAssoc L h g f) {B' : V} (b : B ⟶ B') :
    IsAssoc L h (g ≫ L.map b) f := by
  rw [IsAssoc] at H ⊢
  rw [unitProd_comp_map_left, unitProd_comp_map_right, unitProd_comp_map_left,
    unitProd_comp_map_right, ← H, Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp,
    associator_naturality_middle]

/-- Associativity is kept by maps of the third factor. -/
theorem IsAssoc.comp₃ (H : IsAssoc L h g f) {A' : V} (a : A ⟶ A') :
    IsAssoc L h g (f ≫ L.map a) := by
  rw [IsAssoc] at H ⊢
  rw [unitProd_comp_map_right, unitProd_comp_map_right, unitProd_comp_map_right, ← H,
    Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, associator_naturality_right]

/-- Associativity at the identity of the unit. -/
theorem isAssoc_id : IsAssoc L (𝟙 _) g f := by
  rw [IsAssoc, unitProd_id_left, unitProd_id_left, unitProd_comp_map_left, Category.assoc,
    ← L.map_comp]
  congr 2
  monoidal

end

variable (L) in
/-- The product is associative. -/
theorem unitProd_assoc {A B C : V} (h : L.obj (𝟙_ V) ⟶ L.obj C) (g : L.obj (𝟙_ V) ⟶ L.obj B)
    (f : L.obj (𝟙_ V) ⟶ L.obj A) :
    unitProd L (unitProd L h g) f ≫ L.map (α_ C B A).hom = unitProd L h (unitProd L g f) := by
  let Q : LeftDeformation V := leftDeformation
  have hQ (X : V) : cofibrantObjects (Q.functor.obj X) := isCofibrantObjects X
  have (X : V) : IsIso (L.map (Q.ι.app X)) := isIso_map L (Q.weakEquivalence_ι_app X)
  change IsAssoc L h g f
  suffices H : ∀ (g : L.obj (𝟙_ V) ⟶ L.obj (Q.functor.obj B))
      (f : L.obj (𝟙_ V) ⟶ L.obj (Q.functor.obj A)) (h : L.obj (𝟙_ V) ⟶ L.obj (Q.functor.obj C)),
      IsAssoc L h g f by
    simpa using ((H (g ≫ inv (L.map (Q.ι.app B))) (f ≫ inv (L.map (Q.ι.app A)))
      (h ≫ inv (L.map (Q.ι.app C)))).comp (Q.ι.app C)).comp₂ (Q.ι.app B) |>.comp₃ (Q.ι.app A)
  intro g f h
  have hBA := tensor_cofibrant (hQ B) (hQ A)
  suffices H : ∀ {C : V} (k : L.obj (𝟙_ V) ⟶ L.obj C) (h : L.obj (𝟙_ V) ⟶ L.obj (Q.functor.obj C)),
      h ≫ L.map (Q.ι.app C) = k → IsAssoc L h g f from H _ h rfl
  intro C k
  induction k using hom_induction with
  | id =>
    intro h hh
    have := isIso_map_ι_whiskerRight L hBA
    exact .of_comp (Q.ι.app (𝟙_ V)) (hh ▸ isAssoc_id)
  | @comp X Y a k hk =>
    intro h hh
    have : h = (k ≫ inv (L.map (Q.ι.app X))) ≫ L.map (Q.functor.map a) := by
      rw [← cancel_mono (L.map (Q.ι.app Y)), hh, Category.assoc, Category.assoc, ← L.map_comp,
        Q.ι.naturality, L.map_comp, IsIso.inv_hom_id_assoc]
      rfl
    rw [this]
    exact (hk _ (by simp)).comp _
  | @of_comp X Y w k hw hk =>
    intro h hh
    have hQw : weakEquivalences V (Q.functor.map w) :=
      (MorphismProperty.HasTwoOutOfSixProperty.of_twoOutOfSix _ (Q.ι.app Y) (𝟙 _)
        (by
          rw [Q.ι.naturality]
          exact MorphismProperty.comp_mem _ _ _ (Q.weakEquivalence_ι_app X) hw)
        (by simpa only [Functor.id_obj, Category.comp_id] using Q.weakEquivalence_ι_app Y)).1
    have := isIso_map_whiskerRight L hQw (hQ X) (hQ Y) hBA
    refine .of_comp (Q.functor.map w) (hk _ ?_)
    rw [Category.assoc, ← L.map_comp, Q.ι.naturality, L.map_comp, reassoc_of% hh]
    rfl

end AdditionalLemmas.DerivedTensor
