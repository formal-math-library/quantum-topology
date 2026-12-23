/-
The mates used by a bundled symmetric monoidal bicategory, as inverses of invertible 2-cells.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.Monoidal

/-!
# Conjugates as induced cells between inverses

The pentagonator on inverse associators, and the units and counits of tensored equivalences, in
the two encodings.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

/-- The conjugate of an invertible cell is the cell induced between chosen inverses. -/
theorem conjugateIsoEquiv_symm_eq {B : Type u} [Bicategory.{w, v} B] {a b : B} {f g : a ⟶ b}
    {f' g' : b ⟶ a} (i : WeakInverse f f') (j : WeakInverse g g') (adj₁ : g ⊣ g')
    (adj₂ : f ⊣ f') (hη : adj₁.unit = j.unit.hom) (hε : adj₂.counit = i.counit.hom)
    (p : f ≅ g) : (conjugateIsoEquiv adj₁ adj₂ p).symm.hom = (i.isoInv j p).hom := by
  change conjugateEquiv adj₂ adj₁ p.inv = _
  rw [conjugateEquiv_apply', hη, hε]
  simp [WeakInverse.isoInv]

/-- Units of composite adjunctions and of composite inverses agree. -/
theorem comp_unit_eq {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f : a ⟶ b} {f' : b ⟶ a}
    {g : b ⟶ c} {g' : c ⟶ b} (i : WeakInverse f f') (j : WeakInverse g g') (adj₁ : f ⊣ f')
    (adj₂ : g ⊣ g') (h₁ : adj₁.unit = i.unit.hom) (h₂ : adj₂.unit = j.unit.hom) :
    (adj₁.comp adj₂).unit = (i.comp j).unit.hom := by
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, h₁, h₂, WeakInverse.comp,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- Counits of composite adjunctions and of composite inverses agree. -/
theorem comp_counit_eq {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f : a ⟶ b} {f' : b ⟶ a}
    {g : b ⟶ c} {g' : c ⟶ b} (i : WeakInverse f f') (j : WeakInverse g g') (adj₁ : f ⊣ f')
    (adj₂ : g ⊣ g') (h₁ : adj₁.counit = i.counit.hom) (h₂ : adj₂.counit = j.counit.hom) :
    (adj₁.comp adj₂).counit = (i.comp j).counit.hom := by
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, h₁, h₂,
    WeakInverse.comp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The cell induced between composites of three inverses, for the two bracketings. -/
theorem isoInv_comp₃ {B : Type u} [Bicategory.{w, v} B] {a b c d : B} {f : a ⟶ b} {f' : b ⟶ a}
    {g : b ⟶ c} {g' : c ⟶ b} {h : c ⟶ d} {h' : d ⟶ c} {l : a ⟶ d} {l' : d ⟶ a}
    (i : WeakInverse f f') (j : WeakInverse g g') (k : WeakInverse h h')
    (m : WeakInverse l l') (p : f ≫ g ≫ h ≅ l) :
    ((i.comp (j.comp k)).isoInv m p).hom =
      (α_ h' g' f').hom ≫ ((i.comp₃ j k).isoInv m p).hom := by
  simp only [WeakInverse.isoInv, WeakInverse.comp₃, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

variable (M : SymMonBicat.{w, v, u})

/-- The counit of an adjunction tensored with an object on the right. -/
theorem tensorAdjunction_counit_right {a b : M.carrier} {f : a ⟶ b} {g : b ⟶ a}
    (i : WeakInverse f g) (adj : f ⊣ g) (h : adj.counit = i.counit.hom) (Z : M.carrier) :
    (M.monoidal.tensorAdjunction adj (Bicategory.Adjunction.id Z)).counit =
      (@WeakInverse.tensorRight M.carrier _ a b (symMonData M) f g i Z).counit.hom := by
  simp [TensorAssociator.tensorAdjunction, Adjunction.prod, Bicategory.Adjunction.id, h,
    Pseudofunctor.mapAdjunction, symMonData_tensor]
  erw [← M.monoidal.tensor.map₂_comp_assoc]
  congr 3 <;> simp

/-- The unit of an adjunction tensored with an object on the left. -/
theorem tensorAdjunction_unit_left {a b : M.carrier} {f : a ⟶ b} {g : b ⟶ a}
    (i : WeakInverse f g) (adj : f ⊣ g) (h : adj.unit = i.unit.hom) (Z : M.carrier) :
    (M.monoidal.tensorAdjunction (Bicategory.Adjunction.id Z) adj).unit =
      (@WeakInverse.tensorLeft M.carrier _ a b (symMonData M) Z f g i).unit.hom := by
  simp [TensorAssociator.tensorAdjunction, Adjunction.prod, Bicategory.Adjunction.id, h,
    Pseudofunctor.mapAdjunction, symMonData_tensor]
  erw [← M.monoidal.tensor.map₂_comp_assoc]
  congr 3
  apply Prod.ext <;> simp

/-- The counit of an adjunction tensored with an object on the left. -/
theorem tensorAdjunction_counit_left {a b : M.carrier} {f : a ⟶ b} {g : b ⟶ a}
    (i : WeakInverse f g) (adj : f ⊣ g) (h : adj.counit = i.counit.hom) (Z : M.carrier) :
    (M.monoidal.tensorAdjunction (Bicategory.Adjunction.id Z) adj).counit =
      (@WeakInverse.tensorLeft M.carrier _ a b (symMonData M) Z f g i).counit.hom := by
  simp [TensorAssociator.tensorAdjunction, Adjunction.prod, Bicategory.Adjunction.id, h,
    Pseudofunctor.mapAdjunction, symMonData_tensor]
  erw [← M.monoidal.tensor.map₂_comp_assoc]
  congr 3 <;> simp

/-- The conjugate of the pentagonator is the pentagonator on the inverse associators. -/
theorem conjApp_eq_pentagonatorInv (a b c d : M.carrier) :
    (M.monoidal.pentagonator.conjApp a b c d).hom =
      (α_ _ _ _).hom ≫
        (@SymmetricMonoidalBicategoryData.pentagonatorInv M.carrier _ (symMonData M) a b c d).hom
        := by
  unfold Pentagonator.conjApp
  erw [conjugateIsoEquiv_symm_eq
    ((@WeakInverse.tensorRight M.carrier _ _ _ (symMonData M) _ _
        (.ofEquivalence (appEquiv M.monoidal.associator ((a, b), c))) d).comp
      ((WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((a, _), d))).comp
        (@WeakInverse.tensorLeft M.carrier _ _ _ (symMonData M) a _ _
          (.ofEquivalence (appEquiv M.monoidal.associator ((b, c), d))))))
    ((WeakInverse.ofEquivalence (appEquiv M.monoidal.associator ((_, c), d))).comp
      (.ofEquivalence (appEquiv M.monoidal.associator ((a, b), _))))]
  · exact isoInv_comp₃ _ _ _ _ _
  · exact comp_unit_eq _ _ _ _ rfl rfl
  · exact comp_counit_eq _ _ _ _ (tensorAdjunction_counit_right M _ _ rfl d)
      (comp_counit_eq _ _ _ _ rfl (tensorAdjunction_counit_left M _ _ rfl a))

end Canon.Bridge
