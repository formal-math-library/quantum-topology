import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Trace
import Canon.DouglasReutter.Pentagon

/-!
# The pentagonator endomorphisms of a one-object 2-category

In a 2-category with one object the pentagonator endomorphisms of ten 1-morphisms are the
composites, in the braided category of 1-endomorphisms, that the 10j symbols of a ribbon category
take the trace of; such composites commute with isomorphisms of the objects and with braided
functors.

## Main results

* `DouglasReutter.cellEq_pentagonPos`, `DouglasReutter.cellEq_pentagonNeg`
* `DouglasReutter.map_ribbonPentagonPos`, `DouglasReutter.map_ribbonPentagonNeg`
-/

universe w v u v₁ u₁

namespace DouglasReutter

open CategoryTheory MonoidalCategory

section Composite

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}

/-- The endomorphism of `034 ⊗ (023 ⊗ 012)` whose trace is the positive 10j symbol of a ribbon
category. -/
def ribbonPentagonPos (p0123 : a023 ⊗ a012 ⟶ a013 ⊗ a123)
    (p0134 : a034 ⊗ a013 ⟶ a014 ⊗ a134) (p1234 : a134 ⊗ a123 ⟶ a124 ⊗ a234)
    (m0124 : a014 ⊗ a124 ⟶ a024 ⊗ a012) (m0234 : a024 ⊗ a234 ⟶ a034 ⊗ a023) :
    a034 ⊗ (a023 ⊗ a012) ⟶ a034 ⊗ (a023 ⊗ a012) :=
  a034 ◁ p0123 ≫ (α_ a034 a013 a123).inv ≫ p0134 ▷ a123 ≫
    (α_ a014 a134 a123).hom ≫ a014 ◁ p1234 ≫ (α_ a014 a124 a234).inv ≫ m0124 ▷ a234 ≫
    (α_ a024 a012 a234).hom ≫ a024 ◁ (β_ a012 a234).hom ≫ (α_ a024 a234 a012).inv ≫
    m0234 ▷ a012 ≫ (α_ a034 a023 a012).hom

/-- The endomorphism of `034 ⊗ (023 ⊗ 012)` whose trace is the negative 10j symbol of a ribbon
category. -/
def ribbonPentagonNeg (p0234 : a034 ⊗ a023 ⟶ a024 ⊗ a234)
    (p0124 : a024 ⊗ a012 ⟶ a014 ⊗ a124) (m1234 : a124 ⊗ a234 ⟶ a134 ⊗ a123)
    (m0134 : a014 ⊗ a134 ⟶ a034 ⊗ a013) (m0123 : a013 ⊗ a123 ⟶ a023 ⊗ a012) :
    a034 ⊗ (a023 ⊗ a012) ⟶ a034 ⊗ (a023 ⊗ a012) :=
  (α_ a034 a023 a012).inv ≫ p0234 ▷ a012 ≫ (α_ a024 a234 a012).hom ≫
    a024 ◁ (β_ a012 a234).inv ≫ (α_ a024 a012 a234).inv ≫ p0124 ▷ a234 ≫
    (α_ a014 a124 a234).hom ≫ a014 ◁ m1234 ≫ (α_ a014 a134 a123).inv ≫ m0134 ▷ a123 ≫
    (α_ a034 a013 a123).hom ≫ a034 ◁ m0123

section Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe v₂ u₂

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
  [F.Braided]

/-- Isomorphisms of the images of two objects give one of the image of their product. -/
@[simps!]
noncomputable def tensorImageIso {x y : C} {b c : D} (e : F.obj x ≅ b) (e' : F.obj y ≅ c) :
    F.obj (x ⊗ y) ≅ b ⊗ c :=
  (μIso F x y).symm ≪≫ (e ⊗ᵢ e')

variable {x y y' z : C} {b c c' d : D} (e : F.obj x ≅ b) (i : F.obj y ≅ c) (j : F.obj y' ≅ c')
  (l : F.obj z ≅ d)

/-- Whiskering the conjugate of an image on the left. -/
theorem whiskerLeft_image (g : y ⟶ y') :
    b ◁ (i.inv ≫ F.map g ≫ j.hom) =
      (tensorImageIso F e i).inv ≫ F.map (x ◁ g) ≫ (tensorImageIso F e j).hom := by
  simp only [tensorImageIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    μIso_hom, μIso_inv, tensorIso_hom, tensorIso_inv, Category.assoc]
  rw [← μ_natural_right_assoc, μ_δ_assoc, ← id_tensorHom, ← id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Iso.inv_hom_id]

/-- Whiskering the conjugate of an image on the right. -/
theorem whiskerRight_image (g : y ⟶ y') :
    (i.inv ≫ F.map g ≫ j.hom) ▷ b =
      (tensorImageIso F i e).inv ≫ F.map (g ▷ x) ≫ (tensorImageIso F j e).hom := by
  simp only [tensorImageIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    μIso_hom, μIso_inv, tensorIso_hom, tensorIso_inv, Category.assoc]
  rw [← μ_natural_left_assoc, μ_δ_assoc, ← tensorHom_id, ← tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Iso.inv_hom_id]

/-- The associator is the conjugate of an image. -/
theorem associator_image :
    (α_ b c d).hom = (tensorImageIso F (tensorImageIso F e i) l).inv ≫ F.map (α_ x y z).hom ≫
      (tensorImageIso F e (tensorImageIso F i l)).hom := by
  rw [Iso.eq_inv_comp]
  simp only [tensorImageIso, Iso.trans_hom, Iso.symm_hom, μIso_inv, tensorIso_hom,
    Category.assoc]
  have h₁ : δ F x y ≫ (e.hom ⊗ₘ i.hom) ⊗ₘ l.hom =
      δ F x y ▷ F.obj z ≫ ((e.hom ⊗ₘ i.hom) ⊗ₘ l.hom) := by
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : e.hom ⊗ₘ δ F y z ≫ (i.hom ⊗ₘ l.hom) =
      F.obj x ◁ δ F y z ≫ (e.hom ⊗ₘ (i.hom ⊗ₘ l.hom)) := by
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  rw [h₁, h₂, Category.assoc, MonoidalCategory.associator_naturality,
    Functor.OplaxMonoidal.associativity_assoc]

/-- The inverse associator is the conjugate of an image. -/
theorem associator_inv_image :
    (α_ b c d).inv = (tensorImageIso F e (tensorImageIso F i l)).inv ≫ F.map (α_ x y z).inv ≫
      (tensorImageIso F (tensorImageIso F e i) l).hom := by
  have h : α_ b c d = (tensorImageIso F (tensorImageIso F e i) l).symm ≪≫
      F.mapIso (α_ x y z) ≪≫ tensorImageIso F e (tensorImageIso F i l) :=
    Iso.ext (associator_image F e i l)
  simpa using congrArg Iso.inv h

/-- The braiding is the conjugate of an image. -/
theorem braiding_image :
    (β_ b c).hom = (tensorImageIso F e i).inv ≫ F.map (β_ x y).hom ≫
      (tensorImageIso F i e).hom := by
  rw [Iso.eq_inv_comp, Functor.map_braiding]
  simp [tensorImageIso, BraidedCategory.braiding_naturality]

/-- The inverse braiding is the conjugate of an image. -/
theorem braiding_inv_image :
    (β_ b c).inv = (tensorImageIso F i e).inv ≫ F.map (β_ x y).inv ≫
      (tensorImageIso F e i).hom := by
  have h : β_ b c = (tensorImageIso F e i).symm ≪≫ F.mapIso (β_ x y) ≪≫
      tensorImageIso F i e :=
    Iso.ext (braiding_image F e i)
  simpa using congrArg Iso.inv h

variable {b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : D}
  (e012 : F.obj a012 ≅ b012) (e013 : F.obj a013 ≅ b013) (e014 : F.obj a014 ≅ b014)
  (e023 : F.obj a023 ≅ b023) (e024 : F.obj a024 ≅ b024) (e034 : F.obj a034 ≅ b034)
  (e123 : F.obj a123 ≅ b123) (e124 : F.obj a124 ≅ b124) (e134 : F.obj a134 ≅ b134)
  (e234 : F.obj a234 ≅ b234)

/-- Braided functors commute with the positive composite. -/
theorem map_ribbonPentagonPos (p0123 : a023 ⊗ a012 ⟶ a013 ⊗ a123)
    (p0134 : a034 ⊗ a013 ⟶ a014 ⊗ a134) (p1234 : a134 ⊗ a123 ⟶ a124 ⊗ a234)
    (m0124 : a014 ⊗ a124 ⟶ a024 ⊗ a012) (m0234 : a024 ⊗ a234 ⟶ a034 ⊗ a023) :
    ribbonPentagonPos
        ((tensorImageIso F e023 e012).inv ≫ F.map p0123 ≫ (tensorImageIso F e013 e123).hom)
        ((tensorImageIso F e034 e013).inv ≫ F.map p0134 ≫ (tensorImageIso F e014 e134).hom)
        ((tensorImageIso F e134 e123).inv ≫ F.map p1234 ≫ (tensorImageIso F e124 e234).hom)
        ((tensorImageIso F e014 e124).inv ≫ F.map m0124 ≫ (tensorImageIso F e024 e012).hom)
        ((tensorImageIso F e024 e234).inv ≫ F.map m0234 ≫ (tensorImageIso F e034 e023).hom) =
      (tensorImageIso F e034 (tensorImageIso F e023 e012)).inv ≫
        F.map (ribbonPentagonPos p0123 p0134 p1234 m0124 m0234) ≫
        (tensorImageIso F e034 (tensorImageIso F e023 e012)).hom := by
  simp only [ribbonPentagonPos, whiskerLeft_image F e034, whiskerLeft_image F e014,
    whiskerLeft_image F e024, whiskerRight_image F e123, whiskerRight_image F e234,
    whiskerRight_image F e012,
    associator_inv_image F e034 e013 e123,
    associator_image F e014 e134 e123, associator_inv_image F e014 e124 e234,
    associator_image F e024 e012 e234, braiding_image F e012 e234,
    associator_inv_image F e024 e234 e012, associator_image F e034 e023 e012,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Braided functors commute with the negative composite. -/
theorem map_ribbonPentagonNeg (p0234 : a034 ⊗ a023 ⟶ a024 ⊗ a234)
    (p0124 : a024 ⊗ a012 ⟶ a014 ⊗ a124) (m1234 : a124 ⊗ a234 ⟶ a134 ⊗ a123)
    (m0134 : a014 ⊗ a134 ⟶ a034 ⊗ a013) (m0123 : a013 ⊗ a123 ⟶ a023 ⊗ a012) :
    ribbonPentagonNeg
        ((tensorImageIso F e034 e023).inv ≫ F.map p0234 ≫ (tensorImageIso F e024 e234).hom)
        ((tensorImageIso F e024 e012).inv ≫ F.map p0124 ≫ (tensorImageIso F e014 e124).hom)
        ((tensorImageIso F e124 e234).inv ≫ F.map m1234 ≫ (tensorImageIso F e134 e123).hom)
        ((tensorImageIso F e014 e134).inv ≫ F.map m0134 ≫ (tensorImageIso F e034 e013).hom)
        ((tensorImageIso F e013 e123).inv ≫ F.map m0123 ≫ (tensorImageIso F e023 e012).hom) =
      (tensorImageIso F e034 (tensorImageIso F e023 e012)).inv ≫
        F.map (ribbonPentagonNeg p0234 p0124 m1234 m0134 m0123) ≫
        (tensorImageIso F e034 (tensorImageIso F e023 e012)).hom := by
  simp only [ribbonPentagonNeg, whiskerLeft_image F e034, whiskerLeft_image F e014,
    whiskerLeft_image F e024, whiskerRight_image F e123, whiskerRight_image F e234,
    whiskerRight_image F e012,
    associator_inv_image F e034 e023 e012, associator_image F e024 e234 e012,
    braiding_inv_image F e012 e234, associator_inv_image F e024 e012 e234,
    associator_image F e014 e124 e234, associator_inv_image F e014 e134 e123,
    associator_image F e034 e013 e123,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

end Functor

end Composite

section OneObject

open Bicategory SemistrictMonoidal MonoidalOpposite

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  [Subsingleton B] {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  {t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂} {t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃}
  {t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄} {t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃}
  {t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃} {t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄}
  {t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄} {t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄}
  {t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄} {t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄}
  {f012 f013 f014 f023 f024 f034 f123 f124 f134 f234 : EndUnit M}

omit [Subsingleton B] in
/-- The braiding of two 1-endomorphisms, read as a 2-morphism, is the inverse of the braiding of
the interchangers. -/
theorem unmop_braiding_hom (X Y : EndUnit M) :
    (@BraidedCategory.braiding _ _ _ M.toGrayMonoid.endUnitBraided X Y).hom.unmop =
      (M.toGrayMonoid.endUnitBraiding X.unmop Y.unmop).inv :=
  rfl

/-- The composite of the 1-morphisms of the first bracketing of a tetrahedron is that of the two
triangles. -/
theorem assocLeft_heq {A X C D E : B} {t : M.tensorObj A X ⟶ D} {t' : M.tensorObj D C ⟶ E}
    {f f' : M.tensorUnit ⟶ M.tensorUnit} (ht : HEq t f) (ht' : HEq t' f') :
    HEq (assocLeft M t t') (f ≫ f') :=
  id_hom_comp_heq (eqToHom_heq_id _ _) (hom_comp_heq (tensorRight_obj_heq _ ht) ht')

/-- The composite of the 1-morphisms of the second bracketing of a tetrahedron is that of the two
triangles. -/
theorem assocRight_heq {A X C D E : B} {t : M.tensorObj X C ⟶ D} {t' : M.tensorObj A D ⟶ E}
    {f f' : M.tensorUnit ⟶ M.tensorUnit} (ht : HEq t f) (ht' : HEq t' f') :
    HEq (assocRight M t t') (f ≫ f') :=
  hom_comp_heq (tensorLeft_obj_heq _ ht) ht'

section Chain

variable {a b a' b' : B} {f g g₁ h : a ⟶ b} {f' g' g₁' h' : a' ⟶ b'}

omit [Bicategory.Strict B] in
/-- A 2-morphism of an equality between two 2-morphisms agrees with any identity there. -/
theorem CellEq.comp_eqToHom_comp {α : f ⟶ g} {β : g₁ ⟶ h} (e : g = g₁) {α' : f' ⟶ g'}
    {β' : g₁' ⟶ h'} {κ : g' ⟶ g₁'} {z : a' ⟶ b'} (hα : CellEq α α') (hκ : CellEq κ (𝟙 z))
    (hβ : CellEq β β') : CellEq (α ≫ CategoryTheory.eqToHom e ≫ β) (α' ≫ κ ≫ β') :=
  hα.comp (((CellEq.eqToHom e hα.2.1).trans ((CellEq.id hκ.1).trans hκ.symm)).comp hβ)

omit [Bicategory.Strict B] in
/-- A final 2-morphism of an equality agrees with any identity there. -/
theorem CellEq.comp_eqToHom_end {α : f ⟶ g} (e : g = g₁) {α' : f' ⟶ g'} {κ : g' ⟶ g₁'}
    {z : a' ⟶ b'} (hα : CellEq α α') (hκ : CellEq κ (𝟙 z)) :
    CellEq (α ≫ CategoryTheory.eqToHom e) (α' ≫ κ) :=
  hα.comp ((CellEq.eqToHom e hα.2.1).trans ((CellEq.id hκ.1).trans hκ.symm))

omit [Bicategory.Strict B] in
/-- An initial 2-morphism of an equality agrees with any identity there. -/
theorem CellEq.eqToHom_comp_of {β : g₁ ⟶ h} (e : g = g₁) {β' : g₁' ⟶ h'} {κ : g' ⟶ g₁'}
    {z : a' ⟶ b'} (hκ : CellEq κ (𝟙 z)) (hβ : CellEq β β') :
    CellEq (CategoryTheory.eqToHom e ≫ β) (κ ≫ β') :=
  ((CellEq.eqToHom e (((heq_of_eq e).trans hβ.1).trans (hκ.2.1.trans hκ.1.symm))).trans
    ((CellEq.id hκ.1).trans hκ.symm)).comp hβ

end Chain

variable (h012 : HEq t₀₁₂ f012.unmop) (h123 : HEq t₁₂₃ f123.unmop) (h234 : HEq t₂₃₄ f234.unmop)
  (h014 : HEq t₀₁₄ f014.unmop) (h024 : HEq t₀₂₄ f024.unmop) (h034 : HEq t₀₃₄ f034.unmop)

include h012 h123 h234 h014 h024 h034

/-- The pentagonator endomorphism of a positive 4-simplex is the composite of the category of
1-endomorphisms. -/
theorem cellEq_pentagonPos {a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃}
    {a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄}
    {a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄}
    {b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄}
    {b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄}
    {p0123 : f023 ⊗ f012 ⟶ f013 ⊗ f123} {p0134 : f034 ⊗ f013 ⟶ f014 ⊗ f134}
    {p1234 : f134 ⊗ f123 ⟶ f124 ⊗ f234} {m0124 : f014 ⊗ f124 ⟶ f024 ⊗ f012}
    {m0234 : f024 ⊗ f234 ⟶ f034 ⊗ f023} (c₄ : CellEq a₄ p0123.unmop)
    (c₂ : CellEq a₂ p0134.unmop) (c₀ : CellEq a₀ p1234.unmop) (c₃ : CellEq b₃ m0124.unmop)
    (c₁ : CellEq b₁ m0234.unmop) :
    CellEq (pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).hom a₄ a₂ a₀ b₃ b₁)
      (@ribbonPentagonPos _ _ _ M.toGrayMonoid.endUnitBraided _ _ _ _ _ _ _ _ _ _
        p0123 p0134 p1234 m0124 m0234).unmop := by
  have hid : ∀ {a b : B} (e : a = b), HEq (CategoryTheory.eqToHom e) (𝟙 M.tensorUnit) :=
    fun e => eqToHom_heq_id e _
  have T₁ := CellEq.whiskerRight (cellEq_tensorRight_map O₃₄ c₄) h034
  have T₂ := CellEq.whiskerLeft (tensorRight_obj_heq O₃₄ (tensorLeft_obj_heq O₀₁ h123))
    (CellEq.whiskerLeft_of_heq_id (hid (M.tensorObj_assoc O₀₁ O₁₃ O₃₄)) c₂)
  have T₃ := CellEq.whiskerLeft_of_heq_id (hid (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄))
    (CellEq.whiskerRight (cellEq_tensorLeft_map O₀₁ c₀) h014)
  have T₄ := CellEq.whiskerLeft_of_heq_id (hid (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄))
    (CellEq.whiskerLeft (tensorLeft_obj_heq O₀₁ (tensorLeft_obj_heq O₁₂ h234)) c₃)
  have T₅ := CellEq.whiskerLeft_of_heq_id (hid (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄))
    (CellEq.whiskerRight ((cellEq_interchange h012 h234).1.trans
      (cellEq_endUnitBraiding_inv f012.unmop f234.unmop).symm) h024)
  have T₆ := CellEq.whiskerLeft_of_heq_id (hid (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄))
    (CellEq.whiskerLeft (tensorRight_obj_heq (M.tensorObj O₂₃ O₃₄) h012) c₁)
  exact CellEq.comp_eqToHom_comp _ T₁ (CellEq.associator_hom _ _ _)
    (CellEq.comp_eqToHom_comp _ T₂ (CellEq.associator_inv _ _ _)
      (CellEq.comp_eqToHom_comp _ T₃ (CellEq.associator_hom _ _ _)
        (CellEq.comp_eqToHom_comp _ T₄ (CellEq.associator_inv _ _ _)
          (CellEq.comp_eqToHom_comp _ T₅ (CellEq.associator_hom _ _ _)
            (CellEq.comp_eqToHom_end _ T₆ (CellEq.associator_inv _ _ _))))))

/-- The pentagonator endomorphism of a negative 4-simplex is the composite of the category of
1-endomorphisms. -/
theorem cellEq_pentagonNeg {a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄}
    {a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄}
    {b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄}
    {b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄}
    {b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃}
    {p0234 : f034 ⊗ f023 ⟶ f024 ⊗ f234} {p0124 : f024 ⊗ f012 ⟶ f014 ⊗ f124}
    {m1234 : f124 ⊗ f234 ⟶ f134 ⊗ f123} {m0134 : f014 ⊗ f134 ⟶ f034 ⊗ f013}
    {m0123 : f013 ⊗ f123 ⟶ f023 ⊗ f012} (c₁ : CellEq a₁ p0234.unmop)
    (c₃ : CellEq a₃ p0124.unmop) (c₀ : CellEq b₀ m1234.unmop) (c₂ : CellEq b₂ m0134.unmop)
    (c₄ : CellEq b₄ m0123.unmop) :
    CellEq (pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).inv a₁ a₃ b₀ b₂ b₄)
      (@ribbonPentagonNeg _ _ _ M.toGrayMonoid.endUnitBraided _ _ _ _ _ _ _ _ _ _
        p0234 p0124 m1234 m0134 m0123).unmop := by
  have hid : ∀ {a b : B} (e : a = b), HEq (CategoryTheory.eqToHom e) (𝟙 M.tensorUnit) :=
    fun e => eqToHom_heq_id e _
  have hbr : CellEq (M.interchange t₀₁₂ t₂₃₄).inv
      (M.toGrayMonoid.endUnitBraiding f012.unmop f234.unmop).hom :=
    (cellEq_interchange h012 h234).2.trans
      ⟨hom_comp_heq (tensorRight_obj_heq _ HEq.rfl) (tensorLeft_obj_heq _ HEq.rfl),
        hom_comp_heq (tensorLeft_obj_heq _ HEq.rfl) (tensorRight_obj_heq _ HEq.rfl),
        (M.toGrayMonoid.endUnitBraiding_hom f012.unmop f234.unmop).symm⟩
  have T₁ := CellEq.whiskerLeft_of_heq_id (hid (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄))
    (CellEq.whiskerLeft (tensorRight_obj_heq (M.tensorObj O₂₃ O₃₄) h012) c₁)
  have T₂ := CellEq.whiskerLeft_of_heq_id (hid (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄))
    (CellEq.whiskerRight hbr h024)
  have T₃ := CellEq.whiskerLeft_of_heq_id (hid (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄))
    (CellEq.whiskerLeft (tensorLeft_obj_heq O₀₁ (tensorLeft_obj_heq O₁₂ h234)) c₃)
  have T₄ := CellEq.whiskerLeft_of_heq_id (hid (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄))
    (CellEq.whiskerRight (cellEq_tensorLeft_map O₀₁ c₀) h014)
  have T₅ := CellEq.whiskerLeft (tensorRight_obj_heq O₃₄ (tensorLeft_obj_heq O₀₁ h123))
    (CellEq.whiskerLeft_of_heq_id (hid (M.tensorObj_assoc O₀₁ O₁₃ O₃₄)) c₂)
  have T₆ := CellEq.whiskerRight (cellEq_tensorRight_map O₃₄ c₄) h034
  exact CellEq.eqToHom_comp_of _ (CellEq.associator_hom _ _ _)
    (CellEq.comp_eqToHom_comp _ T₁ (CellEq.associator_inv _ _ _)
      (CellEq.comp_eqToHom_comp _ T₂ (CellEq.associator_hom _ _ _)
        (CellEq.comp_eqToHom_comp _ T₃ (CellEq.associator_inv _ _ _)
          (CellEq.comp_eqToHom_comp _ T₄ (CellEq.associator_hom _ _ _)
            (CellEq.comp_eqToHom_comp _ T₅ (CellEq.associator_inv _ _ _) T₆)))))

end OneObject

end DouglasReutter
