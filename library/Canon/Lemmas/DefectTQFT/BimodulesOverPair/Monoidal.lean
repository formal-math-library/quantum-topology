/-
The tensor product over two commutative algebras, and the monoidal category that it forms.
-/
import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.Bimod.Idempotents
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Nested
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Product
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Unit
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The tensor product of bimodules over a pair

Let `A` and `B` be commutative Δ-separable Frobenius algebras of an idempotent complete braided
category `E`.  The product of two `A`–`B`-bimodules is the image of the averaging idempotent of
their tensor product; with unit `A ⊗ B` it makes the category of bimodules monoidal, and the
projections make the forgetful functor lax monoidal.

The braiding is an implicit argument of the results that are applied to a named monoidal
structure, so that it is read off from that structure.

* `DefectTQFT.BimodulesOverPair.tensor`, `proj`, `incl`: the product.
* `DefectTQFT.BimodulesOverPair.monoidalBimod`: the monoidal category.
* `DefectTQFT.BimodulesOverPair.laxForget`: the lax monoidal forgetful functor.
-/

universe w v u

namespace DefectTQFT.BimodulesOverPair

open CategoryTheory Limits MonoidalCategory MonObj ComonObj BraidedCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

include hA hB in
/-- The idempotent of `X ⊗ Y` has an equalizer with the identity: its image. -/
theorem hasEqualizer_pairProjector (X Y : Bimod (Mon.mk A) (Mon.mk B)) :
    HasEqualizer (𝟙 (X.X ⊗ Y.X)) (pairProjector X Y) :=
  (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent E).1 inferInstance _ _
    (pairProjector_idem X Y hA hB)

/-- The product over `A` and `B` of two bimodules: the image of the idempotent of `X ⊗ Y`, as the
equalizer of the idempotent and the identity. -/
noncomputable def tensor (X Y : Bimod (Mon.mk A) (Mon.mk B)) : Bimod (Mon.mk A) (Mon.mk B) :=
  haveI := hasEqualizer_pairProjector hA hB X Y
  TensorCat.Bimod.ofSplit (M := pairBimod X Y) (pairProjectorHom X Y)
    (equalizer.ι (𝟙 (X.X ⊗ Y.X)) (pairProjector X Y))
    (equalizer.lift (pairProjector X Y)
      ((Category.comp_id _).trans (pairProjector_idem X Y hA hB).symm))
    (equalizer.hom_ext <| by
      rw [Category.assoc, equalizer.lift_ι, ← equalizer.condition, Category.comp_id,
        Category.id_comp])
    (equalizer.lift_ι _ _)

/-- The projection onto the product. -/
noncomputable def proj (X Y : Bimod (Mon.mk A) (Mon.mk B)) :
    X.X ⊗ Y.X ⟶ (tensor hA hB X Y).X :=
  haveI := hasEqualizer_pairProjector hA hB X Y
  equalizer.lift (pairProjector X Y)
    ((Category.comp_id _).trans (pairProjector_idem X Y hA hB).symm)

/-- The inclusion of the product. -/
noncomputable def incl (X Y : Bimod (Mon.mk A) (Mon.mk B)) :
    (tensor hA hB X Y).X ⟶ X.X ⊗ Y.X :=
  haveI := hasEqualizer_pairProjector hA hB X Y
  equalizer.ι (𝟙 (X.X ⊗ Y.X)) (pairProjector X Y)

variable (X Y : Bimod (Mon.mk A) (Mon.mk B))

/-- The inclusion is a section of the projection. -/
@[reassoc]
theorem incl_proj : incl hA hB X Y ≫ proj hA hB X Y = 𝟙 _ := by
  have := hasEqualizer_pairProjector hA hB X Y
  change equalizer.ι (𝟙 (X.X ⊗ Y.X)) (pairProjector X Y) ≫ equalizer.lift (pairProjector X Y)
    ((Category.comp_id _).trans (pairProjector_idem X Y hA hB).symm) = 𝟙 _
  refine equalizer.hom_ext ?_
  rw [Category.assoc, equalizer.lift_ι, ← equalizer.condition, Category.comp_id,
    Category.id_comp]

/-- The projection followed by the inclusion is the idempotent. -/
@[reassoc]
theorem proj_incl : proj hA hB X Y ≫ incl hA hB X Y = pairProjector X Y :=
  have := hasEqualizer_pairProjector hA hB X Y
  equalizer.lift_ι (f := 𝟙 (X.X ⊗ Y.X)) (pairProjector X Y)
    ((Category.comp_id _).trans (pairProjector_idem X Y hA hB).symm)

instance isSplitEpi_proj : IsSplitEpi (proj hA hB X Y) :=
  IsSplitEpi.mk' ⟨incl hA hB X Y, incl_proj hA hB X Y⟩

instance epi_proj_whiskerRight (Z : E) : Epi (proj hA hB X Y ▷ Z) :=
  inferInstanceAs (Epi ((tensorRight Z).map (proj hA hB X Y)))

instance epi_proj_whiskerLeft (Z : E) : Epi (Z ◁ proj hA hB X Y) :=
  inferInstanceAs (Epi ((tensorLeft Z).map (proj hA hB X Y)))

instance epi_proj_whiskerRight₂ (Z Z' : E) : Epi (proj hA hB X Y ▷ Z ▷ Z') :=
  inferInstanceAs (Epi ((tensorRight Z ⋙ tensorRight Z').map (proj hA hB X Y)))

instance epi_whiskerLeft_proj_whiskerRight (Z Z' : E) : Epi (Z ◁ proj hA hB X Y ▷ Z') :=
  inferInstanceAs (Epi ((tensorRight Z' ⋙ tensorLeft Z).map (proj hA hB X Y)))

/-- The idempotent followed by the projection is the projection. -/
@[reassoc]
theorem pairProjector_proj : pairProjector X Y ≫ proj hA hB X Y = proj hA hB X Y := by
  rw [← proj_incl hA hB X Y, Category.assoc, incl_proj, Category.comp_id]

/-- The projection is balanced over `(A, B)`. -/
theorem proj_balanced : IsBalancedOverPair X Y (proj hA hB X Y) := by
  obtain ⟨hl, hr⟩ := pairProjector_balanced X Y
  rw [IsBalancedOverPair, ← pairProjector_proj hA hB X Y]
  exact ⟨by rw [reassoc_of% hl], by rw [reassoc_of% hr]⟩

/-- `A` acts on the product through the first factor. -/
theorem proj_actLeft :
    A ◁ proj hA hB X Y ≫ (tensor hA hB X Y).actLeft =
      pairLeftFst X Y ≫ proj hA hB X Y := by
  change A ◁ proj hA hB X Y ≫ A ◁ incl hA hB X Y ≫ pairLeftFst X Y ≫ proj hA hB X Y = _
  rw [← whiskerLeft_comp_assoc, proj_incl, reassoc_of% (pairProjector_actLeft X Y),
    pairProjector_proj]

/-- `B` acts on the product through the second factor. -/
theorem proj_actRight :
    proj hA hB X Y ▷ B ≫ (tensor hA hB X Y).actRight =
      pairRightSnd X Y ≫ proj hA hB X Y := by
  change proj hA hB X Y ▷ B ≫ incl hA hB X Y ▷ B ≫ pairRightSnd X Y ≫ proj hA hB X Y = _
  rw [← comp_whiskerRight_assoc, proj_incl, reassoc_of% (pairProjector_actRight X Y),
    pairProjector_proj]

/-- A balanced morphism factors through the projection. -/
@[reassoc]
theorem proj_incl_comp {Z : E} (h : X.X ⊗ Y.X ⟶ Z) (hh : IsBalancedOverPair X Y h) :
    proj hA hB X Y ≫ incl hA hB X Y ≫ h = h := by
  rw [proj_incl_assoc, pairProjector_comp X Y hA hB h hh]

/-- The map out of the product of a balanced morphism that respects the outer actions. -/
noncomputable def lift {Z : Bimod (Mon.mk A) (Mon.mk B)} (h : X.X ⊗ Y.X ⟶ Z.X)
    (hh : IsBalancedOverPair X Y h) (hl : A ◁ h ≫ Z.actLeft = pairLeftFst X Y ≫ h)
    (hr : h ▷ B ≫ Z.actRight = pairRightSnd X Y ≫ h) : tensor hA hB X Y ⟶ Z where
  hom := incl hA hB X Y ≫ h
  left_act_hom := by
    rw [← cancel_epi (A ◁ proj hA hB X Y)]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (proj_actLeft hA hB X Y))).trans ?_
    rw [Category.assoc, proj_incl_comp hA hB X Y h hh, ← whiskerLeft_comp_assoc,
      proj_incl_comp hA hB X Y h hh, hl]
  right_act_hom := by
    rw [← cancel_epi (proj hA hB X Y ▷ B)]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (proj_actRight hA hB X Y))).trans ?_
    rw [Category.assoc, proj_incl_comp hA hB X Y h hh, ← comp_whiskerRight_assoc,
      proj_incl_comp hA hB X Y h hh, hr]

/-- The map out of the product restricts to the given morphism. -/
@[reassoc]
theorem proj_lift {Z : Bimod (Mon.mk A) (Mon.mk B)} (h : X.X ⊗ Y.X ⟶ Z.X)
    (hh : IsBalancedOverPair X Y h) (hl : A ◁ h ≫ Z.actLeft = pairLeftFst X Y ≫ h)
    (hr : h ▷ B ≫ Z.actRight = pairRightSnd X Y ≫ h) :
    proj hA hB X Y ≫ (lift hA hB X Y h hh hl hr).hom = h :=
  proj_incl_comp hA hB X Y h hh

variable {X Y} in
/-- The tensor product of two maps followed by the projection is balanced. -/
theorem tensorHom_proj_balanced {X' Y' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X') (g : Y ⟶ Y') :
    IsBalancedOverPair X Y ((f.hom ⊗ₘ g.hom) ≫ proj hA hB X' Y') := by
  obtain ⟨hl, hr⟩ := proj_balanced hA hB X' Y'
  constructor
  · rw [reassoc_of% (pairLeftFst_natural f g), reassoc_of% (pairLeftSnd_natural f g), hl]
  · rw [reassoc_of% (pairRightFst_natural f g), reassoc_of% (pairRightSnd_natural f g), hr]

variable {X Y} in
/-- The tensor product of two maps followed by the projection respects the outer action of
`A`. -/
theorem tensorHom_proj_actLeft {X' Y' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X') (g : Y ⟶ Y') :
    A ◁ ((f.hom ⊗ₘ g.hom) ≫ proj hA hB X' Y') ≫ (tensor hA hB X' Y').actLeft =
      pairLeftFst X Y ≫ (f.hom ⊗ₘ g.hom) ≫ proj hA hB X' Y' := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, proj_actLeft,
    ← reassoc_of% (pairLeftFst_natural f g)]

variable {X Y} in
/-- The tensor product of two maps followed by the projection respects the outer action of
`B`. -/
theorem tensorHom_proj_actRight {X' Y' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f.hom ⊗ₘ g.hom) ≫ proj hA hB X' Y') ▷ B ≫ (tensor hA hB X' Y').actRight =
      pairRightSnd X Y ≫ (f.hom ⊗ₘ g.hom) ≫ proj hA hB X' Y' := by
  rw [comp_whiskerRight, Category.assoc, proj_actRight,
    ← reassoc_of% (pairRightSnd_natural f g)]

variable {X Y} in
/-- The product of two maps of bimodules. -/
noncomputable def tensorMap {X' Y' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor hA hB X Y ⟶ tensor hA hB X' Y' where
  hom := incl hA hB X Y ≫ (f.hom ⊗ₘ g.hom) ≫ proj hA hB X' Y'
  left_act_hom := by
    exact (lift hA hB X Y _ (tensorHom_proj_balanced hA hB f g)
      (tensorHom_proj_actLeft hA hB f g) (tensorHom_proj_actRight hA hB f g)).left_act_hom
  right_act_hom := by
    exact (lift hA hB X Y _ (tensorHom_proj_balanced hA hB f g)
      (tensorHom_proj_actLeft hA hB f g) (tensorHom_proj_actRight hA hB f g)).right_act_hom

variable {X Y} in
/-- The product of two maps is induced by their tensor product. -/
@[reassoc]
theorem proj_tensorMap {X' Y' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X') (g : Y ⟶ Y') :
    proj hA hB X Y ≫ (tensorMap hA hB f g).hom = (f.hom ⊗ₘ g.hom) ≫ proj hA hB X' Y' :=
  proj_incl_comp hA hB X Y _ (tensorHom_proj_balanced hA hB f g)

/-- The isomorphism `(A ⊗ B) ⊗_{A,B} X ≅ X` given by the actions. -/
noncomputable def leftUnitIso : tensor hA hB (pairUnit A B) X ≅ X :=
  Bimod.isoOfIso
    { hom := incl hA hB (pairUnit A B) X ≫ pairUnitAct X
      inv := (λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X ≫ proj hA hB (pairUnit A B) X
      hom_inv_id := by
        rw [Category.assoc, pairUnitAct_generates X _ (proj_balanced hA hB _ X), incl_proj]
      inv_hom_id := by
        rw [Category.assoc, Category.assoc,
          proj_incl_comp hA hB _ X _ (pairUnitAct_balanced X), pairUnitElement_pairUnitAct] }
    (by exact (lift hA hB (pairUnit A B) X (Z := X) (pairUnitAct X) (pairUnitAct_balanced X)
      (pairUnitAct_actLeft X) (pairUnitAct_actRight X)).left_act_hom)
    (by exact (lift hA hB (pairUnit A B) X (Z := X) (pairUnitAct X) (pairUnitAct_balanced X)
      (pairUnitAct_actLeft X) (pairUnitAct_actRight X)).right_act_hom)

/-- The isomorphism `X ⊗_{A,B} (A ⊗ B) ≅ X` given by the actions. -/
noncomputable def rightUnitIso : tensor hA hB X (pairUnit A B) ≅ X :=
  Bimod.isoOfIso
    { hom := incl hA hB X (pairUnit A B) ≫ actPairUnit X
      inv := (ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B ≫ proj hA hB X (pairUnit A B)
      hom_inv_id := by
        rw [Category.assoc, actPairUnit_generates X _ (proj_balanced hA hB X _), incl_proj]
      inv_hom_id := by
        rw [Category.assoc, Category.assoc,
          proj_incl_comp hA hB X _ _ (actPairUnit_balanced X), actPairUnit_pairUnitElement] }
    (by exact (lift hA hB X (pairUnit A B) (Z := X) (actPairUnit X) (actPairUnit_balanced X)
      (actPairUnit_actLeft X) (actPairUnit_actRight X)).left_act_hom)
    (by exact (lift hA hB X (pairUnit A B) (Z := X) (actPairUnit X) (actPairUnit_balanced X)
      (actPairUnit_actLeft X) (actPairUnit_actRight X)).right_act_hom)

/-- The left unit isomorphism restricts to the action of `A ⊗ B`. -/
@[reassoc]
theorem proj_leftUnitIso :
    proj hA hB (pairUnit A B) X ≫ (leftUnitIso hA hB X).hom.hom = pairUnitAct X :=
  proj_incl_comp hA hB _ X _ (pairUnitAct_balanced X)

/-- The right unit isomorphism restricts to the action of `A ⊗ B`. -/
@[reassoc]
theorem proj_rightUnitIso :
    proj hA hB X (pairUnit A B) ≫ (rightUnitIso hA hB X).hom.hom = actPairUnit X :=
  proj_incl_comp hA hB X _ _ (actPairUnit_balanced X)

variable (L : Bimod (Mon.mk A) (Mon.mk B))

/-- From `(X ⊗ Y) ⊗ L` to the iterated product grouped to the right. -/
noncomputable def projRight : (X.X ⊗ Y.X) ⊗ L.X ⟶ (tensor hA hB X (tensor hA hB Y L)).X :=
  (α_ X.X Y.X L.X).hom ≫ X.X ◁ proj hA hB Y L ≫ proj hA hB X (tensor hA hB Y L)

/-- From `X ⊗ (Y ⊗ L)` to the iterated product grouped to the left. -/
noncomputable def projLeft : X.X ⊗ Y.X ⊗ L.X ⟶ (tensor hA hB (tensor hA hB X Y) L).X :=
  (α_ X.X Y.X L.X).inv ≫ proj hA hB X Y ▷ L.X ≫ proj hA hB (tensor hA hB X Y) L

/-- The associator's restriction to the product of the first two factors with the third. -/
noncomputable def regroupRight :
    (tensor hA hB X Y).X ⊗ L.X ⟶ (tensor hA hB X (tensor hA hB Y L)).X :=
  incl hA hB X Y ▷ L.X ≫ projRight hA hB X Y L

/-- The inverse associator's restriction to the first factor with the product of the others. -/
noncomputable def regroupLeft :
    X.X ⊗ (tensor hA hB Y L).X ⟶ (tensor hA hB (tensor hA hB X Y) L).X :=
  X.X ◁ incl hA hB Y L ≫ projLeft hA hB X Y L

/-- `regroupRight` extends `projRight`. -/
@[reassoc]
theorem proj_regroupRight :
    proj hA hB X Y ▷ L.X ≫ regroupRight hA hB X Y L = projRight hA hB X Y L := by
  rw [regroupRight, ← comp_whiskerRight_assoc, proj_incl]
  exact pairProjector_whiskerRight_comp X Y hA hB _
    (nested_left X Y L _ (proj_balanced hA hB _ _) (proj_actLeft hA hB Y L))
    (nested_right X Y L _ (proj_balanced hA hB Y L) (proj_balanced hA hB _ _)
      (proj_actRight hA hB Y L))

/-- `regroupLeft` extends `projLeft`. -/
@[reassoc]
theorem proj_regroupLeft :
    X.X ◁ proj hA hB Y L ≫ regroupLeft hA hB X Y L = projLeft hA hB X Y L := by
  rw [regroupLeft, ← whiskerLeft_comp_assoc, proj_incl]
  exact pairProjector_whiskerLeft_comp Y L hA hB _
    (nested_left' X Y L _ (proj_balanced hA hB X Y) (proj_balanced hA hB _ _)
      (proj_actLeft hA hB X Y))
    (nested_right' X Y L _ (proj_balanced hA hB _ _) (proj_actRight hA hB X Y))

/-- `regroupRight` is balanced. -/
theorem regroupRight_balanced :
    IsBalancedOverPair (tensor hA hB X Y) L (regroupRight hA hB X Y L) := by
  refine balanced_of_factor X Y L (tensor hA hB X Y) (incl_proj hA hB X Y) _
    (proj_actLeft hA hB X Y) (proj_actRight hA hB X Y) ?_ ?_
  · simp only [proj_regroupRight]
    exact nested_outer_left X Y L _ (proj_balanced hA hB Y L) (proj_balanced hA hB _ _)
      (proj_actLeft hA hB Y L)
  · simp only [proj_regroupRight]
    exact nested_outer_right X Y L _ (proj_balanced hA hB Y L)

/-- `regroupLeft` is balanced. -/
theorem regroupLeft_balanced :
    IsBalancedOverPair X (tensor hA hB Y L) (regroupLeft hA hB X Y L) := by
  refine balanced_of_factor' X Y L (tensor hA hB Y L) (incl_proj hA hB Y L) _
    (proj_actLeft hA hB Y L) (proj_actRight hA hB Y L) ?_ ?_
  · simp only [proj_regroupLeft]
    exact nested_outer_left' X Y L _ (proj_balanced hA hB X Y)
  · simp only [proj_regroupLeft]
    exact nested_outer_right' X Y L _ (proj_balanced hA hB X Y) (proj_balanced hA hB _ _)
      (proj_actRight hA hB X Y)

/-- `regroupRight` respects the outer action of `A`. -/
theorem regroupRight_actLeft :
    A ◁ regroupRight hA hB X Y L ≫ (tensor hA hB X (tensor hA hB Y L)).actLeft =
      pairLeftFst (tensor hA hB X Y) L ≫ regroupRight hA hB X Y L := by
  rw [← cancel_epi (A ◁ proj hA hB X Y ▷ L.X), ← whiskerLeft_comp_assoc, proj_regroupRight,
    projRight]
  refine (nested_actLeft X Y L _ (proj_actLeft hA hB _ _)).trans ?_
  simp only [pairLeftFst, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (A ◁ proj hA hB X Y),
    proj_actLeft]
  simp only [pairLeftFst, comp_whiskerRight, Category.assoc]
  rw [proj_regroupRight]
  rfl

/-- `regroupRight` respects the outer action of `B`. -/
theorem regroupRight_actRight :
    regroupRight hA hB X Y L ▷ B ≫ (tensor hA hB X (tensor hA hB Y L)).actRight =
      pairRightSnd (tensor hA hB X Y) L ≫ regroupRight hA hB X Y L := by
  rw [← cancel_epi (proj hA hB X Y ▷ L.X ▷ B), ← comp_whiskerRight_assoc, proj_regroupRight,
    projRight]
  refine (nested_actRight X Y L _ (proj_actRight hA hB Y L) (proj_actRight hA hB _ _)).trans ?_
  simp only [pairRightSnd, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, proj_regroupRight]
  rfl

/-- The associator. -/
noncomputable def assocIso :
    tensor hA hB (tensor hA hB X Y) L ≅ tensor hA hB X (tensor hA hB Y L) :=
  Bimod.isoOfIso
    { hom := incl hA hB (tensor hA hB X Y) L ≫ incl hA hB X Y ▷ L.X ≫ (α_ X.X Y.X L.X).hom ≫
        X.X ◁ proj hA hB Y L ≫ proj hA hB X (tensor hA hB Y L)
      inv := incl hA hB X (tensor hA hB Y L) ≫ X.X ◁ incl hA hB Y L ≫ (α_ X.X Y.X L.X).inv ≫
        proj hA hB X Y ▷ L.X ≫ proj hA hB (tensor hA hB X Y) L
      hom_inv_id := by
        change (_ ≫ regroupRight hA hB X Y L) ≫ _ ≫ regroupLeft hA hB X Y L = _
        rw [← cancel_epi (proj hA hB (tensor hA hB X Y) L),
          ← cancel_epi (proj hA hB X Y ▷ L.X), Category.assoc,
          proj_incl_comp_assoc hA hB _ _ _ (regroupRight_balanced hA hB X Y L),
          proj_regroupRight_assoc, projRight, Category.assoc, Category.assoc,
          proj_incl_comp hA hB _ _ _ (regroupLeft_balanced hA hB X Y L), proj_regroupLeft,
          projLeft, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        change (_ ≫ regroupLeft hA hB X Y L) ≫ _ ≫ regroupRight hA hB X Y L = _
        rw [← cancel_epi (proj hA hB X (tensor hA hB Y L)),
          ← cancel_epi (X.X ◁ proj hA hB Y L), Category.assoc,
          proj_incl_comp_assoc hA hB _ _ _ (regroupLeft_balanced hA hB X Y L),
          proj_regroupLeft_assoc, projLeft, Category.assoc, Category.assoc,
          proj_incl_comp hA hB _ _ _ (regroupRight_balanced hA hB X Y L), proj_regroupRight,
          projRight, Iso.inv_hom_id_assoc, Category.comp_id] }
    (by exact (lift hA hB (tensor hA hB X Y) L (Z := tensor hA hB X (tensor hA hB Y L)) _
      (regroupRight_balanced hA hB X Y L) (regroupRight_actLeft hA hB X Y L)
      (regroupRight_actRight hA hB X Y L)).left_act_hom)
    (by exact (lift hA hB (tensor hA hB X Y) L (Z := tensor hA hB X (tensor hA hB Y L)) _
      (regroupRight_balanced hA hB X Y L) (regroupRight_actLeft hA hB X Y L)
      (regroupRight_actRight hA hB X Y L)).right_act_hom)

/-- The associator restricts to the associator of `E`. -/
@[reassoc]
theorem proj_assocIso :
    proj hA hB X Y ▷ L.X ≫ proj hA hB (tensor hA hB X Y) L ≫ (assocIso hA hB X Y L).hom.hom =
      (α_ X.X Y.X L.X).hom ≫ X.X ◁ proj hA hB Y L ≫ proj hA hB X (tensor hA hB Y L) :=
  (congrArg _ (proj_incl_comp hA hB _ L _ (regroupRight_balanced hA hB X Y L))).trans
    (proj_regroupRight hA hB X Y L)

/-- The inverse associator restricts to that of `E`. -/
@[reassoc]
theorem proj_assocIso_inv :
    X.X ◁ proj hA hB Y L ≫ proj hA hB X (tensor hA hB Y L) ≫ (assocIso hA hB X Y L).inv.hom =
      (α_ X.X Y.X L.X).inv ≫ proj hA hB X Y ▷ L.X ≫ proj hA hB (tensor hA hB X Y) L := by
  rw [← cancel_epi (α_ X.X Y.X L.X).hom, Iso.hom_inv_id_assoc, ← proj_assocIso_assoc,
    ← Bimod.comp_hom', Iso.hom_inv_id, Bimod.id_hom', Category.comp_id]

/-- The product of identities is the identity. -/
theorem tensorMap_id (X Y : Bimod (Mon.mk A) (Mon.mk B)) :
    tensorMap hA hB (𝟙 X) (𝟙 Y) = 𝟙 (tensor hA hB X Y) := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB X Y), proj_tensorMap]
  simp

/-- The product of maps respects composition. -/
theorem tensorMap_comp {X X' X'' Y Y' Y'' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X')
    (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    tensorMap hA hB f g ≫ tensorMap hA hB f' g' = tensorMap hA hB (f ≫ f') (g ≫ g') := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB X Y), Bimod.comp_hom', proj_tensorMap_assoc, proj_tensorMap,
    proj_tensorMap, Bimod.comp_hom', Bimod.comp_hom', ← tensorHom_comp_tensorHom, Category.assoc]

/-- The associator is natural. -/
theorem assocIso_natural {X X' Y Y' L L' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X')
    (g : Y ⟶ Y') (h : L ⟶ L') :
    tensorMap hA hB (tensorMap hA hB f g) h ≫ (assocIso hA hB X' Y' L').hom =
      (assocIso hA hB X Y L).hom ≫ tensorMap hA hB f (tensorMap hA hB g h) := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (tensor hA hB X Y) L), ← cancel_epi (proj hA hB X Y ▷ L.X)]
  simp only [Bimod.comp_hom', proj_tensorMap_assoc]
  rw [whiskerRight_comp_tensorHom_assoc, proj_tensorMap, ← tensorHom_comp_whiskerRight_assoc]
  rw [proj_assocIso, proj_assocIso_assoc, associator_naturality_assoc, proj_tensorMap,
    tensorHom_comp_whiskerLeft_assoc, whiskerLeft_comp_tensorHom_assoc, proj_tensorMap]

/-- The pentagon. -/
theorem assocIso_pentagon (W X Y Z : Bimod (Mon.mk A) (Mon.mk B)) :
    tensorMap hA hB (assocIso hA hB W X Y).hom (𝟙 Z) ≫
        (assocIso hA hB W (tensor hA hB X Y) Z).hom ≫
          tensorMap hA hB (𝟙 W) (assocIso hA hB X Y Z).hom =
      (assocIso hA hB (tensor hA hB W X) Y Z).hom ≫
        (assocIso hA hB W X (tensor hA hB Y Z)).hom := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (tensor hA hB (tensor hA hB W X) Y) Z),
    ← cancel_epi (proj hA hB (tensor hA hB W X) Y ▷ Z.X),
    ← cancel_epi (proj hA hB W X ▷ Y.X ▷ Z.X)]
  simp only [Bimod.comp_hom', proj_tensorMap_assoc, Bimod.id_hom', tensorHom_id]
  simp only [← comp_whiskerRight_assoc, proj_assocIso]
  simp only [comp_whiskerRight, Category.assoc]
  rw [proj_assocIso_assoc, proj_tensorMap, Bimod.id_hom', id_tensorHom, proj_assocIso_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, proj_assocIso,
    associator_naturality_middle_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, proj_assocIso]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- Naturality of the left unit isomorphism. -/
theorem leftUnitIso_natural {X Y : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ Y) :
    tensorMap hA hB (𝟙 (pairUnit A B)) f ≫ (leftUnitIso hA hB Y).hom =
      (leftUnitIso hA hB X).hom ≫ f := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (pairUnit A B) X)]
  simp only [Bimod.comp_hom', proj_tensorMap_assoc, Bimod.id_hom', proj_leftUnitIso,
    proj_leftUnitIso_assoc, id_tensorHom, pairUnitAct, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_naturality_right_assoc, bimod_hom_actLeft,
    ← whiskerLeft_comp_assoc A X.actRight, bimod_hom_actRight,
    ← whiskerLeft_comp_assoc A (B ◁ f.hom), braiding_inv_naturality_right]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Naturality of the right unit isomorphism. -/
theorem rightUnitIso_natural {X Y : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ Y) :
    tensorMap hA hB f (𝟙 (pairUnit A B)) ≫ (rightUnitIso hA hB Y).hom =
      (rightUnitIso hA hB X).hom ≫ f := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB X (pairUnit A B))]
  simp only [Bimod.comp_hom', proj_tensorMap_assoc, Bimod.id_hom', proj_rightUnitIso,
    proj_rightUnitIso_assoc, tensorHom_id, actPairUnit, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_left_assoc, bimod_hom_actRight,
    ← comp_whiskerRight_assoc X.actLeft, bimod_hom_actLeft,
    ← comp_whiskerRight_assoc (f.hom ▷ A), braiding_inv_naturality_left]
  simp only [comp_whiskerRight, Category.assoc]

/-- The triangle. -/
theorem assocIso_triangle (X Y : Bimod (Mon.mk A) (Mon.mk B)) :
    (assocIso hA hB X (pairUnit A B) Y).hom ≫
        tensorMap hA hB (𝟙 X) (leftUnitIso hA hB Y).hom =
      tensorMap hA hB (rightUnitIso hA hB X).hom (𝟙 Y) := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (tensor hA hB X (pairUnit A B)) Y),
    ← cancel_epi (proj hA hB X (pairUnit A B) ▷ Y.X)]
  simp only [Bimod.comp_hom', Bimod.id_hom', proj_tensorMap, tensorHom_id]
  rw [proj_assocIso_assoc, proj_tensorMap, Bimod.id_hom', id_tensorHom,
    ← whiskerLeft_comp_assoc, proj_leftUnitIso, ← comp_whiskerRight_assoc, proj_rightUnitIso]
  exact balanced_pairUnitAct X (proj_balanced hA hB X Y)

/-- Bimodules over two commutative Δ-separable algebras form a monoidal category. -/
@[instance_reducible]
noncomputable def monoidalBimod : MonoidalCategory (Bimod (Mon.mk A) (Mon.mk B)) :=
  letI : MonoidalCategoryStruct (Bimod (Mon.mk A) (Mon.mk B)) :=
    { tensorObj := tensor hA hB
      whiskerLeft := fun X _ _ f => tensorMap hA hB (𝟙 X) f
      whiskerRight := fun f Y => tensorMap hA hB f (𝟙 Y)
      tensorHom := fun f g => tensorMap hA hB f g
      tensorUnit := pairUnit A B
      associator := assocIso hA hB
      leftUnitor := leftUnitIso hA hB
      rightUnitor := rightUnitIso hA hB }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => by exact tensorMap_id hA hB X Y)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by exact tensorMap_comp hA hB f₁ f₂ g₁ g₂)
    (associator_naturality := fun f g h => by exact assocIso_natural hA hB f g h)
    (leftUnitor_naturality := fun f => by exact leftUnitIso_natural hA hB f)
    (rightUnitor_naturality := fun f => by exact rightUnitIso_natural hA hB f)
    (pentagon := fun W X Y Z => by exact assocIso_pentagon hA hB W X Y Z)
    (triangle := fun X Y => by exact assocIso_triangle hA hB X Y)

/-- Taking underlying objects is lax monoidal, by the projections and the product of the units. -/
@[instance_reducible]
noncomputable def laxForget {b : BraidedCategory E} {_ : IsCommMonObj A} {_ : IsCommMonObj B} :
    letI := monoidalBimod hA hB
    (Bimod.forget (Mon.mk A) : Bimod (Mon.mk A) (Mon.mk B) ⥤ E).LaxMonoidal :=
  letI := monoidalBimod hA hB
  ⟨pairUnitElement A B, fun X Y => proj hA hB X Y,
    fun f Y =>
      ((proj_tensorMap hA hB f (𝟙 Y)).trans (congrArg (· ≫ _) (tensorHom_id _ _))).symm,
    fun X f =>
      ((proj_tensorMap hA hB (𝟙 X) f).trans (congrArg (· ≫ _) (id_tensorHom _ _))).symm,
    fun X Y Z => proj_assocIso hA hB X Y Z,
    fun X => Eq.trans
      (((Iso.inv_comp_eq _).1 (pairUnitElement_pairUnitAct X)).trans (Category.comp_id _)).symm
      (congrArg (pairUnitElement A B ▷ _ ≫ ·) (proj_leftUnitIso hA hB X)).symm,
    fun X => Eq.trans
      (((Iso.inv_comp_eq _).1 (actPairUnit_pairUnitElement X)).trans (Category.comp_id _)).symm
      (congrArg (_ ◁ pairUnitElement A B ≫ ·) (proj_rightUnitIso hA hB X)).symm⟩

section Linear

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

variable [Preadditive E] [MonoidalPreadditive E]

omit [BraidedCategory E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The product of maps is additive in each map. -/
theorem monoidalPreadditiveBimod {b : BraidedCategory E} {_ : IsCommMonObj A}
    {_ : IsCommMonObj B} :
    letI := monoidalBimod hA hB; MonoidalPreadditive (Bimod (Mon.mk A) (Mon.mk B)) :=
  letI := monoidalBimod hA hB
  { whiskerLeft_zero := fun {X Y Z} => Bimod.hom_ext _ _ <| by
      change incl hA hB X Y ≫ ((𝟙 X.X) ⊗ₘ (0 : Y.X ⟶ Z.X)) ≫ proj hA hB X Z = 0
      simp
    zero_whiskerRight := fun {X Y Z} => Bimod.hom_ext _ _ <| by
      change incl hA hB Y X ≫ ((0 : Y.X ⟶ Z.X) ⊗ₘ 𝟙 X.X) ≫ proj hA hB Z X = 0
      simp
    whiskerLeft_add := fun {X Y Z} f g => Bimod.hom_ext _ _ <| by
      change incl hA hB X Y ≫ (𝟙 X.X ⊗ₘ (f.hom + g.hom)) ≫ proj hA hB X Z =
        incl hA hB X Y ≫ (𝟙 X.X ⊗ₘ f.hom) ≫ proj hA hB X Z +
          incl hA hB X Y ≫ (𝟙 X.X ⊗ₘ g.hom) ≫ proj hA hB X Z
      simp [MonoidalPreadditive.whiskerLeft_add]
    add_whiskerRight := fun {X Y Z} f g => Bimod.hom_ext _ _ <| by
      change incl hA hB Y X ≫ ((f.hom + g.hom) ⊗ₘ 𝟙 X.X) ≫ proj hA hB Z X =
        incl hA hB Y X ≫ (f.hom ⊗ₘ 𝟙 X.X) ≫ proj hA hB Z X +
          incl hA hB Y X ≫ (g.hom ⊗ₘ 𝟙 X.X) ≫ proj hA hB Z X
      simp [MonoidalPreadditive.add_whiskerRight] }

variable (k : Type w) [Semiring k] [Linear k E] [MonoidalLinear k E]

omit [BraidedCategory E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The product of maps is linear in each map. -/
theorem monoidalLinearBimod {b : BraidedCategory E} {_ : IsCommMonObj A} {_ : IsCommMonObj B} :
    letI := monoidalBimod hA hB
    letI := monoidalPreadditiveBimod hA hB
    MonoidalLinear k (Bimod (Mon.mk A) (Mon.mk B)) :=
  letI := monoidalBimod hA hB
  letI := monoidalPreadditiveBimod hA hB
  { whiskerLeft_smul := fun X {Y Z} r f => Bimod.hom_ext _ _ <| by
      change incl hA hB X Y ≫ (𝟙 X.X ⊗ₘ (r • f.hom)) ≫ proj hA hB X Z =
        r • (incl hA hB X Y ≫ (𝟙 X.X ⊗ₘ f.hom) ≫ proj hA hB X Z)
      simp [MonoidalLinear.whiskerLeft_smul]
    smul_whiskerRight := fun r {Y Z} f X => Bimod.hom_ext _ _ <| by
      change incl hA hB Y X ≫ ((r • f.hom) ⊗ₘ 𝟙 X.X) ≫ proj hA hB Z X =
        r • (incl hA hB Y X ≫ (f.hom ⊗ₘ 𝟙 X.X) ≫ proj hA hB Z X)
      simp [MonoidalLinear.smul_whiskerRight] }

end Linear

/-- Balanced morphisms are exactly those that factor, uniquely, through the projection. -/
theorem existsUnique_of_isBalancedOverPair (X Y : Bimod (Mon.mk A) (Mon.mk B)) {Z : E}
    (h : X.X ⊗ Y.X ⟶ Z) (hh : IsBalancedOverPair X Y h) :
    ∃! g : (tensor hA hB X Y).X ⟶ Z, proj hA hB X Y ≫ g = h :=
  ⟨incl hA hB X Y ≫ h, proj_incl_comp hA hB X Y h hh, fun g hg => by
    rw [← hg, incl_proj_assoc]⟩

end DefectTQFT.BimodulesOverPair
