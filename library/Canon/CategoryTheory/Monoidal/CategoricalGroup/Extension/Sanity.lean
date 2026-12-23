import Canon.CategoryTheory.Monoidal.CategoricalGroup.Extension
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.CategoricalGroup.MonoidGraded
import Canon.Lemmas.CategoricalGroup.ScalarAction

universe v u

namespace CategoryTheory

open MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MonoidalCategory

namespace ExtensionSanity

/-- The property satisfied by every object. -/
def allObjects (C : Type u) [Category.{v} C] : ObjectProperty C := fun _ => True

instance (C : Type u) [Category.{v} C] [MonoidalCategory C] : (allObjects C).IsMonoidal where
  prop_unit := trivial
  prop_tensor _ _ _ _ := trivial

/-- Half-braidings with the same components are equal. -/
theorem halfBraiding_ext {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}
    {b b' : HalfBraiding X} (h : ∀ U, (b.β U).hom = (b'.β U).hom) : b = b' := by
  cases b; cases b'; congr 1; funext U; exact Iso.ext (h U)

/-- `S₃`, helper. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The subgroup `{1, (0 1)}` of `S₃` as objects of `Discrete S₃`. -/
def swapProp : ObjectProperty (Discrete S3) :=
  fun X => X.as ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

instance : swapProp.IsMonoidal where
  prop_unit := Subgroup.one_mem _
  prop_tensor _ _ hX hY := Subgroup.mul_mem _ hX hY

/-- The discrete monoidal category of a group is a gr-category. -/
instance isCategoricalGroup_discrete (H : Type) [Group H] : IsCategoricalGroup (Discrete H) where
  isUnit_skeleton x := by
    have key : ∀ a b : H, a * b = 1 →
        toSkeleton (Discrete.mk a) * toSkeleton (Discrete.mk b) = 1 := fun a b hab => by
      erw [← Skeleton.toSkeleton_tensorObj]
      exact _root_.Quotient.sound (s := isIsomorphicSetoid _)
        ⟨Discrete.eqToIso (X := Discrete.mk a ⊗ Discrete.mk b) (Y := 𝟙_ (Discrete H)) hab⟩
    induction x using _root_.Quotient.inductionOn with
    | h X => exact ⟨⟨_, _, key X.as X.as⁻¹ (mul_inv_cancel _), key _ _ (inv_mul_cancel _)⟩, rfl⟩

/-- `(ℤ, +)` written multiplicatively, helper. -/
abbrev Zm : Type := Multiplicative ℤ

/-- The identity grading of `Discrete ℤ` (trivial component `{0}`), helper. -/
def idGrading : GradingFunctor Zm (Discrete Zm) :=
  { toFunctor := Discrete.monoidalFunctor (MonoidHom.id Zm) }

/-- The grading of `Discrete ℤ` by the trivial group (trivial component everything), helper. -/
def unitGrading : GradingFunctor PUnit (Discrete Zm) := MonoidalFunctor.trivial _ _

/-- The identity monoidal functor of `Discrete ℤ`, helper. -/
def idFunctor : MonoidalFunctor (Discrete Zm) (Discrete Zm) := { toFunctor := 𝟭 _ }

def discreteTrivialization {D : Type} [Category D] [MonoidalCategory D]
    (F : MonoidalFunctor D (Discrete Zm)) (h : ∀ X, (F.obj X).as = 1) :
    MonoidalFunctor.Trivialization F where
  hom := { hom := { app := fun X => Discrete.eqToHom (h X)
                    naturality := by intros; exact Subsingleton.elim _ _ }
           isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }
  inv := { hom := { app := fun X => Discrete.eqToHom (h X).symm
                    naturality := by intros; exact Subsingleton.elim _ _ }
           isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }

/-- The grading `ℤ/4 ↠ ℤ/2` of `Discrete (ℤ/4)`, helper. -/
def zmod4Grading : GradingFunctor (Multiplicative (ZMod 2)) (Discrete (Multiplicative (ZMod 4))) :=
  { toFunctor := Discrete.monoidalFunctor
      (AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom) }

/-- The grading of the trivial gr-category by `ℤ/2` (not faithful), helper. -/
def punitGrading : GradingFunctor (Multiplicative (ZMod 2)) (Discrete PUnit) :=
  MonoidalFunctor.trivial _ _

/-- The inclusion `S¹ ⊆ ℂ`, helper. -/
def circleIncl : C(Metric.sphere (0 : ℂ) 1, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- `ℤ/2`, multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- `ℤ/2 → S₃`, generator to `(0 1)`. -/
def swapHom : Z2 →* S3 where
  toFun x := if x = 1 then 1 else Equiv.swap 0 1
  map_one' := if_pos rfl
  map_mul' := by decide

/-- The grading of `Discrete (ℤ/2)` by `S₃` through `swapHom` (not faithful), helper. -/
def swapGrading : GradingFunctor S3 (Discrete Z2) :=
  { toFunctor := Discrete.monoidalFunctor swapHom }

/-- The sign `D₃ → ℤ/2`: rotations to `1`, reflections to the generator. -/
def dihSign : DihedralGroup 3 →* Z2 where
  toFun
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by decide

/-- The splitting `ℤ/2 → D₃`, generator to the reflection `sr 0`. -/
def dihSection : Z2 →* DihedralGroup 3 where
  toFun x := if x = 1 then 1 else .sr 0
  map_one' := if_pos rfl
  map_mul' := by decide

/-- Conjugation by the splitting: `ℤ/2` acts on `D₃`, by inversion on rotations. -/
def dihConj : Z2 →* MulAut (DihedralGroup 3) := MulAut.conj.comp dihSection

/-- The sign grading `∂ : Discrete D₃ → ℤ/2`, trivial component the rotations `ℤ/3`. -/
def dihGrading : GradingFunctor Z2 (Discrete (DihedralGroup 3)) :=
  { toFunctor := Discrete.monoidalFunctor dihSign }

/-- Rotations commute. -/
theorem dih_rot_comm :
    ∀ x y : DihedralGroup 3, dihSign x = 1 → dihSign y = 1 → x * y = y * x := by
  decide

/-- `x y = (s y s⁻¹) x` for `s` the reflection over `∂x`. -/
theorem dih_crossed :
    ∀ x y : DihedralGroup 3, dihSign y = 1 → x * y = dihConj (dihSign x) y * x := by
  decide

theorem dihSign_conj (g : Z2) (y : DihedralGroup 3) : dihSign (dihConj g y) = dihSign y := by
  revert g y; decide

instance subsingleton_hom_sub {Γ : Type} (P : ObjectProperty (Discrete Γ))
    (X Y : P.FullSubcategory) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

/-- The rotations `C₁ = ℤ/3 ⊂ Discrete D₃`, braided by commutativity. -/
instance braidedRotations : BraidedCategory (dihGrading.component 1).FullSubcategory where
  braiding X Y := (dihGrading.component 1).fullyFaithfulι.preimageIso
    (Discrete.eqToIso (dih_rot_comm X.obj.as Y.obj.as X.property Y.property))
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  braiding_naturality_left := by intros; exact Subsingleton.elim _ _
  hexagon_forward := by intros; exact Subsingleton.elim _ _
  hexagon_reverse := by intros; exact Subsingleton.elim _ _

/-- The rotations over `D₃`: `Aut⊗` of the rotations is thin. -/
theorem rot_aut_hom_ext {X Y : MonoidalAutGroupoid (dihGrading.component 1).FullSubcategory}
    (a b : X ⟶ Y) : a = b :=
  Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))

/-- The isomorphism between rotations with equal underlying elements. -/
def rotIso {X Y : (dihGrading.component 1).FullSubcategory} (h : X.obj.as = Y.obj.as) : X ≅ Y :=
  (dihGrading.component 1).fullyFaithfulι.preimageIso (Discrete.eqToIso h)

/-- The endofunctor `y ↦ s y s⁻¹` of the rotations, `s` the reflection over `g`. -/
def rotFunctor (g : Z2) : (dihGrading.component 1).FullSubcategory ⥤
    (dihGrading.component 1).FullSubcategory where
  obj Y := ⟨⟨dihConj g Y.obj.as⟩, (dihSign_conj g Y.obj.as).trans Y.property⟩
  map f := (rotIso (congrArg (dihConj g) (Discrete.eq_of_hom f.hom))).hom
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

instance (g : Z2) : (rotFunctor g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := rotIso (map_one (dihConj g)).symm
      μIso := fun X Y => rotIso (map_mul (dihConj g) X.obj.as Y.obj.as).symm
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }

/-- Lax monoidal endofunctors of the rotations with the same object map are isomorphic. -/
def rotLaxIso (F F' : LaxMonoidalFunctor (dihGrading.component 1).FullSubcategory
    (dihGrading.component 1).FullSubcategory) (h : ∀ X, (F.obj X).obj.as = (F'.obj X).obj.as) :
    F ≅ F' :=
  LaxMonoidalFunctor.isoOfComponents (fun X => rotIso (h X))
    (fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

/-- Every morphism of the rotations is invertible. -/
theorem rot_isIso {X Y : (dihGrading.component 1).FullSubcategory} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨(rotIso (Discrete.eq_of_hom f.hom).symm).hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- `y ↦ s y s⁻¹` as a tensor autoequivalence of the rotations. -/
def rotAut (g : Z2) : MonoidalAutGroupoid (dihGrading.component 1).FullSubcategory :=
  ⟨⟨LaxMonoidalFunctor.of (rotFunctor g), ⟨rot_isIso _, fun _ _ => rot_isIso _⟩, by
    refine isUnit_iff_exists.mpr ⟨toSkeleton ⟨LaxMonoidalFunctor.of (rotFunctor g⁻¹),
      ⟨rot_isIso _, fun _ _ => rot_isIso _⟩⟩, ?_, ?_⟩ <;>
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound (s := isIsomorphicSetoid _)
        ⟨ObjectProperty.isoMk _ (rotLaxIso _ _ fun X => by
          change dihConj _ (dihConj _ X.obj.as) = X.obj.as
          rw [← MulAut.mul_apply, ← map_mul]
          simp)⟩⟩⟩

/-- The braided action of `ℤ/2` on the rotations `ℤ/3` by inversion (conjugation by a reflection
of `D₃`), helper. -/
def inversionAction : BraidedAction Z2 (dihGrading.component 1).FullSubcategory where
  functor := Discrete.functor rotAut
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Core.isoMk (ObjectProperty.isoMk _ (rotLaxIso _ _ fun X => by
        change X.obj.as = dihConj 1 X.obj.as
        rw [map_one]; rfl))
      μIso := fun g h => Core.isoMk (ObjectProperty.isoMk _ (rotLaxIso _ _ fun X => by
        change dihConj g.as (dihConj h.as X.obj.as) = dihConj (g.as * h.as) X.obj.as
        rw [map_mul]; rfl))
      μIso_hom_natural_left := fun _ _ => rot_aut_hom_ext _ _
      μIso_hom_natural_right := fun _ _ => rot_aut_hom_ext _ _
      associativity := fun _ _ _ => rot_aut_hom_ext _ _
      left_unitality := fun _ => rot_aut_hom_ext _ _
      right_unitality := fun _ => rot_aut_hom_ext _ _ }
  braided _ _ _ := Subsingleton.elim _ _

/-- `ModuleCat (ZMod 7)`, whose `π₁ = (ZMod 7)ˣ` is nontrivial. -/
abbrev M7 : Type 1 := ModuleCat.{0} (ZMod 7)

/-- The character `rᵏ ↦ 2ᵏ` of the rotations, into `ZMod 7` (`2³ = 1`), helper. -/
def chi : DihedralGroup 3 → ZMod 7
  | .r i => 2 ^ i.val
  | .sr _ => 1

/-- Its inverse, `rᵏ ↦ 4ᵏ`. -/
def chiInv : DihedralGroup 3 → ZMod 7
  | .r i => 4 ^ i.val
  | .sr _ => 1

theorem chi_mul : ∀ x y : DihedralGroup 3, dihSign x = 1 → dihSign y = 1 →
    chi (x * y) = chi x * chi y := by
  decide

theorem chi_mul_chiInv : ∀ x : DihedralGroup 3, chi x * chiInv x = 1 := by decide

/-- The automorphism `a • 𝟙` of `𝟙`, for `a b = 1`. -/
def charIso (a b : ZMod 7) (h : a * b = 1) : 𝟙_ M7 ≅ 𝟙_ M7 where
  hom := a • 𝟙 _
  inv := b • 𝟙 _
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id, h, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id, mul_comm, h, one_smul]

/-- The trivialization of the trivial functor `D₃ → M7` on the rotations given by the character
`rᵏ ↦ 2ᵏ`. -/
def charTrivialization :
    dihGrading.TrivialComponentTrivialization (MonoidalFunctor.trivial _ M7) :=
  let e : (dihGrading.restrictTrivial (MonoidalFunctor.trivial _ M7)).toFunctor ≅
      (MonoidalFunctor.trivial (dihGrading.component 1).FullSubcategory M7).toFunctor :=
    NatIso.ofComponents (fun X => charIso _ _ (chi_mul_chiInv X.obj.as)) fun {X Y} f => by
      have h : X.obj.as = Y.obj.as := Discrete.eq_of_hom f.hom
      change 𝟙 (𝟙_ M7) ≫ (chi Y.obj.as • 𝟙 (𝟙_ M7)) = (chi X.obj.as • 𝟙 (𝟙_ M7)) ≫ 𝟙 (𝟙_ M7)
      rw [h, Category.id_comp, Category.comp_id]
  have : NatTrans.IsMonoidal e.hom :=
    { unit := by
        change (𝟙 (𝟙_ M7) ≫ 𝟙 (𝟙_ M7)) ≫ ((1 : ZMod 7) • 𝟙 (𝟙_ M7)) = 𝟙 _
        rw [one_smul, Category.comp_id, Category.comp_id]
      tensor := fun X Y => by
        change ((λ_ (𝟙_ M7)).hom ≫ 𝟙 _) ≫ (chi (X.obj.as * Y.obj.as) • 𝟙 (𝟙_ M7)) =
          ((chi X.obj.as • 𝟙 (𝟙_ M7)) ⊗ₘ (chi Y.obj.as • 𝟙 (𝟙_ M7))) ≫ (λ_ (𝟙_ M7)).hom
        rw [chi_mul _ _ X.property Y.property, tensorHom_def]
        simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
          Category.comp_id, smul_smul, mul_comm] }
  { hom := { hom := e.hom }
    inv := { hom := e.inv }
    hom_inv_id := MonoidalFunctor.Hom.ext e.hom_inv_id
    inv_hom_id := MonoidalFunctor.Hom.ext e.inv_hom_id }

/-- Remark E.4(ii): a braiding on `C` is a central structure on `D = C`.
Catalogue: qt-def-central-subcategory-central-structure. -/
theorem centralStructure_nonempty_of_braided (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : Nonempty (CentralStructure (allObjects C)) :=
  ⟨{ halfBraiding := fun {X} _ => (Center.ofBraidedObj X).2
     naturality := by intro _ _ _ _ f U; exact braiding_naturality_left f U
     unit := fun U => braiding_tensorUnit_left U
     tensor := fun {X X'} _ _ U => braiding_tensor_left_hom X X' U }⟩

/-- The lift `D ⥤ Z(C)` is strictly monoidal on objects: `lift (X ⊗ Y) = lift X ⊗ lift Y`.
Catalogue: qt-def-central-subcategory-central-structure. -/
theorem centralStructure_lift_obj_tensor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {P : ObjectProperty C} [P.IsMonoidal] (S : CentralStructure P) (X Y : P.FullSubcategory) :
    S.lift.obj (X ⊗ Y) = S.lift.obj X ⊗ S.lift.obj Y :=
  Sigma.ext rfl (heq_of_eq (halfBraiding_ext fun U => S.tensor X.property Y.property U))

/-- The lift sends `𝟙` to the unit of `Z(C)`.
Catalogue: qt-def-central-subcategory-central-structure. -/
theorem centralStructure_lift_obj_unit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {P : ObjectProperty C} [P.IsMonoidal] (S : CentralStructure P) :
    S.lift.obj (𝟙_ P.FullSubcategory) = 𝟙_ (Center C) :=
  Sigma.ext rfl (heq_of_eq (halfBraiding_ext fun U => S.unit U))

/-- Non-instance: `{1, (0 1)} ⊂ S₃` is braided (abelian) but not central in `Discrete S₃`.
Catalogue: qt-def-central-subcategory-central-structure. -/
theorem centralStructure_isEmpty_swap : IsEmpty (CentralStructure swapProp) := by
  refine ⟨fun S => ?_⟩
  have h := Discrete.eq_of_hom
    ((S.halfBraiding (X := ⟨Equiv.swap 0 1⟩) (Subgroup.mem_zpowers _)).β ⟨Equiv.swap 1 2⟩).hom
  exact absurd (congrArg (fun σ : S3 => σ 0) h) (by decide)

/-- `f|_B` is determined by the braiding of `B`: two extensions agree on `X ∈ B`.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem groupExtension_braiding_eq_of_mem {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [IsCategoricalGroup C] {G : Type} [Group G] {d : GradingFunctor G C}
    [BraidedCategory (d.component 1).FullSubcategory]
    {a : BraidedAction G (d.component 1).FullSubcategory} (E E' : GroupExtension d a) {X : C}
    (hX : d.component 1 X) (Y : (d.component 1).FullSubcategory) :
    E.braiding X Y = E'.braiding X Y :=
  Iso.ext ((E.restrict ⟨X, hX⟩ Y).trans (E'.restrict ⟨X, hX⟩ Y).symm)

/-- The defining condition of a braided action: every `a_g` is a braided functor in Mathlib's sense,
with the lax monoidal structure of `a_g` (`Functor.Braided`, strong since `a_g ∈ Aut⊗(B)`).
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem braidedAction_act_braided {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] {G : Type} [Group G] (a : BraidedAction G B) (g : G) :
    ∃ h : (a.act g).toFunctor.Braided, h.toLaxMonoidal = (a.act g).laxMonoidal := by
  obtain ⟨⟨hε, hμ⟩, -⟩ := (a.functor.obj ⟨g⟩).of.property
  let : (a.act g).toFunctor.Monoidal := Functor.Monoidal.ofLaxMonoidal _
  exact ⟨{ braided := a.braided g }, rfl⟩

/-- Degenerate: the trivial gr-category is not an extension of `ℤ/2` (the grading is not onto).
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem groupExtension_isEmpty_punit
    (a : BraidedAction (Multiplicative (ZMod 2)) (punitGrading.component 1).FullSubcategory) :
    IsEmpty (GroupExtension punitGrading a) :=
  ⟨fun E => by
    obtain ⟨X, hX⟩ := E.faithful (Multiplicative.ofAdd 1)
    exact absurd (show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 from hX) (by decide)⟩

/-- Non-instance: `D₃` graded by the sign, with the rotations braided by commutativity, is not a
central extension of `ℤ/2`: a reflection `s` and the rotation `r` have `s r ≠ r s`.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem centralExtension_isEmpty_dihedral3 : IsEmpty (CentralExtension dihGrading) := by
  refine ⟨fun E => ?_⟩
  have h := Discrete.eq_of_hom (E.braiding ⟨DihedralGroup.sr 0⟩ ⟨⟨DihedralGroup.r 1⟩, rfl⟩).hom
  change DihedralGroup.sr 0 * DihedralGroup.r 1 = DihedralGroup.r 1 * DihedralGroup.sr 0 at h
  exact absurd h (by decide)

/-- Remark E.9(ii): `1 → ℤ/3 → S₃ = D₃ → ℤ/2 → 1` is an extension of `ℤ/2` by the braided
gr-category `ℤ/3` with the inversion action, `c_{x,y} : x y = (s y s⁻¹) x`.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem groupExtension_nonempty_dihedral3 :
    Nonempty (GroupExtension dihGrading inversionAction) :=
  ⟨{ faithful := fun g => ⟨⟨dihSection g⟩, by revert g; decide⟩
     braiding := fun X Y => Discrete.eqToIso (dih_crossed X.as Y.obj.as Y.property)
     naturality_left := fun _ _ => Subsingleton.elim _ _
     naturality_right := by intros; exact Subsingleton.elim _ _
     hexagon_right := fun _ _ _ => Subsingleton.elim _ _
     hexagon_left := fun _ _ _ => Subsingleton.elim _ _
     restrict := fun _ _ => Subsingleton.elim _ _ }⟩

/-- For the trivial action `c_{X,Y}` on `X, Y ∈ B` is exactly the braiding of `B`.
Catalogue: qt-def-central-extension-of-a-group-by-a-braided-categorical-group. -/
theorem centralExtension_braiding_of_mem {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [IsCategoricalGroup C] {G : Type} [Group G] {d : GradingFunctor G C}
    [BraidedCategory (d.component 1).FullSubcategory] (E : CentralExtension d)
    (X Y : (d.component 1).FullSubcategory) : (E.braiding X.obj Y).hom = (β_ X Y).hom.hom := by
  rw [E.restrict]
  change (β_ X Y).hom.hom ≫ (𝟙 Y.obj ≫ 𝟙 Y.obj) ▷ X.obj = _
  simp

/-- `ℤ/2 → ℤ/4 → ℤ/2` is a central extension of `ℤ/2` by `ℤ/2` (`π₁ = 0`, Remark E.9(ii)).
Catalogue: qt-def-central-extension-of-a-group-by-a-braided-categorical-group. -/
theorem centralExtension_nonempty_zmod4 : Nonempty (CentralExtension zmod4Grading) :=
  ⟨{ faithful := fun g => ⟨⟨Multiplicative.ofAdd (Multiplicative.toAdd g).val⟩, by
        revert g; decide⟩
     braiding := fun X Y => Discrete.eqToIso (mul_comm X.as Y.obj.as)
     naturality_left := by intros; exact Subsingleton.elim _ _
     naturality_right := by intros; exact Subsingleton.elim _ _
     hexagon_right := by intros; exact Subsingleton.elim _ _
     hexagon_left := by intros; exact Subsingleton.elim _ _
     restrict := by intros; exact Subsingleton.elim _ _ }⟩

/-- `C = M = Discrete ℤ`, `∂ = id` (`C₁ = {0}`): `F = id` restricted to `C₁` is trivializable.
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem trivialComponentTrivialization_nonempty_id :
    Nonempty (idGrading.TrivialComponentTrivialization idFunctor) :=
  ⟨discreteTrivialization _ fun X => X.property⟩

/-- Non-instance: for the grading by the trivial group (`C₁ = C`), `F = id` is not trivializable
on `C₁`, since `F(1) ≠ 𝟙`.
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem trivialComponentTrivialization_isEmpty_unitGrading :
    IsEmpty (unitGrading.TrivialComponentTrivialization idFunctor) :=
  ⟨fun α => absurd (Discrete.eq_of_hom (α.hom.hom.app ⟨⟨Multiplicative.ofAdd 1⟩, rfl⟩))
    (by decide)⟩

/-- Lemma E.6: `F = id = id ∘ ∂` comes from `Func(G, M)`, so its trivialization is `G`-invariant.
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem isInvariantTrivialization_id (α : idGrading.TrivialComponentTrivialization idFunctor) :
    idGrading.IsInvariantTrivialization α := by
  intro c X Y hX hY e; exact Subsingleton.elim _ _

/-- `Discrete ℤ` is a groupoid. -/
instance isGroupoid_discreteZm : IsGroupoid (Discrete Zm) where
  all_isIso f := ⟨⟨Discrete.eqToHom (Discrete.eq_of_hom f).symm, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩

/-- `Discrete ℤ` is right rigid, `Xᘁ = -X`. -/
instance discreteRightRigidZm : RightRigidCategory (Discrete Zm) where
  rightDual X := { rightDual := ⟨X.as⁻¹⟩
                   exact := { coevaluation' := Discrete.eqToHom (mul_inv_cancel X.as).symm
                              evaluation' := Discrete.eqToHom (inv_mul_cancel X.as)
                              coevaluation_evaluation' := Subsingleton.elim _ _
                              evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- Smoke test, not a characterisation: the `π₀(C)`-action on `T_{C₁}(F)` and its fixed points
for `C = M = Discrete ℤ`, `∂ = id`, `F = id`, where every `α` is invariant and fixed by every `X`.
`M` is thin, so `T_{C₁}(F)` is a subsingleton and this holds for every endomap of it; the genuine
test of the action is `trivializationAction_char` below.
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem trivializationAction_id (α : idGrading.TrivialComponentTrivialization idFunctor)
    (X : Discrete Zm) :
    idGrading.IsInvariantTrivialization α ∧ idGrading.trivializationAction X α = α :=
  ⟨isInvariantTrivialization_id α,
    Iso.ext (MonoidalFunctor.Hom.ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _)))⟩

/-- `Discrete D₃` is a groupoid. -/
instance isGroupoid_discreteDih : IsGroupoid (Discrete (DihedralGroup 3)) where
  all_isIso f := ⟨⟨Discrete.eqToHom (Discrete.eq_of_hom f).symm, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩

/-- `Discrete D₃` is right rigid, `Xᘁ = X⁻¹`. -/
instance discreteRightRigidDih : RightRigidCategory (Discrete (DihedralGroup 3)) where
  rightDual X := { rightDual := ⟨X.as⁻¹⟩
                   exact := { coevaluation' := Discrete.eqToHom (mul_inv_cancel X.as).symm
                              evaluation' := Discrete.eqToHom (inv_mul_cancel X.as)
                              coevaluation_evaluation' := Subsingleton.elim _ _
                              evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- The unit map of `Ad_A` in `ModuleCat (ZMod 7)` written out. -/
theorem adjointConjugation_ε_M7 (A B : M7) [ExactPairing A B] :
    ε (adjointConjugation A B) = η_ A B ≫ A ◁ (λ_ B).inv := by
  change (η_ A B ⊗≫ 𝟙 (A ⊗ 𝟙_ M7 ⊗ B)) = _
  monoidal

/-- `Ad_A` has invertible unit map when `η_ A B` is invertible. -/
theorem isIso_ε_adjointConjugation_M7 (A B : M7) [ExactPairing A B] [IsIso (η_ A B)] :
    IsIso (ε (adjointConjugation A B)) := by
  rw [adjointConjugation_ε_M7]; infer_instance

/-- The inverse unit map of `Ad_{F(X)}`, `F : D₃ → M7` trivial, with the pairing `(F X, F Xᘁ)`
transported along `F`. -/
noncomputable def trivialActionUnitInv (X : Discrete (DihedralGroup 3)) :
    𝟙_ M7 ⊗ 𝟙_ M7 ⊗ 𝟙_ M7 ⟶ 𝟙_ M7 :=
  letI := mapExactPairing (MonoidalFunctor.trivial (Discrete (DihedralGroup 3)) M7).toFunctor X Xᘁ
  @inv _ _ _ _ (ε (adjointConjugation
      ((MonoidalFunctor.trivial (Discrete (DihedralGroup 3)) M7).obj X)
      ((MonoidalFunctor.trivial (Discrete (DihedralGroup 3)) M7).obj Xᘁ)))
    (@isIso_ε_adjointConjugation_M7 _ _ _ (by
      change IsIso (𝟙 _ ≫ 𝟙 _ ≫ (λ_ (𝟙_ M7)).inv)
      infer_instance))

/-- The components of `X · α` for the trivial functor `D₃ → M7`: `Ad_{F(X)}(α_Z)` for
`Z = Ad_X⁻¹(Y)`, between the structure maps. -/
theorem trivializationAction_trivial_app (X : Discrete (DihedralGroup 3))
    (α : dihGrading.TrivialComponentTrivialization (MonoidalFunctor.trivial _ M7))
    (Y : (dihGrading.component 1).FullSubcategory) :
    (dihGrading.trivializationAction X α).hom.hom.app Y =
      (λ_ (𝟙_ M7)).inv ≫ 𝟙_ M7 ◁ (λ_ (𝟙_ M7)).inv ≫
        𝟙_ M7 ◁ (α.hom.hom.app ((dihGrading.conjugationEquivalence X).inverse.obj Y) ▷ 𝟙_ M7) ≫
          trivialActionUnitInv X :=
  rfl

/-- The components of `charTrivialization`. -/
theorem charTrivialization_app (Z : (dihGrading.component 1).FullSubcategory) :
    charTrivialization.hom.hom.app Z = chi Z.obj.as • 𝟙 (𝟙_ M7) :=
  rfl

/-- Scalars pass through the structure maps of a component. -/
theorem unitComponent_smul (c : ZMod 7) (Q : 𝟙_ M7 ⊗ 𝟙_ M7 ⊗ 𝟙_ M7 ⟶ 𝟙_ M7) :
    (λ_ (𝟙_ M7)).inv ≫ 𝟙_ M7 ◁ (λ_ (𝟙_ M7)).inv ≫ 𝟙_ M7 ◁ ((c • 𝟙 (𝟙_ M7)) ▷ 𝟙_ M7) ≫ Q =
      c • ((λ_ (𝟙_ M7)).inv ≫ 𝟙_ M7 ◁ (λ_ (𝟙_ M7)).inv ≫ Q) := by
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp]

/-- `(X · χ)_Y = χ(X⁻¹ Y X)` times the structure maps. -/
theorem trivializationAction_char_app_smul (X : Discrete (DihedralGroup 3))
    (Y : (dihGrading.component 1).FullSubcategory) :
    (dihGrading.trivializationAction X charTrivialization).hom.hom.app Y =
      chi (X.as⁻¹ * (Y.obj.as * X.as⁻¹⁻¹)) •
        ((λ_ (𝟙_ M7)).inv ≫ 𝟙_ M7 ◁ (λ_ (𝟙_ M7)).inv ≫ trivialActionUnitInv X) :=
  (trivializationAction_trivial_app X charTrivialization Y).trans (unitComponent_smul _ _)

/-- The structure maps of a component compose to `𝟙`, by monoidality of `X · χ` at the unit. -/
theorem trivializationAction_char_unit (X : Discrete (DihedralGroup 3)) :
    (λ_ (𝟙_ M7)).inv ≫ 𝟙_ M7 ◁ (λ_ (𝟙_ M7)).inv ≫ trivialActionUnitInv X = 𝟙 _ := by
  have h : 𝟙 (𝟙_ M7) ≫ (dihGrading.trivializationAction X charTrivialization).hom.hom.app
      (𝟙_ _) = 𝟙 (𝟙_ M7) :=
    (dihGrading.trivializationAction X charTrivialization).hom.isMonoidal.unit
  have h2 := (trivializationAction_char_app_smul X (𝟙_ _)).symm.trans
    ((Category.id_comp _).symm.trans h)
  have h1 : chi (X.as⁻¹ * ((𝟙_ (dihGrading.component 1).FullSubcategory).obj.as * X.as⁻¹⁻¹)) =
      1 := by
    change chi (X.as⁻¹ * (1 * X.as⁻¹⁻¹)) = 1
    rw [one_mul, inv_inv, inv_mul_cancel]
    rfl
  rwa [h1, one_smul] at h2

/-- `(X · χ)_Y = χ(X⁻¹ Y X)`: the action is `χ ↦ χ ∘ Ad_X⁻¹`. -/
theorem trivializationAction_char_app (X : Discrete (DihedralGroup 3))
    (Y : (dihGrading.component 1).FullSubcategory) :
    (dihGrading.trivializationAction X charTrivialization).hom.hom.app Y =
      chi (X.as⁻¹ * (Y.obj.as * X.as⁻¹⁻¹)) • 𝟙 (𝟙_ M7) :=
  (trivializationAction_char_app_smul X Y).trans (by rw [trivializationAction_char_unit])

/-- Conjugation by the rotation `r` fixes the rotations. -/
theorem dih_conj_r1 : ∀ y : DihedralGroup 3, dihSign y = 1 →
    (DihedralGroup.r 1)⁻¹ * (y * (DihedralGroup.r 1)⁻¹⁻¹) = y := by
  decide

/-- The `π₀(C)`-action on `T_{C₁}(F)` on a non-thin target: for the sign grading of `D₃`,
`M = ModuleCat (ZMod 7)` and `F` trivial, the reflection `sr 0` moves the character
trivialization `rᵏ ↦ 2ᵏ` (`(sr 0 · χ)_r = χ(r²) = 4 ≠ 2 = χ_r`), while the rotation `r` fixes it.
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem trivializationAction_char :
    dihGrading.trivializationAction ⟨DihedralGroup.sr 0⟩ charTrivialization ≠
        charTrivialization ∧
      dihGrading.trivializationAction ⟨DihedralGroup.r 1⟩ charTrivialization =
        charTrivialization := by
  refine ⟨fun h => ?_, Iso.ext (MonoidalFunctor.Hom.ext (NatTrans.ext (funext fun Y => ?_)))⟩
  · have h' := (trivializationAction_char_app ⟨DihedralGroup.sr 0⟩
      ⟨⟨DihedralGroup.r 1⟩, rfl⟩).symm.trans
      ((congrArg (fun t => t.hom.hom.app ⟨⟨DihedralGroup.r 1⟩, rfl⟩) h).trans
        (charTrivialization_app ⟨⟨DihedralGroup.r 1⟩, rfl⟩))
    have h2 := congrArg (fun f : 𝟙_ M7 ⟶ 𝟙_ M7 => f.hom (1 : ZMod 7)) h'
    change chi ((DihedralGroup.sr 0)⁻¹ * (DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹⁻¹)) * 1 =
      chi (DihedralGroup.r 1) * 1 at h2
    exact absurd h2 (by decide)
  · exact (trivializationAction_char_app _ Y).trans ((congrArg (chi · • 𝟙 (𝟙_ M7))
      (dih_conj_r1 Y.obj.as Y.property)).trans (charTrivialization_app Y).symm)

/-- Non-instance: the trivialization of the trivial functor `D₃ → ModuleCat (ZMod 7)` on the
rotations by the character `rᵏ ↦ 2ᵏ` is not invariant: `s r s⁻¹ = r²` and `2 ≠ 4`.
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem not_isInvariantTrivialization_char :
    ¬ dihGrading.IsInvariantTrivialization charTrivialization := by
  intro h
  have h' := h ⟨DihedralGroup.sr 0⟩ (X := ⟨DihedralGroup.r 1⟩) (Y := ⟨DihedralGroup.r 2⟩) rfl rfl
    (Discrete.eqToIso (by decide))
  change 𝟙_ M7 ◁ ((2 : ZMod 7) • 𝟙 _) ≫ (ρ_ _).hom =
    (λ_ _).hom ≫ 𝟙 _ ≫ (λ_ _).inv ≫ ((4 : ZMod 7) • 𝟙 _) ▷ 𝟙_ M7 ≫ (λ_ _).hom at h'
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, whiskerLeft_id, id_whiskerRight, Category.id_comp, unitors_equal] at h'
  have := congrArg (fun f : 𝟙_ M7 ⊗ 𝟙_ M7 ⟶ 𝟙_ M7 => ((λ_ (𝟙_ M7)).inv ≫ f).hom (1 : ZMod 7)) h'
  simp at this
  have h2 : (2 : ZMod 7) = 4 := this
  exact absurd h2 (by decide)

/-- If `C₁ = C` a morphism of `Func_{C₁}(C, M)` is determined by the trivializations.
Catalogue: qt-def-the-categories-func-c1-c-m-and-func-g-c1-c-m. -/
theorem trivializedFunctor_subsingleton_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {G : Type} [Group G] {d : GradingFunctor G C} {M : Type u} [Category.{v} M]
    [MonoidalCategory M] (h : ∀ X, d.component 1 X) (p q : d.TrivializedFunctor M) :
    Subsingleton (p ⟶ q) := by
  refine ⟨fun φ ψ => Subtype.ext (MonoidalFunctor.Hom.ext (NatTrans.ext (funext fun X => ?_)))⟩
  have e : q.trivialization.hom.hom.app ⟨X, h X⟩ ≫ q.trivialization.inv.hom.app ⟨X, h X⟩ =
      𝟙 _ := congrArg (fun t => t.hom.app ⟨X, h X⟩) q.trivialization.hom_inv_id
  exact (Category.comp_id _).symm.trans ((whisker_eq _ e.symm).trans
    ((Category.assoc _ _ _).symm.trans
    ((eq_whisker ((φ.2 ⟨X, h X⟩).trans (ψ.2 ⟨X, h X⟩).symm) _).trans
      ((Category.assoc _ _ _).trans ((whisker_eq _ e).trans (Category.comp_id _))))))

/-- `(id, α)` lies in `Func^G_{C₁}(C, M)` for `C = M = Discrete ℤ`, `∂ = id`.
Catalogue: qt-def-the-categories-func-c1-c-m-and-func-g-c1-c-m. -/
theorem invariantTrivializedFunctor_nonempty_id :
    Nonempty (idGrading.InvariantTrivializedFunctor (Discrete Zm)) :=
  ⟨⟨⟨idFunctor, discreteTrivialization _ fun X => X.property⟩,
    by intro c X Y hX hY e; exact Subsingleton.elim _ _⟩⟩

/-- Lemma E.6 on an example: the image of the trivial `H : ℤ/2 → ModuleCat (ZMod 7)` under
`Func(G, M) → Func_{C₁}(C, M)` (for `D₃ → ℤ/2`) carries an invariant trivialization, unlike the
character trivialization of the same functor.
Catalogue: qt-def-the-categories-func-c1-c-m-and-func-g-c1-c-m. -/
theorem isInvariantTrivialization_toTrivializedFunctor_trivial :
    dihGrading.IsInvariantTrivialization
      ((GradingFunctor.toTrivializedFunctor dihGrading M7).obj
        (MonoidalFunctor.trivial _ M7)).trivialization := by
  intro c X Y hX hY e
  change 𝟙_ M7 ◁ (𝟙 _ ≫ 𝟙 _) ≫ (ρ_ _).hom =
    ((λ_ _).hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ (λ_ _).inv) ≫ (𝟙 _ ≫ 𝟙 _) ▷ 𝟙_ M7 ≫ (λ_ _).hom
  simp only [whiskerLeft_id, Category.id_comp, Category.comp_id, id_whiskerRight]
  rw [Iso.hom_inv_id_assoc, unitors_equal]

/-- The braided `G`-crossed structure of Remark 4.42(i) on a braided `C` in degree `1`. -/
def braidedGCrossedOfBraided (G : Type) [Group G] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] :
    BraidedGCrossedStructure (MonoidalFunctor.trivial C (Discrete G)) :=
   { action := (BraidedAction.trivial G C).toMonoidalCategoryAction
     braiding := fun X Y => β_ X Y
     naturality_left := fun {X X'} f Y => by
       change f ▷ Y ≫ (β_ X' Y).hom = (β_ X Y).hom ≫ (𝟙 Y ⊗ₘ f)
       rw [id_tensorHom, braiding_naturality_left]
     naturality_right := by intro X _ _ g; exact braiding_naturality_right X g
     hexagon_right := fun X Y Z => by
       change (β_ X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
         Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ 𝟙 (Y ⊗ Z) ▷ X
       rw [id_whiskerRight, Category.comp_id, braiding_tensor_right_hom]
     hexagon_left := fun X X' Y => by
       change (β_ (X ⊗ X') Y).hom = (α_ X X' Y).hom ≫ X ◁ (β_ X' Y).hom ≫ (α_ X Y X').inv ≫
         (β_ X Y).hom ▷ X' ≫ (α_ Y X X').hom ≫ (𝟙 Y ≫ 𝟙 Y) ▷ (X ⊗ X')
       rw [Category.comp_id, id_whiskerRight, Category.comp_id, braiding_tensor_left_hom]
     component_act := fun g _ => (by simp : (1 : G) = g * 1 * g⁻¹)
     braiding_act := fun _ X Y => by
       change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y) ▷ X ≫ 𝟙 (Y ⊗ X)
       simp }

/-- Remark 4.42(i): a braided `C` concentrated in degree `1` (grading not faithful for `G ≠ 1`)
with the trivial action is braided `G`-crossed.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem braidedGCrossedStructure_nonempty_of_braided (G : Type) [Group G] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] :
    Nonempty (BraidedGCrossedStructure (MonoidalFunctor.trivial C (Discrete G))) :=
  ⟨braidedGCrossedOfBraided G C⟩

/-- Remark 4.42(i) at a non-faithful grading: a braided `C` concentrated in degree `1` of `ℤ/2`
(the trivial grading, not onto) carries a braided `ℤ/2`-crossed structure, the trivial action with
the braiding of `C`; the structure is built here, not through `braidedGCrossedOfBraided`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem braidedGCrossedStructure_nonempty_trivialGrading_zmod2 (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] :
    ¬ GradingFunctor.IsFaithful (MonoidalFunctor.trivial C (Discrete Z2)) ∧
      Nonempty (BraidedGCrossedStructure (MonoidalFunctor.trivial C (Discrete Z2))) := by
  refine ⟨fun h => ?_, ⟨
   { action := (BraidedAction.trivial Z2 C).toMonoidalCategoryAction
     braiding := fun X Y => β_ X Y
     naturality_left := fun {X X'} f Y => by
       change f ▷ Y ≫ (β_ X' Y).hom = (β_ X Y).hom ≫ (𝟙 Y ⊗ₘ f)
       rw [id_tensorHom, braiding_naturality_left]
     naturality_right := by intro X _ _ g; exact braiding_naturality_right X g
     hexagon_right := fun X Y Z => by
       change (β_ X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
         Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ 𝟙 (Y ⊗ Z) ▷ X
       rw [id_whiskerRight, Category.comp_id, braiding_tensor_right_hom]
     hexagon_left := fun X X' Y => by
       change (β_ (X ⊗ X') Y).hom = (α_ X X' Y).hom ≫ X ◁ (β_ X' Y).hom ≫ (α_ X Y X').inv ≫
         (β_ X Y).hom ▷ X' ≫ (α_ Y X X').hom ≫ (𝟙 Y ≫ 𝟙 Y) ▷ (X ⊗ X')
       rw [Category.comp_id, id_whiskerRight, Category.comp_id, braiding_tensor_left_hom]
     component_act := fun g _ => (by simp : (1 : Z2) = g * 1 * g⁻¹)
     braiding_act := fun _ X Y => by
       change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y) ▷ X ≫ 𝟙 (Y ⊗ X)
       simp }⟩⟩
  obtain ⟨X, hX⟩ := h (Multiplicative.ofAdd 1)
  exact absurd (show (1 : Z2) = Multiplicative.ofAdd 1 from hX) (by decide)

/-- On the Remark 4.42(i) example the induced braiding of `C₁ = C` is the braiding of `C`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem trivialComponentBraiding_of_braided (G : Type) [Group G] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C]
    (X Y : (GradingFunctor.component (MonoidalFunctor.trivial C (Discrete G)) 1).FullSubcategory) :
    ((braidedGCrossedOfBraided G C).trivialComponentBraiding X Y).hom.hom =
      (β_ X.obj Y.obj).hom := by
  change (β_ X.obj Y.obj).hom ≫ (𝟙 Y.obj ≫ 𝟙 Y.obj) ▷ X.obj = _
  simp

/-- `∂ : ℤ/2 → S₃`, generator to `(0 1)`, with the trivial action: a weak braided `S₃`-crossed
structure (`Discrete (ℤ/2)` is braided).
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem weakBraidedGCrossedStructure_nonempty_swap :
    Nonempty (WeakBraidedGCrossedStructure swapGrading) :=
  ⟨{ action := (BraidedAction.trivial S3 (Discrete Z2)).toMonoidalCategoryAction
     braiding := fun X Y => Discrete.eqToIso (mul_comm X.as Y.as)
     naturality_left := by intros; exact Subsingleton.elim _ _
     naturality_right := by intros; exact Subsingleton.elim _ _
     hexagon_right := by intros; exact Subsingleton.elim _ _
     hexagon_left := by intros; exact Subsingleton.elim _ _ }⟩

/-- Non-instance: for the same `∂` there is no braided `S₃`-crossed structure. `∂` takes only the
values `1` and `(0 1)`, while (a) would force `∂(a_{(1 2)}(gen)) = (1 2)(0 1)(1 2)⁻¹ = (0 2)`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem braidedGCrossedStructure_isEmpty_swap :
    IsEmpty (BraidedGCrossedStructure swapGrading) := by
  refine ⟨fun S => ?_⟩
  have h := S.component_act (Equiv.swap 1 2) ⟨Multiplicative.ofAdd 1⟩
  have hv : ∀ x : Z2, swapHom x = 1 ∨ swapHom x = Equiv.swap 0 1 := by decide
  change swapHom _ = _ at h
  rcases hv ((S.action.act (Equiv.swap 1 2)).obj ⟨Multiplicative.ofAdd 1⟩).as with h' | h' <;>
    rw [h'] at h <;> exact absurd h (by decide)

/-- Remark E.15(ii): on the group `S₃` viewed as a category, graded by the trivial group, a weak
braided crossed structure would make `S₃` abelian; there is none.
Catalogue: qt-def-weak-braided-g-crossed-category-structure. -/
theorem weakBraidedGCrossedStructure_isEmpty_perm :
    IsEmpty (WeakBraidedGCrossedStructure
      (MonoidalFunctor.trivial (Discrete S3) (Discrete PUnit))) := by
  refine ⟨fun W => ?_⟩
  have h₁ := Discrete.eq_of_hom (W.braiding ⟨Equiv.swap 0 1⟩ ⟨Equiv.swap 1 2⟩).hom
  have h₂ := Discrete.eq_of_hom
    ((MonoidalAutGroupoid.natTrans (ε W.action.functor)).app ⟨Equiv.swap (1 : Fin 3) 2⟩)
  have h : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : S3) = Equiv.swap 1 2 * Equiv.swap 0 1 :=
    h₁.trans (congrArg (· * Equiv.swap (0 : Fin 3) 1) h₂.symm)
  exact absurd (congrArg (fun σ : S3 => σ 0) h) (by decide)

open TensorCat in
/-- Remark E.15(ii) on a pointed category: the category of a bicharacter `b` on an abelian group,
graded by the trivial group, carries a weak braided crossed structure with the trivial action
whose braiding has the scalars of `b`; different bicharacters give different structures.
Catalogue: qt-def-weak-braided-g-crossed-category-structure. -/
theorem weakBraidedGCrossedStructure_pointed_exists {A R : Type} [AddCommGroup A] [CommRing R]
    (b : Bicharacter A R) :
    ∃ W : WeakBraidedGCrossedStructure
        (MonoidalFunctor.trivial (Pointed b) (Discrete PUnit.{1})),
      W.action = (BraidedAction.trivial PUnit (Pointed b)).toMonoidalCategoryAction ∧
        ∀ x y : Pointed b, Pointed.scalar (W.braiding x y).hom = b.toFun x.deg y.deg :=
  ⟨(braidedGCrossedOfBraided PUnit (Pointed b)).toWeakBraidedGCrossedStructure, rfl,
    fun _ _ => rfl⟩

open TensorCat in
/-- The two hexagons on a pointed category: for a bicharacter `b` on an abelian group `A`, the
braiding of any weak braided crossed structure on `Pointed b` over the trivial group with the
trivial action has the scalars of a bicharacter of `A`. The first hexagon gives multiplicativity
in the second variable, the second hexagon in the first variable.
Catalogue: qt-def-weak-braided-g-crossed-category-structure. -/
theorem weakBraidedGCrossedStructure_pointed_bicharacter {A R : Type} [AddCommGroup A]
    [CommRing R] (b : Bicharacter A R)
    (W : WeakBraidedGCrossedStructure (MonoidalFunctor.trivial (Pointed b) (Discrete PUnit.{1})))
    (hW : W.action = (BraidedAction.trivial PUnit (Pointed b)).toMonoidalCategoryAction) :
    ∃ c : Bicharacter A R, ∀ x y : Pointed b,
      Pointed.scalar (W.braiding x y).hom = c.toFun x.deg y.deg := by
  obtain ⟨action, braiding, nl, nr, hr, hl⟩ := W
  subst hW
  let σ : ∀ X Y : Pointed b, X ⊗ Y ≅ Y ⊗ X := braiding
  have hr' : ∀ X Y Z : Pointed b, (σ X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫
      (σ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (σ X Z).hom ≫ (α_ Y Z X).inv ≫
        𝟙 (Y ⊗ Z) ▷ X := hr
  have hl' : ∀ X X' Y : Pointed b, (σ (X ⊗ X') Y).hom = (α_ X X' Y).hom ≫
      X ◁ (σ X' Y).hom ≫ (α_ X Y X').inv ≫ (σ X Y).hom ▷ X' ≫ (α_ Y X X').hom ≫
        (𝟙 Y ≫ 𝟙 Y) ▷ (X ⊗ X') := hl
  have hu : ∀ X Y : Pointed b, Pointed.scalar (σ X Y).hom *
      Pointed.scalar (σ X Y).inv = 1 := fun X Y => by
    rw [← Pointed.scalar_comp, Iso.hom_inv_id, Pointed.scalar_id]
  refine ⟨⟨fun g h => Units.mkOfMulEqOne _ _ (hu ⟨g⟩ ⟨h⟩), fun g g' h => Units.ext ?_,
    fun g h h' => Units.ext ?_⟩, fun x y => rfl⟩
  · have := congrArg Pointed.scalar (hl' ⟨g⟩ ⟨g'⟩ ⟨h⟩)
    simp only [Pointed.scalar_comp, Pointed.scalar_associator_hom, Pointed.scalar_associator_inv,
      Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight, Pointed.scalar_id, one_mul,
      mul_one] at this
    exact this.trans (mul_comm _ _)
  · have := congrArg Pointed.scalar (hr' ⟨g⟩ ⟨h⟩ ⟨h'⟩)
    simp only [Pointed.scalar_comp, Pointed.scalar_associator_hom, Pointed.scalar_associator_inv,
      Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight, Pointed.scalar_id, one_mul,
      mul_one] at this
    exact this

/-- Degenerate: over `X = pt` each `C_g` has exactly one object.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem diskObject_punit {G B : Type} [TopologicalSpace B] (f : C(B, PUnit))
    (l : G → C(Metric.sphere (0 : ℂ) 1, B)) (g : G) :
    Nonempty (DiskObject f l g) ∧ Subsingleton (DiskObject f l g) :=
  ⟨⟨⟨ContinuousMap.const _ PUnit.unit, fun _ => rfl⟩⟩, ⟨fun E E' => by
    cases E; cases E'; congr 1; exact ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩⟩

/-- The inclusion `D² ⊆ ℂ` fills the loop `S¹ ⊆ ℂ`.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem diskObject_nonempty_incl {G : Type} (g : G) :
    Nonempty (DiskObject (ContinuousMap.id ℂ) (fun _ : G => circleIncl) g) :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ => rfl⟩⟩

/-- Non-instance: the constant disc at `1` does not fill `S¹ ⊆ ℂ` (it misses `-1`).
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem diskObject_toFun_ne_const {G : Type} (g : G)
    (E : DiskObject (ContinuousMap.id ℂ) (fun _ : G => circleIncl) g) :
    E.toFun ≠ ContinuousMap.const _ 1 := by
  intro h
  have hb := E.boundary ⟨-1, by simp⟩
  rw [h] at hb
  norm_num [circleIncl] at hb

/-- Value: `circleOne` is the point `1` of `S¹ ⊆ ℂ`.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem circleOne_val : ((circleOne : Metric.sphere (0 : ℂ) 1) : ℂ) = 1 :=
  rfl

/-- Value: halfway round, the loop `circleLoop` is at `-1`.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem circleLoop_half :
    ((circleLoop ⟨1 / 2, by norm_num, by norm_num⟩ : Metric.sphere (0 : ℂ) 1) : ℂ) = -1 := by
  change Complex.exp (((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I) = -1
  rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring]
  exact Complex.exp_pi_mul_I

/-- Value: the class of a constant loop is the unit of `π₁(B, b)`.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem loopClass_const {B : Type} [TopologicalSpace B] (b : B) :
    loopClass (ContinuousMap.const (Metric.sphere (0 : ℂ) 1) b) rfl = 1 := by
  change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath ⟦Path.refl b⟧
  congr 2

/-- For a nontrivial `G`, a constant family is never a family of standard loops: `g ↦ [l g]` is
then constant, so not injective.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem not_isStandardLoops_const (G : Type) [Group G] [Nontrivial G] {B : Type}
    [TopologicalSpace B] (b : B) :
    ¬ IsStandardLoops G b (fun _ => ContinuousMap.const (Metric.sphere (0 : ℂ) 1) b) := by
  rintro ⟨_, _, e, he⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (e.injective ((he g).trans (he 1).symm))

/-- The tie bites: there is a `K(ℤ,1)` (the circle) with a point `b` at which the constant loops,
which the untied `DiskObject` accepts, are not standard loops.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem exists_kG1_not_isStandardLoops_const :
    ∃ (B : Type) (_ : TopologicalSpace B) (b : B), IsEilenbergMacLaneOne (Multiplicative ℤ) B ∧
      ¬ IsStandardLoops (Multiplicative ℤ) b
        (fun _ => ContinuousMap.const (Metric.sphere (0 : ℂ) 1) b) :=
  ⟨Circle, inferInstance, 1,
    HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1.isEilenbergMacLaneOne_circle,
    fun ⟨_, _, e, he⟩ => one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd
      (e.injective ((he (Multiplicative.ofAdd 1)).trans (he 1).symm)))⟩

/-- The classifying-space clause bites: on the discrete two-point space `Bool`, the constant loops
at `true` are based and `g ↦ [l g]` is an isomorphism of the trivial group onto `π₁(Bool, true)ᵐᵒᵖ`,
yet they are not standard loops, since `Bool` is not path-connected, so not a `K(G,1)`.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem exists_based_classIso_not_isStandardLoops :
    ∃ (B : Type) (_ : TopologicalSpace B) (b : B) (l : Unit → C(Metric.sphere (0 : ℂ) 1, B))
      (hb : ∀ g, l g circleOne = b),
      (∃ e : Unit ≃* (FundamentalGroup B b)ᵐᵒᵖ,
        ∀ g, e g = MulOpposite.op (loopClass (l g) (hb g))) ∧
      ¬ IsStandardLoops Unit b l := by
  have hpath (p : Path true true) : p = Path.refl true :=
    Path.ext (funext fun t => (PreconnectedSpace.constant inferInstance p.continuous).trans
      (p.source (X := Bool)))
  have hsub : Subsingleton (FundamentalGroup Bool true)ᵐᵒᵖ := ⟨fun x y => by
    apply MulOpposite.unop_injective
    induction MulOpposite.unop x using Quotient.inductionOn with
    | h p =>
      induction MulOpposite.unop y using Quotient.inductionOn with
      | h q => exact congrArg _ ((hpath p).trans (hpath q).symm)⟩
  refine ⟨Bool, inferInstance, true, fun _ => ContinuousMap.const _ true, fun _ => rfl,
    ⟨{ toFun := fun _ => 1
       invFun := fun _ => ()
       left_inv := fun _ => rfl
       right_inv := fun _ => Subsingleton.elim _ _
       map_mul' := fun _ _ => (mul_one 1).symm }, fun _ => Subsingleton.elim _ _⟩, ?_⟩
  rintro ⟨hB, -, -⟩
  have := hB.pathConnectedSpace
  exact Bool.true_eq_false.mp (PreconnectedSpace.constant inferInstance continuous_id)

/-- The chosen product (the page prints no order): `[l_{gh}]` is the class of `l_g` followed by
`l_h`, which in Mathlib's order on `FundamentalGroup` is `[l_h] * [l_g]`.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem IsStandardLoops.loopClass_mul {G : Type} [Group G] {B : Type} [TopologicalSpace B]
    {b : B} {l : G → C(Metric.sphere (0 : ℂ) 1, B)} (hl : IsStandardLoops G b l) (g h : G) :
    loopClass (l (g * h)) (hl.based (g * h)) =
      loopClass (l h) (hl.based h) * loopClass (l g) (hl.based g) := by
  obtain ⟨e, he⟩ := hl.classIso
  apply MulOpposite.op_injective
  rw [MulOpposite.op_mul, ← he, ← he, ← he, map_mul]

/-- Degenerate: over `X = pt` each tied `C_g` has exactly one object.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem stdDiskObject_punit {G B : Type} [Group G] [TopologicalSpace B] (f : C(B, PUnit))
    {b : B} (l : G → C(Metric.sphere (0 : ℂ) 1, B)) (hl : IsStandardLoops G b l) (g : G) :
    Nonempty (StdDiskObject f l hl g) ∧ Subsingleton (StdDiskObject f l hl g) :=
  ⟨⟨⟨⟨ContinuousMap.const _ PUnit.unit, fun _ => rfl⟩⟩⟩, ⟨fun E E' => by
    obtain ⟨⟨φ, _⟩⟩ := E
    obtain ⟨⟨φ', _⟩⟩ := E'
    congr 2
    exact ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩⟩

/-- The unit sphere of `ℂ` as Mathlib's `Circle`. -/
def sphereToCircle : C(Metric.sphere (0 : ℂ) 1, Circle) :=
  ⟨fun z => ⟨z.1, z.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The loops `z ↦ zⁿ : S¹ → S¹ = Bℤ`, `n ∈ ℤ`. -/
noncomputable def powLoopCircle (n : Multiplicative ℤ) : C(Metric.sphere (0 : ℂ) 1, Circle) where
  toFun z := sphereToCircle z ^ Multiplicative.toAdd n
  continuous_toFun := sphereToCircle.continuous.zpow _

/-- Each `z ↦ zⁿ` is based at `1`. -/
theorem powLoopCircle_based (n : Multiplicative ℤ) : powLoopCircle n circleOne = 1 :=
  (congrArg (· ^ Multiplicative.toAdd n)
    (Circle.ext rfl : (show Circle from ⟨1, circleOne.2⟩) = 1)).trans (one_zpow _)

/-- The point `0 ∈ ℝ` over `1 ∈ S¹` for `Circle.exp`. -/
def zeroOverOne : Circle.exp ⁻¹' {1} :=
  ⟨0, Circle.exp_zero⟩

/-- The lift of `z ↦ zⁿ` from `0` along `Circle.exp` ends at `2πn`. -/
theorem monodromy_powLoopCircle (n : Multiplicative ℤ) :
    ((Circle.isCoveringMap_exp.monodromy
      (loopClass (powLoopCircle n) (powLoopCircle_based n) : FundamentalGroup Circle 1)
      zeroOverOne : ℝ)) = ((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi) := by
  have hy : Circle.exp (((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi)) = 1 :=
    Circle.exp_int_mul_two_pi _
  let Γ : Path (0 : ℝ) (((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi)) :=
    { toFun := fun t => ((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp only [Set.Icc.coe_zero, mul_zero]
      target' := by simp only [Set.Icc.coe_one, mul_one] }
  refine congrArg Subtype.val (Circle.isCoveringMap_exp.monodromy_eq_of_map_eq
    (γ := (loopClass (powLoopCircle n) (powLoopCircle_based n) : FundamentalGroup Circle 1))
    (ex := zeroOverOne) (ey := ⟨_, hy⟩) (Γ := ⟦Γ⟧) ?_)
  change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk Γ) _ =
    Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.mk _) _ _
  rw [← Path.Homotopic.Quotient.mk_map]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => Circle.exp_intCast_mul _ _))

/-- The generator of `2πℤ` paired with `n`. -/
theorem zmultiplesTwoPiEquivInt_symm_val (n : ℤ) :
    (HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1.zmultiplesTwoPiEquivInt.symm n : ℝ) =
      n * (2 * Real.pi) := by
  change n • (2 * Real.pi) = _
  exact zsmul_eq_mul _ _

/-- Monodromy sends the class of `z ↦ zⁿ` to `2πn`. -/
theorem fundamentalGroupEquiv_powLoopCircle (n : Multiplicative ℤ) :
    Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv zeroOverOne
      (loopClass (powLoopCircle n) (powLoopCircle_based n)) =
    MulOpposite.op (Multiplicative.ofAdd
      ⟨((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi),
        (AddSubgroup.mem_zmultiples_iff).2 ⟨Multiplicative.toAdd n, zsmul_eq_mul _ _⟩⟩) := by
  change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroOverOne _ = _
  rw [IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
  change ((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi) + 0 = _
  rw [add_zero, monodromy_powLoopCircle]

/-- The inhabitant: the loops `z ↦ zⁿ` are standard loops for `ℤ` in the circle `S¹ = Bℤ` at `1`.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
theorem isStandardLoops_powLoopCircle :
    IsStandardLoops (Multiplicative ℤ) (1 : Circle) powLoopCircle where
  isEilenbergMacLaneOne :=
    HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1.isEilenbergMacLaneOne_circle
  based := powLoopCircle_based
  classIso := ⟨(AddEquiv.toMultiplicative
      HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1.zmultiplesTwoPiEquivInt.symm).trans
      ((MulEquiv.opOp _).trans (MulEquiv.op
        (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv zeroOverOne)).symm),
    fun n => by
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
      apply MulOpposite.unop_injective
      apply MulOpposite.unop_injective
      change (AddEquiv.toMultiplicative
          HT.Witnesses.AlgebraicTopology.EilenbergMacLane.KG1.zmultiplesTwoPiEquivInt.symm) n =
        MulOpposite.unop (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv zeroOverOne
          (loopClass (powLoopCircle n) (powLoopCircle_based n)))
      rw [fundamentalGroupEquiv_powLoopCircle]
      exact Subtype.ext (zmultiplesTwoPiEquivInt_symm_val _)⟩

/-- The inhabitant: for `f : S¹ = Bℤ → ℂ` the inclusion and the standard loops `z ↦ zⁿ`, the disc
`w ↦ w²` fills `f ∘ l₂`: an object of the tied `C_2`.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
noncomputable def stdDiskObject_circleSquare :
    StdDiskObject ⟨((↑) : Circle → ℂ), continuous_subtype_val⟩ powLoopCircle
      isStandardLoops_powLoopCircle (Multiplicative.ofAdd 2) where
  toFun := ⟨fun w => (w : ℂ) ^ 2, continuous_subtype_val.pow 2⟩
  boundary z := by
    change (z : ℂ) ^ 2 = (z : ℂ) ^ (2 : ℤ)
    norm_cast

/-- The centre `Z(Γ)` as a property of objects of `Discrete Γ`. -/
def centerPropPrep (Γ : Type) [Group Γ] : ObjectProperty (Discrete Γ) :=
  fun X => X.as ∈ Subgroup.center Γ

instance (Γ : Type) [Group Γ] : (centerPropPrep Γ).IsMonoidal where
  prop_unit := Subgroup.one_mem _
  prop_tensor _ _ hX hY := Subgroup.mul_mem _ hX hY

/-- The central structure of `Z(Γ) ⊆ Discrete Γ`: the half-braiding `z ⊗ U = U ⊗ z`. -/
def centerCentralStructurePrep (Γ : Type) [Group Γ] : CentralStructure (centerPropPrep Γ) where
  halfBraiding {_} hX :=
    { β := fun U => Discrete.eqToIso (Subgroup.mem_center_iff.mp hX U.as).symm
      monoidal := fun _ _ => Subsingleton.elim _ _
      naturality := fun _ => Subsingleton.elim _ _ }
  naturality _ _ _ _ := Subsingleton.elim _ _
  unit _ := Subsingleton.elim _ _
  tensor _ _ _ := Subsingleton.elim _ _

/-- The centre `{1, r²}` of the dihedral group `D₄` (order 8) with its half-braidings: a central
structure on a proper full monoidal subcategory of the non-braided gr-category `Discrete D₄`.
See more: DGNO, On braided fusion categories I, Definition E.3.
Catalogue: qt-def-central-subcategory-central-structure. -/
def centralStructure_prepWitness : CentralStructure (centerPropPrep (DihedralGroup 4)) :=
  centerCentralStructurePrep _

/-- The central subcategory `Z(D₄) = {1, r²} ⊆ Discrete D₄`.
See more: DGNO, On braided fusion categories I, Definition E.3.
Catalogue: qt-def-central-subcategory-central-structure. -/
def centralSubcategory_prepWitness : CentralSubcategory (Discrete (DihedralGroup 4)) :=
  ⟨centerPropPrep _, centerCentralStructurePrep _⟩

/-- Nondegeneracy: `r²` lies in the central subcategory `Z(D₄)` and `r` does not.
Catalogue: qt-def-central-subcategory-central-structure. -/
theorem centralSubcategory_prepWitness_prop :
    centralSubcategory_prepWitness.prop ⟨DihedralGroup.r 2⟩ ∧
      ¬ centralSubcategory_prepWitness.prop ⟨DihedralGroup.r 1⟩ := by
  refine ⟨Subgroup.mem_center_iff.mpr (by decide), fun h => ?_⟩
  have := Subgroup.mem_center_iff.mp h (DihedralGroup.sr 0)
  exact absurd this (by decide)

/-- Nondegeneracy of `inversionAction`: the generator of `ℤ/2` sends the rotation `r` to `r²`.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem inversionAction_act_r (h : dihGrading.component 1 ⟨DihedralGroup.r 1⟩) :
    ((inversionAction.act (Multiplicative.ofAdd 1)).obj ⟨_, h⟩).obj = ⟨DihedralGroup.r 2⟩ := by
  change (⟨dihConj (Multiplicative.ofAdd 1) (DihedralGroup.r 1)⟩ : Discrete _) = _
  congr 1

/-- The splitting is a section of the sign. -/
theorem dihSign_dihSection_prep (g : Z2) : dihSign (dihSection g) = g := by revert g; decide

/-- `1 → ℤ/3 → S₃ = D₃ → ℤ/2 → 1` as an extension of `ℤ/2` by the braided gr-category `ℤ/3` with
the inversion action: `c_{x,y} : x y = (s y s⁻¹) x` for `s` the reflection over `∂x`.
See more: DGNO, On braided fusion categories I, Definition E.8 (Remark E.9(ii)).
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
def groupExtension_prepWitness : GroupExtension dihGrading inversionAction where
  faithful g := ⟨⟨dihSection g⟩, dihSign_dihSection_prep g⟩
  braiding X Y := Discrete.eqToIso (dih_crossed X.as Y.obj.as Y.property)
  naturality_left _ _ := Subsingleton.elim _ _
  naturality_right := by intros; exact Subsingleton.elim _ _
  hexagon_right _ _ _ := Subsingleton.elim _ _
  hexagon_left _ _ _ := Subsingleton.elim _ _
  restrict _ _ := Subsingleton.elim _ _

def discreteTrivializationPrep {D H : Type} [Category D] [MonoidalCategory D] [Group H]
    (F : MonoidalFunctor D (Discrete H)) (h : ∀ X, (F.obj X).as = 1) :
    MonoidalFunctor.Trivialization F where
  hom := { hom := { app := fun X => Discrete.eqToHom (h X)
                    naturality := by intros; exact Subsingleton.elim _ _ }
           isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }
  inv := { hom := { app := fun X => Discrete.eqToHom (h X).symm
                    naturality := by intros; exact Subsingleton.elim _ _ }
           isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }

/-- The object `(∂, α)` of `Func_{C₁}(S₃, ℤ/2)`: the sign `∂ : S₃ → ℤ/2` with its canonical
trivialization on `C₁ = ℤ/3`.
See more: DGNO, On braided fusion categories I, §E.3, unnumbered.
Catalogue: qt-def-the-categories-func-c1-c-m-and-func-g-c1-c-m. -/
def trivializedFunctor_prepWitness : dihGrading.TrivializedFunctor (Discrete Z2) :=
  ⟨dihGrading, discreteTrivializationPrep _ fun X => X.property⟩

/-- The identity grading of `Discrete D₃`. -/
def dihIdGradingPrep : GradingFunctor (DihedralGroup 3) (Discrete (DihedralGroup 3)) :=
  { toFunctor := Discrete.monoidalFunctor (MonoidHom.id _) }

/-- Every morphism of `Discrete D₃` is invertible. -/
theorem dihDisc_isIso_prep {X Y : Discrete (DihedralGroup 3)} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨Discrete.eqToHom (Discrete.eq_of_hom f).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- `Aut⊗(Discrete D₃)` is thin. -/
theorem dihDisc_aut_hom_ext_prep {X Y : MonoidalAutGroupoid (Discrete (DihedralGroup 3))}
    (a b : X ⟶ Y) : a = b :=
  Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))

/-- Lax monoidal endofunctors of `Discrete D₃` with the same object map are isomorphic. -/
def dihDiscLaxIsoPrep
    (F F' : LaxMonoidalFunctor (Discrete (DihedralGroup 3)) (Discrete (DihedralGroup 3)))
    (h : ∀ X, (F.obj X).as = (F'.obj X).as) : F ≅ F' :=
  LaxMonoidalFunctor.isoOfComponents (fun X => Discrete.eqToIso (h X))
    (fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

/-- Conjugation `x ↦ g x g⁻¹` as a tensor autoequivalence of `Discrete D₃`. -/
def dihConjAutPrep (g : DihedralGroup 3) : MonoidalAutGroupoid (Discrete (DihedralGroup 3)) :=
  ⟨⟨LaxMonoidalFunctor.of (Discrete.monoidalFunctor (MulAut.conj g).toMonoidHom),
    ⟨dihDisc_isIso_prep _, fun _ _ => dihDisc_isIso_prep _⟩, by
    refine isUnit_iff_exists.mpr ⟨toSkeleton ⟨LaxMonoidalFunctor.of
      (Discrete.monoidalFunctor (MulAut.conj g⁻¹).toMonoidHom),
      ⟨dihDisc_isIso_prep _, fun _ _ => dihDisc_isIso_prep _⟩⟩, ?_, ?_⟩ <;>
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound (s := isIsomorphicSetoid _)
        ⟨ObjectProperty.isoMk _ (dihDiscLaxIsoPrep _ _ fun X => by
          change MulAut.conj _ (MulAut.conj _ X.as) = X.as
          rw [← MulAut.mul_apply, ← map_mul]
          simp)⟩⟩⟩

/-- The conjugation action `a_g(x) = g x g⁻¹` of `D₃` on `Discrete D₃`. -/
def dihConjActionPrep : MonoidalCategoryAction (DihedralGroup 3) (Discrete (DihedralGroup 3)) where
  functor := Discrete.functor dihConjAutPrep
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Core.isoMk (ObjectProperty.isoMk _ (dihDiscLaxIsoPrep _ _ fun X => by
        change X.as = MulAut.conj 1 X.as
        rw [map_one]; rfl))
      μIso := fun g h => Core.isoMk (ObjectProperty.isoMk _ (dihDiscLaxIsoPrep _ _ fun X => by
        change MulAut.conj g.as (MulAut.conj h.as X.as) = MulAut.conj (g.as * h.as) X.as
        rw [map_mul]; rfl))
      μIso_hom_natural_left := fun _ _ => dihDisc_aut_hom_ext_prep _ _
      μIso_hom_natural_right := fun _ _ => dihDisc_aut_hom_ext_prep _ _
      associativity := fun _ _ _ => dihDisc_aut_hom_ext_prep _ _
      left_unitality := fun _ => dihDisc_aut_hom_ext_prep _ _
      right_unitality := fun _ => dihDisc_aut_hom_ext_prep _ _ }

/-- `Discrete S₃ = Discrete D₃`, graded by the identity, with the conjugation action and
`c_{x,y} : x y = (x y x⁻¹) x`: a weak braided `D₃`-crossed structure (`D₃` is not abelian, so
the crossed braiding is not a braiding).
See more: DGNO, On braided fusion categories I, Definition E.17.
Catalogue: qt-def-weak-braided-g-crossed-category-structure. -/
def weakBraidedGCrossed_prepWitness : WeakBraidedGCrossedStructure dihIdGradingPrep where
  action := dihConjActionPrep
  braiding X Y := Discrete.eqToIso (by
    change X.as * Y.as = X.as * Y.as * X.as⁻¹ * X.as
    exact (inv_mul_cancel_right _ _).symm)
  naturality_left _ _ := Subsingleton.elim _ _
  naturality_right := by intros; exact Subsingleton.elim _ _
  hexagon_right _ _ _ := Subsingleton.elim _ _
  hexagon_left _ _ _ := Subsingleton.elim _ _

/-- The same data is a braided `D₃`-crossed gr-category: `a_g(C_h) = C_{ghg⁻¹}` and `a_g` carries
`c_{x,y}` to `c_{gxg⁻¹, gyg⁻¹}`.
See more: DGNO, On braided fusion categories I, §E.5.2.
Catalogue: qt-def-braided-g-crossed-category-2. -/
def braidedGCrossed_prepWitness : BraidedGCrossedStructure dihIdGradingPrep where
  toWeakBraidedGCrossedStructure := weakBraidedGCrossed_prepWitness
  component_act _ _ := rfl
  braiding_act _ _ _ := Subsingleton.elim _ _

/-- Nondegeneracy: the action of the reflection `sr 0` sends `r` to `r⁻¹ = r²`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem dihConjActionPrep_act :
    (braidedGCrossed_prepWitness.action.act (DihedralGroup.sr 0)).obj ⟨DihedralGroup.r 1⟩ =
      ⟨DihedralGroup.r 2⟩ := by
  change (⟨MulAut.conj (DihedralGroup.sr 0) (DihedralGroup.r 1)⟩ : Discrete _) = _
  congr 1

/-- The standard loops `l_n : S¹ → S¹ = Bℤ`, `z ↦ zⁿ`. -/
noncomputable def powLoopPrep (n : Zm) : C(Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1) where
  toFun z := ⟨(z : ℂ) ^ Multiplicative.toAdd n, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_zpow, norm_eq_of_mem_sphere z, one_zpow])⟩
  continuous_toFun := (continuous_subtype_val.zpow₀ _ fun z =>
    Or.inl (ne_zero_of_mem_unit_sphere z)).subtype_mk _

/-- For `f : S¹ = Bℤ → ℂ` the inclusion, the disc `w ↦ w²` fills `f ∘ l₂`: an object of `C_2`.
See more: DGNO, On braided fusion categories I, §E.5.3, unnumbered.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
def diskObject_prepWitness : DiskObject circleIncl powLoopPrep (Multiplicative.ofAdd 2 : Zm) where
  toFun := ⟨fun w => (w : ℂ) ^ 2, continuous_subtype_val.pow 2⟩
  boundary z := by
    change (z : ℂ) ^ 2 = (z : ℂ) ^ (2 : ℤ)
    norm_cast

/-- The central structure on `D = C` given by a braiding of `C` (Remark E.4(ii)), helper. -/
def centralStructureOfBraided (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : CentralStructure (allObjects C) where
  halfBraiding := fun {X} _ => (Center.ofBraidedObj X).2
  naturality := by intro _ _ _ _ f U; exact braiding_naturality_left f U
  unit := fun U => braiding_tensorUnit_left U
  tensor := fun {X X'} _ _ U => braiding_tensor_left_hom X X' U

/-- Remark E.4(ii): for the central structure of a braiding `β` on `D = C`, the source's
`c_{Y,X}` is `β_{X,Y}⁻¹` (not `β_{Y,X}`, which differs from it as soon as `C` is not symmetric).
Catalogue: qt-def-central-subcategory-central-structure. -/
theorem centralStructure_braiding_test (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) :
    CentralStructure.braiding (centralStructureOfBraided C) (X := X) trivial Y = (β_ X Y).symm :=
  rfl

/-- The plane `(ZMod 7)²` as an object of `ModuleCat (ZMod 7)`. -/
def plane7 : M7 := ModuleCat.of (ZMod 7) (Fin 2 → ZMod 7)

/-- Remark E.4(ii) on an explicit object: for the central structure of the symmetric braiding of
`ModuleCat (ZMod 7)`, `c_{V,V}` on `V = (ZMod 7)²` is the inverse of the swap of `V ⊗ V`, not the
identity of `V ⊗ V` (the only type-correct default at `X = Y`).
Catalogue: qt-def-central-subcategory-central-structure. -/
theorem centralStructure_braiding_plane7 :
    CentralStructure.braiding (centralStructureOfBraided M7) (X := plane7) trivial plane7 =
      (β_ plane7 plane7).symm :=
  centralStructure_braiding_test M7 plane7 plane7

/-- The trivial braided action on the rotations `ℤ/3` admits no extension structure on `D₃`
(sign grading), while on `ℤ/4 → ℤ/2` it does: a junk action (e.g. inversion) would admit one.
Catalogue: qt-def-central-extension-of-a-group-by-a-braided-categorical-group. -/
theorem braidedAction_trivial_test :
    IsEmpty (GroupExtension dihGrading
      (BraidedAction.trivial Z2 (dihGrading.component 1).FullSubcategory)) ∧
    Nonempty (GroupExtension zmod4Grading
      (BraidedAction.trivial Z2 (zmod4Grading.component 1).FullSubcategory)) :=
  ⟨centralExtension_isEmpty_dihedral3, centralExtension_nonempty_zmod4⟩

/-- The pairing `(F X, F Xᘁ)` transported along the trivial `F : D₃ → ModuleCat (ZMod 7)` has
coevaluation `λ⁻¹` and evaluation `λ` (the canonical unit pairing).
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem mapExactPairing_test :
    (mapExactPairing (MonoidalFunctor.trivial (Discrete (DihedralGroup 3)) M7).toFunctor
        ⟨DihedralGroup.sr 0⟩ ⟨DihedralGroup.sr 0⟩ᘁ).coevaluation' = (λ_ (𝟙_ M7)).inv ∧
      (mapExactPairing (MonoidalFunctor.trivial (Discrete (DihedralGroup 3)) M7).toFunctor
        ⟨DihedralGroup.sr 0⟩ ⟨DihedralGroup.sr 0⟩ᘁ).evaluation' = (λ_ (𝟙_ M7)).hom := by
  constructor
  · change 𝟙 _ ≫ 𝟙 _ ≫ (λ_ (𝟙_ M7)).inv = _
    simp
  · change (λ_ (𝟙_ M7)).hom ≫ 𝟙 _ ≫ 𝟙 _ = _
    simp

/-- For the trivial `F : D₃ → ModuleCat (ZMod 7)` the component of `F ∘ Ad_X ≅ Ad_{F X} ∘ F`
is the unitor composite `λ⁻¹ ≫ 𝟙 ◁ λ⁻¹` (canonical on `𝟙`: coincident).
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem adjointConjugationCompIso_test :
    (adjointConjugationCompIso (MonoidalFunctor.trivial (Discrete (DihedralGroup 3)) M7).toFunctor
        ⟨DihedralGroup.sr 0⟩ ⟨DihedralGroup.sr 0⟩).hom.app ⟨DihedralGroup.r 1⟩ =
      (λ_ (𝟙_ M7)).inv ≫ 𝟙_ M7 ◁ (λ_ (𝟙_ M7)).inv :=
  rfl

/-- `Ad_s` for the reflection `s = sr 0` of `D₃` sends the rotation `r` to `s r s⁻¹ = r²`
(not to `r`, as the identity functor would).
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem conjugation_test :
    ((GradingFunctor.conjugation dihGrading ⟨DihedralGroup.sr 0⟩ ⟨DihedralGroup.sr 0⟩ᘁ).obj
      ⟨⟨DihedralGroup.r 1⟩, rfl⟩).obj = ⟨DihedralGroup.r 2⟩ :=
  rfl

/-- The equivalence `Ad_s : C₁ ≌ C₁` (`s = sr 0`, sign grading of `D₃`) and its inverse both send
`r` to `r²`, so it is not the identity equivalence.
Catalogue: qt-def-set-of-trivializations-t-c1-f-and-the-induced-action-of-0-c. -/
theorem conjugationEquivalence_test :
    ((GradingFunctor.conjugationEquivalence dihGrading ⟨DihedralGroup.sr 0⟩).functor.obj
      ⟨⟨DihedralGroup.r 1⟩, rfl⟩).obj = ⟨DihedralGroup.r 2⟩ ∧
    ((GradingFunctor.conjugationEquivalence dihGrading ⟨DihedralGroup.sr 0⟩).inverse.obj
      ⟨⟨DihedralGroup.r 1⟩, rfl⟩).obj = ⟨DihedralGroup.r 2⟩ :=
  ⟨rfl, rfl⟩

/-- `Func^G_{C₁}(D₃, ModuleCat (ZMod 7))` (sign grading) contains the image of the trivial
`H : ℤ/2 → M` under Lemma E.6, but not the trivial functor with its character trivialization:
it is neither empty nor all of `Func_{C₁}(D₃, M)`.
Catalogue: qt-def-the-categories-func-c1-c-m-and-func-g-c1-c-m. -/
theorem invariantTrivializedFunctor_test :
    (∃ q : GradingFunctor.InvariantTrivializedFunctor dihGrading M7,
      q.obj = (GradingFunctor.toTrivializedFunctor dihGrading M7).obj
        (MonoidalFunctor.trivial _ M7)) ∧
    ¬ ∃ q : GradingFunctor.InvariantTrivializedFunctor dihGrading M7,
      q.obj = ⟨MonoidalFunctor.trivial _ M7, charTrivialization⟩ := by
  refine ⟨⟨⟨_, isInvariantTrivialization_toTrivializedFunctor_trivial⟩, rfl⟩, ?_⟩
  rintro ⟨⟨p, hp⟩, hq⟩
  change p = _ at hq
  subst hq
  exact not_isInvariantTrivialization_char hp

/-- A braided gr-category as a central extension of the trivial group by itself: `C₁ = C`, the
trivial action, and `c_{X,Y}` the braiding. -/
def centralExtensionOfBraided (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [IsCategoricalGroup C] :
    CentralExtension (MonoidalFunctor.trivial C (Discrete PUnit.{1})) where
  faithful := fun _ => ⟨𝟙_ C, rfl⟩
  braiding := fun X Y => β_ X Y.obj
  naturality_left := fun {X X'} f Y => by
    change f ▷ Y.obj ≫ (β_ X' Y.obj).hom = (β_ X Y.obj).hom ≫ (𝟙 Y.obj ⊗ₘ f)
    rw [id_tensorHom, braiding_naturality_left]
  naturality_right := by intro X _ _ g; exact braiding_naturality_right X g.hom
  hexagon_right := fun X Y Z => by
    change (β_ X (Y.obj ⊗ Z.obj)).hom = (α_ X Y.obj Z.obj).inv ≫ (β_ X Y.obj).hom ▷ Z.obj ≫
      (α_ Y.obj X Z.obj).hom ≫ Y.obj ◁ (β_ X Z.obj).hom ≫ (α_ Y.obj Z.obj X).inv ≫
        𝟙 (Y.obj ⊗ Z.obj) ▷ X
    rw [id_whiskerRight, Category.comp_id, braiding_tensor_right_hom]
  hexagon_left := fun X X' Y => by
    change (β_ (X ⊗ X') Y.obj).hom = (α_ X X' Y.obj).hom ≫ X ◁ (β_ X' Y.obj).hom ≫
      (α_ X Y.obj X').inv ≫ (β_ X Y.obj).hom ▷ X' ≫ (α_ Y.obj X X').hom ≫
        (𝟙 Y.obj ≫ 𝟙 Y.obj) ▷ (X ⊗ X')
    rw [Category.comp_id, id_whiskerRight, Category.comp_id, braiding_tensor_left_hom]
  restrict := fun X Y => by
    change (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ (𝟙 Y.obj ≫ 𝟙 Y.obj) ▷ X.obj
    rw [Category.comp_id, id_whiskerRight, Category.comp_id]

attribute [local instance] TensorCat.DeltaCategory.superBraided

/-- The super lines: the gr-category with objects `ℤ/2`, automorphism group `ℤ/2` of every
object (`π₀ = π₁ = ℤ/2`, not thin), braided by the sign rule. -/
abbrev SuperLines : Type := TensorCat.DeltaCategory Z2 Z2

/-- A gr-category that is not thin: the super lines, with the sign rule as braiding, are a central
extension of the trivial group by themselves, and the isomorphism `c_{X,Y}` of the structure
built from the braiding is the scalar `-1` (the generator of `π₁ = ℤ/2`) on two odd lines.
Catalogue: qt-def-central-extension-of-a-group-by-a-braided-categorical-group. -/
theorem centralExtension_superLines_exists :
    ∃ E : CentralExtension (MonoidalFunctor.trivial SuperLines (Discrete PUnit.{1})),
      TensorCat.DeltaCategory.scalar
        (E.braiding (TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1)) ⟨TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1), rfl⟩).hom =
          Multiplicative.ofAdd 1 :=
  ⟨centralExtensionOfBraided SuperLines, rfl⟩

/-- The restriction condition on a category that is not thin: in every central extension
structure on the super lines over the trivial group, `c_{X,Y}` has the scalar of the sign rule
(`-1` on two odd lines, `1` otherwise). The flips with scalar `1` are natural and satisfy both
hexagons, but they are not the braiding of `B`.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem centralExtension_superLines_braiding_scalar
    (E : CentralExtension (MonoidalFunctor.trivial SuperLines (Discrete PUnit.{1})))
    (X Y : (GradingFunctor.component
      (MonoidalFunctor.trivial SuperLines (Discrete PUnit.{1})) 1).FullSubcategory) :
    TensorCat.DeltaCategory.scalar (E.braiding X.obj Y).hom =
      TensorCat.DeltaCategory.signPairing X.obj.as Y.obj.as := by
  rw [centralExtension_braiding_of_mem E X Y]
  rfl

/-- The braided condition where it has content. On the lines `TensorCat.DeltaCategory Γ A` with any
braiding (a category that is not thin), a group acting through automorphisms `σ` of the scalars
acts by tensor autoequivalences; this monoidal action is a braided action exactly when every
`σ g` fixes the scalars of the braiding.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem braidedAction_scalarAction_iff {Γ A G : Type} [Monoid Γ] [CommGroup A] [Group G]
    [BraidedCategory (TensorCat.DeltaCategory Γ A)] (σ : G →* MulAut A) :
    (∃ a : BraidedAction G (TensorCat.DeltaCategory Γ A),
      a.toMonoidalCategoryAction = TensorCat.DeltaCategory.scalarAction σ) ↔
      ∀ (g : G) (X Y : TensorCat.DeltaCategory Γ A),
        σ g (TensorCat.DeltaCategory.scalar (β_ X Y).hom) =
          TensorCat.DeltaCategory.scalar (β_ X Y).hom := by
  constructor
  · rintro ⟨⟨act, hbr⟩, rfl⟩ g X Y
    have h := congrArg TensorCat.DeltaCategory.scalar (hbr g X Y)
    change (1 : A) * σ g (TensorCat.DeltaCategory.scalar (β_ X Y).hom) =
      TensorCat.DeltaCategory.scalar (β_ X Y).hom * 1 at h
    rwa [one_mul, mul_one] at h
  · intro h
    exact ⟨⟨TensorCat.DeltaCategory.scalarAction σ, fun g X Y => TensorCat.DeltaCategory.hom_ext (by
      change (1 : A) * σ g (TensorCat.DeltaCategory.scalar (β_ X Y).hom) =
        TensorCat.DeltaCategory.scalar (β_ X Y).hom * 1
      rw [h, one_mul, mul_one])⟩, rfl⟩

section CubicLines

attribute [local instance] TensorCat.DeltaCategory.cubicBraided

/-- Non-instance: a monoidal action by tensor autoequivalences that is not a braided action. The
automorphisms of `ℤ/3` act on the scalars of the `ℤ/3`-lines braided by `b(x, y) = x y`; inversion
sends `b(1, 1) = 1` to `2`, so the square of the braided condition fails on the line of degree `1`.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem not_braidedAction_scalarAction_cubic :
    ¬ ∃ a : BraidedAction (MulAut (Multiplicative (ZMod 3)))
        (TensorCat.DeltaCategory (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))),
      a.toMonoidalCategoryAction = TensorCat.DeltaCategory.scalarAction (MonoidHom.id _) := by
  rw [braidedAction_scalarAction_iff]
  intro h
  exact absurd (h (MulEquiv.inv _) (TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1)) (TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1))) (by decide)

end CubicLines

section FlipLines

attribute [local instance] TensorCat.DeltaCategory.flipBraided

/-- Instance on a category that is not thin, with an action that moves morphisms: the same
action of the automorphisms of `ℤ/3` on the `ℤ/3`-lines is a braided action for the braiding with
all scalars `1`, and inversion sends the automorphism `1` of a line to the automorphism `2`.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
theorem braidedAction_scalarAction_flip :
    ∃ a : BraidedAction (MulAut (Multiplicative (ZMod 3)))
        (TensorCat.DeltaCategory (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))),
      a.toMonoidalCategoryAction = TensorCat.DeltaCategory.scalarAction (MonoidHom.id _) ∧
        ∀ X : TensorCat.DeltaCategory (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3)),
          TensorCat.DeltaCategory.scalar ((a.act (MulEquiv.inv _)).map
            (TensorCat.DeltaCategory.isoOfEq (rfl : X.as = X.as) (Multiplicative.ofAdd 1)).hom) =
              Multiplicative.ofAdd 2 := by
  obtain ⟨a, ha⟩ := (braidedAction_scalarAction_iff (Γ := Multiplicative (ZMod 3))
    (MonoidHom.id (MulAut (Multiplicative (ZMod 3))))).2 (fun g _ _ => by
      change g 1 = 1
      exact map_one g)
  refine ⟨a, ha, fun X => ?_⟩
  obtain ⟨act, hbr⟩ := a
  subst ha
  rfl

end FlipLines

section CrossedLines

open TensorCat.DeltaCategory in
/-- The lines `TensorCat.DeltaCategory Γ A` with a braiding, all in degree `1` of `G`, with `G`
acting through automorphisms `σ` of the scalars and the braiding as `G`-braiding: a weak braided
`G`-crossed structure for every `σ`. -/
def weakCrossedOfScalarAction {Γ A G : Type} [Monoid Γ] [CommGroup A] [Group G]
    [BraidedCategory (TensorCat.DeltaCategory Γ A)] (σ : G →* MulAut A) :
    WeakBraidedGCrossedStructure
      (MonoidalFunctor.trivial (TensorCat.DeltaCategory Γ A) (Discrete G)) where
  action := scalarAction σ
  braiding X Y := β_ X Y
  naturality_left := fun {X X'} f Y => by
    have h := congrArg scalar (braiding_naturality_left f Y)
    change scalar f * scalar (β_ X' Y).hom = scalar (β_ X Y).hom * scalar f at h
    refine hom_ext ?_
    change scalar f * scalar (β_ X' Y).hom = scalar (β_ X Y).hom *
      (scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ) (σ g)).map
        _).iso.hom.hom.hom.app Y) * scalar f)
    rw [scalar_map_scalarTwistAut_app, one_mul, h]
  naturality_right := fun X {Y Y'} g => by
    have h := congrArg scalar (braiding_naturality_right X g)
    change scalar g * scalar (β_ X Y').hom = scalar (β_ X Y).hom * scalar g at h
    refine hom_ext ?_
    change scalar g * scalar (β_ X Y').hom = scalar (β_ X Y).hom *
      σ 1 (scalar g)
    rw [map_one, h]
    rfl
  hexagon_right := fun X Y Z => by
    have h := congrArg scalar (braiding_tensor_right_hom X Y Z)
    change scalar (β_ X (Y ⊗ Z)).hom = (1 : A) * (scalar (β_ X Y).hom *
      (1 * (scalar (β_ X Z).hom * 1))) at h
    refine hom_ext ?_
    change scalar (β_ X (Y ⊗ Z)).hom = (1 : A) * (scalar (β_ X Y).hom *
      (1 * (scalar (β_ X Z).hom * (1 * 1))))
    rw [h]
    simp only [mul_one]
  hexagon_left := fun X X' Y => by
    have h := congrArg scalar (braiding_tensor_left_hom X X' Y)
    change scalar (β_ (X ⊗ X') Y).hom = (1 : A) * (scalar (β_ X' Y).hom *
      (1 * (scalar (β_ X Y).hom * 1))) at h
    refine hom_ext ?_
    change scalar (β_ (X ⊗ X') Y).hom = (1 : A) * (scalar (β_ X' Y).hom *
      (1 * (scalar (β_ X Y).hom * (1 * ((1 : A) *
        scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ) (σ g)).map
          _).iso.hom.hom.hom.app Y))))))
    rw [scalar_map_scalarTwistAut_app, h]
    simp only [mul_one]

open TensorCat.DeltaCategory in
/-- The compatibility of the action with the `G`-braiding where it has content. On the lines
`TensorCat.DeltaCategory Γ A` with any braiding (a category that is not thin), all in degree `1` of
`G`, let `G` act through automorphisms `σ` of the scalars. A braided `G`-crossed structure with
this action whose `G`-braiding has the scalars of the braiding exists exactly when every `σ g`
fixes these scalars: the conjugation condition on degrees holds for every `σ`, so the
compatibility with the `G`-braiding alone decides.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem braidedGCrossedStructure_scalarAction_iff {Γ A G : Type} [Monoid Γ] [CommGroup A]
    [Group G] [BraidedCategory (TensorCat.DeltaCategory Γ A)] (σ : G →* MulAut A) :
    (∃ S : BraidedGCrossedStructure
        (MonoidalFunctor.trivial (TensorCat.DeltaCategory Γ A) (Discrete G)),
      S.action = scalarAction σ ∧ ∀ X Y : TensorCat.DeltaCategory Γ A,
        scalar (S.braiding X Y).hom = scalar (β_ X Y).hom) ↔
      ∀ (g : G) (X Y : TensorCat.DeltaCategory Γ A),
        σ g (scalar (β_ X Y).hom) = scalar (β_ X Y).hom := by
  constructor
  · rintro ⟨⟨⟨action, braiding, nl, nr, hr, hl⟩, hc, hb⟩, hact, hs⟩ g X Y
    change action = scalarAction σ at hact
    subst hact
    have h := congrArg scalar (hb g X Y)
    change (1 : A) * σ g (scalar (braiding X Y).hom) = scalar (braiding X Y).hom *
      (((1 : A) * (scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ) (σ g)).map
        _).iso.hom.hom.hom.app Y) * (1 : A)⁻¹)) * 1) at h
    rw [scalar_map_scalarTwistAut_app, hs X Y] at h
    simpa using h
  · intro h
    refine ⟨⟨weakCrossedOfScalarAction σ, fun g _ => (by simp : (1 : G) = g * 1 * g⁻¹),
      fun g X Y => hom_ext ?_⟩, rfl, fun _ _ => rfl⟩
    change (1 : A) * σ g (scalar (β_ X Y).hom) = scalar (β_ X Y).hom *
      (((1 : A) * (scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ) (σ g)).map
        _).iso.hom.hom.hom.app Y) * (1 : A)⁻¹)) * 1)
    rw [scalar_map_scalarTwistAut_app, h]
    simp

end CrossedLines

/-- The `ℤ/3`-lines with scalars `ℤ/3`: objects `ℤ/3`, every object with automorphism group
`ℤ/3`. -/
abbrev Z3Lines : Type :=
  TensorCat.DeltaCategory (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))

section CrossedCubicLines

attribute [local instance] TensorCat.DeltaCategory.cubicBraided

/-- Non-instance failing only the compatibility of the action with the `G`-braiding. On the
`ℤ/3`-lines braided by `b(x, y) = x y`, all in degree `1`, with the automorphisms of `ℤ/3` acting
on the scalars, the braiding is a weak braided crossed structure, and the action sends the
component of degree `h` to that of degree `g h g⁻¹`. No braided crossed structure has this weak
part: inversion sends `c_{X,X} = b(1, 1) = 1` on the line of degree `1` to the scalar `2`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem exists_weak_component_act_not_braidedGCrossedStructure_cubic :
    ∃ W : WeakBraidedGCrossedStructure
        (MonoidalFunctor.trivial Z3Lines (Discrete (MulAut (Multiplicative (ZMod 3))))),
      W.action = TensorCat.DeltaCategory.scalarAction (MonoidHom.id _) ∧
      (∀ X Y : Z3Lines, TensorCat.DeltaCategory.scalar (W.braiding X Y).hom =
        TensorCat.DeltaCategory.mulPairing 3 X.as Y.as) ∧
      (∀ (g : MulAut (Multiplicative (ZMod 3))) (X : Z3Lines),
        ((MonoidalFunctor.trivial Z3Lines (Discrete (MulAut (Multiplicative (ZMod 3))))).obj
          ((W.action.act g).obj X)).as =
        g * ((MonoidalFunctor.trivial Z3Lines
          (Discrete (MulAut (Multiplicative (ZMod 3))))).obj X).as * g⁻¹) ∧
      ¬ ∃ S : BraidedGCrossedStructure
          (MonoidalFunctor.trivial Z3Lines (Discrete (MulAut (Multiplicative (ZMod 3))))),
        S.toWeakBraidedGCrossedStructure = W := by
  refine ⟨weakCrossedOfScalarAction (MonoidHom.id _), rfl, fun _ _ => rfl,
    fun g _ => (by simp : (1 : MulAut (Multiplicative (ZMod 3))) = g * 1 * g⁻¹), ?_⟩
  rintro ⟨S, hS⟩
  have h := (braidedGCrossedStructure_scalarAction_iff (Γ := Multiplicative (ZMod 3))
    (MonoidHom.id (MulAut (Multiplicative (ZMod 3))))).1
      ⟨S, congrArg WeakBraidedGCrossedStructure.action hS, fun X Y =>
        congrArg (fun W => TensorCat.DeltaCategory.scalar (W.braiding X Y).hom) hS⟩
  exact absurd (h (MulEquiv.inv _) (TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1)) (TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1))) (by decide)

end CrossedCubicLines

section CrossedFlipLines

attribute [local instance] TensorCat.DeltaCategory.flipBraided

/-- Instance on a category that is not thin, with an action that moves morphisms: the
`ℤ/3`-lines with the braiding all of whose scalars are `1`, all in degree `1`, carry a braided
crossed structure in which the automorphisms of `ℤ/3` act on the scalars; inversion sends the
automorphism `1` of a line to the automorphism `2`, and `c_{X,Y}` has scalar `1`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem braidedGCrossedStructure_scalarAction_flip :
    ∃ S : BraidedGCrossedStructure
        (MonoidalFunctor.trivial Z3Lines (Discrete (MulAut (Multiplicative (ZMod 3))))),
      S.action = TensorCat.DeltaCategory.scalarAction (MonoidHom.id _) ∧
      (∀ X Y : Z3Lines, TensorCat.DeltaCategory.scalar (S.braiding X Y).hom = 1) ∧
      ∀ X : Z3Lines, TensorCat.DeltaCategory.scalar ((S.action.act (MulEquiv.inv _)).map
        (TensorCat.DeltaCategory.isoOfEq (rfl : X.as = X.as) (Multiplicative.ofAdd 1)).hom) =
          Multiplicative.ofAdd 2 := by
  obtain ⟨S, hact, hs⟩ := (braidedGCrossedStructure_scalarAction_iff
    (Γ := Multiplicative (ZMod 3)) (MonoidHom.id (MulAut (Multiplicative (ZMod 3))))).2
      (fun g _ _ => by
        change g 1 = 1
        exact map_one g)
  refine ⟨S, hact, fun X Y => (hs X Y).trans rfl, fun X => ?_⟩
  obtain ⟨⟨action, braiding, nl, nr, hr, hl⟩, hc, hb⟩ := S
  change action = _ at hact
  subst hact
  rfl

end CrossedFlipLines

/-- Coherence step of the first hexagon on the trivial component. -/
theorem hexagon_forward_aux {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y Z Y' Z' : C} (b : X ⊗ Z ⟶ Z' ⊗ X) (i : Y' ⟶ Y) (j : Z' ⟶ Z) :
    (α_ Y' X Z).hom ≫ Y' ◁ b ≫ (α_ Y' Z' X).inv ≫ i ▷ Z' ▷ X ≫ (α_ Y Z' X).hom ≫
      Y ◁ j ▷ X ≫ (α_ Y Z X).inv ≫ (α_ Y Z X).hom =
    i ▷ X ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ b ≫ Y ◁ j ▷ X := by
  calc _ = (α_ Y' X Z).hom ≫ (Y' ◁ b ≫ i ▷ (Z' ⊗ X)) ≫ Y ◁ j ▷ X := by monoidal
    _ = (α_ Y' X Z).hom ≫ (i ▷ (X ⊗ Z) ≫ Y ◁ b) ≫ Y ◁ j ▷ X := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- Coherence step of the second hexagon on the trivial component. -/
theorem hexagon_reverse_aux {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y Z W V U : C} (c : X ⊗ W ⟶ V ⊗ X) (c' : X ⊗ Z ⟶ U ⊗ X) (i : W ⟶ Z) (m : V ⟶ U)
    (j : U ⟶ Z) (h : X ◁ i ≫ c' = c ≫ m ▷ X) :
    (α_ X W Y).inv ≫ c ▷ Y ≫ (α_ V X Y).hom ≫ (m ≫ j) ▷ (X ⊗ Y) ≫ (α_ Z X Y).inv =
      X ◁ i ▷ Y ≫ (α_ X Z Y).inv ≫ (c' ≫ j ▷ X) ▷ Y := by
  calc _ = (α_ X W Y).inv ≫ (c ≫ m ▷ X) ▷ Y ≫ j ▷ X ▷ Y := by monoidal
    _ = (α_ X W Y).inv ≫ (X ◁ i ≫ c') ▷ Y ≫ j ▷ X ▷ Y := by rw [h]
    _ = _ := by monoidal

section TrivialComponent

open MonoidalAutGroupoid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {G : Type*} [Group G]
  {d : GradingFunctor G C} (S : BraidedGCrossedStructure d)

/-- The unit isomorphism of the action at an object `X` of the trivial component: the monoidal
natural isomorphism from the identity functor to the functor of the degree of `X`, which is `1`. -/
def unitAt (X : (d.component 1).FullSubcategory) :
    𝟙_ (MonoidalAutGroupoid C) ⟶ S.action.functor.obj (d.obj X.obj) :=
  ε S.action.functor ≫ S.action.functor.map (Discrete.eqToHom X.property.symm)

/-- The unit isomorphisms at two objects of the trivial component joined by a morphism differ by
the action of that morphism. -/
theorem unitAt_comp_map {X Y : (d.component 1).FullSubcategory} (f : X ⟶ Y) :
    unitAt S X ≫ S.action.functor.map (d.map f.hom) = unitAt S Y := by
  unfold unitAt
  rw [Category.assoc, ← Functor.map_comp]
  congr 2
  exact Subsingleton.elim _ _

/-- The unit isomorphism at a tensor product of two objects of the trivial component is the
product of the two unit isomorphisms, followed by the structure maps of the action and of the
grading. -/
theorem unitAt_tensor (X Y : (d.component 1).FullSubcategory) :
    unitAt S (X ⊗ Y) = (λ_ (𝟙_ (MonoidalAutGroupoid C))).inv ≫ (unitAt S X ⊗ₘ unitAt S Y) ≫
      μ S.action.functor (d.obj X.obj) (d.obj Y.obj) ≫
        S.action.functor.map (μ d.toFunctor X.obj Y.obj) := by
  unfold unitAt
  have h1 : (ε S.action.functor ⊗ₘ ε S.action.functor) ≫ μ S.action.functor (𝟙_ _) (𝟙_ _) =
      (λ_ (𝟙_ (MonoidalAutGroupoid C))).hom ≫ ε S.action.functor ≫
        S.action.functor.map (λ_ (𝟙_ (Discrete G))).inv := by
    rw [tensorHom_def', Category.assoc, ← leftUnitor_naturality_assoc,
      Functor.LaxMonoidal.left_unitality, Category.assoc, Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id]
  rw [← tensorHom_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
    reassoc_of% h1, Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact Subsingleton.elim _ _

/-- The inverse unit isomorphism is natural. -/
theorem unitAt_inv_naturality (X : (d.component 1).FullSubcategory) {Y Z : C} (g : Y ⟶ Z) :
    (S.action.act (d.obj X.obj).as).map g ≫ (natIso (unitAt S X)).inv.app Z =
      (natIso (unitAt S X)).inv.app Y ≫ g :=
  (natIso (unitAt S X)).inv.naturality g

/-- The inverse unit isomorphism is monoidal. -/
theorem unitAt_inv_tensor (X : (d.component 1).FullSubcategory) (Y Z : C) :
    μ (S.action.act (d.obj X.obj).as).toFunctor Y Z ≫ (natIso (unitAt S X)).inv.app (Y ⊗ Z) =
      (natIso (unitAt S X)).inv.app Y ⊗ₘ (natIso (unitAt S X)).inv.app Z := by
  have h := (unitAt S X).iso.hom.hom.isMonoidal.tensor Y Z
  have h' : (natIso (unitAt S X)).hom.app (Y ⊗ Z) =
      ((natIso (unitAt S X)).hom.app Y ⊗ₘ (natIso (unitAt S X)).hom.app Z) ≫
        μ (S.action.act (d.obj X.obj).as).toFunctor Y Z := (Category.id_comp _).symm.trans h
  rw [← cancel_epi ((natIso (unitAt S X)).hom.app Y ⊗ₘ (natIso (unitAt S X)).hom.app Z),
    ← Category.assoc, ← h', Iso.hom_inv_id_app, tensorHom_comp_tensorHom, Iso.hom_inv_id_app,
    Iso.hom_inv_id_app, id_tensorHom_id]
  rfl

/-- The inverse unit isomorphism at a tensor product. -/
theorem unitAt_inv_tensorObj (X Y : (d.component 1).FullSubcategory) (Z : C) :
    (natTrans (μ S.action.functor (d.obj X.obj) (d.obj Y.obj) ≫
        S.action.functor.map (μ d.toFunctor X.obj Y.obj))).app Z ≫
      (natIso (unitAt S (X ⊗ Y))).inv.app Z =
      (S.action.act (d.obj X.obj).as).map ((natIso (unitAt S Y)).inv.app Z) ≫
        (natIso (unitAt S X)).inv.app Z := by
  have h : (natIso (unitAt S (X ⊗ Y))).hom.app Z =
      ((natIso (unitAt S X)).hom.app Z ≫
        (S.action.act (d.obj X.obj).as).map ((natIso (unitAt S Y)).hom.app Z)) ≫
        (natTrans (μ S.action.functor (d.obj X.obj) (d.obj Y.obj) ≫
          S.action.functor.map (μ d.toFunctor X.obj Y.obj))).app Z :=
    (congrArg (fun φ => (natTrans φ).app Z) (unitAt_tensor S X Y)).trans (Category.id_comp _)
  rw [← cancel_epi ((natIso (unitAt S X)).hom.app Z ≫
      (S.action.act (d.obj X.obj).as).map ((natIso (unitAt S Y)).hom.app Z)),
    ← Category.assoc, ← h, Iso.hom_inv_id_app, Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app]
  erw [Functor.map_id]
  rw [Category.id_comp, Iso.hom_inv_id_app]

/-- The isomorphisms `c_{X,Y} : X ⊗ Y ≅ Y ⊗ X` of the trivial component are natural in `Y`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem trivialComponentBraiding_naturality_right (X : (d.component 1).FullSubcategory)
    {Y Z : (d.component 1).FullSubcategory} (f : Y ⟶ Z) :
    X ◁ f ≫ (S.trivialComponentBraiding X Z).hom =
      (S.trivialComponentBraiding X Y).hom ≫ f ▷ X := by
  apply (d.component 1).ι.map_injective
  change X.obj ◁ f.hom ≫ (S.braiding X.obj Z.obj).hom ≫
      (natIso (unitAt S X)).inv.app Z.obj ▷ X.obj =
    ((S.braiding X.obj Y.obj).hom ≫ (natIso (unitAt S X)).inv.app Y.obj ▷ X.obj) ≫
      f.hom ▷ X.obj
  rw [reassoc_of% S.naturality_right X.obj f.hom, Category.assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, unitAt_inv_naturality]

/-- The isomorphisms `c_{X,Y} : X ⊗ Y ≅ Y ⊗ X` of the trivial component are natural in `X`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem trivialComponentBraiding_naturality_left {X Y : (d.component 1).FullSubcategory}
    (f : X ⟶ Y) (Z : (d.component 1).FullSubcategory) :
    f ▷ Z ≫ (S.trivialComponentBraiding Y Z).hom =
      (S.trivialComponentBraiding X Z).hom ≫ Z ◁ f := by
  apply (d.component 1).ι.map_injective
  change f.hom ▷ Z.obj ≫ (S.braiding Y.obj Z.obj).hom ≫
      (natIso (unitAt S Y)).inv.app Z.obj ▷ Y.obj =
    ((S.braiding X.obj Z.obj).hom ≫ (natIso (unitAt S X)).inv.app Z.obj ▷ X.obj) ≫
      Z.obj ◁ f.hom
  have h : (natTrans (S.action.functor.map (d.map f.hom))).app Z.obj ≫
      (natIso (unitAt S Y)).inv.app Z.obj = (natIso (unitAt S X)).inv.app Z.obj := by
    have h' : (natIso (unitAt S Y)).hom.app Z.obj = (natIso (unitAt S X)).hom.app Z.obj ≫
        (natTrans (S.action.functor.map (d.map f.hom))).app Z.obj :=
      congrArg (fun φ => (natTrans φ).app Z.obj) (unitAt_comp_map S f).symm
    rw [← cancel_epi ((natIso (unitAt S X)).hom.app Z.obj), ← Category.assoc, ← h',
      Iso.hom_inv_id_app, Iso.hom_inv_id_app]
  rw [reassoc_of% S.naturality_left f.hom Z.obj, Category.assoc, tensorHom_def,
    Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, h]
  rfl

/-- The first hexagon for the isomorphisms `c_{X,Y}` of the trivial component.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem trivialComponentBraiding_hexagon_forward (X Y Z : (d.component 1).FullSubcategory) :
    (α_ X Y Z).hom ≫ (S.trivialComponentBraiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (S.trivialComponentBraiding X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (S.trivialComponentBraiding X Z).hom := by
  apply (d.component 1).ι.map_injective
  change (α_ X.obj Y.obj Z.obj).hom ≫ ((S.braiding X.obj (Y.obj ⊗ Z.obj)).hom ≫
      (natIso (unitAt S X)).inv.app (Y.obj ⊗ Z.obj) ▷ X.obj) ≫ (α_ Y.obj Z.obj X.obj).hom =
    ((S.braiding X.obj Y.obj).hom ≫ (natIso (unitAt S X)).inv.app Y.obj ▷ X.obj) ▷ Z.obj ≫
      (α_ Y.obj X.obj Z.obj).hom ≫
        Y.obj ◁ ((S.braiding X.obj Z.obj).hom ≫ (natIso (unitAt S X)).inv.app Z.obj ▷ X.obj)
  rw [S.hexagon_right]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, unitAt_inv_tensor, tensorHom_def]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_assoc]
  exact congrArg (fun t => (S.braiding X.obj Y.obj).hom ▷ Z.obj ≫ t)
    (hexagon_forward_aux (S.braiding X.obj Z.obj).hom ((natIso (unitAt S X)).inv.app Y.obj)
      ((natIso (unitAt S X)).inv.app Z.obj))

/-- The second hexagon for the isomorphisms `c_{X,Y}` of the trivial component.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem trivialComponentBraiding_hexagon_reverse (X Y Z : (d.component 1).FullSubcategory) :
    (α_ X Y Z).inv ≫ (S.trivialComponentBraiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (S.trivialComponentBraiding Y Z).hom ≫ (α_ X Z Y).inv ≫
        (S.trivialComponentBraiding X Z).hom ▷ Y := by
  apply (d.component 1).ι.map_injective
  change (α_ X.obj Y.obj Z.obj).inv ≫ ((S.braiding (X.obj ⊗ Y.obj) Z.obj).hom ≫
      (natIso (unitAt S (X ⊗ Y))).inv.app Z.obj ▷ (X.obj ⊗ Y.obj)) ≫
        (α_ Z.obj X.obj Y.obj).inv =
    X.obj ◁ ((S.braiding Y.obj Z.obj).hom ≫ (natIso (unitAt S Y)).inv.app Z.obj ▷ Y.obj) ≫
      (α_ X.obj Z.obj Y.obj).inv ≫
        ((S.braiding X.obj Z.obj).hom ≫ (natIso (unitAt S X)).inv.app Z.obj ▷ X.obj) ▷ Y.obj
  rw [S.hexagon_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc, unitAt_inv_tensorObj, whiskerLeft_comp, Category.assoc]
  exact congrArg (fun t => X.obj ◁ (S.braiding Y.obj Z.obj).hom ≫ t)
    (hexagon_reverse_aux (S.braiding X.obj ((S.action.act (d.obj Y.obj).as).obj Z.obj)).hom
      (S.braiding X.obj Z.obj).hom ((natIso (unitAt S Y)).inv.app Z.obj)
      ((S.action.act (d.obj X.obj).as).map ((natIso (unitAt S Y)).inv.app Z.obj))
      ((natIso (unitAt S X)).inv.app Z.obj)
      (S.naturality_right X.obj ((natIso (unitAt S Y)).inv.app Z.obj)))

/-- The trivial component of a braided `G`-crossed category, braided by the isomorphisms
`c_{X,Y}` of `trivialComponentBraiding`. -/
@[instance_reducible]
def trivialComponentBraided : BraidedCategory (d.component 1).FullSubcategory where
  braiding := S.trivialComponentBraiding
  braiding_naturality_right := trivialComponentBraiding_naturality_right S
  braiding_naturality_left := trivialComponentBraiding_naturality_left S
  hexagon_forward := trivialComponentBraiding_hexagon_forward S
  hexagon_reverse := trivialComponentBraiding_hexagon_reverse S

/-- The stated consequence of the definition: for every braided `G`-crossed structure the
isomorphisms `c_{X,Y} : X ⊗ Y ≅ Y ⊗ X` on objects of the trivial component form a braiding on
the monoidal subcategory `C₁`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem exists_braidedCategory_trivialComponent :
    ∃ B : BraidedCategory (d.component 1).FullSubcategory,
      ∀ X Y : (d.component 1).FullSubcategory, B.braiding X Y = S.trivialComponentBraiding X Y :=
  ⟨trivialComponentBraided S, fun _ _ => rfl⟩

end TrivialComponent

section ScalarLines

open TensorCat.DeltaCategory MonoidalAutGroupoid

variable {Γ A G : Type} [CommMonoid Γ] [CommGroup A] [Group G]

/-- In the scalar action the unit map `Id ⟶ T_1` has components of scalar `1`. -/
theorem scalar_ε_scalarAction_app (σ : G →* MulAut A) (Y : TensorCat.DeltaCategory Γ A) :
    scalar ((natTrans (ε (scalarAction (Γ := Γ) σ).functor)).app Y) = 1 := rfl

/-- In the scalar action the image of a morphism of `G` has components of scalar `1`. -/
theorem scalar_map_scalarAction_app (σ : G →* MulAut A) {x y : Discrete G} (f : x ⟶ y)
    (Y : TensorCat.DeltaCategory Γ A) :
    scalar ((natTrans ((scalarAction (Γ := Γ) σ).functor.map f)).app Y) = 1 :=
  scalar_map_scalarTwistAut_app σ f Y

/-- On a structure with the scalar action, the braiding of the trivial component has the scalars
of the `G`-braiding: the unit isomorphism of the scalar action has scalar `1`. In the structures
of `braidedGCrossedStructure_scalarAction_iff` the trivial component, here all lines, is braided
with the scalars of the given braiding of the lines.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem scalar_trivialComponentBraiding_scalarAction (σ : G →* MulAut A)
    (S : BraidedGCrossedStructure
      (MonoidalFunctor.trivial (TensorCat.DeltaCategory Γ A) (Discrete G)))
    (hS : S.action = scalarAction σ)
    (X Y : (GradingFunctor.component
      (MonoidalFunctor.trivial (TensorCat.DeltaCategory Γ A) (Discrete G)) 1).FullSubcategory) :
    scalar (S.trivialComponentBraiding X Y).hom.hom =
      scalar (S.braiding X.obj Y.obj).hom := by
  obtain ⟨⟨action, braiding, nl, nr, hxr, hxl⟩, ca, hact⟩ := S
  change action = scalarAction σ at hS
  subst hS
  have h := congrArg (fun t => scalar (t.app Y.obj))
    (natIso (ε (scalarAction (Γ := Γ) σ).functor ≫ (scalarAction (Γ := Γ) σ).functor.map
      (Discrete.eqToHom X.property.symm))).hom_inv_id
  change scalar ((natTrans (ε (scalarAction (Γ := Γ) σ).functor)).app Y.obj) *
    scalar ((natTrans ((scalarAction (Γ := Γ) σ).functor.map _)).app Y.obj) *
      scalar ((natIso (ε (scalarAction (Γ := Γ) σ).functor ≫
        (scalarAction (Γ := Γ) σ).functor.map (Discrete.eqToHom X.property.symm))).inv.app
          Y.obj) = 1 at h
  rw [scalar_ε_scalarAction_app, scalar_map_scalarAction_app, one_mul, one_mul] at h
  change scalar (braiding X.obj Y.obj).hom *
    scalar ((natIso (ε (scalarAction (Γ := Γ) σ).functor ≫
      (scalarAction (Γ := Γ) σ).functor.map (Discrete.eqToHom X.property.symm))).inv.app
        Y.obj) = _
  rw [h, mul_one]

/-- The fourth roots of unity, written multiplicatively. -/
abbrev Z4 : Type := Multiplicative (ZMod 4)

/-- The pairing `(x, y) ↦ (-1)^(x y)` of `ℤ/4` with values in the fourth roots of unity: the square
of `(x, y) ↦ i^(x y)`. -/
def signPairingFour (x y : Z4) : Z4 := mulPairing 4 x y * mulPairing 4 x y

/-- Every automorphism of the fourth roots of unity fixes the squares `1` and `-1`. -/
theorem mulAut_mul_self_Z4 (g : MulAut Z4) (a : Z4) : g (a * a) = a * a := by
  have key : ∀ t : Z4, t * t = 1 → t = 1 ∨ t = Multiplicative.ofAdd 2 := by decide
  have hsq : ∀ t : Z4, t * t = 1 ∨ t * t = Multiplicative.ofAdd 2 := by decide
  rcases hsq a with h | h
  · rw [h, map_one]
  · rw [h]
    rcases key (g (Multiplicative.ofAdd 2)) (by
      rw [← map_mul, show (Multiplicative.ofAdd 2 : Z4) * Multiplicative.ofAdd 2 = 1 from by
        decide, map_one]) with h1 | h2
    · exact absurd (g.injective (h1.trans (map_one g).symm)) (by decide)
    · exact h2

end ScalarLines

section GradedLines

open TensorCat.DeltaCategory MonoidalAutGroupoid

variable (Γ A H : Type) [CommGroup Γ] [CommGroup A] [Group H]

/-- The grading of the lines `TensorCat.DeltaCategory Γ A` by the group `Γ × H`: the line of degree
`x` lies in degree `(x, 1)`. -/
def linesGrading : GradingFunctor (Γ × H) (TensorCat.DeltaCategory Γ A) where
  toFunctor :=
    { obj := fun X => ⟨(X.as, 1)⟩
      map := fun f => Discrete.eqToHom (congrArg (fun x : Γ => ((x, 1) : Γ × H)) (as_eq_of_hom f))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Discrete.eqToIso rfl
      μIso := fun X Y => Discrete.eqToIso (by
        change ((X.as, 1) : Γ × H) * (Y.as, 1) = (X.as * Y.as, 1)
        rw [Prod.mk_mul_mk, one_mul])
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }

variable {Γ A H}

/-- The scalars of the second factor act: `(x, h)` applies `τ h` to the scalars. -/
abbrev sndAction (τ : H →* MulAut A) : Γ × H →* MulAut A := τ.comp (MonoidHom.snd Γ H)

/-- The graded lines with `Γ × H` acting through the second factor and the `G`-braiding with the
scalars of a bicharacter `b` that every `τ h` fixes. -/
def gradedLinesGCrossed (τ : H →* MulAut A) (b : Γ → Γ → A)
    (hl : ∀ x y z, b (x * y) z = b x z * b y z) (hr : ∀ x y z, b x (y * z) = b x y * b x z)
    (hτ : ∀ h x y, τ h (b x y) = b x y) :
    BraidedGCrossedStructure (linesGrading Γ A H) where
  action := scalarAction (sndAction τ)
  braiding X Y := isoOfEq (mul_comm X.as Y.as) (b X.as Y.as)
  naturality_left {X X'} f Y := hom_ext <| by
    change scalar f * b X'.as Y.as = b X.as Y.as *
      (scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ)
        (sndAction (Γ := Γ) τ g)).map ((linesGrading Γ A H).map f)).iso.hom.hom.hom.app Y) *
          scalar f)
    rw [scalar_map_scalarTwistAut_app, ← as_eq_of_hom f, one_mul, mul_comm]
  naturality_right X {Y Y'} g := hom_ext <| by
    change scalar g * b X.as Y'.as = b X.as Y.as * τ 1 (scalar g)
    rw [map_one, ← as_eq_of_hom g, mul_comm]
    rfl
  hexagon_right X Y Z := hom_ext <| by
    change b X.as (Y.as * Z.as) = 1 * (b X.as Y.as * (1 * (b X.as Z.as * (1 * 1))))
    simp only [hr, one_mul, mul_one]
  hexagon_left X X' Y := hom_ext <| by
    change b (X.as * X'.as) Y.as = 1 * (b X'.as Y.as * (1 * (b X.as Y.as * (1 *
      (1 * scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ)
        (sndAction (Γ := Γ) τ g)).map
          (μ (linesGrading Γ A H).toFunctor X X')).iso.hom.hom.hom.app Y))))))
    rw [scalar_map_scalarTwistAut_app]
    simp only [hl, one_mul, mul_one]
    exact mul_comm _ _
  component_act g X := by
    change ((X.as, 1) : Γ × H) = g * (X.as, 1) * g⁻¹
    refine Prod.ext ?_ ?_
    · change X.as = g.1 * X.as * g.1⁻¹
      rw [mul_comm g.1, mul_inv_cancel_right]
    · change (1 : H) = g.2 * 1 * g.2⁻¹
      rw [mul_one, mul_inv_cancel]
  braiding_act γ X Y := hom_ext <| by
    have hδ : ∀ g h : Discrete (Γ × H), scalar ((natTrans (δ (scalarAction (Γ := Γ)
        (sndAction (Γ := Γ) τ)).functor g h)).app Y) = 1 := fun g h => by
      have h1 := congrArg (fun φ => scalar ((natTrans φ).app Y))
        (Functor.Monoidal.μ_δ (scalarAction (Γ := Γ) (sndAction (Γ := Γ) τ)).functor g h)
      change (1 : A) * scalar ((natTrans (δ (scalarAction (Γ := Γ)
        (sndAction (Γ := Γ) τ)).functor g h)).app Y) = 1 at h1
      rwa [one_mul] at h1
    change 1 * τ γ.2 (b X.as Y.as) = b X.as Y.as *
      (1 * (scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ)
        (sndAction (Γ := Γ) τ g)).map _).iso.hom.hom.hom.app Y) *
          scalar ((natTrans (δ (scalarAction (Γ := Γ)
            (sndAction (Γ := Γ) τ)).functor _ _)).app Y)) * 1)
    rw [scalar_map_scalarTwistAut_app, hδ, hτ]
    simp only [one_mul, mul_one]

/-- The compatibility of the action with the `G`-braiding under a grading that is not trivial.
Grade the lines `TensorCat.DeltaCategory Γ A` by `Γ × H`, the line of degree `x` in degree `(x, 1)`,
and let `(x, h)` act through the automorphism `τ h` of the scalars. A braided crossed structure
with this action whose `G`-braiding has the scalars of a bicharacter `b` exists exactly when
every `τ h` fixes every `b x y`, also for lines `x` outside the trivial component.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem braidedGCrossedStructure_gradedLines_iff (τ : H →* MulAut A) (b : Γ → Γ → A)
    (hl : ∀ x y z, b (x * y) z = b x z * b y z) (hr : ∀ x y z, b x (y * z) = b x y * b x z) :
    (∃ S : BraidedGCrossedStructure (linesGrading Γ A H),
      S.action = scalarAction (sndAction τ) ∧
        ∀ X Y : TensorCat.DeltaCategory Γ A, scalar (S.braiding X Y).hom = b X.as Y.as) ↔
      ∀ (h : H) (x y : Γ), τ h (b x y) = b x y := by
  constructor
  · rintro ⟨S, hS, hb⟩ h x y
    obtain ⟨⟨action, braiding, nl, nr, hxr, hxl⟩, ca, hact⟩ := S
    change action = scalarAction (sndAction τ) at hS
    subst hS
    have hδ : ∀ g g' : Discrete (Γ × H), scalar ((natTrans (δ (scalarAction (Γ := Γ)
        (sndAction (Γ := Γ) τ)).functor g g')).app (of y)) = 1 := fun g g' => by
      have h1 := congrArg (fun φ => scalar ((natTrans φ).app ((of y) : TensorCat.DeltaCategory Γ A)))
        (Functor.Monoidal.μ_δ (scalarAction (Γ := Γ) (sndAction (Γ := Γ) τ)).functor g g')
      change (1 : A) * scalar ((natTrans (δ (scalarAction (Γ := Γ)
        (sndAction (Γ := Γ) τ)).functor g g')).app (of y)) = 1 at h1
      rwa [one_mul] at h1
    have h2 := congrArg scalar (hact (1, h) (of x) (of y))
    change 1 * τ h (scalar (braiding (of x) (of y)).hom) = scalar (braiding (of x) (of y)).hom *
      (1 * (scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ)
        (sndAction (Γ := Γ) τ g)).map _).iso.hom.hom.hom.app (of y)) *
          scalar ((natTrans (δ (scalarAction (Γ := Γ)
            (sndAction (Γ := Γ) τ)).functor _ _)).app (of y))) * 1) at h2
    rw [scalar_map_scalarTwistAut_app, hδ] at h2
    simp only [one_mul, mul_one] at h2
    have hb' := hb (of x) (of y)
    change scalar (braiding (of x) (of y)).hom = b x y at hb'
    rwa [hb'] at h2
  · intro h
    exact ⟨gradedLinesGCrossed τ b hl hr h, rfl, fun _ _ => rfl⟩

/-- Instance with a grading that is not trivial and an action that is not trivial, on a category
that is not thin: the `ℤ/4`-graded lines with the fourth roots of unity as scalars, the line of
degree `x` in degree `(x, 1)` of `ℤ/4 × Aut`, the automorphisms of the scalars acting through the
second factor, and the `G`-braiding `(-1)^(x y)`. The line of degree `1` is outside the trivial
component, and two such lines pass each other with `-1`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem braidedGCrossedStructure_gradedLines_sign :
    ∃ S : BraidedGCrossedStructure (linesGrading Z4 Z4 (MulAut Z4)),
      S.action = scalarAction (sndAction (MonoidHom.id _)) ∧
        (∀ X Y : TensorCat.DeltaCategory Z4 Z4,
          scalar (S.braiding X Y).hom = signPairingFour X.as Y.as) ∧
        ¬ (linesGrading Z4 Z4 (MulAut Z4)).component 1 (TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1)) ∧
        scalar (S.braiding (TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1)) (TensorCat.DeltaCategory.of (Multiplicative.ofAdd 1))).hom =
          Multiplicative.ofAdd 2 := by
  obtain ⟨S, hS, hb⟩ := (braidedGCrossedStructure_gradedLines_iff
    (MonoidHom.id (MulAut Z4)) signPairingFour
    (fun x y z => by
      unfold signPairingFour
      rw [mulPairing_mul_left, mul_mul_mul_comm])
    (fun x y z => by
      unfold signPairingFour
      rw [mulPairing_mul_right, mul_mul_mul_comm])).2
    (fun g x y => mulAut_mul_self_Z4 g _)
  refine ⟨S, hS, hb, fun h => ?_, (hb _ _).trans (by decide)⟩
  exact absurd (congrArg _root_.Prod.fst
    (show ((Multiplicative.ofAdd 1, 1) : Z4 × MulAut Z4) = 1 from h)) (by decide)

/-- Non-instance that fails only the compatibility of the action with the `G`-braiding, and
only outside the trivial component: on the same graded lines with the same action, the
`G`-braiding `i^(x y)` is natural and satisfies both hexagons, and on the trivial component (the
lines of degree `0`) its scalars are `1`; but complex conjugation sends the scalar `i` of two
lines of degree `1` to `-i`.
Catalogue: qt-def-braided-g-crossed-category-2. -/
theorem not_braidedGCrossedStructure_gradedLines_quartic :
    ¬ ∃ S : BraidedGCrossedStructure (linesGrading Z4 Z4 (MulAut Z4)),
      S.action = scalarAction (sndAction (MonoidHom.id _)) ∧
        ∀ X Y : TensorCat.DeltaCategory Z4 Z4,
          scalar (S.braiding X Y).hom = mulPairing 4 X.as Y.as := by
  rw [braidedGCrossedStructure_gradedLines_iff (MonoidHom.id (MulAut Z4)) (mulPairing 4)
    (mulPairing_mul_left 4) (mulPairing_mul_right 4)]
  intro h
  exact absurd (h (MulEquiv.inv Z4) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
    (by decide)

end GradedLines

end ExtensionSanity

end MonoidalCategory

end CategoryTheory

namespace QT.Witnesses.CategoryTheory.Monoidal.CategoricalGroup.Extension

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.Functor.LaxMonoidal _root_.CategoryTheory.Functor.OplaxMonoidal

/-- A thin monoidal category over a group `Γ`: a key `B → Γ`, multiplicative on objects, with a
morphism `X ⟶ Y` exactly when the keys agree. -/
structure ThinOver (B : Type) [Category.{0} B] [MonoidalCategory B] (Γ : Type) [Group Γ] where
  /-- The key of an object. -/
  key : B → Γ
  key_tensor (X Y : B) : key (X ⊗ Y) = key X * key Y
  key_unit : key (𝟙_ B) = 1
  eq_of_hom {X Y : B} : (X ⟶ Y) → key X = key Y
  hom_of_eq {X Y : B} : key X = key Y → (X ⟶ Y)
  thin (X Y : B) : Subsingleton (X ⟶ Y)

namespace ThinOver

variable {B : Type} [Category.{0} B] [MonoidalCategory B] {Γ : Type} [Group Γ] (T : ThinOver B Γ)

/-- The isomorphism between objects with equal keys. -/
def isoOfEq {X Y : B} (h : T.key X = T.key Y) : X ≅ Y where
  hom := T.hom_of_eq h
  inv := T.hom_of_eq h.symm
  hom_inv_id := (T.thin _ _).elim _ _
  inv_hom_id := (T.thin _ _).elim _ _

include T in
/-- Every morphism of a thin category over a group is invertible. -/
theorem isIso {X Y : B} (g : X ⟶ Y) : IsIso g :=
  ⟨⟨T.hom_of_eq (T.eq_of_hom g).symm, (T.thin _ _).elim _ _, (T.thin _ _).elim _ _⟩⟩

/-- The endofunctor covering an endomorphism `φ` of `Γ`. -/
def endoFunctor (φ : Γ →* Γ) (f : B → B) (hf : ∀ X, T.key (f X) = φ (T.key X)) : B ⥤ B where
  obj := f
  map g := T.hom_of_eq (by rw [hf, hf, T.eq_of_hom g])
  map_id _ := (T.thin _ _).elim _ _
  map_comp _ _ := (T.thin _ _).elim _ _

/-- Its strong monoidal structure. -/
instance endoFunctorMonoidal (φ : Γ →* Γ) (f : B → B) (hf : ∀ X, T.key (f X) = φ (T.key X)) :
    (T.endoFunctor φ f hf).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := T.isoOfEq (by
        change T.key (𝟙_ B) = T.key (f (𝟙_ B))
        rw [hf, T.key_unit, map_one])
      μIso := fun X Y => T.isoOfEq (by
        change T.key (f X ⊗ f Y) = T.key (f (X ⊗ Y))
        rw [T.key_tensor, hf, hf, hf, T.key_tensor, map_mul])
      μIso_hom_natural_left := fun _ _ => (T.thin _ _).elim _ _
      μIso_hom_natural_right := fun _ _ => (T.thin _ _).elim _ _
      associativity := fun _ _ _ => (T.thin _ _).elim _ _
      left_unitality := fun _ => (T.thin _ _).elim _ _
      right_unitality := fun _ => (T.thin _ _).elim _ _ }

/-- The endofunctor as a lax monoidal functor. -/
def endo (φ : Γ →* Γ) (f : B → B) (hf : ∀ X, T.key (f X) = φ (T.key X)) :
    LaxMonoidalFunctor B B :=
  LaxMonoidalFunctor.of (T.endoFunctor φ f hf)

theorem endo_isStrong (φ : Γ →* Γ) (f : B → B) (hf : ∀ X, T.key (f X) = φ (T.key X)) :
    LaxMonoidalFunctor.isStrong B (T.endo φ f hf) :=
  ⟨isIso T _, fun _ _ => isIso T _⟩

/-- Lax monoidal endofunctors with the same keys are isomorphic. -/
def laxIso (F F' : LaxMonoidalFunctor B B) (h : ∀ X, T.key (F.obj X) = T.key (F'.obj X)) :
    F ≅ F' :=
  LaxMonoidalFunctor.isoOfComponents (fun X => T.isoOfEq (h X))
    (fun _ => (T.thin _ _).elim _ _) ((T.thin _ _).elim _ _) (fun _ _ => (T.thin _ _).elim _ _)

include T in
/-- Morphisms of `Aut⊗(B)` are unique. -/
theorem aut_hom_ext {X Y : MonoidalAutGroupoid B} (a b : X ⟶ Y) : a = b :=
  Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun _ => (T.thin _ _).elim _ _))))

/-- The tensor autoequivalence covering an automorphism `φ` of `Γ`. -/
def autObj (φ : Γ ≃* Γ) (f f' : B → B) (hf : ∀ X, T.key (f X) = φ (T.key X))
    (hf' : ∀ X, T.key (f' X) = φ.symm (T.key X)) : MonoidalAutGroupoid B :=
  ⟨⟨T.endo φ.toMonoidHom f (fun X => by rw [hf X]; rfl), T.endo_isStrong _ _ _, by
    refine isUnit_iff_exists.mpr ⟨toSkeleton ⟨T.endo φ.symm.toMonoidHom f'
      (fun X => by rw [hf' X]; rfl), T.endo_isStrong _ _ _⟩, ?_, ?_⟩ <;>
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound (s := isIsomorphicSetoid _)
        ⟨ObjectProperty.isoMk _ (T.laxIso _ _ fun X => by
          first
          | (change T.key (f (f' X)) = T.key X; rw [hf, hf']; simp)
          | (change T.key (f' (f X)) = T.key X; rw [hf', hf]; simp))⟩⟩⟩

/-- The action of `G` on `B` through `ρ : G →* Aut(Γ)`, `a_g` covering `ρ g`. -/
def action {G : Type} [Group G] (ρ : G →* MulAut Γ) (f : G → B → B)
    (hf : ∀ g X, T.key (f g X) = ρ g (T.key X)) : MonoidalCategoryAction G B where
  functor := Discrete.functor fun g => T.autObj (ρ g) (f g) (f g⁻¹) (hf g)
    (fun X => by rw [hf, map_inv]; rfl)
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Core.isoMk (ObjectProperty.isoMk _ (T.laxIso _ _ fun X => by
        change T.key X = T.key (f 1 X)
        rw [hf, map_one]; rfl))
      μIso := fun g h => Core.isoMk (ObjectProperty.isoMk _ (T.laxIso _ _ fun X => by
        change T.key (f g.as (f h.as X)) = T.key (f (g.as * h.as) X)
        rw [hf, hf, hf, map_mul]; rfl))
      μIso_hom_natural_left := fun _ _ => T.aut_hom_ext _ _
      μIso_hom_natural_right := fun _ _ => T.aut_hom_ext _ _
      associativity := fun _ _ _ => T.aut_hom_ext _ _
      left_unitality := fun _ => T.aut_hom_ext _ _
      right_unitality := fun _ => T.aut_hom_ext _ _ }

end ThinOver

/-- `Discrete Γ` over `Γ`. -/
def discreteThin (Γ : Type) [Group Γ] : ThinOver (Discrete Γ) Γ where
  key X := X.as
  key_tensor _ _ := rfl
  key_unit := rfl
  eq_of_hom g := Discrete.eq_of_hom g
  hom_of_eq h := Discrete.eqToHom h
  thin _ _ := inferInstance

instance subsingleton_hom_sub {Γ : Type} (P : ObjectProperty (Discrete Γ))
    (X Y : P.FullSubcategory) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

/-- A monoidal full subcategory of `Discrete Γ` over `Γ`. -/
def subThin {Γ : Type} [Group Γ] (P : ObjectProperty (Discrete Γ)) [P.IsMonoidal] :
    ThinOver P.FullSubcategory Γ where
  key X := X.obj.as
  key_tensor _ _ := rfl
  key_unit := rfl
  eq_of_hom g := Discrete.eq_of_hom g.hom
  hom_of_eq h := ObjectProperty.homMk (Discrete.eqToHom h)
  thin _ _ := inferInstance

/-- The centre `Z(Γ)` as a property of objects of `Discrete Γ`. -/
def centerProp (Γ : Type) [Group Γ] : ObjectProperty (Discrete Γ) :=
  fun X => X.as ∈ Subgroup.center Γ

instance (Γ : Type) [Group Γ] : (centerProp Γ).IsMonoidal where
  prop_unit := Subgroup.one_mem _
  prop_tensor _ _ hX hY := Subgroup.mul_mem _ hX hY

/-- The central structure of `Z(Γ) ⊆ Discrete Γ`: the half-braiding `z ⊗ U = U ⊗ z`. -/
def centerCentralStructure (Γ : Type) [Group Γ] :
    MonoidalCategory.CentralStructure (centerProp Γ) where
  halfBraiding {_} hX :=
    { β := fun U => Discrete.eqToIso (Subgroup.mem_center_iff.mp hX U.as).symm
      monoidal := fun _ _ => Subsingleton.elim _ _
      naturality := fun _ => Subsingleton.elim _ _ }
  naturality _ _ _ _ := Subsingleton.elim _ _
  unit _ := Subsingleton.elim _ _
  tensor _ _ _ := Subsingleton.elim _ _

/-- The centre `{1, r²}` of the dihedral group `D₄` (order 8) with its half-braidings: a central
structure on a full monoidal subcategory of the non-braided gr-category `Discrete D₄`.
See more: DGNO, On braided fusion categories I, Definition E.3.
Catalogue: qt-def-central-subcategory-central-structure. -/
def centralStructure_dihedral4 :
    MonoidalCategory.CentralStructure (centerProp (DihedralGroup 4)) :=
  centerCentralStructure _

/-- The central subcategory `Z(D₄) = {1, r²} ⊆ Discrete D₄`.
See more: DGNO, On braided fusion categories I, Definition E.3.
Catalogue: qt-def-central-subcategory-central-structure. -/
def centralSubcategory_dihedral4 :
    MonoidalCategory.CentralSubcategory (Discrete (DihedralGroup 4)) :=
  ⟨centerProp _, centerCentralStructure _⟩

/-- Nondegeneracy: `r²` lies in the central subcategory and `r` does not. -/
theorem centralSubcategory_dihedral4_prop :
    centralSubcategory_dihedral4.prop ⟨DihedralGroup.r 2⟩ ∧
      ¬ centralSubcategory_dihedral4.prop ⟨DihedralGroup.r 1⟩ := by
  refine ⟨Subgroup.mem_center_iff.mpr (by decide), fun h => ?_⟩
  have := Subgroup.mem_center_iff.mp h (DihedralGroup.sr 0)
  exact absurd this (by decide)

/-- `ℤ/2`, multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The sign `D₃ → ℤ/2`: rotations to `1`, reflections to the generator. -/
def dihSign : DihedralGroup 3 →* Z2 where
  toFun
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by decide

/-- The splitting `ℤ/2 → D₃`, generator to the reflection `sr 0`. -/
def dihSection : Z2 →* DihedralGroup 3 where
  toFun x := if x = 1 then 1 else .sr 0
  map_one' := if_pos rfl
  map_mul' := by decide

theorem dihSign_dihSection (g : Z2) : dihSign (dihSection g) = g := by revert g; decide

/-- Conjugation by the splitting: `ℤ/2` acts on `D₃` (inversion on rotations). -/
def dihConj : Z2 →* MulAut (DihedralGroup 3) := MulAut.conj.comp dihSection

theorem dihSign_conj (g : Z2) (y : DihedralGroup 3) : dihSign (dihConj g y) = dihSign y := by
  revert g y; decide

theorem dih_rot_comm : ∀ x y : DihedralGroup 3, dihSign x = 1 → dihSign y = 1 → x * y = y * x := by
  decide

theorem dih_crossed :
    ∀ x y : DihedralGroup 3, dihSign y = 1 → x * y = dihConj (dihSign x) y * x := by
  decide

/-- The grading `∂ : Discrete D₃ → ℤ/2` by the sign. -/
def dihGrading : MonoidalCategory.GradingFunctor Z2 (Discrete (DihedralGroup 3)) :=
  { toFunctor := Discrete.monoidalFunctor dihSign }

/-- The trivial component `C₁ = ℤ/3` (the rotations) is braided by `r^i r^j = r^j r^i`. -/
instance braidedRotations : BraidedCategory (dihGrading.component 1).FullSubcategory where
  braiding X Y := (subThin _).isoOfEq (dih_rot_comm X.obj.as Y.obj.as X.property Y.property)
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  braiding_naturality_left := by intros; exact Subsingleton.elim _ _
  hexagon_forward := by intros; exact Subsingleton.elim _ _
  hexagon_reverse := by intros; exact Subsingleton.elim _ _

/-- The object map of `a_g` on the rotations. -/
def rotMap (g : Z2) (Y : (dihGrading.component 1).FullSubcategory) :
    (dihGrading.component 1).FullSubcategory :=
  ⟨⟨dihConj g Y.obj.as⟩, (dihSign_conj g Y.obj.as).trans Y.property⟩

/-- The braided action of `ℤ/2` on the braided gr-category `ℤ/3` of rotations by inversion
(conjugation by a reflection of `D₃`).
See more: DGNO, On braided fusion categories I, Definition E.8.
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
def braidedAction_rotations :
    MonoidalCategory.BraidedAction Z2 (dihGrading.component 1).FullSubcategory where
  toMonoidalCategoryAction := (subThin _).action dihConj rotMap fun _ _ => rfl
  braided _ _ _ := Subsingleton.elim _ _

/-- `1 → ℤ/3 → S₃ = D₃ → ℤ/2 → 1` as an extension of `ℤ/2` by the braided gr-category `ℤ/3` with
the inversion action: `c_{x,y} : x y = (s y s⁻¹) x` for `s` the reflection over `∂x`.
See more: DGNO, On braided fusion categories I, Definition E.8 (Remark E.9(ii)).
Catalogue: qt-def-extension-of-a-group-by-a-braided-gr-category-2-group. -/
def groupExtension_dihedral3 :
    MonoidalCategory.GroupExtension dihGrading braidedAction_rotations where
  faithful g := ⟨⟨dihSection g⟩, dihSign_dihSection g⟩
  braiding X Y := Discrete.eqToIso (dih_crossed X.as Y.obj.as Y.property)
  naturality_left _ _ := Subsingleton.elim _ _
  naturality_right := by intros; exact Subsingleton.elim _ _
  hexagon_right _ _ _ := Subsingleton.elim _ _
  hexagon_left _ _ _ := Subsingleton.elim _ _
  restrict _ _ := Subsingleton.elim _ _

/-- Nondegeneracy: the action of the generator of `ℤ/2` inverts the rotation `r`. -/
theorem braidedAction_rotations_act (h : dihGrading.component 1 ⟨DihedralGroup.r 1⟩) :
    ((braidedAction_rotations.act (Multiplicative.ofAdd 1)).obj ⟨_, h⟩).obj =
      ⟨DihedralGroup.r 2⟩ := by
  change (⟨dihConj (Multiplicative.ofAdd 1) (DihedralGroup.r 1)⟩ : Discrete _) = _
  congr 1

def discreteTrivialization {D H : Type} [Category D] [MonoidalCategory D] [Group H]
    (F : MonoidalFunctor D (Discrete H)) (h : ∀ X, (F.obj X).as = 1) :
    MonoidalFunctor.Trivialization F where
  hom := { hom := { app := fun X => Discrete.eqToHom (h X)
                    naturality := by intros; exact Subsingleton.elim _ _ }
           isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }
  inv := { hom := { app := fun X => Discrete.eqToHom (h X).symm
                    naturality := by intros; exact Subsingleton.elim _ _ }
           isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }

/-- The object `(∂, α)` of `Func_{C₁}(S₃, ℤ/2)`: the sign `∂ : S₃ → ℤ/2` (pulled back from the
identity of `ℤ/2`) with its canonical trivialization on `C₁ = ℤ/3`.
See more: DGNO, On braided fusion categories I, §E.3, unnumbered.
Catalogue: qt-def-the-categories-func-c1-c-m-and-func-g-c1-c-m. -/
def trivializedFunctor_dihedral3 : dihGrading.TrivializedFunctor (Discrete Z2) :=
  ⟨dihGrading, discreteTrivialization _ fun X => X.property⟩

/-- The identity grading of `Discrete D₃`. -/
def dihIdGrading : MonoidalCategory.GradingFunctor (DihedralGroup 3) (Discrete (DihedralGroup 3)) :=
  { toFunctor := Discrete.monoidalFunctor (MonoidHom.id _) }

/-- The conjugation action `a_g(x) = g x g⁻¹` of `D₃` on `Discrete D₃`. -/
def dihConjAction : MonoidalCategoryAction (DihedralGroup 3) (Discrete (DihedralGroup 3)) :=
  (discreteThin _).action MulAut.conj (fun g X => ⟨MulAut.conj g X.as⟩) fun _ _ => rfl

/-- `Discrete S₃ = Discrete D₃`, graded by the identity, with the conjugation action and
`c_{x,y} : x y = (x y x⁻¹) x`: a weak braided `D₃`-crossed structure.
See more: DGNO, On braided fusion categories I, Definition E.17.
Catalogue: qt-def-weak-braided-g-crossed-category-structure. -/
def weakGCrossed_dihedral3 :
    MonoidalCategory.WeakBraidedGCrossedStructure dihIdGrading where
  action := dihConjAction
  braiding X Y := Discrete.eqToIso (by
    change X.as * Y.as = X.as * Y.as * X.as⁻¹ * X.as
    group)
  naturality_left _ _ := Subsingleton.elim _ _
  naturality_right := by intros; exact Subsingleton.elim _ _
  hexagon_right _ _ _ := Subsingleton.elim _ _
  hexagon_left _ _ _ := Subsingleton.elim _ _

/-- The same data is a braided `D₃`-crossed gr-category: `a_g(C_h) = C_{ghg⁻¹}` and `a_g` carries
`c_{x,y}` to `c_{gxg⁻¹, gyg⁻¹}`.
See more: DGNO, On braided fusion categories I, §E.5.2.
Catalogue: qt-def-braided-g-crossed-category-2. -/
def gCrossed_dihedral3 :
    MonoidalCategory.BraidedGCrossedStructure dihIdGrading where
  toWeakBraidedGCrossedStructure := weakGCrossed_dihedral3
  component_act _ _ := rfl
  braiding_act _ _ _ := Subsingleton.elim _ _

/-- Nondegeneracy: the crossed braiding moves `r` past `sr 0` to `r⁻¹ = r²`. -/
theorem dihConjAction_act :
    (dihConjAction.act (DihedralGroup.sr 0)).obj ⟨DihedralGroup.r 1⟩ = ⟨DihedralGroup.r 2⟩ := by
  change (⟨MulAut.conj (DihedralGroup.sr 0) (DihedralGroup.r 1)⟩ : Discrete _) = _
  congr 1

/-- `ℤ`, multiplicatively. -/
abbrev Zm : Type := Multiplicative ℤ

/-- The standard loops `l_n : S¹ → S¹ = Bℤ`, `z ↦ zⁿ`. -/
noncomputable def powLoop (n : Zm) : C(Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1) where
  toFun z := ⟨(z : ℂ) ^ Multiplicative.toAdd n, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_zpow, norm_eq_of_mem_sphere z, one_zpow])⟩
  continuous_toFun := (continuous_subtype_val.zpow₀ _ fun z =>
    Or.inl (ne_zero_of_mem_unit_sphere z)).subtype_mk _

/-- For `f : S¹ = Bℤ → ℂ` the inclusion, the disc `w ↦ w²` fills `f ∘ l₂`: an object of `C_2`.
See more: DGNO, On braided fusion categories I, §E.5.3, unnumbered.
Catalogue: qt-con-a-braided-g-crossed-gr-category-from-a-map-bg-x. -/
def diskObject_square :
    MonoidalCategory.DiskObject MonoidalCategory.ExtensionSanity.circleIncl powLoop
      (Multiplicative.ofAdd 2 : Zm) where
  toFun := ⟨fun w => (w : ℂ) ^ 2, continuous_subtype_val.pow 2⟩
  boundary z := by
    change (z : ℂ) ^ 2 = (z : ℂ) ^ (2 : ℤ)
    norm_cast

end QT.Witnesses.CategoryTheory.Monoidal.CategoricalGroup.Extension
