/-
The bicategory of paragraphs up to shifts, its tensor product and its structure equivalences.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Pushed

/-!
# Bicategory, tensor and equivalence laws of the shifts

A law without variable cells holds for shifts as it holds for values, since its sides are rigid.  A
law with variable cells holds by pushing both sides to their variables and using the law of `N`.

* `BordismPresentation.Signature.laws₁_sameShifts`, `laws₂_sameShifts`, `laws₃_sameShifts`: the
  first three layers of laws of an admissible congruence.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar Set SymmetricMonoidalComputad SymmetricMonoidalPresentation

attribute [local implicit_reducible] Cells Carrier

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}
  {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))} (hL : IsLoopFamily φ L)
include hL

/-- The classes of paragraphs with the same shifts form a bicategory. -/
theorem laws₁_sameShifts : Laws₁ (sameShifts φ L) := by
  have k := φ.laws₁_ker
  refine ⟨isCongruence_sameShifts φ L, ⟨?_, ?_,
    fun _ _ _ _ f g h => ⟨sound_of_rigid (k.snd.1.2.2.1 f g h).1 ?_ ?_,
      sound_of_rigid (k.snd.1.2.2.1 f g h).2 ?_ ?_⟩,
    fun _ _ f => ⟨⟨sound_of_rigid (k.snd.1.2.2.2.1 f).1.1 ?_ ?_,
      sound_of_rigid (k.snd.1.2.2.2.1 f).1.2 ?_ ?_⟩,
      sound_of_rigid (k.snd.1.2.2.2.1 f).2.1 ?_ ?_, sound_of_rigid (k.snd.1.2.2.2.1 f).2.2 ?_ ?_⟩,
    fun _ _ _ f g => ⟨sound_of_rigid (k.snd.1.2.2.2.2.1 f g).1 ?_ ?_,
      sound_of_rigid (k.snd.1.2.2.2.2.1 f g).2 ?_ ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ _ _ f g h i =>
      sound_of_rigid (k.snd.1.2.2.2.2.2.2.2.2.2.2.2.2.1 f g h i) ?_ ?_,
    fun _ _ _ f g => sound_of_rigid (k.snd.1.2.2.2.2.2.2.2.2.2.2.2.2.2 f g) ?_ ?_⟩,
    fun _ _ _ _ x => ⟨sound_of_rigid (k.snd.2.1 x).1 ?_ ?_,
      sound_of_rigid (k.snd.2.1 x).2 ?_ ?_⟩, ?_⟩
  any_goals
    (repeat' first
    | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
    | apply IsRigid.tensor | apply IsRigid.append hL); done
  on_goal 1 =>
    rintro _ _ _ _ ⟨p⟩
    refine ⟨Quot.sound ?_, Quot.sound ?_⟩
    all_goals apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    · exact image2_singleton_left.trans ((image_congr' fun v => Category.id_comp v).trans
        (image_id' _))
    · exact image2_singleton_right.trans ((image_congr' fun v => Category.comp_id v).trans
        (image_id' _))
  on_goal 1 =>
    rintro _ _ _ _ _ _ ⟨p⟩ ⟨q⟩ ⟨t⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    exact image2_assoc fun _ _ _ => Category.assoc _ _ _
  on_goal 1 =>
    rintro _ _ _ f _ _ _ ⟨p⟩ ⟨q⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    exact image_image2_distrib fun v w => Bicategory.whiskerLeft_comp _ v w
  on_goal 1 =>
    rintro _ _ _ _ _ _ ⟨p⟩ ⟨q⟩ i
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    exact image_image2_distrib fun v w => Bicategory.comp_whiskerRight v w _
  on_goal 1 =>
    rintro _ _ _ _ ⟨p⟩
    refine ⟨Quot.sound ?_, Quot.sound ?_⟩
    all_goals apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    all_goals rw [image2_singleton_left, image2_singleton_right, image_image]
    · exact image_congr' fun v => Bicategory.id_whiskerLeft v
    · exact image_congr' fun v => Bicategory.whiskerRight_id v
  on_goal 1 =>
    rintro _ _ _ _ f g _ _ ⟨p⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    rw [image2_singleton_left, image2_singleton_right]
    refine Eq.trans ?_
      ((image_image _ _ _).trans ((image_image _ _ _).trans (image_image _ _ _))).symm
    exact image_congr' fun v => Bicategory.comp_whiskerLeft _ _ v
  on_goal 1 =>
    rintro _ _ _ _ _ _ ⟨p⟩ g i
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    rw [image2_singleton_left, image2_singleton_right]
    refine Eq.trans ?_
      ((image_image _ _ _).trans ((image_image _ _ _).trans (image_image _ _ _))).symm
    exact image_congr' fun v => Bicategory.whiskerRight_comp v _ _
  on_goal 1 =>
    rintro _ _ _ _ f _ _ ⟨p⟩ i
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    rw [image2_singleton_left, image2_singleton_right]
    refine Eq.trans ?_
      ((image_image _ _ _).trans ((image_image _ _ _).trans (image_image _ _ _))).symm
    refine (image_image _ _ _).trans ?_
    exact image_congr' fun v => Bicategory.whisker_assoc _ v _
  on_goal 1 =>
    rintro _ _ _ _ _ _ _ ⟨p⟩ ⟨q⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    refine (image2_image_left _ _).trans ((image2_image_right _ _).trans ?_)
    refine ((image2_swap _ _ _).trans ?_).trans
      ((image2_image_left _ _).trans (image2_image_right _ _)).symm
    exact image2_congr' fun v w => Bicategory.whisker_exchange v w
  on_goal 1 =>
    rintro _ _ _ _ _ _ _ ⟨p⟩ ⟨q⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    exact (image2_image_left _ _).trans ((image2_image_right _ _).trans (image2_swap _ _ _))

/-- The tensor product is a homomorphism of this bicategory. -/
theorem laws₂_sameShifts (h₁ : Laws₁ (sameShifts φ L)) : Laws₂ h₁ := by
  have k := φ.laws₂_ker φ.laws₁_ker
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ f
    refine sound_of_rigid (k.1 f) ?_ ?_
    all_goals repeat' first
      | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
      | apply IsRigid.tensor
  · rintro _ _ _ _ _ ⟨⟨p⟩, ⟨p'⟩⟩ ⟨⟨q⟩, ⟨q'⟩⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    exact image2_image2_image2_comm fun v w v' w' => tensorMap₂_comp _ v w v' w'
  · rintro _ _ _ f _ _ ⟨⟨p⟩, ⟨p'⟩⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    refine (image2_image_left _ _).trans ((image2_image_right _ _).trans ?_)
    refine Eq.trans ?_ ((image2_between _ _ _).trans
      ((image_image _ _ _).trans (image_image2 _ _))).symm
    exact image2_congr' fun v v' => tensorMap₂_whiskerLeft _ _ _ v v'
  · rintro _ _ _ _ _ ⟨⟨p⟩, ⟨p'⟩⟩ g
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | exact (isRigid_sym hL _).isPushed | exact (isRigid_symInv hL _).isPushed
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    refine (image2_image_left _ _).trans ((image2_image_right _ _).trans ?_)
    refine Eq.trans ?_ ((image2_between _ _ _).trans
      ((image_image _ _ _).trans (image_image2 _ _))).symm
    exact image2_congr' fun v v' => tensorMap₂_whiskerRight _ v v' _ _
  · intro _ _ _ _ f g h
    refine sound_of_rigid (k.2.2.2.2.1 f g h) ?_ ?_
    all_goals repeat' first
      | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
      | apply IsRigid.tensor | apply IsRigid.append hL
  · intro _ _ f
    refine sound_of_rigid (k.2.2.2.2.2.1 f) ?_ ?_
    all_goals repeat' first
      | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
      | apply IsRigid.tensor | apply IsRigid.append hL
  · intro _ _ f
    refine sound_of_rigid (k.2.2.2.2.2.2 f) ?_ ?_
    all_goals repeat' first
      | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
      | apply IsRigid.tensor | apply IsRigid.append hL

/-- The associator symbols form an adjoint equivalence among the classes with the same shifts. -/
theorem laws₃_sameShifts_assoc
    {h₁ : Laws₁ (sameShifts φ L)} (h₂ : Laws₂ h₁) :
    SymbolEquivLaws (F := tensorLeftAssoc (tensor h₂))
      (K := tensorRightAssoc (tensor h₂)) (fun X => BinaryWord₁.Symbol.assoc X.1.1 X.1.2 X.2)
      (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.assocNat f.1.1 f.1.2 f.2))) := by
  obtain ⟨w₁, w₂, k, -⟩ := φ.isAdmissible_ker
  refine ⟨⟨?_, fun a => sound_of_rigid (k.1.1.2.1 a) ?_ ?_,
      fun _ _ _ f g => sound_of_rigid (k.1.1.2.2 f g) ?_ ?_⟩,
    ⟨?_, fun a => sound_of_rigid (k.1.2.1.2.1 a) ?_ ?_,
      fun _ _ _ f g => sound_of_rigid (k.1.2.1.2.2 f g) ?_ ?_⟩,
    fun _ _ f => sound_of_rigid (k.1.2.2.1 f) ?_ ?_,
    fun _ _ f => sound_of_rigid (k.1.2.2.2.1 f) ?_ ?_,
    fun a => Iso.ext (sound_of_rigid (congrArg Iso.hom (k.1.2.2.2.2 a)) ?_ ?_)⟩
  any_goals
    (repeat' first
    | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
    | apply IsRigid.tensor | apply IsRigid.append hL); done
  all_goals
    rintro X Y F G ⟨⟨⟨p⟩, ⟨p'⟩⟩, ⟨p''⟩⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | (refine IsRigid.isPushed ?_; repeat' first
   | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
   | apply IsRigid.tensor | apply IsRigid.append hL
           done)
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    refine ((image2_singleton_right.trans (image_image _ _ _))).trans
      (Eq.trans ?_ (image2_singleton_left.trans (image_image _ _ _)).symm)
    refine (image_image2 _ _).trans (Eq.trans ?_ (image_image2 _ _).symm)
  · exact image2_assoc fun v v' v'' => assocNat_natural N v v' v''
  · refine (image2_assoc fun v v' v'' => ?_).symm
    have eG := congrArg Iso.hom (Model.kerValIso_assocInvNat (φ := φ) (h₃ := k)
      G.1.1 G.1.2 G.2)
    have eF := congrArg Iso.hom (Model.kerValIso_assocInvNat (φ := φ) (h₃ := k)
      F.1.1 F.1.2 F.2)
    exact (((congrArg (_ ≫ ·) eG).trans (assocInvNat_natural N v v' v'')).trans
      (congrArg (· ≫ _) eF).symm).symm

/-- The left unitor symbols form an adjoint equivalence among these classes. -/
theorem laws₃_sameShifts_leftUnitor {h₁ : Laws₁ (sameShifts φ L)} (h₂ : Laws₂ h₁) :
    SymbolEquivLaws (F := (Prod.sectR (B := Carrier (sameShifts φ L) h₁) .unit
          (Carrier (sameShifts φ L) h₁)).toPseudofunctor.comp (tensor h₂))
      (K := Pseudofunctor.id (Carrier (sameShifts φ L) h₁))
      (fun a => BinaryWord₁.Symbol.leftUnitor a)
      (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.leftUnitNat f))) := by
  obtain ⟨w₁, w₂, k, -⟩ := φ.isAdmissible_ker
  refine ⟨⟨?_, fun a => sound_of_rigid (k.2.1.1.2.1 a) ?_ ?_,
      fun _ _ _ f g => sound_of_rigid (k.2.1.1.2.2 f g) ?_ ?_⟩,
    ⟨?_, fun a => sound_of_rigid (k.2.1.2.1.2.1 a) ?_ ?_,
      fun _ _ _ f g => sound_of_rigid (k.2.1.2.1.2.2 f g) ?_ ?_⟩,
    fun _ _ f => sound_of_rigid (k.2.1.2.2.1 f) ?_ ?_,
    fun _ _ f => sound_of_rigid (k.2.1.2.2.2.1 f) ?_ ?_,
    fun a => Iso.ext (sound_of_rigid (congrArg Iso.hom (k.2.1.2.2.2.2 a)) ?_ ?_)⟩
  any_goals
    (repeat' first
    | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
    | apply IsRigid.tensor | apply IsRigid.append hL); done
  all_goals
    rintro a b f g ⟨p⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | (refine IsRigid.isPushed ?_; repeat' first
   | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
   | apply IsRigid.tensor | apply IsRigid.append hL
           done)
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
  · refine ((image2_singleton_right.trans (image_image _ _ _))).trans
      (Eq.trans ?_ (image2_singleton_left.trans (image_image _ _ _)).symm)
    refine (congrArg (image _) image2_singleton_left).trans ((image_image _ _ _).trans ?_)
    exact image_congr' fun v =>
      N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality (a := φ.word a) (b := φ.word b)
        (f := φ.sentence f) (g := φ.sentence g) v
  · refine ((image2_singleton_right.trans (image_image _ _ _))).trans
      (Eq.trans ?_ (image2_singleton_left.trans (image_image _ _ _)).symm)
    refine Eq.trans ?_ ((congrArg (image _) image2_singleton_left).trans (image_image _ _ _)).symm
    refine image_congr' fun v => ?_
    have eG := congrArg Iso.hom ((Model.kerValIso_mateNat (φ := φ) (h₁ := w₁)
      (F := (Prod.sectR (B := Carrier φ.ker w₁) .unit (Carrier φ.ker w₁)).toPseudofunctor.comp
        (tensor w₂))
      (K := Pseudofunctor.id (Carrier φ.ker w₁))
      (fun _ _ f => Iso.symm (symIso w₁ (BinaryWord₂.Symbol.leftUnitNat f)))
      (fun X => symIso w₁ (.unit (BinaryWord₁.Symbol.leftUnitor X)))
      (fun X => symIso w₁ (.counit (BinaryWord₁.Symbol.leftUnitor X))) g).trans
        (N.monoidal.tensorUnit.leftUnitor.inv_naturality_eq_mateNatIso (φ.sentence g)).symm)
    have eF := congrArg Iso.hom ((Model.kerValIso_mateNat (φ := φ) (h₁ := w₁)
      (F := (Prod.sectR (B := Carrier φ.ker w₁) .unit (Carrier φ.ker w₁)).toPseudofunctor.comp
        (tensor w₂))
      (K := Pseudofunctor.id (Carrier φ.ker w₁))
      (fun _ _ f => Iso.symm (symIso w₁ (BinaryWord₂.Symbol.leftUnitNat f)))
      (fun X => symIso w₁ (.unit (BinaryWord₁.Symbol.leftUnitor X)))
      (fun X => symIso w₁ (.counit (BinaryWord₁.Symbol.leftUnitor X))) f).trans
        (N.monoidal.tensorUnit.leftUnitor.inv_naturality_eq_mateNatIso (φ.sentence f)).symm)
    exact ((congrArg (_ ≫ ·) eG).trans
      (N.monoidal.tensorUnit.leftUnitor.inv.naturality_naturality v)).trans
      (congrArg (· ≫ _) eF).symm


/-- The right unitor symbols form an adjoint equivalence among these classes. -/
theorem laws₃_sameShifts_rightUnitor {h₁ : Laws₁ (sameShifts φ L)} (h₂ : Laws₂ h₁) :
    SymbolEquivLaws (F := Pseudofunctor.id (Carrier (sameShifts φ L) h₁))
      (K := (Prod.sectL (Carrier (sameShifts φ L) h₁)
          (C := Carrier (sameShifts φ L) h₁) .unit).toPseudofunctor.comp (tensor h₂))
      (fun a => BinaryWord₁.Symbol.rightUnitor a)
      (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.rightUnitNat f))) := by
  obtain ⟨w₁, w₂, k, -⟩ := φ.isAdmissible_ker
  refine ⟨⟨?_, fun a => sound_of_rigid (k.2.2.1.1.2.1 a) ?_ ?_,
      fun _ _ _ f g => sound_of_rigid (k.2.2.1.1.2.2 f g) ?_ ?_⟩,
    ⟨?_, fun a => sound_of_rigid (k.2.2.1.2.1.2.1 a) ?_ ?_,
      fun _ _ _ f g => sound_of_rigid (k.2.2.1.2.1.2.2 f g) ?_ ?_⟩,
    fun _ _ f => sound_of_rigid (k.2.2.1.2.2.1 f) ?_ ?_,
    fun _ _ f => sound_of_rigid (k.2.2.1.2.2.2.1 f) ?_ ?_,
    fun a => Iso.ext (sound_of_rigid (congrArg Iso.hom (k.2.2.1.2.2.2.2 a)) ?_ ?_)⟩
  any_goals
    (repeat' first
    | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
    | apply IsRigid.tensor | apply IsRigid.append hL); done
  all_goals
    rintro a b f g ⟨p⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | (refine IsRigid.isPushed ?_; repeat' first
   | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
   | apply IsRigid.tensor | apply IsRigid.append hL
           done)
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
  · refine ((image2_singleton_right.trans (image_image _ _ _))).trans
      (Eq.trans ?_ (image2_singleton_left.trans (image_image _ _ _)).symm)
    refine Eq.trans ?_ ((congrArg (image _) image2_singleton_right).trans (image_image _ _ _)).symm
    exact image_congr' fun v =>
      N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality (a := φ.word a) (b := φ.word b)
        (f := φ.sentence f) (g := φ.sentence g) v
  · refine ((image2_singleton_right.trans (image_image _ _ _))).trans
      (Eq.trans ?_ (image2_singleton_left.trans (image_image _ _ _)).symm)
    refine (congrArg (image _) image2_singleton_right).trans ((image_image _ _ _).trans ?_)
    refine image_congr' fun v => ?_
    have eG := congrArg Iso.hom (Model.kerValIso_rNat (φ := φ) (h₃ := k) g)
    have eF := congrArg Iso.hom (Model.kerValIso_rNat (φ := φ) (h₃ := k) f)
    exact ((congrArg (_ ≫ ·) eG).trans
      (N.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality v)).trans
      (congrArg (· ≫ _) eF).symm


/-- The braiding symbols form an adjoint equivalence among these classes. -/
theorem laws₃_sameShifts_braid {h₁ : Laws₁ (sameShifts φ L)} (h₂ : Laws₂ h₁) :
    SymbolEquivLaws (F := tensor h₂)
      (K := (Bicategory.Prod.swap (Carrier (sameShifts φ L) h₁)
          (Carrier (sameShifts φ L) h₁)).toPseudofunctor.comp (tensor h₂))
      (fun X => BinaryWord₁.Symbol.braid X.1 X.2)
      (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.braidNat f.1 f.2))) := by
  obtain ⟨w₁, w₂, k, -⟩ := φ.isAdmissible_ker
  refine ⟨⟨?_, fun a => sound_of_rigid (k.2.2.2.1.1.2.1 a) ?_ ?_,
      fun _ _ _ f g => sound_of_rigid (k.2.2.2.1.1.2.2 f g) ?_ ?_⟩,
    ⟨?_, fun a => sound_of_rigid (k.2.2.2.1.2.1.2.1 a) ?_ ?_,
      fun _ _ _ f g => sound_of_rigid (k.2.2.2.1.2.1.2.2 f g) ?_ ?_⟩,
    fun _ _ f => sound_of_rigid (k.2.2.2.1.2.2.1 f) ?_ ?_,
    fun _ _ f => sound_of_rigid (k.2.2.2.1.2.2.2.1 f) ?_ ?_,
    fun a => Iso.ext (sound_of_rigid (congrArg Iso.hom (k.2.2.2.1.2.2.2.2 a)) ?_ ?_)⟩
  any_goals
    (repeat' first
    | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
    | apply IsRigid.tensor | apply IsRigid.append hL); done
  all_goals
    rintro a b f g ⟨⟨p⟩, ⟨p'⟩⟩
    apply Quot.sound
    apply sameShifts_of_isPushed
    all_goals
      try (repeat' first
        | (refine IsRigid.isPushed ?_; repeat' first
   | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
   | apply IsRigid.tensor | apply IsRigid.append hL
           done)
        | apply IsPushed.whiskerLeft hL
        | apply IsPushed.whiskerRight hL | apply IsPushed.hcomp
        | apply IsPushed.tensor | apply IsPushed.append hL
        | exact isPushed_self hL _); done
    refine ((image2_singleton_right.trans (image_image _ _ _))).trans
      (Eq.trans ?_ (image2_singleton_left.trans (image_image _ _ _)).symm)
    refine (image_image2 _ _).trans (Eq.trans ?_ (image_image2 _ _).symm)
    refine Eq.trans ?_ (image2_swap _ _ _).symm
  · exact image2_congr' fun v v' => bNat_natural N v v'
  · refine image2_congr' fun v v' => ?_
    have eG := congrArg Iso.hom (Model.kerValIso_bInvNat (φ := φ) (h₃ := k) g.1 g.2)
    have eF := congrArg Iso.hom (Model.kerValIso_bInvNat (φ := φ) (h₃ := k) f.1 f.2)
    exact ((congrArg (_ ≫ ·) eG).trans (bInvNat_natural N v' v)).trans
      (congrArg (· ≫ _) eF).symm


theorem laws₃_sameShifts
    {h₁ : Laws₁ (sameShifts φ L)} (h₂ : Laws₂ h₁) : Laws₃ h₂ := by
  obtain ⟨w₁, w₂, k, -⟩ := φ.isAdmissible_ker
  refine ⟨laws₃_sameShifts_assoc hL h₂, laws₃_sameShifts_leftUnitor hL h₂,
    laws₃_sameShifts_rightUnitor hL h₂, laws₃_sameShifts_braid hL h₂,
    fun (a : FreeMonoidalCategory P.gen₀) =>
      Iso.ext (sound_of_rigid (congrArg Iso.hom (k.2.2.2.2 a)) ?_ ?_)⟩
  all_goals repeat' first
    | exact isRigid_sym hL _ | exact isRigid_symInv hL _ | apply IsRigid.hcomp
    | apply IsRigid.tensor | apply IsRigid.append hL

end BordismPresentation.Signature
