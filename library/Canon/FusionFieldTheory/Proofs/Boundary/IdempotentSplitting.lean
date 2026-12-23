/-
Idempotent bimodule transformations out of semisimple bimodule categories split.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingAction
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.TC.Bicategory

/-!
# Split idempotents of bimodule functors

An idempotent endomorphism of a bimodule functor between finite bimodule categories splits at
every object, and the images form a functor which inherits both lineators. When the source is
semisimple it is right exact, so it is a bimodule functor of which the idempotent is the
splitting.

* `FusionFieldTheory.Boundary.exists_splitting_of_idempotent`: the splitting.
-/

noncomputable section

open CategoryTheory Limits TensorCat TensorCat.FinBimodCat
open MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace FusionFieldTheory.Boundary

universe w v u

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k A B}

/-- **Idempotents split.** An idempotent endomorphism of a bimodule functor out of a semisimple
bimodule category is the projection to a retract. -/
theorem exists_splitting_of_idempotent [IsSemisimple M.carrier] (F : M ⟶ N) (e : F ⟶ F)
    (he : e ≫ e = e) :
    ∃ (K : M ⟶ N) (i : K ⟶ F) (q : F ⟶ K), i ≫ q = 𝟙 K ∧ q ≫ i = e := by
  have : IsLocallyFinite k M.carrier := M.isFiniteAbelian.toIsLocallyFinite
  have : IsLocallyFinite k N.carrier := N.isFiniteAbelian.toIsLocallyFinite
  have : IsIdempotentComplete N.carrier :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have : F.toFunctor.Additive := F.isRightExactLinear.1
  have : F.toFunctor.Linear k := F.isRightExactLinear.2.1
  choose K i q hiq hqi using fun m : M.carrier =>
    IsIdempotentComplete.idempotents_split (F.toFunctor.obj m) (e.1.app m)
      (congrArg (fun ν : F ⟶ F => ν.1.app m) he)
  have hie : ∀ m, i m ≫ e.1.app m = i m := fun m => by rw [← hqi, reassoc_of% (hiq m)]
  have heq : ∀ m, e.1.app m ≫ q m = q m := fun m => by
    rw [← hqi, Category.assoc, hiq, Category.comp_id]
  obtain ⟨J', hJ'⟩ : ∃ J' : ∀ {m m' : M.carrier}, (m ⟶ m') → (K m ⟶ K m'),
      ∀ {m m'} (f : m ⟶ m'), J' f = i m ≫ F.toFunctor.map f ≫ q m' :=
    ⟨fun {m m'} f => i m ≫ F.toFunctor.map f ≫ q m', fun _ => rfl⟩
  let J : M.carrier ⥤ N.carrier :=
    { obj := K
      map := J'
      map_id := fun m => by rw [hJ']; simp [hiq]
      map_comp := fun {a b c} f g => by
        simp only [hJ', Category.assoc]
        rw [reassoc_of% (hqi b), ← e.1.naturality_assoc, heq, Functor.map_comp, Category.assoc] }
  have hmap : ∀ {m m'} (f : m ⟶ m'), J.map f ≫ i m' = i m ≫ F.toFunctor.map f := fun {m m'} f => by
    change J' f ≫ i m' = _
    rw [hJ', Category.assoc, Category.assoc, hqi, e.1.naturality, reassoc_of% (hie m)]
  obtain ⟨dl, hl⟩ : ∃ dl : ∀ (a : A.carrier) (m : M.carrier), J.obj (a ⊙ₗ m) ≅ a ⊙ₗ J.obj m,
    ∀ (a : A.carrier) (m : M.carrier),
      (dl a m).hom ≫ a ⊴ₗ i m = i (a ⊙ₗ m) ≫ δₗ F.toFunctor a m := by
    refine ⟨fun a m =>
    { hom := i (a ⊙ₗ m) ≫ δₗ F.toFunctor a m ≫ a ⊴ₗ q m
      inv := a ⊴ₗ i m ≫ μₗ F.toFunctor a m ≫ q (a ⊙ₗ m)
      hom_inv_id := by
        simp only [Category.assoc]
        rw [← MonoidalLeftAction.actionHomRight_comp_assoc, hqi, reassoc_of% (e.2.1 a m),
          Functor.LeftLinear.δₗ_comp_μₗ_assoc, reassoc_of% (hie (a ⊙ₗ m)), hiq]
      inv_hom_id := by
        simp only [Category.assoc]
        rw [reassoc_of% (hqi (a ⊙ₗ m)), ← reassoc_of% (e.2.1 a m),
          Functor.LeftLinear.μₗ_comp_δₗ_assoc, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalLeftAction.actionHomRight_comp,
          heq, hiq, MonoidalLeftAction.actionHomRight_id] }, fun a m => by
    change (i (a ⊙ₗ m) ≫ δₗ F.toFunctor a m ≫ a ⊴ₗ q m) ≫ a ⊴ₗ i m = _
    rw [Category.assoc, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, hqi, e.2.1 a m,
      reassoc_of% (hie (a ⊙ₗ m))]⟩
  obtain ⟨dr, hr⟩ : ∃ dr : ∀ (m : M.carrier) (b : B.carrier), J.obj (m ⊙ᵣ b) ≅ J.obj m ⊙ᵣ b,
    ∀ (m : M.carrier) (b : B.carrier),
      (dr m b).hom ≫ i m ⊵ᵣ b = i (m ⊙ᵣ b) ≫ δᵣ F.toFunctor m b := by
    refine ⟨fun m b =>
    { hom := i (m ⊙ᵣ b) ≫ δᵣ F.toFunctor m b ≫ q m ⊵ᵣ b
      inv := i m ⊵ᵣ b ≫ μᵣ F.toFunctor m b ≫ q (m ⊙ᵣ b)
      hom_inv_id := by
        simp only [Category.assoc]
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hqi, reassoc_of% (e.2.2 m b),
          Functor.RightLinear.δᵣ_comp_μᵣ_assoc, reassoc_of% (hie (m ⊙ᵣ b)), hiq]
      inv_hom_id := by
        simp only [Category.assoc]
        rw [reassoc_of% (hqi (m ⊙ᵣ b)), ← reassoc_of% (e.2.2 m b),
          Functor.RightLinear.μᵣ_comp_δᵣ_assoc, ← MonoidalRightAction.comp_actionHomLeft,
            ← MonoidalRightAction.comp_actionHomLeft,
          heq, hiq, MonoidalRightAction.id_actionHomLeft] }, fun m b => by
    change (i (m ⊙ᵣ b) ≫ δᵣ F.toFunctor m b ≫ q m ⊵ᵣ b) ≫ i m ⊵ᵣ b = _
    rw [Category.assoc, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, hqi, e.2.2 m b,
      reassoc_of% (hie (m ⊙ᵣ b))]⟩
  have : ∀ m, IsSplitMono (i m) := fun m => ⟨⟨⟨q m, hiq m⟩⟩⟩
  have : ∀ (a : A.carrier) m, Mono (a ⊴ₗ i m) := fun a m =>
    (⟨⟨⟨a ⊴ₗ q m, by rw [← MonoidalLeftAction.actionHomRight_comp, hiq,
      MonoidalLeftAction.actionHomRight_id]⟩⟩⟩ :
      IsSplitMono (a ⊴ₗ i m)).mono
  have : ∀ (b : B.carrier) m, Mono (i m ⊵ᵣ b) := fun b m =>
    (⟨⟨⟨q m ⊵ᵣ b, by rw [← MonoidalRightAction.comp_actionHomLeft, hiq,
      MonoidalRightAction.id_actionHomLeft]⟩⟩⟩ :
      IsSplitMono (i m ⊵ᵣ b)).mono
  let lJ : J.LeftLinear A.carrier := TensorCat.leftLinearOfLineator J dl
    (fun {a a'} f m => by
      rw [← cancel_mono (a' ⊴ₗ i m), Category.assoc, Category.assoc, hl, reassoc_of% (hmap _),
        δₗ_naturality_left, ← MonoidalLeftAction.action_exchange, reassoc_of% (hl a m)])
    (fun a {m m'} f => by
      rw [← cancel_mono (a ⊴ₗ i m'), Category.assoc, Category.assoc, hl, reassoc_of% (hmap _),
        δₗ_naturality_right, ← MonoidalLeftAction.actionHomRight_comp, hmap,
          MonoidalLeftAction.actionHomRight_comp,
        reassoc_of% (hl a m)])
    (fun a a' m => by
      have : Mono (a ⊴ₗ a' ⊴ₗ i m) := (⟨⟨⟨a ⊴ₗ a' ⊴ₗ q m, by
        rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp, hiq,
          MonoidalLeftAction.actionHomRight_id, MonoidalLeftAction.actionHomRight_id]⟩⟩⟩ :
        IsSplitMono (a ⊴ₗ a' ⊴ₗ i m)).mono
      rw [← cancel_mono (a ⊴ₗ a' ⊴ₗ i m)]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp, hl, MonoidalLeftAction.actionHomRight_comp,
        reassoc_of% (hl a (a' ⊙ₗ m)),
        reassoc_of% (hmap _), ← δₗ_associativity, ← reassoc_of% (hl (a ⊗ a') m)]
      simp)
    fun m => by
      have h := MonoidalLeftAction.actionUnitIso_hom_naturality (C := A.carrier) (i m)
      rw [← cancel_mono (i m), Category.assoc, hmap]
      refine (congrArg ((dl _ m).hom ≫ ·) h).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hl _ m))).trans ?_
      rw [Category.assoc, δₗ_unitality_hom]
  let rJ : J.RightLinear B.carrier := TensorCat.rightLinearOfLineator J dr
    (fun m {b b'} f => by
      rw [← cancel_mono (i m ⊵ᵣ b'), Category.assoc, Category.assoc, hr, reassoc_of% (hmap _),
        δᵣ_naturality_right, MonoidalRightAction.action_exchange, reassoc_of% (hr m b)])
    (fun {m m'} f b => by
      rw [← cancel_mono (i m' ⊵ᵣ b), Category.assoc, Category.assoc, hr, reassoc_of% (hmap _),
        δᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft, hmap,
          MonoidalRightAction.comp_actionHomLeft,
        reassoc_of% (hr m b)])
    (fun m b b' => by
      have : Mono ((i m ⊵ᵣ b) ⊵ᵣ b') := (⟨⟨⟨(q m ⊵ᵣ b) ⊵ᵣ b', by
        rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft, hiq,
          MonoidalRightAction.id_actionHomLeft, MonoidalRightAction.id_actionHomLeft]⟩⟩⟩ :
        IsSplitMono ((i m ⊵ᵣ b) ⊵ᵣ b')).mono
      rw [← cancel_mono ((i m ⊵ᵣ b) ⊵ᵣ b')]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft, hr, MonoidalRightAction.comp_actionHomLeft,
        reassoc_of% (hr (m ⊙ᵣ b) b'),
        reassoc_of% (hmap _), ← δᵣ_associativity, ← reassoc_of% (hr m (b ⊗ b'))]
      simp
      rfl)
    fun m => by
      have h := MonoidalRightAction.actionUnitIso_hom_naturality (C := B.carrier) (i m)
      rw [← cancel_mono (i m), Category.assoc, hmap]
      refine (congrArg ((dr m _).hom ≫ ·) h).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hr m _))).trans ?_
      rw [Category.assoc, δᵣ_unitality_hom]
  have : J.Additive := ⟨fun {m m' f g} => by
    change J' (f + g) = J' f + J' g
    simp [hJ', F.toFunctor.map_add]⟩
  have hJ : IsRightExactLinear k J := ⟨inferInstance, ⟨fun {m m'} f r => by
    change J' (r • f) = r • J' f
    simp [hJ', F.toFunctor.map_smul]⟩,
      TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k J⟩
  let L : M ⟶ N := ⟨J, hJ, fun a m b => by
    have hm : Mono (a ⊴ₗ i m ⊵ᵣ b) :=
      (⟨⟨⟨a ⊴ₗ q m ⊵ᵣ b, by rw [← MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalRightAction.comp_actionHomLeft, hiq,
        MonoidalRightAction.id_actionHomLeft,
          MonoidalLeftAction.actionHomRight_id]⟩⟩⟩ : IsSplitMono (a ⊴ₗ i m ⊵ᵣ b)).mono
    change J.map _ ≫ (dl a (m ⊙ᵣ b)).hom ≫ a ⊴ₗ (dr m b).hom =
      (dr (a ⊙ₗ m) b).hom ≫ (dl a m).hom ⊵ᵣ b ≫ _
    rw [← cancel_mono (a ⊴ₗ i m ⊵ᵣ b)]
    simp only [Category.assoc]
    rw [← MonoidalLeftAction.actionHomRight_comp, hr, MonoidalLeftAction.actionHomRight_comp,
      reassoc_of% (hl a (m ⊙ᵣ b)),
      reassoc_of% (hmap _), F.middle, ← BimoduleCategory.middle_natural,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, hl,
        MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% (hr (a ⊙ₗ m) b)]⟩
  refine ⟨L, ⟨{ app := i, naturality := fun m m' f => hmap f }, fun a m => hl a m,
      fun m b => hr m b⟩,
    ⟨{ app := q, naturality := fun m m' f => ?_ }, fun a m => ?_, fun m b => ?_⟩,
    BimoduleFunctor.hom_ext (NatTrans.ext (funext hiq)),
    BimoduleFunctor.hom_ext (NatTrans.ext (funext hqi))⟩
  · rw [← cancel_mono (i m'), Category.assoc, Category.assoc]
    change F.toFunctor.map f ≫ q m' ≫ i m' = q m ≫ J.map f ≫ i m'
    rw [hmap, hqi, reassoc_of% (hqi m), e.1.naturality]
  · change δₗ F.toFunctor a m ≫ a ⊴ₗ q m = q (a ⊙ₗ m) ≫ (dl a m).hom
    rw [← cancel_mono (a ⊴ₗ i m), Category.assoc, Category.assoc, hl,
      ← MonoidalLeftAction.actionHomRight_comp,
      hqi, reassoc_of% (hqi (a ⊙ₗ m)), e.2.1]
  · change δᵣ F.toFunctor m b ≫ q m ⊵ᵣ b = q (m ⊙ᵣ b) ≫ (dr m b).hom
    rw [← cancel_mono (i m ⊵ᵣ b), Category.assoc, Category.assoc, hr,
      ← MonoidalRightAction.comp_actionHomLeft,
      hqi, reassoc_of% (hqi (m ⊙ᵣ b)), e.2.2]

end FusionFieldTheory.Boundary
