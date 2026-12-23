import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.Proofs.TensorRestriction

/-!
# Colimit preserving functors as an exponential

For a cocomplete `D`, composing with evaluation identifies the space of colimit preserving
functors from `A` to `Fun^L(C, D)` with the space of functors `C × A ⟶ D` that preserve colimits
in each variable: currying identifies the two quasicategories, and so their cores.

See more: Lurie, *Higher algebra*, Remark 4.8.1.6 and Remark 4.8.1.18.

## Main results

* `InfinityCat.exists_isHomotopyEquivalence_exponential`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- An isomorphism of full parts that is a restriction of an isomorphism restricts to cores. -/
theorem exists_iso_core_inf {X Y : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)} (f : X ⟶ Y)
    (e : (fullSubcomplex X P : SSet.{u}) ≅ (fullSubcomplex Y Q : SSet.{u}))
    (he : e.hom ≫ (fullSubcomplex Y Q).ι = (fullSubcomplex X P).ι ≫ f) :
    ∃ Φ : ((core X ⊓ fullSubcomplex X P : Subcomplex _) : SSet.{u}) ≅
        ((core Y ⊓ fullSubcomplex Y Q : Subcomplex _) : SSet.{u}),
      Φ.hom ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ f := by
  let a : ((core X ⊓ fullSubcomplex X P : Subcomplex _) : SSet.{u}) ⟶
      (fullSubcomplex X P : SSet.{u}) := Subcomplex.homOfLE inf_le_right
  let b : ((core Y ⊓ fullSubcomplex Y Q : Subcomplex _) : SSet.{u}) ⟶
      (fullSubcomplex Y Q : SSet.{u}) := Subcomplex.homOfLE inf_le_right
  have key : ∀ {X Y : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}
      (g : (fullSubcomplex X P : SSet.{u}) ⟶ (fullSubcomplex Y Q : SSet.{u})),
      Subcomplex.range ((Subcomplex.homOfLE inf_le_right :
        ((core X ⊓ fullSubcomplex X P : Subcomplex _) : SSet.{u}) ⟶
          (fullSubcomplex X P : SSet.{u})) ≫ g ≫ (fullSubcomplex Y Q).ι) ≤
        core Y ⊓ fullSubcomplex Y Q := by
    intro X Y P Q g
    rintro d _ ⟨x, rfl⟩
    refine ⟨fun k => ?_, (g.app d ⟨x.1, x.2.2⟩).2⟩
    let y : (fullSubcomplex X P : SSet.{u}).obj d := ⟨x.1, x.2.2⟩
    have n : (g ≫ (fullSubcomplex Y Q).ι).app (op ⦋1⦌) ((fullSubcomplex X P : SSet.{u}).map k.op y)
        = Y.map k.op ((g ≫ (fullSubcomplex Y Q).ι).app d y) :=
      NatTrans.naturality_apply (g ≫ (fullSubcomplex Y Q).ι) k.op y
    have h := (isInvertibleEdge_fullSubcomplex
      ((fullSubcomplex X P : SSet.{u}).map k.op y) (x.2.1 k)).map (g ≫ (fullSubcomplex Y Q).ι)
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' ((g ≫ (fullSubcomplex Y Q).ι).app (op ⦋1⦌)
      ((fullSubcomplex X P : SSet.{u}).map k.op y))) n
      (isInvertibleEdge_of_edge_eq (f := (Edge.mk' ((fullSubcomplex X P : SSet.{u}).map k.op y)).map
        (g ≫ (fullSubcomplex Y Q).ι)) rfl h)
  refine ⟨⟨Subcomplex.lift _ (key e.hom), Subcomplex.lift _ (key e.inv), ?_, ?_⟩, ?_⟩
  · ext d x
    exact Subtype.ext (congrArg Subtype.val
      (congrArg (fun g => g.app d (a.app d x)) e.hom_inv_id) :)
  · ext d x
    exact Subtype.ext (congrArg Subtype.val
      (congrArg (fun g => g.app d (b.app d x)) e.inv_hom_id) :)
  · change a ≫ e.hom ≫ (fullSubcomplex Y Q).ι = _
    rw [he, ← Category.assoc]
    rfl

variable {A C D : SSet.{u}}

/-- Composing with the two evaluations is uncurrying, with the variables exchanged. -/
theorem curryFunctors_comp_evaluation :
    (MonoidalClosed.pre (lift (snd A C) (fst A C))).app D ≫ curryFunctors A C D ≫
      MonoidalClosed.curry ((α_ C A _).hom ≫ (C ◁ (ihom.ev A).app _) ≫ (ihom.ev C).app D) =
        𝟙 _ := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq, uncurry_uncurry_comp_curryFunctors,
    MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
  ext m ⟨⟨c, a⟩, G⟩
  rfl

variable [Quasicategory A] [Quasicategory C] [Quasicategory D]

/-- **The exponential clause**: composing with evaluation is a homotopy equivalence of the space of
colimit preserving functors `A ⟶ Fun^L(C, D)` and that of functors `C × A ⟶ D` preserving colimits
in each variable. -/
theorem exists_isHomotopyEquivalence_exponential
    (hD : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K D) :
    ∃ Φ : ((core ((ihom A).obj (cocontinuousFunctors.{w} C D : SSet.{u})) ⊓
          cocontinuousFunctors.{w} A (cocontinuousFunctors.{w} C D : SSet.{u}) :
            Subcomplex _) : SSet.{u}) ⟶
        ((core ((ihom (C ⊗ A)).obj D) ⊓ biCocontinuousFunctors.{w} C A D :
          Subcomplex _) : SSet.{u}),
      Φ ≫ Subcomplex.ι _ =
          Subcomplex.ι _ ≫ (ihom A).map (cocontinuousFunctors.{w} C D).ι ≫
            MonoidalClosed.curry ((α_ C A _).hom ≫ (C ◁ (ihom.ev A).app _) ≫
              (ihom.ev C).app D) ∧
        InfinityFoundations.IsHomotopyEquivalence Φ := by
  let β : A ⊗ C ⟶ C ⊗ A := lift (snd A C) (fst A C)
  obtain ⟨⟨c, hc⟩⟩ := nonempty_separatelyCocontinuousIso.{w} A C D hD
  have hswap : ∀ (v : ((ihom (C ⊗ A)).obj D) _⦋0⦌),
      ((MonoidalClosed.pre β).app D).app _ v ∈ separatelyCocontinuousMaps.{w} A C D ↔
        v ∈ separatelyCocontinuousMaps.{w} C A D := by
    intro v
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [homOfVertex_pre]
    simp only [β, ← Category.assoc, comp_lift, lift_fst, lift_snd]
    exact and_comm
  let γ : C ⊗ A ⟶ A ⊗ C := lift (snd C A) (fst C A)
  let i : (ihom (C ⊗ A)).obj D ≅ (ihom (A ⊗ C)).obj D :=
    { hom := (MonoidalClosed.pre β).app D
      inv := (MonoidalClosed.pre γ).app D
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, show γ ≫ β = 𝟙 _ by
          apply CartesianMonoidalCategory.hom_ext <;> simp [β, γ], MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, show β ≫ γ = 𝟙 _ by
          apply CartesianMonoidalCategory.hom_ext <;> simp [β, γ], MonoidalClosed.pre_id]
        rfl }
  obtain ⟨R, hR⟩ := exists_iso_fullSubcomplex i
    (P := separatelyCocontinuousMaps.{w} C A D) (Q := separatelyCocontinuousMaps.{w} A C D)
    fun v => (hswap v).symm
  let e := (R ≪≫ c).symm
  have he : e.hom ≫ (fullSubcomplex _ (separatelyCocontinuousMaps.{w} C A D)).ι =
      (fullSubcomplex _ (cocontinuousMaps.{w} A
        (fullSubcomplex _ (cocontinuousMaps.{w} C D) : SSet.{u}))).ι ≫
        (ihom A).map (fullSubcomplex _ (cocontinuousMaps.{w} C D)).ι ≫
          MonoidalClosed.curry ((α_ C A _).hom ≫ (C ◁ (ihom.ev A).app _) ≫
            (ihom.ev C).app D) := by
    rw [← cancel_epi (R ≪≫ c).hom]
    refine (Iso.hom_inv_id_assoc (R ≪≫ c) _).trans ?_
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hc, reassoc_of% hR]
    exact ((congrArg ((fullSubcomplex _ _).ι ≫ ·) curryFunctors_comp_evaluation).trans
      (Category.comp_id _)).symm
  rw [biCocontinuousFunctors_eq]
  obtain ⟨Φ, hΦ⟩ := exists_iso_core_inf _ e he
  exact ⟨Φ.hom, hΦ, Φ.inv, ⟨RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm Φ.hom_inv_id)⟩,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm Φ.inv_hom_id)⟩⟩

end InfinityCat
