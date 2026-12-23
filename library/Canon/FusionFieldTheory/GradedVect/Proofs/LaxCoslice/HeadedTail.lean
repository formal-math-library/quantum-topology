/-
Extensions of shifted cells with a given first column and a given outer face.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.HeadedCells
import Canon.Lemmas.HigherCat.Suspension

/-!
# Shifted cells with a given first column and outer face

The free headed diagram on `P` contains `P` as the families which avoid the head. So shifted cells
with a given first column extend along trivial cofibrations also when their outer faces are
prescribed on the larger diagram.

## Main definitions

* `FusionFieldTheory.Codiagonal.Headed.tailIncl`: the elements as families avoiding the head.

## Main results

* `FusionFieldTheory.Codiagonal.exists_headed_tail_extension`: the extension.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
open CobordismLow.Local (Index)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Codiagonal.Headed

variable {P Q : Index 2 ⥤ SSet.{0}} {l : SimplexCategoryᵒᵖ}

/-- The operators which forget the new first vertex. -/
abbrev tailNat : onLevels shiftLevels ⟶ 𝟭 (Index 2) :=
  NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftTail)

variable (P) in
/-- An element as a family which avoids the head. -/
def tailIncl : P ⟶ free P :=
  unit P ≫ Functor.whiskerRight tailNat (free P)

/-- An element as a family is its element at the tail. -/
theorem tailIncl_app (d : Index 2) (x : (P.obj d).obj l) :
    ((tailIncl P).app d).app l x = element (tailNat.app d) x :=
  (map_element (tailNat.app d) (𝟙 _) x).trans (by rw [Category.id_comp])

/-- At its own index the family of an element is that element. -/
theorem tailIncl_app_self (d : Index 2) (x : (P.obj d).obj l) :
    (((tailIncl P).app d).app l x).1 d (𝟙 d) = some x := by
  classical
  rw [tailIncl_app]
  have hh : NoHead (tailNat.app d ≫ 𝟙 d) := fun i ↦ Fin.succ_ne_zero _
  refine (if_pos hh).trans (congrArg some ?_)
  have hd : dropHead (tailNat.app d ≫ 𝟙 d) = 𝟙 d := by
    refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ σ_zero_succ _))
    · exact Category.id_comp (𝟙 (d.2.unop 1))
  rw [hd, P.map_id]
  rfl

variable (i : P ⟶ Q)

/-- Elements as families are natural. -/
theorem tailIncl_freeMap : tailIncl P ≫ freeMap i = i ≫ tailIncl Q :=
  NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ((congrArg (((freeMap i).app d).app l) (tailIncl_app d x)).trans
      (freeMap_element i _ x)).trans (tailIncl_app d _).symm))

/-- Elements embed into families. -/
instance mono_tailIncl : Mono (tailIncl P) := by
  have : ∀ d, Mono ((tailIncl P).app d) := fun d ↦ by
    have : ∀ l, Mono (((tailIncl P).app d).app l) := fun l ↦ (mono_iff_injective _).2 fun x y h ↦
      Option.some_injective _ ((tailIncl_app_self d x).symm.trans
        ((congrArg (fun F : Elem P d l ↦ F.1 d (𝟙 d)) h).trans (tailIncl_app_self d y)))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The free headed diagram on `P` with the elements of `Q` avoiding the head, in that on `Q`. -/
abbrev tailDesc : pushout (tailIncl P) i ⟶ free Q :=
  pushout.desc (freeMap i) (tailIncl Q) (tailIncl_freeMap i)

/-- The relative free headed diagram embeds into the free one. -/
instance mono_tailDesc [Mono i] : Mono (tailDesc i) := by
  have : ∀ d, Mono ((tailDesc i).app d) := fun d ↦ by
    have : ∀ l, Mono (((tailDesc i).app d).app l) := fun l ↦ by
      have hp := ((IsPushout.of_hasPushout (tailIncl P) i).map
        ((evaluation (Index 2) SSet.{0}).obj d)).map
          ((evaluation SimplexCategoryᵒᵖ Type).obj l)
      have hi : Function.Injective ((i.app d).app l) := (mono_iff_injective _).1 inferInstance
      have hf : Function.Injective (((freeMap i).app d).app l) :=
        (mono_iff_injective _).1 inferInstance
      have ht : Function.Injective (((tailIncl Q).app d).app l) :=
        (mono_iff_injective _).1 inferInstance
      refine Types.mono_of_isPushout_of_isPullback hp
        (r' := ((freeMap i).app d).app l) (b' := ((tailIncl Q).app d).app l) ?_ ?_ ?_ ?_
      · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · exact NatTrans.congr_app (NatTrans.congr_app (tailIncl_freeMap i) d) l
        · exact fun x y h ↦ hi h.2
        · intro F y h
          have h' := (congrArg (fun G : Elem Q d l ↦ G.1 d (𝟙 d)) h).trans (tailIncl_app_self d y)
          obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 h'
          refine ⟨x, hf ?_, hx⟩
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
            (tailIncl_freeMap i) d) l) x).trans ((congrArg _ hx).trans h.symm)
      · change ((pushout.inl (tailIncl P) i ≫ tailDesc i).app d).app l = _
        rw [tailDesc, pushout.inl_desc]
      · change ((pushout.inr (tailIncl P) i ≫ tailDesc i).app d).app l = _
        rw [tailDesc, pushout.inr_desc]
      · exact fun x y _ _ h ↦ ht h
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- This inclusion is a levelwise weak equivalence when `P ⟶ Q` is a trivial cofibration. -/
theorem isLevelwiseWeakEquivalence_tailDesc [Mono i] (hi : Canon.IsLevelwiseWeakEquivalence i) :
    Canon.IsLevelwiseWeakEquivalence (tailDesc i) := fun d ↦ by
  have : Mono (((evaluation (Index 2) SSet.{0}).obj d).map i) :=
    inferInstanceAs (Mono (i.app d))
  have h₁ := Canon.IsWeakEquivalence.of_isPushout
    ((IsPushout.of_hasPushout (tailIncl P) i).map ((evaluation (Index 2) SSet.{0}).obj d)) (hi d)
  refine (Canon.IsWeakEquivalence.comp_iff_right h₁).1 ?_
  change Canon.IsWeakEquivalence ((pushout.inl (tailIncl P) i ≫ tailDesc i).app d)
  rw [tailDesc, pushout.inl_desc]
  exact isLevelwiseWeakEquivalence_freeMap i hi d

end FusionFieldTheory.Codiagonal.Headed

namespace FusionFieldTheory.Codiagonal

open Headed

/-- **Extensions with given first column and outer face.** Over an injectively fibrant diagram
shifted cells with a given first column extend along a trivial cofibration, with the same first
column and with any given extension of their outer faces. -/
theorem exists_headed_tail_extension {M : Index 2 ⥤ SSet.{0}} (hM : Canon.IsInjectivelyFibrant M)
    (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
    {P Q : Index 2 ⥤ SSet.{0}} (i : P ⟶ Q) [Mono i]
    (hi : Canon.IsLevelwiseWeakEquivalence i) (u : P ⟶ onLevels shiftLevels ⋙ M)
    (hu : ∀ d, u.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d) (t : Q ⟶ M)
    (ht : u ≫ Functor.whiskerRight tailNat M = i ≫ t) :
    ∃ w : Q ⟶ onLevels shiftLevels ⋙ M,
      i ≫ w = u ∧ (∀ d, w.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d) ∧
        w ≫ Functor.whiskerRight tailNat M = t := by
  have e : tailIncl P ≫ transpose z u hu = i ≫ t := by
    refine Eq.trans (NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun l ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_))) ht
    exact (congrArg (value z u d l) (tailIncl_app d x)).trans (value_element z u hu _ x)
  obtain ⟨W, hW⟩ := hM (tailDesc i) inferInstance (isLevelwiseWeakEquivalence_tailDesc i hi)
    (pushout.desc (transpose z u hu) t e)
  have hl : freeMap i ≫ W = transpose z u hu := by
    rw [← pushout.inl_desc (freeMap i) (tailIncl Q) (tailIncl_freeMap i), Category.assoc, hW,
      pushout.inl_desc]
  have hr : tailIncl Q ≫ W = t := by
    rw [← pushout.inr_desc (freeMap i) (tailIncl Q) (tailIncl_freeMap i), Category.assoc, hW,
      pushout.inr_desc]
  refine ⟨unit Q ≫ Functor.whiskerLeft (onLevels shiftLevels) W, ?_, fun d ↦ ?_, ?_⟩
  · refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun l ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
    change (W.app _).app l (element (𝟙 _) ((i.app d).app l x)) = (u.app d).app l x
    rw [← freeMap_element]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hl _) l) _).trans ?_
    refine (value_element z u hu _ x).trans ?_
    rw [M.map_id]
    rfl
  · refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (W.naturality (headMap d)) l)
      (element (𝟙 _) x)).symm.trans ?_
    change (W.app _).app l (((free Q).map (headMap d)).app l (element (𝟙 _) x)) =
      (z.app d).app l PUnit.unit
    rw [map_element, element_eq_head _ (fun _ ↦ rfl), ← freeMap_head i]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hl _) l) _).trans ?_
    exact (value_head z u _ l).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (headValue_colLevels z d) l) PUnit.unit)
  · refine Eq.trans (NatTrans.ext (funext fun d ↦ ?_)) hr
    exact (Category.assoc _ _ _).trans
      ((congrArg ((unit Q).app d ≫ ·) (W.naturality (tailNat.app d)).symm).trans
        (Category.assoc _ _ _).symm)

end FusionFieldTheory.Codiagonal
