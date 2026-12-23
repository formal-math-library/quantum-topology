import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension

/-!
# The replacement of an injectively fibrant diagram retracts onto it

Constant families embed a diagram in its cobar construction, so an injectively fibrant diagram is
a retract of it. An extension property for the replacement is thereby one for the diagram itself.

## Main results

* `CobordismGeneral.Values.exists_retraction_unit`
* `CobordismGeneral.Values.exists_lift_of_extendsOver`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open Canon (mapSpace)

namespace CobordismGeneral.Values

section

variable {J : Type} [SmallCategory J] (Y : J ⥤ SSet.{0})

/-- Constant families are distinct. -/
theorem mono_unit : Mono (Canon.InjectiveReplacement.unit Y) := by
  have : ∀ j, Mono ((Canon.InjectiveReplacement.unit Y).app j) := fun j ↦ by
    have : ∀ l, Mono (((Canon.InjectiveReplacement.unit Y).app j).app l) := fun l ↦
      (mono_iff_injective _).2 fun y y' e ↦ by
        let σ := ComposableArrows.mk₀ j
        have h := congrArg
          (fun t ↦ CartesianMonoidalCategory.lift (𝟙 (SSet.stdSimplex.obj l.unop))
            (SSet.const (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) ≫
              Canon.InjectiveReplacement.Family.app t σ (𝟙 j)) e
        change CartesianMonoidalCategory.lift _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫
            SSet.yonedaEquiv.symm y ≫ _ =
          CartesianMonoidalCategory.lift _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫
            SSet.yonedaEquiv.symm y' ≫ _ at h
        rw [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst_assoc,
          Category.id_comp, Category.id_comp] at h
        have hσ : Y.map (𝟙 j ≫ σ.map (homOfLE (Fin.zero_le (Fin.last 0)))) = 𝟙 (Y.obj j) :=
          (congrArg Y.map (Category.id_comp (𝟙 j))).trans (Y.map_id j)
        have h' := (congrArg (SSet.yonedaEquiv.symm y ≫ ·) hσ).symm.trans
          (h.trans (congrArg (SSet.yonedaEquiv.symm y' ≫ ·) hσ))
        exact SSet.yonedaEquiv.symm.injective
          (((Category.comp_id _).symm.trans h').trans (Category.comp_id _))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- **An injectively fibrant diagram is a retract of its replacement.** -/
theorem exists_retraction_unit {Y : J ⥤ SSet.{0}} (hY : Canon.IsInjectivelyFibrant Y) :
    ∃ r, Canon.InjectiveReplacement.unit Y ≫ r = 𝟙 Y :=
  hY _ (mono_unit Y) (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y) (𝟙 Y)

end

variable {n : ℕ} {X W : Local.Diagram n} {Z : Local.Diagram n}

/-- The constant families, as a map to the replacement of a diagram read as a target. -/
noncomputable abbrev unitModel (Z : Local.Diagram n) :
    Z ⟶ Local.model (Functor.curry.obj Z) :=
  (Functor.currying.counitIso.app Z).inv ≫ Canon.InjectiveReplacement.unit _

/-- An extension property for the replacement of an injectively fibrant diagram is one for the
diagram. -/
theorem exists_lift_of_extendsOver (hZ : Canon.IsInjectivelyFibrant Z) {α : X ⟶ W}
    {T : Set (SSet.π₀ (mapSpace X (Local.model (Functor.curry.obj Z))))}
    (h : Local.ExtendsOver (Functor.curry.obj Z) T α) {A B : SSet.{0}} (i : A ⟶ B) [Mono i]
    (u : A ⟶ mapSpace W Z) (v : B ⟶ mapSpace X Z) (e : u ≫ mapSpace.precomp α Z = i ≫ v)
    (hv : ∀ b, SSet.π₀.mk ((mapSpace.postcomp X (unitModel Z)).app _ (v.app (op ⦋0⦌) b)) ∈ T) :
    ∃ w : B ⟶ mapSpace W Z, i ≫ w = u ∧ w ≫ mapSpace.precomp α Z = v := by
  let η := unitModel Z
  have hZ' : Canon.IsInjectivelyFibrant (Functor.uncurry.obj (Functor.curry.obj Z)) := by
    intro P Q j hj hw t
    obtain ⟨t', ht'⟩ := hZ j hj hw (t ≫ (Functor.currying.counitIso.app Z).hom)
    exact ⟨t' ≫ (Functor.currying.counitIso.app Z).inv, by
      rw [← Category.assoc, ht', Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  obtain ⟨r₀, hr₀⟩ := exists_retraction_unit hZ'
  let r := r₀ ≫ (Functor.currying.counitIso.app Z).hom
  have hr : η ≫ r = 𝟙 Z := by
    rw [Category.assoc]
    erw [reassoc_of% hr₀]
    exact Iso.inv_hom_id _
  have back : ∀ {K : SSet.{0}} {V : Local.Diagram n} (t : K ⟶ mapSpace V Z),
      (t ≫ mapSpace.postcomp V η) ≫ mapSpace.postcomp V r = t := fun t ↦ by
    rw [Category.assoc, ← mapSpace.postcomp_comp, hr, mapSpace.postcomp_id, Category.comp_id]
  have hnat : ∀ {Z' Z'' : Local.Diagram n} (g : Z' ⟶ Z''),
      mapSpace.postcomp W g ≫ mapSpace.precomp α Z'' =
        mapSpace.precomp α Z' ≫ mapSpace.postcomp X g := fun g ↦ rfl
  obtain ⟨w, hw, hw'⟩ := h i (u ≫ mapSpace.postcomp W η) (v ≫ mapSpace.postcomp X η)
    (by rw [Category.assoc, hnat, ← Category.assoc, e, Category.assoc])
    fun b ↦ by
      rw [NatTrans.comp_app_apply]
      exact hv b
  refine ⟨w ≫ mapSpace.postcomp W r, ?_, ?_⟩
  · rw [← Category.assoc, hw, back]
  · rw [Category.assoc, hnat, ← Category.assoc, hw', back]

end CobordismGeneral.Values
