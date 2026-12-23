import Canon.Bridge.Proofs.StableHomotopy.AndersonDual
import Canon.Bridge.Proofs.StableHomotopy.ComparisonClassCriterion
import Canon.Bridge.Proofs.StableHomotopy.ShiftSuspension
import Canon.Bridge.Proofs.StableHomotopy.SpanEquivalence
import Canon.Bridge.Proofs.SymmetryType.StableSymmetry
import Canon.Other.Proofs.StableHomotopy.StableSpan.Proofs

/-!
# Restriction to dimension `n` in the other part of the library, read here

The comparison bijection of the other part of the library, for the stable symmetry type of a stabilization and
the splitting of a lift, says that restriction along the stabilisation of spans is bijective on
classes into a constant span. Read here, the constant span of the shift of `J` is the span of the
target `Σ^(n+1) J`.

## Main statements

* `PositivitySpan.nonempty_otherConstantIso`: the two constant spans of a suspended target.
* `SymmetryType.Stabilization.ReflectionLift.bijective_restrict_ofOtherSpan_stabilisation`:
  restriction along the stabilisation of the other part of the library, read here, is bijective.
-/

noncomputable section

open CategoryTheory

open Canon.StableHomotopy (borelEquivalences stableEquivalences TwoGroup gammaTwistFunctor
  gammaTwistFunctor_map_mem)

namespace Canon.StableHomotopy.HomotopyPullbackClasses

open _root_.Canon.StableHomotopy.PositivitySpan

universe v v' u u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : D ⥤ C}
  {WC : MorphismProperty C} {WD : MorphismProperty D}
  [WC.ContainsIdentities] [WD.ContainsIdentities]

/-- A class into a constant span is the class of its positive part. -/
theorem ofPositive_toPositive (hF : ∀ ⦃A B : D⦄ (g : A ⟶ B), WD g → WC (F.map g))
    {X : PositivitySpan F} (hX : WC X.incl) {T : D} (y : HomotopyPullbackClasses WC WD X T) :
    ofPositive hF hX (toPositive y) = y := by
  let W := weakEquivalences F WC WD
  let K : WD.Localization ⥤ W.Localization :=
    Localization.Construction.lift (constantFunctor F ⋙ W.Q)
      fun _ _ g hg => W.Q_inverts _ ⟨hF g hg, hF g hg, hg⟩
  let B : W.Localization ⥤ W.Localization :=
    Localization.Construction.lift (boundarySpan F ⋙ W.Q)
      fun _ _ f hf => W.Q_inverts _ ⟨hf.2.1, hf.2.1, hf.2.2⟩
  let e : B ⟶ 𝟭 W.Localization := Localization.Construction.natTransExtension
    { app := fun Y => W.Q.map ((boundarySpanTo F).app Y)
      naturality := fun Y Y' f => (W.Q.map_comp _ _).symm.trans
        ((congrArg W.Q.map ((boundarySpanTo F).naturality f)).trans (W.Q.map_comp _ _)) }
  let P : W.Localization ⥤ WD.Localization := positiveLift
  let τ : B ⟶ P ⋙ K := Localization.Construction.natTransExtension
    { app := fun Y => W.Q.map ((boundarySpanToConstant F).app Y)
      naturality := fun Y Y' f => (W.Q.map_comp _ _).symm.trans
        ((congrArg W.Q.map ((boundarySpanToConstant F).naturality f)).trans (W.Q.map_comp _ _)) }
  have he : ∀ Y, e.app (W.Q.obj Y) = W.Q.map ((boundarySpanTo F).app Y) := fun Y =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) Y
  have hτ : ∀ Y, τ.app (W.Q.obj Y) = W.Q.map ((boundarySpanToConstant F).app Y) := fun Y =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) Y
  have hc : (boundarySpanToConstant F).app (constant F T) =
      (boundarySpanTo F).app (constant F T) := hom_ext rfl rfl rfl
  have h₁ := τ.naturality y
  have h₂ := e.naturality y
  rw [hτ, hτ, hc] at h₁
  rw [he, he] at h₂
  let i := Localization.Construction.wIso (W := W) ((boundarySpanTo F).app X)
    ⟨hX, WC.id_mem _, WD.id_mem _⟩
  refine (congrArg (i.inv ≫ ·) (h₁.symm.trans h₂)).trans ?_
  exact i.inv_hom_id_assoc y

end Canon.StableHomotopy.HomotopyPullbackClasses

namespace PositivitySpan

/-- The constant spans, on the homotopy category. -/
def hoConstant : SequentialSpectrum.HomotopyCategory.{0} ⥤ spanEquivalences.Localization :=
  Localization.Construction.lift (constantFunctor GSpectrum.signLoopFunctor ⋙ spanEquivalences.Q)
    fun _ _ g hg =>
      have h := (SequentialSpectrum.weakEquivalences_loopMap_iff g).2 hg
      spanEquivalences.Q_inverts _ ⟨h, h, hg⟩

/-- The constant span on the suspension of `Σ^j J` is that of the shift of `J` by `j` in the other
part of the library. -/
theorem nonempty_otherConstantIso (J : SequentialSpectrum.{0}) (j : ℕ) :
    Nonempty (spanEquivalences.Q.obj (constant GSpectrum.signLoopFunctor
        (SequentialSpectrum.suspension^[j] J).suspension) ≅
      spanEquivalences.Q.obj (ofOtherSpan.obj (Canon.StableHomotopy.PositivitySpan.constant
        gammaTwistFunctor ((SequentialSpectrum.toOther.obj J).shift (j : ℤ))))) := by
  obtain ⟨e⟩ := SequentialSpectrum.nonempty_iso_hoToOther_iterate_suspension J j
  obtain ⟨f⟩ := SequentialSpectrum.nonempty_iso_shiftOne_suspension
    (SequentialSpectrum.ofOther.obj ((SequentialSpectrum.toOther.obj J).shift (j : ℤ)))
  exact ⟨hoConstant.mapIso (SequentialSpectrum.hoSuspension.mapIso
      (SequentialSpectrum.hoOfOther.mapIso e) ≪≫ f.symm) ≪≫
    spanEquivalences.Q.mapIso (ofOtherSpanConstantIso _).symm⟩

end PositivitySpan

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- Restriction along the stabilisation of spans of the other part of the library, read here, is bijective on
classes into the span of the target.

Route: the bijection `bijective_stableRestriction_proved` of the other part of the library, read through the
equivalence of homotopy categories of spans. -/
theorem bijective_restrict_ofOtherSpan_stabilisation (hS : m = 0 → Function.Surjective S.ρ)
    {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0) :
    Function.Bijective (PositivitySpan.restrict
      (PositivitySpan.ofOtherSpan.map (L.toSplitting.stabilisation (Nat.succ_pos m))) :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences
        (PositivitySpan.ofOtherSpan.obj (L.toSplitting.stableSpan (Nat.succ_pos m)))
        (targetSpan (SequentialSpectrum.suspension^[m + 1 + 1] J)) → _) := by
  obtain ⟨c⟩ := PositivitySpan.nonempty_otherConstantIso J (m + 1 + 1)
  refine PositivitySpan.bijective_restrict_congr _ _ (Iso.refl _) (Iso.refl _)
    (targetSpanIso _ ≪≫ c) ((Category.id_comp _).trans (Category.comp_id _).symm)
    (PositivitySpan.bijective_restrict_ofOtherSpan _ ?_)
  have h := (Canon.StableHomotopy.bijective_stableRestriction_proved T.toStableSymmetryType (m + 1)
    (Nat.succ_pos m) fun h1 => T.hasTimeReversal_toStableSymmetryType (hS (by omega))).2.2
      (SequentialSpectrum.toOther.obj J) hJ.toOther L.toSplitting
  have hs : Function.Surjective fun u => Canon.StableHomotopy.HomotopyPullbackClasses.ofPositive
      (T := Canon.StableHomotopy.theoryTarget (SequentialSpectrum.toOther.obj J) (m + 1))
      (fun _ _ _ hg => gammaTwistFunctor_map_mem hg)
      (L.toSplitting.stableSpan_incl_mem_borelEquivalences (Nat.succ_pos m)) u :=
    fun y => ⟨_, Canon.StableHomotopy.HomotopyPullbackClasses.ofPositive_toPositive _ _ y⟩
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, rfl⟩ := hs y
    exact congrArg _ (h.1 hxy)
  · obtain ⟨u, hu⟩ := h.2 z
    exact ⟨_, hu⟩

end SymmetryType.Stabilization.ReflectionLift
