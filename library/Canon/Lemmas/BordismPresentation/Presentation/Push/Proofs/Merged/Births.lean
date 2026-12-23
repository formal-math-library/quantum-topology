/-
Births and deaths of colours at merged states.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Forward
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Birth
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Standard.Front

/-!
# Births at merged states

A colour born in front of a merged state is a component without handles in front of the others,
whatever their order, so the birth and the death of a colour at merged states are merged cells.

## Main results

* `Push.isMergedCell_birth`: both are merged cells.
* `Push.isMergedPush_birth`: so births without pairs push merged states to merged cells.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- A born component beside a value, followed by a cell of that value. -/
theorem born_read {B : Type*} [Bicategory B] {o : B} {S T X P : o ⟶ o} (n : 𝟙 o ⟶ T) (k : T ⟶ S)
    (M : X ≅ P) {U : o ⟶ o} (A : U ≅ S ≫ X) {z : X ⟶ U}
    (hz : z ≫ A.hom = (λ_ X).inv ≫ n ▷ X ≫ k ▷ X) :
    M.inv ≫ z ≫ (A ≪≫ whiskerLeftIso S M).hom = (λ_ P).inv ≫ n ▷ P ≫ k ▷ P := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [reassoc_of% hz, ← whisker_exchange, ← whisker_exchange_assoc]
  simp

/-- A dying component beside a value, after a cell of that value. -/
theorem dying_read {B : Type*} [Bicategory B] {o : B} {S T X P : o ⟶ o} (k : S ⟶ T) (n : T ⟶ 𝟙 o)
    (M : X ≅ P) {U : o ⟶ o} (A : U ≅ S ≫ X) {z : U ⟶ X}
    (hz : z = A.hom ≫ k ▷ X ≫ n ▷ X ≫ (λ_ X).hom) :
    (A ≪≫ whiskerLeftIso S M).inv ≫ z ≫ M.hom = k ▷ P ≫ n ▷ P ≫ (λ_ P).hom := by
  subst hz
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← leftUnitor_naturality, whisker_exchange_assoc, whisker_exchange_assoc]
  simp

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ} {h : D.RigidityLaw}
  {hR : D.IsRibbon}

/-- **A colour born or dying at a merged state is a merged cell.** -/
theorem isMergedCell_birth (hu : Forest.UnitsAgree D.leftUnit D.rightUnit) {q : ℕ}
    {ps : List (Fin q × Fin q)} (hps : (⟨q, PUnit.unit, ps⟩ : State.{u} []).IsMerged) :
    IsMergedCell D h (IsStandardCell D hR) (⟨q, PUnit.unit, ps⟩ : State.{u} [])
        ⟨q + 1, PUnit.unit, ps.map fun p => (p.1.succ, p.2.succ)⟩
        ((TailMove.birth D q ps).pushAt rfl rfl) ∧
      IsMergedCell D h (IsStandardCell D hR) (⟨q + 1, PUnit.unit,
          ps.map fun p => (p.1.succ, p.2.succ)⟩ : State.{u} []) ⟨q, PUnit.unit, ps⟩
        ((TailMove.birth D q ps).pullAt rfl rfl) := by
  obtain ⟨l, hl⟩ := hps.exists_colours
  change List (Fin q) at l
  obtain rfl : ps = loopsOf l := hl
  have key : ∀ {X X' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit} {cs cs' : List ℕ}
      (eX : X = X') (ec : cs = cs') (L : X' ≅ StandardHandle.closed D cs')
      (A : X ≅ StandardHandle.closed D cs),
      eqToHom eX ≫ L.hom = A.hom ≫ eqToHom (congrArg (StandardHandle.closed D) ec) →
      eqToHom eX ≫ L.hom = A.hom ≫ eqToHom (congrArg (StandardHandle.closed D) ec) ∧
        L.inv ≫ eqToHom eX.symm = eqToHom (congrArg (StandardHandle.closed D) ec.symm) ≫ A.inv := by
    rintro X X' cs cs' rfl rfl L A e
    obtain rfl : L = A := Iso.ext (by simpa using e)
    simp
  obtain ⟨e₁, e₂⟩ := key _ (handleCounts_sorted 0 l).symm _
    (componentState D h 0 ⟨q, PUnit.unit, loopsOf l⟩ ≪≫
      whiskerLeftIso (MappingClass.surface D 0) (mergedIso D h q l))
    (mergedIso_sorted D h 0 l)
  refine ⟨⟨l, List.replicate 0 0 ++ l.map Fin.succ, rfl, loopsOf_sorted 0 l, ?_⟩,
    ⟨List.replicate 0 0 ++ l.map Fin.succ, l, loopsOf_sorted 0 l, rfl, ?_⟩⟩
  · rw [eqToHom_refl, Category.id_comp]
    refine (congrArg (IsComposite D (IsStandardCell D hR)) ?_).mpr
      ((IsComposite.single (IsStandardCell.birth (handleCounts q l))).eqToHom_conj rfl
        (handleCounts_sorted 0 l).symm)
    rw [eqToHom_refl, Category.id_comp]
    refine (congrArg (fun x => _ ≫ _ ≫ x) e₁).trans ?_
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ((Category.assoc _ _ _).trans ?_)
    exact born_read D.nu (D.unit ◁ (λ_ D.counit).inv) (mergedIso D h q l)
      (componentState D h 0 ⟨q, PUnit.unit, loopsOf l⟩)
      (componentState_birth_pushAt h hu ⟨q, PUnit.unit, loopsOf l⟩)
  · rw [eqToHom_refl, Category.id_comp, ← Category.assoc _ (eqToHom _)]
    refine (congrArg (IsComposite D (IsStandardCell D hR)) ?_).mpr
      ((IsComposite.single (IsStandardCell.death (handleCounts q l))).eqToHom_conj
        (handleCounts_sorted 0 l) rfl)
    rw [eqToHom_refl, Category.comp_id]
    refine (congrArg (fun x => x ≫ _) e₂).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) (dying_read (D.unit ◁ (λ_ D.counit).hom) D.nuDagger
      (mergedIso D h q l) (componentState D h 0 ⟨q, PUnit.unit, loopsOf l⟩)
      (componentState_birth_pullAt h hu ⟨q, PUnit.unit, loopsOf l⟩))

/-- A birth without pairs pushes each merged state to a merged cell. -/
theorem isMergedPush_birth (hu : Forest.UnitsAgree D.leftUnit D.rightUnit) (l : List (Fin q)) :
    IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) (.birth D q []) l := by
  have e : (TailMove.birth D q []).withPairs (loopsOf l) = TailMove.birth D q (loopsOf l) :=
    TailMove.ofDrop_withPairs D _ _ _ _ _
  unfold IsMergedPush
  rw [e, ← TailMove.pushAt_rfl]
  refine (isMergedCell_birth (hR := hR) hu ?_).1
  intro p hp
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hp
  rfl

end BordismPresentation.Push
