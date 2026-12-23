/-
Forward composites are pushes along single good maps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.DropMoves.Join
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.DropMoves.Transpose
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StepScanned
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Neutral
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps.Pairless

/-!
# Forward composites as good maps

The moves of colours without pairs keep births, so a composite of pushes along moves of colours
is the push of one map which carries exchanges and keeps births.

## Main results

* `Push.IsBareMove.exists_isGood`: a move without pairs comes from a good map.
* `Push.Forward.exists_isGood`: a forward composite is the push of a good map.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {q₀ q₁ r₀ r₁ U : B}

/-- A cell between dropped colours put behind a slot, with the empty pairs taken off. -/
theorem behind_drop_hom {C : q₁ ⟶ q₀} {C' : r₁ ⟶ r₀} {F : q₀ ⟶ r₀} {F₁ : q₁ ⟶ r₁}
    {d : q₀ ⟶ U} {d' : r₀ ⟶ U} (n : F₁ ≫ C' ≅ C ≫ F) (x : d ⟶ F ≫ d') :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm).symm d ≪≫ α_ _ _ _).hom ≫
        C ◁ (𝟙 q₀ ◁ x ≫ (α_ _ _ _).inv ≫ (ρ_ F ≪≫ (λ_ F).symm).inv ▷ d' ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ n.inv ▷ (𝟙 r₀ ≫ d') ≫ (α_ _ _ _).hom ≫
            F₁ ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C' ≪≫ (λ_ C').symm).symm d' ≪≫
              α_ _ _ _).inv =
      𝟙 q₁ ◁ (C ◁ x ≫ (α_ _ _ _).inv ≫ n.inv ▷ d' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        (ρ_ F₁ ≪≫ (λ_ F₁).symm).inv ▷ (C' ≫ d') ≫ (α_ _ _ _).hom := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A cell backward between dropped colours put behind a slot, with the empty pairs taken off. -/
theorem behind_drop_inv {C : q₁ ⟶ q₀} {C' : r₁ ⟶ r₀} {F : q₀ ⟶ r₀} {F₁ : q₁ ⟶ r₁}
    {d : q₀ ⟶ U} {d' : r₀ ⟶ U} (n : F₁ ≫ C' ≅ C ≫ F) (x : F ≫ d' ⟶ d) :
    F₁ ◁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C' ≪≫ (λ_ C').symm).symm d' ≪≫
          α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ n.hom ▷ (𝟙 r₀ ≫ d') ≫ (α_ _ _ _).hom ≫
        C ◁ ((α_ _ _ _).inv ≫ (ρ_ F ≪≫ (λ_ F).symm).hom ▷ d' ≫ (α_ _ _ _).hom ≫ 𝟙 q₀ ◁ x) ≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm).symm d ≪≫ α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ (ρ_ F₁ ≪≫ (λ_ F₁).symm).hom ▷ (C' ≫ d') ≫ (α_ _ _ _).hom ≫
        𝟙 q₁ ◁ ((α_ _ _ _).inv ≫ n.hom ▷ d' ≫ (α_ _ _ _).hom ≫ C ◁ x) := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- An identity square behind an identity passage. -/
theorem idSides_passages {P R : q₀ ⟶ q₀} :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Canon.BicatSquare.idSides P) R ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso P (λ_ R ≪≫ (ρ_ R).symm) ≪≫ (α_ _ _ _).symm =
      λ_ (P ≫ R) ≪≫ (ρ_ (P ≫ R)).symm := by
  ext
  dsimp [Canon.BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]
  bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The identity passes pairs trivially. -/
theorem pairsNat_id {q : ℕ} :
    ∀ ps : List (Fin q × Fin q),
      (⟨ColourMap.mapPairs (Forest.ColourMap.id q : ColourMap D q q) ps,
          ColourMap.pairsNat (Forest.ColourMap.id q : ColourMap D q q) ps⟩ :
        Σ l : List (Fin q × Fin q),
          𝟙 (Forest.slots D.obj q) ≫ pairsRun D l ≅ pairsRun D ps ≫ 𝟙 (Forest.slots D.obj q)) =
        ⟨ps, λ_ _ ≪≫ (ρ_ _).symm⟩
  | [] => by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    change (ρ_ _ ≪≫ (λ_ _).symm).hom = (λ_ _ ≪≫ (ρ_ _).symm).hom
    simp [unitors_equal, unitors_inv_equal]
  | p :: ps => by
    let step : (Σ l : List (Fin q × Fin q),
        𝟙 (Forest.slots D.obj q) ≫ pairsRun D l ≅ pairsRun D ps ≫ 𝟙 (Forest.slots D.obj q)) →
        Σ l : List (Fin q × Fin q),
          𝟙 (Forest.slots D.obj q) ≫ pairsRun D l ≅
            pairsRun D (p :: ps) ≫ 𝟙 (Forest.slots D.obj q) :=
      fun z => ⟨p :: z.1, (α_ _ _ _).symm ≪≫
        whiskerRightIso (ColourMap.pairNat (Forest.ColourMap.id q : ColourMap D q q) p.1 p.2) _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ z.2 ≪≫ (α_ _ _ _).symm⟩
    refine (congrArg step (pairsNat_id ps)).trans (Sigma.ext rfl (heq_of_eq ?_))
    dsimp only [step]
    rw [pairPass_id]
    exact idSides_passages

/-- The identity pushes by the identity. -/
theorem DropMove.push_id {q : ℕ} (ps : List (Fin q × Fin q)) :
    (⟨ps, 𝟙 _⟩ : Σ l : List (Fin q × Fin q), (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶
        (⟨q, PUnit.unit, l⟩ : State.{u} []).value D) =
      ⟨(DropMove.id D q).map.mapPairs ps,
        (DropMove.id D q).push (L := ([] : List PUnit.{u + 1})) PUnit.unit ps⟩ := by
  let f : (Σ l : List (Fin q × Fin q),
      𝟙 (Forest.slots D.obj q) ≫ pairsRun D l ≅ pairsRun D ps ≫ 𝟙 (Forest.slots D.obj q)) →
      Σ l : List (Fin q × Fin q), (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶
        (⟨q, PUnit.unit, l⟩ : State.{u} []).value D :=
    fun z => ⟨z.1, Forest.addAll D.unit q ◁ (pairsRun D ps ◁ (λ_ _).inv) ≫
      (whiskerLeftIso (Forest.addAll D.unit q)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso z.2.symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ (Forest.addAll D.unit q)) _).hom⟩
  refine Eq.trans ?_ ((congrArg f (pairsNat_id ps)).symm.trans (Sigma.ext rfl (heq_of_eq rfl)))
  refine Sigma.ext rfl (heq_of_eq ?_)
  dsimp only [f]
  dsimp [State.value, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A move of colours is a move. -/
theorem IsColourMove.isTailMove {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T) :
    IsTailMove D T := by
  induction hT with
  | transpose q ps => exact .transpose q ps
  | join q ps => exact .join q ps
  | birth q ps => exact .birth q ps
  | behind _ ih => exact ih.behind
  | cons a b _ ih => exact ih.cons a b

/-- The move of a comparison of dropped colours behind a slot is that of the comparison behind
it. -/
theorem TailMove.behind_ofDrop {q r : ℕ} (M : DropMove D q r)
    (d : M.map.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q) :
    (TailMove.ofDrop D M.map M.cups M.drop d []).behind =
      TailMove.ofDrop D M.behind.map M.behind.cups M.behind.drop
        ((α_ _ _ _).inv ≫ (Forest.capHeadNat D.counit M.map.hom).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          Forest.capHead D.counit (Forest.slots D.obj q) ◁ d) [] := by
  simp only [TailMove.ofDrop, TailMove.behind, DropMove.behind]
  congr 1
  · exact behind_drop_hom (Forest.capHeadNat D.counit M.map.hom) M.drop
  · exact behind_drop_inv (Forest.capHeadNat D.counit M.map.hom) d

variable (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)

include hB hu ht hj ha

/-- A move of colours without pairs comes from a good map. -/
theorem IsBareMove.exists_isGood {q r : ℕ} {T : TailMove D q r} (hT : IsBareMove D T) :
    ∃ (M : DropMove D q r) (d : M.map.hom ≫ Forest.dropAll D.counit r ⟶
      Forest.dropAll D.counit q), M.IsGood ∧ T = TailMove.ofDrop D M.map M.cups M.drop d [] := by
  suffices h : ∃ (M : DropMove D q r) (d : M.map.hom ≫ Forest.dropAll D.counit r ⟶
      Forest.dropAll D.counit q), M.KeepsBirths ∧ T = TailMove.ofDrop D M.map M.cups M.drop d [] by
    obtain ⟨M, d, hM, rfl⟩ := h
    exact ⟨M, d, ⟨isBraidNatural_map ht hj ha hT.isColourMove.isTailMove, hM, ⟨d⟩⟩, rfl⟩
  induction hT with
  | transpose q => exact ⟨.ofMove _ _ _, _, keepsBirths_transpose D q, rfl⟩
  | join q => exact ⟨.ofMove _ _ _, _, keepsBirths_join D hB hu q, rfl⟩
  | birth q => exact ⟨.ofMove _ _ _, _, keepsBirths_birth D q, rfl⟩
  | behind _ ih =>
    obtain ⟨M, d, hM, rfl⟩ := ih
    exact ⟨M.behind, _, hM.behind, TailMove.behind_ofDrop M d⟩

/-- A forward composite is the push of one good map with its function of colours. -/
theorem Forward.exists_isGood {s t : State.{u} []} {f : Fin s.count → Fin t.count}
    {z : s.value D ⟶ t.value D} (hz : Forward D s t f z) :
    ∃ M : DropMove D s.count t.count, M.IsGood ∧ M.map.toFun = f ∧
      (⟨t.pairs, z⟩ : Σ l : List (Fin t.count × Fin t.count),
          s.value D ⟶ (⟨t.count, PUnit.unit, l⟩ : State.{u} []).value D) =
        ⟨M.map.mapPairs s.pairs, M.push (L := ([] : List PUnit.{u + 1})) PUnit.unit s.pairs⟩ := by
  induction hz with
  | id =>
    obtain ⟨q, ⟨⟩, ps⟩ := s
    refine ⟨DropMove.id D q, ⟨Forest.ColourMap.isBraidNatural_id _ _ _ _,
      DropMove.keepsBirths_id q, ⟨(λ_ _).hom⟩⟩, rfl, ?_⟩
    exact DropMove.push_id ps
  | @append q r T f y _ hT ih =>
    obtain ⟨s₀, ⟨⟩, ps₀⟩ := s
    obtain ⟨M, hM, rfl, e⟩ := ih
    obtain ⟨T₀, qs, h₀, rfl⟩ := hT.exists_bare
    obtain ⟨U, d, hU, rfl⟩ := h₀.exists_isGood hB hu ht hj ha
    revert y
    rw [TailMove.ofDrop_withPairs]
    intro y e _
    refine ⟨M.comp U, hM.comp hU, rfl, ?_⟩
    rw [DropMove.push_comp, ofDrop_push]
    exact (congrArg (fun A : Σ l : List (Fin q × Fin q),
        (⟨s₀, PUnit.unit, ps₀⟩ : State.{u} []).value D ⟶
          (⟨q, PUnit.unit, l⟩ : State.{u} []).value D =>
      (⟨U.map.mapPairs A.1, A.2 ≫ U.push (L := ([] : List PUnit.{u + 1})) PUnit.unit A.1⟩ :
        Σ l : List (Fin r × Fin r), (⟨s₀, PUnit.unit, ps₀⟩ : State.{u} []).value D ⟶
          (⟨r, PUnit.unit, l⟩ : State.{u} []).value D)) e)

end BordismPresentation.Push
