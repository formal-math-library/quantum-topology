/-
Pulls along births reduce.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Merging
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Ends

/-!
# Deaths reduce

When births commute with the moves of colours as cells backward and forward, a pull along a birth
is carried along a merging to one between merged states.  So it reduces to a class with these.

## Main results

* `Push.Forward.exists_birth`: forward composites carry pulls along births.
* `Push.IsMergeBase.reduces_birth`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

variable (D) in
/-- Births commute with the bare moves as cells backward and forward. -/
def HasBirthSquares : Prop :=
  ∀ {q r : ℕ} {U : TailMove D q r}, IsBareMove D U →
    ∃ S : MoveSquare (TailMove.birth D q []) U U.behind (TailMove.birth D r []), S.IsMate

/-- Forward composites carry pulls along births. -/
theorem Forward.exists_birth (hB : HasBirthSquares D) {s t : State.{u} []}
    {f : Fin s.count → Fin t.count} {y : s.value D ⟶ t.value D} (hy : Forward D s t f y) :
    ∃ y', Forward D
        (⟨s.count + 1, PUnit.unit, s.pairs.map fun p => (p.1.succ, p.2.succ)⟩ : State.{u} [])
        ⟨t.count + 1, PUnit.unit, t.pairs.map fun p => (p.1.succ, p.2.succ)⟩
        (Forest.behindFun f) y' ∧
      (TailMove.birth D s.count s.pairs).pullAt rfl rfl ≫ y =
        y' ≫ (TailMove.birth D t.count t.pairs).pullAt rfl rfl := by
  induction hy with
  | id =>
    refine ⟨𝟙 _, (Forward.id _).congr_fun ?_,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
    funext i
    cases i using Fin.cases <;> rfl
  | @append q r T f y _ hT ih =>
    obtain ⟨y', hy', e⟩ := ih
    obtain ⟨T₀, ps, hT₀, rfl⟩ := hT.exists_bare
    obtain ⟨S₀, hS₀⟩ := hB hT₀
    obtain ⟨S, hS⟩ := hS₀.withPairs ps
    have hs : (T₀.withPairs ps).source = ps := by
      rw [TailMove.withPairs_source, hT₀.source_eq, List.append_nil]
    have ht : (T₀.withPairs ps).target = T₀.map.mapPairs ps := by
      rw [TailMove.withPairs_target, hT₀.target_eq, List.append_nil]
    have hV : (T₀.behind.withPairs (ps.map fun p => (p.1.succ, p.2.succ))).source =
        (T₀.withPairs ps).source.map fun p => (p.1.succ, p.2.succ) := by
      rw [TailMove.withPairs_source, hT₀.behind.source_eq, List.append_nil, hs]
    have hV' : (T₀.behind.withPairs (ps.map fun p => (p.1.succ, p.2.succ))).target =
        (T₀.withPairs ps).target.map fun p => (p.1.succ, p.2.succ) := by
      rw [TailMove.withPairs_target, hT₀.behind.target_eq, List.append_nil, ht]
      simp only [ColourMap.mapPairs, List.map_map]
      rfl
    have hfun : Forest.behindFun ((T₀.withPairs ps).map.toFun ∘ f) =
        (T₀.behind.withPairs (ps.map fun p => (p.1.succ, p.2.succ))).map.toFun ∘
          Forest.behindFun f := by
      funext i
      rw [TailMove.withPairs_toFun, TailMove.withPairs_toFun]
      cases i using Fin.cases <;> rfl
    refine ⟨_, (hy'.comp ((hT₀.behind.withPairs _).forward_pushAt hV hV')).congr_fun hfun.symm,
      ?_⟩
    revert S
    rw [show ((TailMove.birth D q []).withPairs ps) = TailMove.birth D q ps from
        TailMove.ofDrop_withPairs D _ _ _ _ ps,
      show ((TailMove.birth D r []).withPairs (T₀.map.mapPairs ps)) =
          TailMove.birth D r (T₀.map.mapPairs ps) from TailMove.ofDrop_withPairs D _ _ _ _ _]
    intro S hS
    have key : ∀ (a : List (Fin q × Fin q)) (ha : a = ps) (c : List (Fin r × Fin r))
        (hc : c = T₀.map.mapPairs ps) (h₁ : (T₀.withPairs ps).source = a)
        (h₂ : (T₀.withPairs ps).target = c) hV hV',
        (TailMove.birth D q a).pullAt.{w, v, u₁, u} rfl rfl ≫ (T₀.withPairs ps).pushAt h₁ h₂ =
          (T₀.behind.withPairs (ps.map fun p => (p.1.succ, p.2.succ))).pushAt
              (ps := a.map fun p => (p.1.succ, p.2.succ))
              (ps' := c.map fun p => (p.1.succ, p.2.succ)) hV hV' ≫
            (TailMove.birth D r c).pullAt rfl rfl := by
      rintro _ rfl _ rfl h₁ h₂ hV hV'
      exact hS.pullAt_pushAt_eq rfl rfl h₁ h₂ hV hV' rfl rfl
    have k := key _ hs _ ht rfl rfl hV hV'
    rw [← TailMove.pushAt_rfl]
    calc
      _ = ((TailMove.birth D _ _).pullAt rfl rfl ≫ y) ≫ (T₀.withPairs ps).pushAt rfl rfl :=
        (Category.assoc _ _ _).symm
      _ = (y' ≫ (TailMove.birth D _ _).pullAt rfl rfl) ≫ (T₀.withPairs ps).pushAt rfl rfl :=
        congrArg (· ≫ (T₀.withPairs ps).pushAt.{w, v, u₁, u} rfl rfl) e
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (y' ≫ ·) k).trans (Category.assoc _ _ _).symm)

variable {W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop} (hW : IsMergeBase D W)
include hW

/-- **A pull along a birth reduces.** -/
theorem IsMergeBase.reduces_birth (hB : HasBirthSquares D)
    (hpull : ∀ (q : ℕ) (ps : List (Fin q × Fin q)),
      (⟨q, PUnit.unit, ps⟩ : State.{u} []).IsMerged →
      W ⟨q + 1, PUnit.unit, ps.map fun p => (p.1.succ, p.2.succ)⟩ ⟨q, PUnit.unit, ps⟩
        ((TailMove.birth D q ps).pullAt rfl rfl))
    (q : ℕ) (ps : List (Fin q × Fin q)) :
    Reduces D W ((TailMove.birth D q ps).pullAt.{w, v, u₁, u} rfl rfl) := by
  obtain ⟨⟨k, ⟨⟩, ps'⟩, f, J, hJ⟩ := exists_isMerging D (⟨q, PUnit.unit, ps⟩ : State.{u} [])
  obtain ⟨y', hy', e⟩ := hJ.forward.exists_birth hB
  have hm : (⟨k + 1, PUnit.unit, ps'.map fun p => (p.1.succ, p.2.succ)⟩ :
      State.{u} []).IsMerged := fun p hp => by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    exact congrArg Fin.succ (hJ.merged p' hp')
  exact hW.reduces_of_square (reduces_of_mem hm hJ.merged (hpull k ps' hJ.merged)) hy' hJ.forward
    hJ.surjective hJ.linked e

end BordismPresentation.Push
