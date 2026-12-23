/-
A join pulled back and pushed is a pair step.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Split.Bubble
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Split.FreshLoop
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Unique.Scanned

/-!
# Splits followed by joins

At two letters of two fresh colours a split followed by its join is `μ†` followed by `μ` at the
second letter, so a pair step.  Scans carry this from distinct colours to every state, and behind
further colours.  So a split followed by its join reduces once the moves of pairs and the planar
loops do.

## Main results

* `Push.pairStep_secondLoop`: `μ†` followed by `μ` at the second letter is a pair step.
* `Push.IsColourMove.pairStep_pullPush`: pulls of joins followed by their pushes are pair steps.
* `Push.IsMergeBase.reduces_split`: they reduce.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer tensorId tensorHom tensorHom₂ tensorIso
  swapHead)

noncomputable section

namespace BordismPresentation.Push

open Planar

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B]

/-- A conjugate by a keeping scan, in front of what follows. -/
theorem keep_conj_hom {W W' Q U : B} {g : W ⟶ W'} {O : W' ⟶ Q} {O₁ : W ⟶ Q} (S : g ≫ O ≅ O₁)
    (y : O ⟶ O) (t : Q ⟶ U) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (S ≪≫ (ρ_ _).symm) t ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso O₁ (λ_ t))).inv ≫
      g ◁ y ▷ t ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (S ≪≫ (ρ_ _).symm) t ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso O₁ (λ_ t))).hom = (S.inv ≫ g ◁ y ≫ S.hom) ▷ t := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A comparison followed by its reverse, given that they compose to a loop on the forest. -/
theorem pullPush_loop {X Y Z I : B} {O : X ⟶ Y} {O' : X ⟶ Z} {F : Y ⟶ Z} {Dr : Z ⟶ I} {E : Y ⟶ I}
    (M : O ≫ F ≅ O') (N₀ : F ≫ 𝟙 Z ≅ 𝟙 Y ≫ F) (d : E ⟶ F ≫ Dr) (d' : F ≫ Dr ⟶ E)
    {Z₁ : 𝟙 Y ⟶ 𝟙 Y} {W : O' ⟶ O'} (hd : d' ≫ d = (λ_ _).inv ≫ Z₁ ▷ (F ≫ Dr) ≫ (λ_ _).hom)
    (hN : N₀ = ρ_ F ≪≫ (λ_ F).symm) (e : outLoop O Z₁ ▷ F ≫ M.hom = M.hom ≫ W) :
    (M.inv ▷ (𝟙 Z ≫ Dr) ≫ (α_ _ _ _).hom ≫
        O ◁ ((α_ _ _ _).inv ≫ N₀.hom ▷ Dr ≫ (α_ _ _ _).hom ≫ 𝟙 Y ◁ d')) ≫
      O ◁ (𝟙 Y ◁ d ≫ (α_ _ _ _).inv ≫ N₀.inv ▷ Dr ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        M.hom ▷ (𝟙 Z ≫ Dr) = W ▷ (𝟙 Z ≫ Dr) := by
  have hW : M.inv ≫ outLoop O Z₁ ▷ F ≫ M.hom = W := by rw [e, Iso.inv_hom_id_assoc]
  subst hN
  dsimp [whiskerRightIso]
  calc
    _ = M.inv ▷ (𝟙 Z ≫ Dr) ≫ (α_ _ _ _).hom ≫ O ◁ ((α_ _ _ _).inv ≫
        ((ρ_ F).hom ≫ (λ_ F).inv) ▷ Dr ≫ (α_ _ _ _).hom ≫ 𝟙 Y ◁ (d' ≫ d) ≫ (α_ _ _ _).inv ≫
          ((λ_ F).hom ≫ (ρ_ F).inv) ▷ Dr ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
            M.hom ▷ (𝟙 Z ≫ Dr) := by bicategory
    _ = (M.inv ≫ outLoop O Z₁ ▷ F ≫ M.hom) ▷ (𝟙 Z ≫ Dr) := by
      rw [hd, outLoop]; bicategory
    _ = _ := by rw [hW]

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

variable (D) in
/-- The split of the two newest colours and the join give `μ†` followed by `μ` at a slot. -/
theorem joinDrop_loop (q : ℕ) :
    ((λ_ _).inv ≫ (joinUnit D q).inv ▷ _ ≫
        tensorHom₂ (𝟙 (𝟙 D.obj)) (tensorHom₂ D.muDagger (𝟙 _)) ▷ _ ≫
          (Forest.joinPadded D.counit D.rightUnit q).inv) ≫
      ((Forest.joinPadded D.counit D.rightUnit q).hom ≫
        tensorHom₂ (𝟙 (𝟙 D.obj)) (tensorHom₂ D.mu (𝟙 _)) ▷ _ ≫ (joinUnit D q).hom ▷ _ ≫
          (λ_ _).hom) =
      (λ_ (Forest.pantsHead D.mul (Forest.slots D.obj q) ≫
            Forest.dropAll D.counit (q + 1))).inv ≫
        ((joinUnit D q).inv ≫ tensorHom₂ (𝟙 (𝟙 D.obj))
            (tensorHom₂ (D.muDagger ≫ D.mu) (𝟙 (𝟙 (Forest.slots D.obj q)))) ≫
          (joinUnit D q).hom) ▷ _ ≫ (λ_ _).hom := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc (tensorHom₂ (𝟙 (𝟙 D.obj)) (tensorHom₂ D.muDagger (𝟙 _))),
    ← Canon.HomFunctor.tensorHom₂_comp, Category.comp_id, ← Canon.HomFunctor.tensorHom₂_comp,
    Category.comp_id]

/-- The pull of a move followed by its push. -/
def PullPushStep {q r : ℕ} (T : TailMove D q r) {L : List PUnit.{u + 1}}
    (c : NestColouring q L) : Prop :=
  PairStep D ⟨r, c.map T.map.toFun, T.target⟩ ⟨r, c.map T.map.toFun, T.target⟩
    (T.pull c ≫ T.push c)

variable (hD : D.IsRibbon) (hM : D.ModularityLaw)
  (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
  (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))

section Steps

include hb ht hj ha

/-- An effect-free scan keeps a pull followed by its push a pair step. -/
theorem PullPushStep.scanned {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T)
    {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') {c : NestColouring q L'}
    {s : NestScanned q L} (hs : scanAct f c = s) (h : PullPushStep T c) :
    PullPushStep (T.moved s.effect) s.colouring :=
  hs ▸ scanned_pullPush (isScanStable_pairStep hb ht hj ha) PairStep.planar
    (isScanNatural_of_isBraidNatural _ _ hb (isBraidNatural_map ht hj ha hT.isTailMove)) f c h

include hD hM hP hT

/-- **`μ†` followed by `μ` at the second letter is a pair step.** -/
theorem pairStep_secondLoop {q : ℕ} {L : List PUnit.{u + 1}} (c d : Fin q)
    (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    PairStep D (⟨q, (c, d, cs), ps⟩ : State (PUnit.unit :: PUnit.unit :: L))
      ⟨q, (c, d, cs), ps⟩
      ((tensorHom₂ (𝟙 (𝟙 D.obj))
        (tensorHom₂ (D.muDagger ≫ D.mu) (𝟙 (Forest.openForest D.mul D.unit q cs)) ▷
          Forest.act D.mul q d) ▷ Forest.act D.mul q c) ▷ tail D ps) := by
  let y := tensorHom₂ (D.muDagger ≫ D.mu)
    (𝟙 (Forest.openForest D.mul D.unit q (L := PUnit.unit :: L) (c, cs))) ▷ Forest.act D.mul q d
  have hz : muDaggerHead D (PUnit.unit :: L) ≫ muHead D (PUnit.unit :: L) =
      (tensorId D.obj _).inv ≫ tensorHom₂ (D.muDagger ≫ D.mu) (𝟙 (𝟙 _)) ≫
        (tensorId D.obj _).hom := by
    simp only [muDaggerHead, muHead, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% Canon.HomFunctor.tensorHom₂_comp, Category.comp_id]
  have h₁ : PairStep D (⟨q, (d, c, cs), ps⟩ : State (PUnit.unit :: PUnit.unit :: L))
      ⟨q, (d, c, cs), ps⟩ (y ▷ tail D ps) := by
    refine (congrArg (PairStep D (⟨q, (d, c, cs), ps⟩ : State (PUnit.unit :: PUnit.unit :: L))
      ⟨q, (d, c, cs), ps⟩) ?_).mp (scansToSteps_muLoop hb ht hj ha hP hT hD hM
        (PUnit.unit :: L) ⟨q, (d, c, cs), ps⟩)
    rw [hz]
    exact whiskerLoop (Forest.act D.mul q d) (tail D ps)
      (tensorHom₂_whiskerRight (D.muDagger ≫ D.mu)
        (Forest.openForest D.mul D.unit q (L := PUnit.unit :: L) (c, cs)))
  have h₂ := (isScanStable_pairStep hb ht hj ha).layer
    (.swap PUnit.unit PUnit.unit L) h₁
  refine (congrArg (PairStep D (⟨q, (c, d, cs), ps⟩ : State (PUnit.unit :: PUnit.unit :: L))
    ⟨q, (c, d, cs), ps⟩) ?_).mp h₂
  let S := Forest.exchangeCell (i := D.unit) (Forest.pass D.mul D.assoc D.braid q c d) cs
  refine (keep_conj_hom S y (tail D ps)).trans (congrArg (· ▷ tail D ps) ?_)
  rw [Iso.inv_comp_eq]
  have h := Move.exchange_natural (f := Forest.openForest D.mul D.unit q cs)
    (Forest.pass D.mul D.assoc D.braid q c d) (D.muDagger ≫ D.mu) (𝟙 (𝟙 D.obj)) (𝟙 _)
  rw [Canon.HomFunctor.tensorHom₂_id, id_whiskerRight] at h
  exact h

/-- At two fresh colours the split followed by the join is a pair step. -/
theorem pullPushStep_join {q : ℕ} {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    PullPushStep (TailMove.join D q []) (L := PUnit.unit :: PUnit.unit :: L)
      ((0 : Fin (q + 2)), NestColouring.map (L := PUnit.unit :: L) Fin.succ
        ((0 : Fin (q + 1)), cs.map Fin.succ)) := by
  let F := Forest.ColourMap.join D.assoc D.braid q
  have k := pairStep_secondLoop hD hM hb ht hj ha hP hT (q := q + 1)
    (F.toFun 0) (F.toFun (Fin.succ 0)) (((cs.map Fin.succ).map Fin.succ).map F.toFun) []
  refine (congrArg (PairStep D _ _) ?_).mpr k
  dsimp only [TailMove.pull, TailMove.push, TailMove.join, TailMove.ofDrop]
  refine pullPush_loop _ _ _ _ (joinDrop_loop D q) rfl ?_
  refine (congrArg (fun k => k ▷ _ ≫ _)
    (Forest.outLoop_secondSlot D (D.muDagger ≫ D.mu) cs)).trans ?_
  have k₂ := Forest.mapCell_natural (F := F) (h := Forest.addJoin D.leftUnit q) (L := L)
    (Fin.succ 0) ((cs.map Fin.succ).map Fin.succ) (D.muDagger ≫ D.mu) (y := 𝟙 _) (y' := 𝟙 _)
    ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact Forest.mapCell_natural (F := F) (h := Forest.addJoin D.leftUnit q)
    (L := PUnit.unit :: L) (0 : Fin (q + 2))
    (Fin.succ 0, (cs.map Fin.succ).map Fin.succ) (𝟙 (𝟙 D.obj)) k₂

omit hD hM hP hT in
/-- Pair steps at distinct colours without pairs give them at every state. -/
theorem pullPushStep_spread {q r : ℕ} {M : DropMove D q r}
    {d : M.map.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q}
    (hm : ∀ ps, IsColourMove D (TailMove.ofDrop D M.map M.cups M.drop d ps))
    (h₀ : PullPushStep (TailMove.ofDrop D M.map M.cups M.drop d []) (distinct.{u} q)) :
    ∀ (ps : List (Fin q × Fin q)) {L : List PUnit.{u + 1}} (c : NestColouring q L),
      PullPushStep (TailMove.ofDrop D M.map M.cups M.drop d ps) c
  | [], L, c => by
    have key : ∀ {L₁ L₂ : List PUnit.{u + 1}} {c₁ : NestColouring q L₁}
        {c₂ : NestColouring q L₂}, Reach c₁ c₂ →
        PullPushStep (TailMove.ofDrop D M.map M.cups M.drop d []) c₁ →
        PullPushStep (TailMove.ofDrop D M.map M.cups M.drop d []) c₂ := by
      intro L₁ L₂ c₁ c₂ h h₁
      induction h with
      | refl => exact h₁
      | scan f hf _ ih =>
        have k := PullPushStep.scanned hb ht hj ha (hm []) f hf (ih h₁)
        exact (congrArg (fun T => PullPushStep T _) (moved_keep _)).mp k
    exact key (reach_distinct c) h₀
  | (a, b) :: ps, L, c => by
    have k := PullPushStep.scanned hb ht hj ha (hm ps) (.of (.pair L))
      (c := ((a, b, c) : NestColouring q (PUnit.unit :: PUnit.unit :: L)))
      (s := ⟨q, .pair a b, c⟩) rfl
      (pullPushStep_spread hm h₀ ps (L := PUnit.unit :: PUnit.unit :: L) (a, b, c))
    exact (congrArg (fun T => PullPushStep T c)
      ((moved_pair _ a b).trans (TailMove.ofDrop_cons D _ _ _ _ ps a b))).mp k

omit hD hM hb ht hj ha hP hT in
/-- A move carrying pairs is one of colours when it is without them. -/
theorem IsColourMove.withPairs {q r : ℕ} {T : TailMove D q r} (h : IsColourMove D T) :
    ∀ ps : List (Fin q × Fin q), IsColourMove D (T.withPairs ps)
  | [] => h
  | (a, b) :: ps => (IsColourMove.withPairs h ps).cons a b

/-- A move without pairs which identifies two colours is given by a comparison of dropped
colours which pulls and pushes to pair steps at distinct colours. -/
theorem IsBareMove.exists_pullPushStep {q r : ℕ} {T : TailMove D q r} (hT₀ : IsBareMove D T)
    {a b : Fin q} (hab : a ≠ b) (e : T.map.toFun a = T.map.toFun b) :
    ∃ (M : DropMove D q r) (d : M.map.hom ≫ Forest.dropAll D.counit r ⟶
      Forest.dropAll D.counit q), T = TailMove.ofDrop D M.map M.cups M.drop d [] ∧
      PullPushStep (TailMove.ofDrop D M.map M.cups M.drop d []) (distinct.{u} q) := by
  induction hT₀ with
  | transpose q =>
    refine absurd ?_ hab
    exact (Function.LeftInverse.injective (g := Forest.transposeFun q) (fun c => by
      cases c using Fin.cases with
      | zero => rfl
      | succ c => cases c using Fin.cases <;> rfl)) e
  | birth q => exact absurd (Fin.succ_injective _ e) hab
  | join q =>
    exact ⟨.ofMove _ _ _, _, rfl, pullPushStep_join hD hM hb ht hj ha hP hT (distinct.{u} q)⟩
  | @behind q r T hT' ih =>
    obtain ⟨a', b', hab', e'⟩ : ∃ a' b', a' ≠ b' ∧ T.map.toFun a' = T.map.toFun b' := by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd rfl hab
        | succ b => exact absurd e.symm (Fin.succ_ne_zero _)
      | succ a =>
        cases b using Fin.cases with
        | zero => exact absurd e (Fin.succ_ne_zero _)
        | succ b => exact ⟨a, b, fun h => hab (congrArg _ h), Fin.succ_injective _ e⟩
    obtain ⟨M, d, rfl, h₀⟩ := ih hab' e'
    refine ⟨M.behind, _, TailMove.behind_ofDrop M d, ?_⟩
    have k := PullPushStep.scanned hb ht hj ha hT'.isColourMove
      (.of (.cap (List.replicate q PUnit.unit)))
      (c := distinct.{u} q) (s := ⟨q + 1, .colour, distinct.{u} (q + 1)⟩) rfl h₀
    exact (congrArg (fun T => PullPushStep T (distinct.{u} (q + 1)))
      ((moved_colour _).trans (TailMove.behind_ofDrop M d))).mp k

/-- **A pull which splits followed by its push is a pair step.** -/
theorem IsColourMove.pairStep_pullPush {q r : ℕ} {T : TailMove D q r} (hc : IsColourMove D T)
    {a b : Fin q} (hab : a ≠ b) (e : T.map.toFun a = T.map.toFun b) {L : List PUnit.{u + 1}}
    (c : NestColouring q L) : PullPushStep T c := by
  obtain ⟨T₀, ps, h₀, rfl⟩ := hc.exists_bare
  have hmap : ∀ ps : List (Fin q × Fin q), (T₀.withPairs ps).map = T₀.map := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => exact ih
  rw [hmap] at e
  obtain ⟨M, d, rfl, k⟩ := h₀.exists_pullPushStep hD hM hb ht hj ha hP hT hab e
  rw [TailMove.ofDrop_withPairs]
  refine pullPushStep_spread hb ht hj ha (fun ps => ?_) k ps c
  rw [← TailMove.ofDrop_withPairs]
  exact h₀.isColourMove.withPairs ps

/-- **A split followed by its join reduces** when moves of pairs and planar loops do. -/
theorem IsMergeBase.reduces_split
    {W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop} (hW : IsMergeBase D W)
    (hpush : ∀ {q r : ℕ} {T : TailMove D q r}, IsPairMove D T →
      Reduces D W (T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit))
    (hpull : ∀ {q r : ℕ} {T : TailMove D q r}, IsPairMove D T →
      Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit))
    (hplanar : ∀ {s : State.{u} []} {z : s.value D ⟶ s.value D}, IsPlanar D s z →
      Reduces D W z)
    {q r : ℕ} {T : TailMove D q r} (hc : IsColourMove D T) {a b : Fin q} (hab : a ≠ b)
    (e : T.map.toFun a = T.map.toFun b) :
    Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit ≫
      T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit) :=
  hW.reduces_pairStep hpush hpull hplanar
    (hc.pairStep_pullPush hD hM hb ht hj ha hP hT hab e _)

end Steps

end BordismPresentation.Push
