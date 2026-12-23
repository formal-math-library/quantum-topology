/-
Pulls which identify no linked colours reduce.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Birth
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Join

/-!
# The cut field

A join or birth behind colours is one behind fewer between transpositions, by squares behind
colours, so pulls along moves of colours which identify no linked colours reduce with those of
joins and births of the newest colours.

## Main definitions

* `Push.HasBirthSlideSquares`: a birth slides past a transposition.
* `Push.IsShuffle`: moves made squares with two bare moves and inverse cells.
* `Push.IsJoinAt`, `Push.IsBirthAt`: joins and births behind a number of colours.

## Main results

* `Push.IsMergeBase.reduces_cut`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A birth slides past a transposition as cells backward. -/
def HasBirthSlideSquares : Prop :=
  ∀ q : ℕ, ∃ S : MoveSquare (TailMove.birth D (q + 1) []) (TailMove.birth D q []).behind
    (TailMove.transpose D q []) (TailMove.idle D (q + 2) []), S.IsPull

/-- Joins behind a number of colours. -/
inductive IsJoinAt : ℕ → ∀ {q r : ℕ}, TailMove D q r → Prop
  /-- The two newest colours joined. -/
  | join (q : ℕ) : IsJoinAt 0 (TailMove.join D q [])
  /-- A further colour. -/
  | behind {n q r : ℕ} {T : TailMove D q r} : IsJoinAt n T → IsJoinAt (n + 1) T.behind

/-- Births behind a number of colours. -/
inductive IsBirthAt : ℕ → ∀ {q r : ℕ}, TailMove D q r → Prop
  /-- A newest colour born. -/
  | birth (q : ℕ) : IsBirthAt 0 (TailMove.birth D q [])
  /-- A further colour. -/
  | behind {n q r : ℕ} {T : TailMove D q r} : IsBirthAt n T → IsBirthAt (n + 1) T.behind

variable {D}

/-- A move with inverse cells along a bijection, made a square with two bare moves. -/
structure IsShuffle {q r : ℕ} (U : TailMove D q r) : Prop where
  /-- It has inverse cells. -/
  inverse : U.IsInverse
  /-- It is a bijection of the colours. -/
  bijective : Function.Bijective U.map.toFun
  /-- It has no pairs. -/
  bare : U.source = [] ∧ U.target = []
  /-- It makes a square with two bare moves and doing nothing. -/
  square : ∃ (k n : ℕ) (A : TailMove D q k) (B : TailMove D k r) (I : TailMove D r r),
    IsBareMove D A ∧ IsBareMove D B ∧ TailMove.IsNeutral D n I ∧
      ∃ S : MoveSquare A U B I, S.IsPush

/-- A function behind a further colour is bijective with it. -/
theorem bijective_behindFun {q k : ℕ} {f : Fin q → Fin k} (hf : Function.Bijective f) :
    Function.Bijective (Forest.behindFun f) :=
  ⟨fun x y e => by
    rcases behindFun_eq e with rfl | ⟨x', y', rfl, rfl, e'⟩
    · rfl
    · exact congrArg Fin.succ (hf.1 e'), surjective_behindFun hf.2⟩

/-- A transposition of colours is bijective. -/
theorem bijective_transposeFun (q : ℕ) : Function.Bijective (Forest.transposeFun q) := by
  refine Function.Involutive.bijective fun x => ?_
  cases x using Fin.cases with
  | zero => rfl
  | succ x => cases x using Fin.cases <;> rfl

/-- Shuffles stay so behind a further colour. -/
theorem IsShuffle.behind {q r : ℕ} {U : TailMove D q r} (h : IsShuffle U) :
    IsShuffle U.behind where
  inverse := h.inverse.behind
  bijective := bijective_behindFun h.bijective
  bare := by simp [TailMove.behind, h.bare.1, h.bare.2]
  square := by
    obtain ⟨k, n, A, B, I, hA, hB, hI, S, hS⟩ := h.square
    exact ⟨_, _, _, _, _, hA.behind, hB.behind, hI.behind, S.behind, hS.behind⟩

/-- A bare move carrying pairs starts from them. -/
theorem IsBareMove.withPairs_source {q r : ℕ} {T : TailMove D q r} (hT : IsBareMove D T)
    (ps : List (Fin q × Fin q)) : (T.withPairs ps).source = ps := by
  rw [TailMove.withPairs_source, hT.source_eq, List.append_nil]

/-- A bare move carrying pairs ends at their images. -/
theorem IsBareMove.withPairs_target {q r : ℕ} {T : TailMove D q r} (hT : IsBareMove D T)
    (ps : List (Fin q × Fin q)) : (T.withPairs ps).target = T.map.mapPairs ps := by
  rw [TailMove.withPairs_target, hT.target_eq, List.append_nil]

/-- Joins behind colours are bare. -/
theorem IsJoinAt.bare {n q r : ℕ} {T : TailMove D q r} (h : IsJoinAt D n T) : IsBareMove D T := by
  induction h with
  | join q => exact .join q
  | behind _ ih => exact ih.behind

/-- Births behind colours are bare. -/
theorem IsBirthAt.bare {n q r : ℕ} {T : TailMove D q r} (h : IsBirthAt D n T) :
    IsBareMove D T := by
  induction h with
  | birth q => exact .birth q
  | behind _ ih => exact ih.behind

/-- The bare moves are joins, births or invertible moves along bijections. -/
theorem IsBareMove.classify {q r : ℕ} {T : TailMove D q r} (hT : IsBareMove D T) :
    (∃ n, IsJoinAt D n T) ∨ (∃ n, IsBirthAt D n T) ∨
      (T.IsInverse ∧ Function.Bijective T.map.toFun) := by
  induction hT with
  | transpose q =>
    exact .inr (.inr ⟨TailMove.isInverse_transpose q [], bijective_transposeFun q⟩)
  | join q => exact .inl ⟨0, .join q⟩
  | birth q => exact .inr (.inl ⟨0, .birth q⟩)
  | behind _ ih =>
    rcases ih with ⟨n, h⟩ | ⟨n, h⟩ | ⟨h, h'⟩
    · exact .inl ⟨n + 1, h.behind⟩
    · exact .inr (.inl ⟨n + 1, h.behind⟩)
    · exact .inr (.inr ⟨h.behind, bijective_behindFun h'⟩)

/-- A join behind colours slides to one behind one fewer. -/
theorem IsJoinAt.exists_square (hS : HasSlideSquares D) {n q r : ℕ} {W : TailMove D q r}
    (h : IsJoinAt D (n + 1) W) :
    ∃ (T : TailMove D q r) (U : TailMove D q q) (V : TailMove D r r),
      IsJoinAt D n T ∧ IsShuffle U ∧ IsBareMove D V ∧ V.IsInverse ∧
        Function.Bijective V.map.toFun ∧ ∃ S : MoveSquare T U V W, S.IsPull := by
  induction n generalizing q r W with
  | zero =>
    cases h with
    | behind h' =>
      cases h'
      rename_i m
      obtain ⟨S, hS'⟩ := hS m
      refine ⟨_, _, _, .join _, ⟨?_, ?_, ⟨rfl, rfl⟩, ?_⟩, .transpose m,
        TailMove.isInverse_transpose m [], bijective_transposeFun m, S, hS'⟩
      · exact (TailMove.isInverse_transpose m []).behind.seq
          (TailMove.isInverse_transpose _ []) rfl
      · exact (bijective_transposeFun (m + 1)).comp
          (bijective_behindFun (bijective_transposeFun m))
      · exact ⟨_, _, _, _, _, (IsBareMove.transpose m).behind, IsBareMove.transpose (m + 1),
          .idle _, _, TailMove.isPush_seqSquare _ _ rfl⟩
  | succ n ih =>
    cases h with
    | behind h' =>
      obtain ⟨T, U, V, hT, hU, hV, hV', hb, S, hS'⟩ := ih h'
      exact ⟨_, _, _, hT.behind, hU.behind, hV.behind, hV'.behind, bijective_behindFun hb,
        S.behind, hS'.behind⟩

/-- A birth behind colours slides to one behind one fewer. -/
theorem IsBirthAt.exists_square (hS : HasBirthSlideSquares D) {n q r : ℕ}
    {U : TailMove D q r} (h : IsBirthAt D (n + 1) U) :
    ∃ (m : ℕ) (T : TailMove D q r) (V : TailMove D r r) (I : TailMove D r r),
      IsBirthAt D n T ∧ TailMove.IsNeutral D m I ∧ IsBareMove D V ∧ V.IsInverse ∧
        Function.Bijective V.map.toFun ∧ ∃ S : MoveSquare T U V I, S.IsPull := by
  induction n generalizing q r U with
  | zero =>
    cases h with
    | behind h' =>
      cases h'
      rename_i m
      obtain ⟨S, hS'⟩ := hS m
      exact ⟨_, _, _, _, .birth _, .idle _, .transpose m, TailMove.isInverse_transpose m [],
        bijective_transposeFun m, S, hS'⟩
  | succ n ih =>
    cases h with
    | behind h' =>
      obtain ⟨m, T, V, I, hT, hI, hV, hV', hb, S, hS'⟩ := ih h'
      exact ⟨_, _, _, _, hT.behind, hI.behind, hV.behind, hV'.behind, bijective_behindFun hb,
        S.behind, hS'.behind⟩

variable {W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop} (hW : IsMergeBase D W)
include hW

/-- A pull along a birth behind colours reduces when those of the newest colour do. -/
theorem IsMergeBase.reduces_birthAt (hS : HasBirthSlideSquares D)
    (hb : ∀ (q : ℕ) (ps : List (Fin q × Fin q)),
      Reduces D W ((TailMove.birth D q ps).pullAt.{w, v, u₁, u} rfl rfl)) :
    ∀ {n q r : ℕ} {U : TailMove D q r}, IsBirthAt D n U → ∀ (ps : List (Fin q × Fin q))
      {ps' : List (Fin r × Fin r)} (hs : (U.withPairs ps).source = ps)
      (ht : (U.withPairs ps).target = ps'),
      Reduces D W ((U.withPairs ps).pullAt.{w, v, u₁, u} hs ht) := by
  intro n
  induction n with
  | zero =>
    intro q r U hU ps ps' hs ht
    cases hU
    revert hs ht
    rw [show (TailMove.birth D q []).withPairs ps = TailMove.birth D q ps from
      TailMove.ofDrop_withPairs D _ _ _ _ ps]
    intro hs ht
    subst ht
    exact hb q ps
  | succ n ih =>
    intro q r U hU ps ps' hs ht
    obtain ⟨m, T, V, I, hT, hI, hV, hV', hVb, S₀, hS₀⟩ := hU.exists_square hS
    obtain ⟨S, hS'⟩ := hS₀.withPairs ps
    have h₀ : U.map.mapPairs ps = ps' := by
      rw [← ht, TailMove.withPairs_target, hU.bare.target_eq, List.append_nil]
    revert S
    rw [h₀]
    intro S hS'
    have hIs : (I.withPairs ps').source = ps' := by
      rw [TailMove.withPairs_source, hI.source_eq.1, List.append_nil]
    have hIt : (I.withPairs ps').target = ps' := by
      rw [TailMove.withPairs_target, hI.source_eq.2, List.append_nil]
      simp [ColourMap.mapPairs, hI.toFun_eq]
    have hVs := hV.withPairs_source (T.map.mapPairs ps)
    have hVt : (V.withPairs (T.map.mapPairs ps)).target = ps' := S.target.symm.trans hIt
    have e := hS'.pullAt_eq.{w, v, u₁, u} (hT.bare.withPairs_source ps)
      (hT.bare.withPairs_target ps) hs ht hVs hVt hIs hIt
    have hI' : (I.withPairs ps').pullAt.{w, v, u₁, u} hIs hIt = 𝟙 _ := by
      have k := (hI.isInverse.withPairs ps').pushAt_pullAt.{w, v, u₁, u} hIs hIt
      rw [hI.pushAt_eq ps' hIs hIt, Category.id_comp] at k
      exact k
    rw [hI', Category.id_comp] at e
    rw [← e]
    exact hW.reduces_comp
      (hW.reduces_pullAt_of_bijective (hV'.withPairs _) (by simpa using hVb) hVs hVt
        ((hV.withPairs _).forward_pushAt hVs hVt))
      (ih hT ps _ _)

/-- A pull along a join of unlinked colours behind others reduces when those of the newest two
do. -/
theorem IsMergeBase.reduces_joinAt (hS : HasSlideSquares D)
    (hj : ∀ (q : ℕ) (ps : List (Fin (q + 2) × Fin (q + 2))),
      ¬(⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked 0 1 →
      Reduces D W ((TailMove.join D q ps).pullAt.{w, v, u₁, u} rfl rfl)) :
    ∀ {n q r : ℕ} {T : TailMove D q r}, IsJoinAt D n T → ∀ (ps : List (Fin q × Fin q))
      {ps' : List (Fin r × Fin r)} (hs : (T.withPairs ps).source = ps)
      (ht : (T.withPairs ps).target = ps'),
      (∀ a b, T.map.toFun a = T.map.toFun b →
        (⟨q, PUnit.unit, ps⟩ : State.{u} []).Linked a b → a = b) →
      Reduces D W ((T.withPairs ps).pullAt.{w, v, u₁, u} hs ht) := by
  intro n
  induction n with
  | zero =>
    intro q r T hT ps ps' hs ht hc
    cases hT
    rename_i m
    revert hs ht
    rw [show (TailMove.join D m []).withPairs ps = TailMove.join D m ps from
      TailMove.ofDrop_withPairs D _ _ _ _ ps]
    intro hs ht
    subst ht
    exact hj m ps fun e => Fin.zero_ne_one (hc 0 1 rfl e)
  | succ n ih =>
    intro q r W' hW' ps ps' hs ht hc
    obtain ⟨T, U, V, hT, hU, hV, hV', hVb, S₀, hS₀⟩ := hW'.exists_square hS
    obtain ⟨g, hg⟩ := Function.bijective_iff_has_inverse.1 hU.bijective
    let ps₀ : List (Fin q × Fin q) := ps.map fun p => (g p.1, g p.2)
    have h₀ : U.map.mapPairs ps₀ = ps := by
      simp only [ColourMap.mapPairs, ps₀, List.map_map]
      exact List.map_id'' (fun p => Prod.ext (hg.2 p.1) (hg.2 p.2)) ps
    obtain ⟨S, hS'⟩ := hS₀.withPairs ps₀
    revert S
    rw [h₀]
    intro S hS'
    have hUs : (U.withPairs ps₀).source = ps₀ := by
      rw [TailMove.withPairs_source, hU.bare.1, List.append_nil]
    have hUt : (U.withPairs ps₀).target = ps := by
      rw [TailMove.withPairs_target, hU.bare.2, List.append_nil, h₀]
    have hVs := hV.withPairs_source (T.map.mapPairs ps₀)
    have hVt : (V.withPairs (T.map.mapPairs ps₀)).target = ps' := S.target.symm.trans ht
    have e := hS'.pullAt_eq.{w, v, u₁, u} (hT.bare.withPairs_source ps₀)
      (hT.bare.withPairs_target ps₀) hUs hUt hVs hVt hs ht
    have hcol : ∀ c, W'.map.toFun (U.map.toFun c) = V.map.toFun (T.map.toFun c) := S₀.colours
    have hct : ∀ a b, T.map.toFun a = T.map.toFun b →
        (⟨q, PUnit.unit, ps₀⟩ : State.{u} []).Linked a b → a = b := fun a b ec hl => by
      refine hU.bijective.1 (hc _ _ (by rw [hcol, hcol, ec]) ?_)
      have h := linked_map (f := U.map.toFun) hl
      rw [show (ps₀.map fun p => (U.map.toFun p.1, U.map.toFun p.2)) = ps from h₀] at h
      exact h
    obtain ⟨k, m, A, B, I, hA, hB, hI, S₁, hS₁⟩ := hU.square
    have hfun : B.map.toFun ∘ A.map.toFun = (U.withPairs ps₀).map.toFun := by
      funext c
      rw [TailMove.withPairs_toFun]
      exact (S₁.colours c).symm.trans (congrFun hI.toFun_eq _)
    have key : (W'.withPairs ps).pullAt.{w, v, u₁, u} hs ht =
        (V.withPairs (T.map.mapPairs ps₀)).pullAt hVs hVt ≫
          (T.withPairs ps₀).pullAt (hT.bare.withPairs_source ps₀) (hT.bare.withPairs_target ps₀) ≫
            (U.withPairs ps₀).pushAt hUs hUt := by
      rw [← Category.assoc, e, Category.assoc, (hU.inverse.withPairs ps₀).pullAt_pushAt hUs hUt,
        Category.comp_id]
    rw [key]
    exact hW.reduces_comp
      (hW.reduces_pullAt_of_bijective (hV'.withPairs _) (by simpa using hVb) hVs hVt
        ((hV.withPairs _).forward_pushAt hVs hVt))
      (hW.reduces_comp (ih hT ps₀ _ _ hct)
        (hW.reduces_forward (((forward_pushAt_shuffle hA hB hI hS₁ hU.bare.2 hUs hUt)).congr_fun
          hfun)))

/-- **A pull which identifies no linked colours reduces**, given the squares of births, joins and
transpositions and the pulls of births and joins between merged states. -/
theorem IsMergeBase.reduces_cut (hB : HasBirthSquares D) (hBS : HasBirthSlideSquares D)
    (hJ : HasJoinSquares D) (hA : HasAssocSquares D) (hS : HasSlideSquares D)
    (hbirth : ∀ (q : ℕ) (ps : List (Fin q × Fin q)),
      (⟨q, PUnit.unit, ps⟩ : State.{u} []).IsMerged →
      W ⟨q + 1, PUnit.unit, ps.map fun p => (p.1.succ, p.2.succ)⟩ ⟨q, PUnit.unit, ps⟩
        ((TailMove.birth D q ps).pullAt rfl rfl))
    (hjoin : ∀ (q : ℕ) (ps : List (Fin (q + 2) × Fin (q + 2))),
      (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).IsMerged →
      W ⟨q + 1, PUnit.unit, ps.map fun p => (Forest.joinFun q p.1, Forest.joinFun q p.2)⟩
        ⟨q + 2, PUnit.unit, ps⟩ ((TailMove.join D q ps).pullAt rfl rfl))
    {q r : ℕ} {T : TailMove D q r} (hT : IsColourMove D T)
    (hc : ∀ a b, T.map.toFun a = T.map.toFun b →
      (⟨q, PUnit.unit, T.source⟩ : State.{u} []).Linked a b → a = b) :
    Reduces D W (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit) := by
  obtain ⟨T₀, ps, h₀, rfl⟩ := hT.exists_bare
  rw [← TailMove.pullAt_rfl]
  have hs := h₀.withPairs_source ps
  have key : ∀ (a : List (Fin q × Fin q)) (ha : a = ps) (h₁ : (T₀.withPairs ps).source = a)
      (b : List (Fin r × Fin r)) (h₂ : (T₀.withPairs ps).target = b),
      (∀ x y, T₀.map.toFun x = T₀.map.toFun y →
        (⟨q, PUnit.unit, a⟩ : State.{u} []).Linked x y → x = y) →
      Reduces D W ((T₀.withPairs ps).pullAt.{w, v, u₁, u} h₁ h₂) := by
    rintro _ rfl h₁ b h₂ hc'
    rcases h₀.classify with ⟨n, h⟩ | ⟨n, h⟩ | ⟨h, hb⟩
    · exact hW.reduces_joinAt hS (hW.reduces_join hJ hA hS hjoin) h _ h₁ h₂ hc'
    · exact hW.reduces_birthAt hBS (hW.reduces_birth hB hbirth) h _ h₁ h₂
    · exact hW.reduces_pullAt_of_bijective (h.withPairs _) (by simpa using hb) h₁ h₂
        ((h₀.withPairs _).forward_pushAt h₁ h₂)
  exact key _ hs rfl _ rfl fun x y e => hc x y (by simpa using e)

end BordismPresentation.Push
