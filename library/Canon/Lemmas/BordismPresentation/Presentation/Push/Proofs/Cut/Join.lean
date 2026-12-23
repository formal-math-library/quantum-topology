/-
Pulls along joins of unlinked colours reduce.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Merging
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Ends

/-!
# Splittings which disconnect reduce

A pull along a join of two unlinked colours is carried along joins of other linked colours, and
by associativity along joins of one of the two with a colour linked to it, to a pull of fewer
colours.  A slide by transpositions exchanges the two.  So it reduces to a class with the pulls
between merged states.

## Main definitions

* `Push.HasJoinSquares`, `Push.HasAssocSquares`, `Push.HasSlideSquares`: the squares used.

## Main results

* `Push.exists_join`: functions of the other colours carry pulls along joins.
* `Push.forward_pushAt_shuffle`: a move made a square with two bare moves pushes forward.
* `Push.IsMergeBase.reduces_join`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Joins commute with the bare moves of the other colours as cells backward and forward. -/
def HasJoinSquares : Prop :=
  ∀ {q r : ℕ} {U : TailMove D q r}, IsBareMove D U →
    ∃ S : MoveSquare (TailMove.join D q []) U.behind.behind U.behind (TailMove.join D r []),
      S.IsMate

/-- Joins associate as cells backward and forward. -/
def HasAssocSquares : Prop :=
  ∀ q : ℕ,
    (∃ S : MoveSquare (TailMove.join D (q + 1) []) (TailMove.join D q []).behind
      (TailMove.join D q []) (TailMove.join D q []), S.IsMate) ∧
    ∃ S : MoveSquare (TailMove.join D q []).behind (TailMove.join D (q + 1) [])
      (TailMove.join D q []) (TailMove.join D q []), S.IsMate

/-- A join slides past two transpositions as cells backward. -/
def HasSlideSquares : Prop :=
  ∀ q : ℕ, ∃ S : MoveSquare (TailMove.join D (q + 1) [])
    ((TailMove.transpose D q []).behind.seq (TailMove.transpose D (q + 1) []) rfl)
    (TailMove.transpose D q []) (TailMove.join D q []).behind, S.IsPull

variable {D}

/-- The function of a further colour commutes with joining the two newest. -/
theorem joinFun_behindFun {q k : ℕ} (f : Fin q → Fin k) (i : Fin (q + 2)) :
    Forest.joinFun k (Forest.behindFun (Forest.behindFun f) i) =
      Forest.behindFun f (Forest.joinFun q i) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Two steps of a further colour compose. -/
theorem behindFun_comp {q k l : ℕ} (f : Fin q → Fin k) (g : Fin k → Fin l) :
    Forest.behindFun (g ∘ f) = Forest.behindFun g ∘ Forest.behindFun f := by
  funext i
  cases i using Fin.cases <;> rfl

/-- A further colour keeps the identity. -/
theorem behindFun_id (q : ℕ) : Forest.behindFun (id : Fin q → Fin q) = id := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Functions of the other colours carry pulls along joins. -/
theorem exists_join (hJ : HasJoinSquares D) {q k : ℕ} {f : Fin q → Fin k}
    (hf : IsMoveFun D f) : ∀ (ps : List (Fin (q + 2) × Fin (q + 2)))
      (ps' : List (Fin (k + 2) × Fin (k + 2))),
      ps' = ps.map (fun p => (Forest.behindFun (Forest.behindFun f) p.1,
        Forest.behindFun (Forest.behindFun f) p.2)) →
      ∃ y y',
        Forward D (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []) ⟨k + 2, PUnit.unit, ps'⟩
          (Forest.behindFun (Forest.behindFun f)) y ∧
        Forward D (⟨q + 1, PUnit.unit,
            ps.map fun p => (Forest.joinFun q p.1, Forest.joinFun q p.2)⟩ : State.{u} [])
          ⟨k + 1, PUnit.unit, ps'.map fun p => (Forest.joinFun k p.1, Forest.joinFun k p.2)⟩
          (Forest.behindFun f) y' ∧
        (TailMove.join D q ps).pullAt rfl rfl ≫ y =
          y' ≫ (TailMove.join D k ps').pullAt rfl rfl := by
  induction hf with
  | id q =>
    intro ps ps' h
    obtain rfl : ps' = ps := by
      rw [h, behindFun_id, behindFun_id]
      exact List.map_id' ps
    exact ⟨𝟙 _, 𝟙 _,
      (Forward.id _).congr_fun (by rw [behindFun_id, behindFun_id]),
      (Forward.id _).congr_fun (behindFun_id q).symm,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | @move q k T hT h =>
    intro ps ps' hps
    obtain ⟨T₀, ps₀, hT₀, rfl⟩ := hT.exists_bare
    obtain rfl : ps₀ = [] := by
      rw [TailMove.withPairs_source] at h
      exact (List.append_eq_nil_iff.1 h).1
    obtain ⟨S₀, hS₀⟩ := hJ hT₀
    obtain ⟨S, hS⟩ := hS₀.withPairs ps
    have hU : (T₀.behind.behind.withPairs ps).source = ps := by
      rw [TailMove.withPairs_source, hT₀.behind.behind.source_eq, List.append_nil]
    have hU' : (T₀.behind.behind.withPairs ps).target = ps' := by
      rw [TailMove.withPairs_target, hT₀.behind.behind.target_eq, List.append_nil, hps]
      rfl
    have hV : (T₀.behind.withPairs
        ((TailMove.join D q []).map.mapPairs ps)).source =
          ps.map fun p => (Forest.joinFun q p.1, Forest.joinFun q p.2) := by
      rw [TailMove.withPairs_source, hT₀.behind.source_eq, List.append_nil]
      rfl
    have hV' : (T₀.behind.withPairs ((TailMove.join D q []).map.mapPairs ps)).target =
        ps'.map fun p => (Forest.joinFun k p.1, Forest.joinFun k p.2) := by
      rw [TailMove.withPairs_target, hT₀.behind.target_eq, List.append_nil, hps]
      simp only [ColourMap.mapPairs, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      exact Prod.ext (joinFun_behindFun _ p.1).symm (joinFun_behindFun _ p.2).symm
    refine ⟨_, _,
      ((hT₀.behind.behind.withPairs ps).forward_pushAt hU hU').congr_fun
        (TailMove.withPairs_toFun _ _),
      ((hT₀.behind.withPairs _).forward_pushAt hV hV').congr_fun
        (TailMove.withPairs_toFun _ _), ?_⟩
    revert S
    rw [show ((TailMove.join D q []).withPairs ps) = TailMove.join D q ps from
        TailMove.ofDrop_withPairs D _ _ _ _ ps,
      show ((TailMove.join D k []).withPairs (T₀.behind.behind.map.mapPairs ps)) =
          TailMove.join D k (T₀.behind.behind.map.mapPairs ps) from
        TailMove.ofDrop_withPairs D _ _ _ _ _]
    intro S hS
    subst hps
    exact hS.pullAt_pushAt_eq rfl rfl hU hU' hV hV' rfl rfl
  | @comp q k l f g _ _ ihf ihg =>
    intro ps ps' h
    obtain ⟨y, y', hy, hy', e⟩ := ihf ps _ rfl
    obtain ⟨z, z', hz, hz', e'⟩ := ihg (ps.map fun p => (Forest.behindFun (Forest.behindFun f) p.1,
      Forest.behindFun (Forest.behindFun f) p.2)) ps'
      (h.trans (by rw [behindFun_comp, behindFun_comp]; simp only [List.map_map]; rfl))
    refine ⟨y ≫ z, y' ≫ z', (hy.comp hz).congr_fun (by rw [behindFun_comp, behindFun_comp]),
      (hy'.comp hz').congr_fun (behindFun_comp f g).symm, ?_⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) e).trans
      ((Category.assoc _ _ _).trans ((congrArg (y' ≫ ·) e').trans (Category.assoc _ _ _).symm)))

/-- A move which two bare moves and doing nothing make a square with pushes forward. -/
theorem forward_pushAt_shuffle {q r k n : ℕ} {A : TailMove D q r} {B : TailMove D r k}
    {U : TailMove D q k} {I : TailMove D k k} (hA : IsBareMove D A) (hB : IsBareMove D B)
    (hI : TailMove.IsNeutral D n I) {S₀ : MoveSquare A U B I} (hS₀ : S₀.IsPush)
    (hU : U.target = [])
    {ps : List (Fin q × Fin q)} {ps' : List (Fin k × Fin k)}
    (h : (U.withPairs ps).source = ps) (h' : (U.withPairs ps).target = ps') :
    Forward D (⟨q, PUnit.unit, ps⟩ : State.{u} []) ⟨k, PUnit.unit, ps'⟩
      (B.map.toFun ∘ A.map.toFun) ((U.withPairs ps).pushAt h h') := by
  obtain ⟨S, hS⟩ := hS₀.withPairs ps
  have h₀ : U.map.mapPairs ps = ps' := by
    rw [← h', TailMove.withPairs_target, hU, List.append_nil]
  have hfun : ∀ c, U.map.toFun c = B.map.toFun (A.map.toFun c) := fun c =>
    (congrFun hI.toFun_eq (U.map.toFun c)).symm.trans (S₀.colours c)
  have hAs : (A.withPairs ps).source = ps := by
    rw [TailMove.withPairs_source, hA.source_eq, List.append_nil]
  have hAt : (A.withPairs ps).target = A.map.mapPairs ps := by
    rw [TailMove.withPairs_target, hA.target_eq, List.append_nil]
  have hBs : (B.withPairs (A.map.mapPairs ps)).source = A.map.mapPairs ps := by
    rw [TailMove.withPairs_source, hB.source_eq, List.append_nil]
  have hBt : (B.withPairs (A.map.mapPairs ps)).target = ps' := by
    rw [TailMove.withPairs_target, hB.target_eq, List.append_nil, ← h₀]
    simp only [ColourMap.mapPairs, List.map_map]
    exact List.map_congr_left fun p _ => Prod.ext (hfun p.1).symm (hfun p.2).symm
  revert S
  rw [h₀]
  intro S hS
  have hIs : (I.withPairs ps').source = ps' := by
    rw [TailMove.withPairs_source, hI.source_eq.1, List.append_nil]
  have hIt : (I.withPairs ps').target = ps' := by
    rw [TailMove.withPairs_target, hI.source_eq.2, List.append_nil]
    simp [ColourMap.mapPairs, hI.toFun_eq]
  have k₁ := hS.pushAt_eq.{w, v, u₁, u} hAs hAt h h' hBs hBt hIs hIt
  rw [hI.pushAt_eq ps' hIs hIt, Category.comp_id] at k₁
  rw [← k₁]
  exact (((hA.withPairs ps).forward_pushAt hAs hAt).comp
    ((hB.withPairs _).forward_pushAt hBs hBt)).congr_fun (by simp)

/-- A function which identifies two colours and no others. -/
theorem exists_collapse {q : ℕ} {a b : Fin (q + 1)} (hab : a ≠ b) :
    ∃ f : Fin (q + 1) → Fin q, Function.Surjective f ∧
      ∀ x y, f x = f y → x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  let e := finSuccAboveEquiv a
  refine ⟨fun x => if h : x = a then e.symm ⟨b, hab.symm⟩ else e.symm ⟨x, h⟩,
    fun y => ⟨(e y).1, ?_⟩, fun x y hxy => ?_⟩
  · dsimp only
    rw [dif_neg (e y).2]
    exact e.symm_apply_apply y
  · by_cases hx : x = a <;> by_cases hy : y = a
    · exact .inl (hx.trans hy.symm)
    · simp only [dif_pos hx, dif_neg hy] at hxy
      exact .inr (.inl ⟨hx, (congrArg Subtype.val (e.symm.injective hxy)).symm⟩)
    · simp only [dif_neg hx, dif_pos hy] at hxy
      exact .inr (.inr ⟨congrArg Subtype.val (e.symm.injective hxy), hy⟩)
    · simp only [dif_neg hx, dif_neg hy] at hxy
      exact .inl (congrArg Subtype.val (e.symm.injective hxy))

/-- A surjective function stays one behind a further colour. -/
theorem surjective_behindFun {q k : ℕ} {f : Fin q → Fin k} (hf : Function.Surjective f) :
    Function.Surjective (Forest.behindFun f) := fun y => by
  cases y using Fin.cases with
  | zero => exact ⟨0, rfl⟩
  | succ y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x.succ, rfl⟩

/-- What a further colour identifies. -/
theorem behindFun_eq {q k : ℕ} {f : Fin q → Fin k} {x y : Fin (q + 1)}
    (h : Forest.behindFun f x = Forest.behindFun f y) :
    x = y ∨ ∃ x' y', x = x'.succ ∧ y = y'.succ ∧ f x' = f y' := by
  cases x using Fin.cases with
  | zero =>
    cases y using Fin.cases with
    | zero => exact .inl rfl
    | succ y => exact absurd h.symm (Fin.succ_ne_zero _)
  | succ x =>
    cases y using Fin.cases with
    | zero => exact absurd h (Fin.succ_ne_zero _)
    | succ y => exact .inr ⟨x, y, rfl, rfl, Fin.succ_injective _ h⟩

variable {W : ∀ m m' : State.{u} [], (m.value D ⟶ m'.value D) → Prop} (hW : IsMergeBase D W)
include hW

/-- A pull along a join is carried along a function of the other colours which identifies only
linked ones. -/
theorem IsMergeBase.reduces_join_map (hJ : HasJoinSquares D) {q k : ℕ}
    (ps : List (Fin (q + 2) × Fin (q + 2))) {f : Fin q → Fin k} (hs : Function.Surjective f)
    (hl : ∀ x y, f x = f y →
      (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked x.succ.succ y.succ.succ)
    (hz : ∀ ps', ps' = ps.map (fun p => (Forest.behindFun (Forest.behindFun f) p.1,
        Forest.behindFun (Forest.behindFun f) p.2)) →
      Reduces D W ((TailMove.join D k ps').pullAt.{w, v, u₁, u} rfl rfl)) :
    Reduces D W ((TailMove.join D q ps).pullAt.{w, v, u₁, u} rfl rfl) := by
  obtain ⟨y, y', hy, hy', e⟩ := exists_join.{w, v, u₁, u} hJ (isMoveFun f) ps _ rfl
  refine hW.reduces_of_square (hz _ rfl) hy' hy (surjective_behindFun (surjective_behindFun hs))
    (fun x z h => ?_) e
  rcases behindFun_eq h with rfl | ⟨x₁, z₁, rfl, rfl, h₁⟩
  · exact .refl _
  rcases behindFun_eq h₁ with rfl | ⟨x₂, z₂, rfl, rfl, h₂⟩
  · exact .refl _
  exact hl _ _ h₂

/-- A pull along a join whose second colour is linked to a third reduces as fewer colours do. -/
theorem IsMergeBase.reduces_join_assoc (hA : HasAssocSquares D) {q : ℕ}
    (ih : ∀ ps : List (Fin (q + 2) × Fin (q + 2)),
      ¬(⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked 0 1 →
      Reduces D W ((TailMove.join D q ps).pullAt.{w, v, u₁, u} rfl rfl))
    (ps : List (Fin (q + 3) × Fin (q + 3)))
    (h : ¬(⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked 0 1)
    (h12 : (⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked 1 2) :
    Reduces D W ((TailMove.join D (q + 1) ps).pullAt.{w, v, u₁, u} rfl rfl) := by
  obtain ⟨S₀, hS₀⟩ := (hA q).1
  obtain ⟨S, hS⟩ := hS₀.withPairs ps
  have hbare : IsBareMove D (TailMove.join D q []).behind := (IsBareMove.join q).behind
  let g : Fin (q + 3) → Fin (q + 2) := Forest.behindFun (Forest.joinFun q)
  have hU : ((TailMove.join D q []).behind.withPairs ps).source = ps := by
    rw [TailMove.withPairs_source, hbare.source_eq, List.append_nil]
  have hU' : ((TailMove.join D q []).behind.withPairs ps).target =
      ps.map fun p => (g p.1, g p.2) := by
    rw [TailMove.withPairs_target, hbare.target_eq, List.append_nil]
    rfl
  have hgs : Function.Surjective g := surjective_behindFun fun c => ⟨c.succ, rfl⟩
  have hgl : ∀ x y, g x = g y → (⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked x y := by
    intro x y e
    rcases behindFun_eq e with rfl | ⟨x', y', rfl, rfl, e'⟩
    · exact .refl _
    cases x' using Fin.cases with
    | zero =>
      cases y' using Fin.cases with
      | zero => exact .refl _
      | succ y' => exact (show (0 : Fin (q + 1)) = y' from e') ▸ h12
    | succ x' =>
      cases y' using Fin.cases with
      | zero => exact (show x' = (0 : Fin (q + 1)) from e').symm ▸ .symm _ _ h12
      | succ y' => exact (show x' = y' from e') ▸ .refl _
  revert S
  rw [show ((TailMove.join D (q + 1) []).withPairs ps) = TailMove.join D (q + 1) ps from
      TailMove.ofDrop_withPairs D _ _ _ _ ps,
    show ((TailMove.join D q []).withPairs ((TailMove.join D q []).behind.map.mapPairs ps)) =
        TailMove.join D q (ps.map fun p => (g p.1, g p.2)) from
      TailMove.ofDrop_withPairs D _ _ _ _ _]
  intro S hS
  have hVs : ((TailMove.join D q []).withPairs
      ((TailMove.join D (q + 1) []).map.mapPairs ps)).source =
        (TailMove.join D (q + 1) ps).target := by
    rw [TailMove.withPairs_source]
    exact List.append_nil _
  have hVt : ((TailMove.join D q []).withPairs
      ((TailMove.join D (q + 1) []).map.mapPairs ps)).target =
        (TailMove.join D q (ps.map fun p => (g p.1, g p.2))).target := S.target.symm
  exact hW.reduces_of_square
    (ih _ fun e => h (linked_of_map hgs hgl (a := 0) (b := 1) e))
    (((IsBareMove.join q).withPairs _).forward_pushAt hVs hVt)
    (((hbare.withPairs ps).forward_pushAt hU hU').congr_fun (TailMove.withPairs_toFun _ _))
    hgs hgl (hS.pullAt_pushAt_eq rfl rfl hU hU' hVs hVt rfl rfl)

/-- A pull along a join behind a colour linked to its first reduces as fewer colours do. -/
theorem IsMergeBase.reduces_join_behind (hA : HasAssocSquares D) {q : ℕ}
    (ih : ∀ ps : List (Fin (q + 2) × Fin (q + 2)),
      ¬(⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked 0 1 →
      Reduces D W ((TailMove.join D q ps).pullAt.{w, v, u₁, u} rfl rfl))
    (ps : List (Fin (q + 3) × Fin (q + 3)))
    (h : ¬(⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked 1 2)
    (h01 : (⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked 0 1)
    {ps' : List (Fin (q + 2) × Fin (q + 2))}
    (hs : ((TailMove.join D q []).behind.withPairs ps).source = ps)
    (ht : ((TailMove.join D q []).behind.withPairs ps).target = ps') :
    Reduces D W (((TailMove.join D q []).behind.withPairs ps).pullAt.{w, v, u₁, u} hs ht) := by
  obtain ⟨S₀, hS₀⟩ := (hA q).2
  obtain ⟨S, hS⟩ := hS₀.withPairs ps
  have hgs : Function.Surjective (Forest.joinFun (q + 1)) := fun c => ⟨c.succ, rfl⟩
  have hgl : ∀ x y, Forest.joinFun (q + 1) x = Forest.joinFun (q + 1) y →
      (⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked x y := by
    intro x y e
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => exact .refl _
      | succ y => exact (show (0 : Fin (q + 2)) = y from e) ▸ h01
    | succ x =>
      cases y using Fin.cases with
      | zero => exact (show x = (0 : Fin (q + 2)) from e).symm ▸ .symm _ _ h01
      | succ y => exact (show x = y from e) ▸ .refl _
  revert S
  rw [show ((TailMove.join D (q + 1) []).withPairs ps) = TailMove.join D (q + 1) ps from
      TailMove.ofDrop_withPairs D _ _ _ _ ps,
    show ((TailMove.join D q []).withPairs ((TailMove.join D (q + 1) []).map.mapPairs ps)) =
        TailMove.join D q (ps.map fun p =>
          (Forest.joinFun (q + 1) p.1, Forest.joinFun (q + 1) p.2)) from
      TailMove.ofDrop_withPairs D _ _ _ _ _]
  intro S hS
  have hVs : ((TailMove.join D q []).withPairs
      ((TailMove.join D q []).behind.map.mapPairs ps)).source = ps' := by
    rw [← ht, TailMove.withPairs_source, TailMove.withPairs_target,
      ((IsBareMove.join q).behind : IsBareMove D _).target_eq, List.append_nil]
    exact List.append_nil _
  have hVt : ((TailMove.join D q []).withPairs
      ((TailMove.join D q []).behind.map.mapPairs ps)).target =
        (TailMove.join D q (ps.map fun p =>
          (Forest.joinFun (q + 1) p.1, Forest.joinFun (q + 1) p.2))).target := S.target.symm
  exact hW.reduces_of_square
    (ih _ fun e => h (linked_of_map hgs hgl (a := 1) (b := 2) e))
    (((IsBareMove.join q).withPairs _).forward_pushAt hVs hVt)
    ((IsColourMove.join (q + 1) ps).forward_pushAt rfl rfl)
    hgs hgl (hS.pullAt_pushAt_eq hs ht rfl rfl hVs hVt rfl rfl)

/-- A pull along a join whose first colour is linked to a third reduces as fewer colours do. -/
theorem IsMergeBase.reduces_join_slide (hA : HasAssocSquares D) (hS : HasSlideSquares D) {q : ℕ}
    (ih : ∀ ps : List (Fin (q + 2) × Fin (q + 2)),
      ¬(⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked 0 1 →
      Reduces D W ((TailMove.join D q ps).pullAt.{w, v, u₁, u} rfl rfl))
    (ps : List (Fin (q + 3) × Fin (q + 3)))
    (h : ¬(⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked 0 1)
    (h02 : (⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked 0 2) :
    Reduces D W ((TailMove.join D (q + 1) ps).pullAt.{w, v, u₁, u} rfl rfl) := by
  obtain ⟨S₀, hS₀⟩ := hS q
  obtain ⟨S, hS'⟩ := hS₀.withPairs ps
  let U := (TailMove.transpose D q []).behind.seq (TailMove.transpose D (q + 1) []) rfl
  let σ : Fin (q + 3) → Fin (q + 3) := U.map.toFun
  have hσ : Function.Bijective σ := by
    have hi : ∀ {n : ℕ}, Function.Involutive (Forest.transposeFun n) := fun {n} x => by
      cases x using Fin.cases with
      | zero => rfl
      | succ x => cases x using Fin.cases <;> rfl
    refine (hi.bijective).comp ⟨fun x y e => ?_, surjective_behindFun hi.surjective⟩
    rcases behindFun_eq e with rfl | ⟨x', y', rfl, rfl, e'⟩
    · rfl
    · exact congrArg Fin.succ (hi.injective e')
  have hlink : ∀ {a b}, σ a = σ b → (⟨q + 3, PUnit.unit, ps⟩ : State.{u} []).Linked a b :=
    fun e => hσ.1 e ▸ .refl _
  have hUs : (U.withPairs ps).source = ps := by
    rw [TailMove.withPairs_source]
    exact List.append_nil _
  have hUt : (U.withPairs ps).target = ps.map fun p => (σ p.1, σ p.2) := by
    rw [TailMove.withPairs_target]
    exact List.append_nil _
  have hWs : ((TailMove.join D q []).behind.withPairs (U.map.mapPairs ps)).source =
      ps.map fun p => (σ p.1, σ p.2) := by
    rw [TailMove.withPairs_source]
    exact List.append_nil _
  revert S
  rw [show ((TailMove.join D (q + 1) []).withPairs ps) = TailMove.join D (q + 1) ps from
      TailMove.ofDrop_withPairs D _ _ _ _ ps,
    show ((TailMove.transpose D q []).withPairs ((TailMove.join D (q + 1) []).map.mapPairs ps)) =
        TailMove.transpose D q ((TailMove.join D (q + 1) []).map.mapPairs ps) from
      TailMove.ofDrop_withPairs D _ _ _ _ _]
  intro S hS'
  have e := hS'.pullAt_eq.{w, v, u₁, u} (a := ps) rfl rfl hUs hUt rfl rfl hWs S.target
  let V := TailMove.transpose D q ((TailMove.join D (q + 1) []).map.mapPairs ps)
  have hV : V.IsInverse := TailMove.isInverse_transpose _ _
  have hU : (U.withPairs ps).IsInverse :=
    (((TailMove.isInverse_transpose q []).behind).seq (TailMove.isInverse_transpose _ [])
      rfl).withPairs ps
  have hw : Reduces D W (((TailMove.join D q []).behind.withPairs (U.map.mapPairs ps)).pullAt
      hWs S.target) :=
    hW.reduces_join_behind hA ih _
      (fun e' => h (linked_of_map hσ.2 (fun _ _ => hlink) (a := 0) (b := 1) e'))
      (.symm _ _ (linked_map h02)) hWs S.target
  have hu : Reduces D W ((U.withPairs ps).pullAt hUs hUt) :=
    hW.reduces_pullAt_of_bijective hU (by simpa using hσ) hUs hUt
      ((forward_pushAt_shuffle (IsBareMove.transpose q).behind (IsBareMove.transpose (q + 1))
        (.idle _) (TailMove.isPush_seqSquare _ _ rfl) rfl hUs hUt).congr_fun
          (TailMove.withPairs_toFun U ps).symm)
  have key : (TailMove.join D (q + 1) ps).pullAt.{w, v, u₁, u} rfl rfl =
      V.pushAt rfl rfl ≫ ((TailMove.join D q []).behind.withPairs (U.map.mapPairs ps)).pullAt
        hWs S.target ≫ (U.withPairs ps).pullAt hUs hUt := by
    rw [← e, ← Category.assoc]
    exact ((congrArg (· ≫ _) (hV.pushAt_pullAt rfl rfl)).trans (Category.id_comp _)).symm
  rw [key]
  exact hW.reduces_comp
    (hW.reduces_forward ((IsColourMove.transpose q _).forward_pushAt rfl rfl))
    (hW.reduces_comp hw hu)

/-- **A pull along a join of unlinked colours reduces.** -/
theorem IsMergeBase.reduces_join (hJ : HasJoinSquares D) (hA : HasAssocSquares D)
    (hS : HasSlideSquares D)
    (hpull : ∀ (q : ℕ) (ps : List (Fin (q + 2) × Fin (q + 2))),
      (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).IsMerged →
      W ⟨q + 1, PUnit.unit, ps.map fun p => (Forest.joinFun q p.1, Forest.joinFun q p.2)⟩
        ⟨q + 2, PUnit.unit, ps⟩ ((TailMove.join D q ps).pullAt rfl rfl)) :
    ∀ (q : ℕ) (ps : List (Fin (q + 2) × Fin (q + 2))),
      ¬(⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked 0 1 →
      Reduces D W ((TailMove.join D q ps).pullAt.{w, v, u₁, u} rfl rfl) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro ps h
    classical
    by_cases hm : (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).IsMerged
    · refine reduces_of_mem ?_ hm (hpull q ps hm)
      intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact congrArg (Forest.joinFun q) (hm p' hp')
    simp only [State.IsMerged, not_forall] at hm
    obtain ⟨⟨a, b⟩, hp, hab⟩ := hm
    have hl : (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked a b := .rel _ _ hp
    clear hp
    have spect : ∀ a b : Fin q, a ≠ b →
        (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked a.succ.succ b.succ.succ →
        Reduces D W ((TailMove.join D q ps).pullAt.{w, v, u₁, u} rfl rfl) := by
      intro a b hab hl
      obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := a.isLt; omega⟩
      obtain ⟨f, hf, hf'⟩ := exists_collapse hab
      have hfl : ∀ x y, f x = f y → (⟨n + 3, PUnit.unit, ps⟩ : State.{u} []).Linked
          x.succ.succ y.succ.succ := fun x y e => by
        rcases hf' x y e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.refl _, hl, .symm _ _ hl]
      refine hW.reduces_join_map hJ ps hf hfl fun ps' hps' => ?_
      subst hps'
      refine ih n (Nat.lt_succ_self n) _ fun e => h ?_
      refine linked_of_map (surjective_behindFun (surjective_behindFun hf)) (fun x y e => ?_)
        (a := 0) (b := 1) e
      rcases behindFun_eq e with rfl | ⟨x₁, y₁, rfl, rfl, e₁⟩
      · exact .refl _
      rcases behindFun_eq e₁ with rfl | ⟨x₂, y₂, rfl, rfl, e₂⟩
      · exact .refl _
      exact hfl _ _ e₂
    have head : ∀ (x : Fin (q + 2)) (c : Fin q), (x = 0 ∨ x = 1) →
        (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).Linked x c.succ.succ →
        Reduces D W ((TailMove.join D q ps).pullAt.{w, v, u₁, u} rfl rfl) := by
      intro x c hx hl
      obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by have := c.isLt; omega⟩
      let σ : Fin (n + 1) → Fin (n + 1) := Equiv.swap 0 c
      have hσ : Function.Bijective σ := Equiv.bijective _
      refine hW.reduces_join_map hJ ps hσ.2 (fun x y e => hσ.1 e ▸ .refl _) fun ps' hps' => ?_
      subst hps'
      have hσ' : Function.Surjective (Forest.behindFun (Forest.behindFun σ)) :=
        surjective_behindFun (surjective_behindFun hσ.2)
      have h' : ¬(⟨n + 3, PUnit.unit, ps.map fun p => (Forest.behindFun (Forest.behindFun σ) p.1,
          Forest.behindFun (Forest.behindFun σ) p.2)⟩ : State.{u} []).Linked 0 1 := fun e =>
        h (linked_of_map hσ' (fun x y e => by
          rcases behindFun_eq e with rfl | ⟨x₁, y₁, rfl, rfl, e₁⟩
          · exact .refl _
          rcases behindFun_eq e₁ with rfl | ⟨x₂, y₂, rfl, rfl, e₂⟩
          · exact .refl _
          exact hσ.1 e₂ ▸ .refl _) (a := 0) (b := 1) e)
      have h2 := linked_map (f := Forest.behindFun (Forest.behindFun σ)) hl
      rw [show Forest.behindFun (Forest.behindFun σ) c.succ.succ = 2 from
        congrArg (fun i : Fin (n + 1) => i.succ.succ) (Equiv.swap_apply_right 0 c)] at h2
      rcases hx with rfl | rfl
      · exact hW.reduces_join_slide hA hS (ih n (Nat.lt_succ_self n)) _ h' h2
      · exact hW.reduces_join_assoc hA (ih n (Nat.lt_succ_self n)) _ h' h2
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b =>
        induction b using Fin.cases with
        | zero => exact absurd hl h
        | succ b => exact head 0 b (.inl rfl) hl
    | succ a =>
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact absurd (.symm _ _ hl) h
        | succ b =>
          induction b using Fin.cases with
          | zero => exact absurd rfl hab
          | succ b => exact head 1 b (.inr rfl) hl
      | succ a =>
        induction b using Fin.cases with
        | zero => exact head 0 a (.inl rfl) (.symm _ _ hl)
        | succ b =>
          induction b using Fin.cases with
          | zero => exact head 1 a (.inr rfl) (.symm _ _ hl)
          | succ b => exact spect a b (fun e => hab (by rw [e])) hl

end BordismPresentation.Push
