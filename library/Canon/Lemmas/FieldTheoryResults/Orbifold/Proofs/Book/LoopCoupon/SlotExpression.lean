/-
Expressions of coupons inserted beside slots, their values, and the slots that they carry.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotLanes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.Insertion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.SlotThread
import Canon.Lemmas.RibbonDiagram.Eval

/-!
# Expressions of insertions

The insertion at the slots of a row is an expression in elementary graphs in which the strands
of the slots take part in rebracketings and crossings only.  So its value is the insertion and
its drawing threads the slots.

## Main definitions

* `FieldTheoryResults.Orbifold.insertExpr`: the expression.

## Main results

* `FieldTheoryResults.Orbifold.eval_insertExpr`: its value.
* `FieldTheoryResults.Orbifold.isThreaded_insertExpr`: it threads the slots.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB RibbonDiagramB

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} {n : ℕ}

/-- The slots and places of the row of the slots `e`. -/
def slotMarks (d : Bool) : ∀ {m : ℕ}, (Fin m → Fin n) → MarkedRow C n
  | 0, _ => .fixed .unit
  | _ + 1, e => (MarkedRow.slot d (e 0)).tensor (slotMarks d fun i => e i.succ)

/-- The marked row of the slots `e`. -/
def slotsMarked (d : Bool) {m : ℕ} (e : Fin m → Fin n) : MarkedRow C n :=
  ⟨fun a => slotRow fun i => (a (e i), d), (slotMarks (C := C) d e).slots,
    (slotMarks (C := C) d e).place⟩

/-- The slots of the row of the slots `e` are the values of `e`. -/
theorem slots_slotsMarked (d : Bool) : ∀ {m : ℕ} (e : Fin m → Fin n),
    (slotsMarked d e : MarkedRow C n).slots = Set.range e
  | 0, e => (Set.range_eq_empty e).symm
  | m + 1, e => by
    show {e 0} ∪ (slotsMarked (C := C) d fun i => e i.succ).slots = _
    rw [slots_slotsMarked d]
    ext j
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ]
    exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl

/-- The row of the slots in increasing order is marked. -/
theorem isMarked_slotsMarked (d : Bool) : ∀ {m : ℕ} (e : Fin m → Fin n), StrictMono e →
    (slotsMarked d e : MarkedRow C n).IsMarked d
  | 0, _, _ => MarkedRow.isMarked_fixed _
  | m + 1, e, he => by
    refine (MarkedRow.isMarked_slot (e 0)).tensor
      (isMarked_slotsMarked d (fun i => e i.succ) fun i j h => he (Fin.succ_lt_succ_iff.2 h)) ?_
    intro i hi j hj
    rw [slots_slotsMarked] at hj
    obtain ⟨l, rfl⟩ := hj
    obtain rfl : i = e 0 := hi
    exact he (Fin.succ_pos l)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Threading depends on the places at the slots only. -/
theorem IsThreaded.congr {d : Bool} {M N : MarkedRow C n}
    {T : ∀ a, RibbonDiagramB C (M.row a) (N.row a)} (h : IsThreaded d M N T)
    {s s' : Set (Fin n)} (hs : s = M.slots) (hs' : s' = N.slots) {p q : Fin n → ℝ × ℝ}
    (hp : ∀ j ∈ s, p j = M.place j) (hq : ∀ j ∈ s', q j = N.place j) :
    IsThreaded d ⟨M.row, s, p⟩ ⟨N.row, s', q⟩ T := by
  subst hs hs'
  obtain ⟨h₀, G, c, hc, hco, hT⟩ := h
  exact ⟨h₀, G, c, fun j hj => by
    show IsTrack (c j) (p j) (q j)
    rw [hp j hj, hq j (h₀ ▸ hj)]
    exact hc j hj, hco, hT⟩

/-- The object of the row of the slots. -/
theorem obj_slotRow : ∀ {m : ℕ} (v : Fin m → C × Bool),
    obj (slotRow v) = slotsObj fun i => signedObj (v i)
  | 0, _ => rfl
  | _ + 1, v => congrArg (signedObj (v 0) ⊗ ·) (obj_slotRow fun i => v i.succ)

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A loop coloured `b` round the strands of the row `W`. -/
def loopExpr (b : C) (W : FreeMonoidalCategory (C × Bool)) : RibbonDiagramB C W W :=
  ((((((RibbonDiagramB.struct (ρ_ W).inv).comp ((RibbonDiagramB.id W).tensor (.cup b))).comp
    (RibbonDiagramB.struct (α_ W (.of (b, true)) (.of (b, false))).inv)).comp
    (((RibbonDiagramB.crossing W (.of (b, true))).comp
      (RibbonDiagramB.crossing (.of (b, true)) W)).tensor
      (RibbonDiagramB.id (.of (b, false))))).comp
    (RibbonDiagramB.struct (α_ W (.of (b, true)) (.of (b, false))).hom)).comp
    ((RibbonDiagramB.id W).tensor (RibbonDiagramB.coupon
      ((FreeMonoidalCategory.of (b, true)).tensor (.of (b, false))) .unit
      (@ExactPairing.evaluation C _ _ (bᘁ : C) b (twistedPairing θ b))))).comp
    (RibbonDiagramB.struct (ρ_ W).hom)

/-- A pair created beside the strand `v`, with a loop round the strand and the first of them. -/
def encirclePairExpr (b : C) (v : C × Bool) (a' : C) : RibbonDiagramB C (.of v)
    (((FreeMonoidalCategory.of v).tensor (.of (a', false))).tensor (.of (a', true))) :=
  (((RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of v)).inv).comp
    ((RibbonDiagramB.id _).tensor (RibbonDiagramB.coupon .unit
      ((FreeMonoidalCategory.of (a', false)).tensor (.of (a', true)))
      (@ExactPairing.coevaluation C _ _ (a'ᘁ : C) a' (twistedPairing θ a'))))).comp
    (RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of v) (.of (a', false)) (.of (a', true))).inv)
    ).comp ((loopExpr θ b _).tensor (RibbonDiagramB.id _))

/-- The pair beside the strand `v` closed. -/
def closePairExpr (v : C × Bool) (a' : C) : RibbonDiagramB C
    (((FreeMonoidalCategory.of v).tensor (.of (a', false))).tensor (.of (a', true))) (.of v) :=
  ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of v) (.of (a', false))
      (.of (a', true))).hom).comp
    ((RibbonDiagramB.id _).tensor (.cap a'))).comp
    (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of v)).hom)

/-- An expression on `L` and `R` past the row `P`, which `L` crosses there and back. -/
def pastExpr (L P R : FreeMonoidalCategory (C × Bool))
    (T : RibbonDiagramB C (L.tensor R) (L.tensor R)) :
    RibbonDiagramB C (L.tensor (P.tensor R)) (L.tensor (P.tensor R)) :=
  ((((((RibbonDiagramB.struct (α_ L P R).inv).comp
    ((RibbonDiagramB.crossing L P).tensor (RibbonDiagramB.id R))).comp
    (RibbonDiagramB.struct (α_ P L R).hom)).comp ((RibbonDiagramB.id P).tensor T)).comp
    (RibbonDiagramB.struct (α_ P L R).inv)).comp
    ((RibbonDiagramB.crossingInv L P).tensor (RibbonDiagramB.id R))).comp
    (RibbonDiagramB.struct (α_ L P R).hom)

/-- **The expression of the insertion at all slots.** -/
def insertExpr : ∀ {m : ℕ} (L : FreeMonoidalCategory (C × Bool)) (v : Fin m → C × Bool)
    (_b a' : Fin m → C) (_ : obj L ⊗ slotsObj a' ⟶ obj L ⊗ slotsObj a'),
    RibbonDiagramB C (L.tensor (slotRow v)) (L.tensor (slotRow v))
  | 0, L, _, _, _, h => RibbonDiagramB.coupon (L.tensor .unit) (L.tensor .unit) h
  | _ + 1, L, v, b, a', h =>
    (((RibbonDiagramB.id L).tensor (((encirclePairExpr θ (b 0) (v 0) (a' 0)).tensor
        (RibbonDiagramB.id (slotRow fun i => v i.succ))).comp
        (RibbonDiagramB.struct (α_ ((FreeMonoidalCategory.of (v 0)).tensor (.of (a' 0, false)))
          (.of (a' 0, true)) (slotRow fun i => v i.succ)).hom))).comp
      (pastExpr L _ _ (((RibbonDiagramB.struct
          (α_ L (.of (a' 0, true)) (slotRow fun i => v i.succ)).inv).comp
        (insertExpr (L.tensor (.of (a' 0, true))) (fun i => v i.succ) (fun i => b i.succ)
          (fun i => a' i.succ) ((α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).hom ≫ h ≫
            (α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).inv))).comp
        (RibbonDiagramB.struct
          (α_ L (.of (a' 0, true)) (slotRow fun i => v i.succ)).hom)))).comp
      ((RibbonDiagramB.id L).tensor ((RibbonDiagramB.struct
        (α_ ((FreeMonoidalCategory.of (v 0)).tensor (.of (a' 0, false))) (.of (a' 0, true))
          (slotRow fun i => v i.succ)).inv).comp
        ((closePairExpr (v 0) (a' 0)).tensor (RibbonDiagramB.id _))))

variable [Preadditive C] [MonoidalPreadditive C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The value of a loop is the encircling. -/
theorem eval_loopExpr (b : C) (W : FreeMonoidalCategory (C × Bool)) :
    eval θ (loopExpr θ b W) =
      @Pivotal.encircle C _ _ _ b (bᘁ : C) _ (twistedPairing θ b) (obj W) := by
  show ((((((ρ_ (obj W)).inv ≫ (𝟙 (obj W) ⊗ₘ η_ b (bᘁ : C))) ≫
      (α_ (obj W) b (bᘁ : C)).inv) ≫
      (((β_ (obj W) b).hom ≫ (β_ b (obj W)).hom) ⊗ₘ 𝟙 (bᘁ : C))) ≫
      (α_ (obj W) b (bᘁ : C)).hom) ≫
      (𝟙 (obj W) ⊗ₘ @ExactPairing.evaluation C _ _ (bᘁ : C) b (twistedPairing θ b))) ≫
      (ρ_ (obj W)).hom = _
  simp only [id_tensorHom, tensorHom_id, Pivotal.encircle, Pivotal.rightPartialTrace,
    Pivotal.monodromy, Category.assoc]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Insertions at a slot beside equal rows agree. -/
theorem insertSlot_eqToHom (b a a' : C) {X Y Y' : C} (hY : Y = Y')
    (g : (X ⊗ a') ⊗ Y' ⟶ (X ⊗ a') ⊗ Y') :
    insertSlot θ b a a' (Y := Y)
        ((α_ X a' Y).inv ≫ ((X ⊗ a') ◁ eqToHom hY ≫ g ≫ (X ⊗ a') ◁ eqToHom hY.symm) ≫
          (α_ X a' Y).hom) =
      X ◁ eqToHom (congrArg (a ⊗ ·) hY) ≫
        insertSlot θ b a a' (Y := Y') ((α_ X a' Y').inv ≫ g ≫ (α_ X a' Y').hom) ≫
          X ◁ eqToHom (congrArg (a ⊗ ·) hY).symm := by
  subst hY
  simp

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The value of the expression is the insertion.** -/
theorem eval_insertExpr : ∀ {m : ℕ} (L : FreeMonoidalCategory (C × Bool)) (v : Fin m → C × Bool)
    (b a' : Fin m → C) (h : obj L ⊗ slotsObj a' ⟶ obj L ⊗ slotsObj a'),
    eval θ (insertExpr θ L v b a' h) = obj L ◁ eqToHom (obj_slotRow v) ≫
      insertSlots θ b (fun i => signedObj (v i)) a' h ≫ obj L ◁ eqToHom (obj_slotRow v).symm
  | 0, L, v, b, a', h => by
    show h = _ ◁ 𝟙 _ ≫ h ≫ _ ◁ 𝟙 _
    simp
  | m + 1, L, v, b, a', h => by
    have ih := eval_insertExpr (L.tensor (.of (a' 0, true))) (fun i => v i.succ)
      (fun i => b i.succ) (fun i => a' i.succ)
      ((α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).hom ≫ h ≫
        (α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).inv)
    refine Eq.trans ?_ (insertSlot_eqToHom θ (b 0) (signedObj (v 0)) (a' 0) (X := obj L)
      (obj_slotRow fun i => v i.succ) (insertSlots θ (fun i => b i.succ)
        (fun i => signedObj (v i.succ)) (fun i => a' i.succ) _))
    set W : C := signedObj (v 0) ⊗ ((a' 0)ᘁ : C)
    set Y : C := obj (slotRow fun i => v i.succ)
    let G := fun (E : W ⟶ W) (r : (obj L ⊗ a' 0) ⊗ Y ⟶ (obj L ⊗ a' 0) ⊗ Y) =>
      ((𝟙 (obj L) ⊗ₘ
        (((((ρ_ (signedObj (v 0))).inv ≫ (𝟙 (signedObj (v 0)) ⊗ₘ
          @ExactPairing.coevaluation C _ _ ((a' 0)ᘁ : C) (a' 0) (twistedPairing θ (a' 0)))) ≫
          (α_ (signedObj (v 0)) ((a' 0)ᘁ : C) (a' 0)).inv) ≫ (E ⊗ₘ 𝟙 (a' 0))) ⊗ₘ 𝟙 Y) ≫
          (α_ W (a' 0) Y).hom) ≫
      ((((((α_ (obj L) W (a' 0 ⊗ Y)).inv ≫ ((β_ (obj L) W).hom ⊗ₘ 𝟙 (a' 0 ⊗ Y))) ≫
        (α_ W (obj L) (a' 0 ⊗ Y)).hom) ≫
        (𝟙 W ⊗ₘ (((α_ (obj L) (a' 0) Y).inv ≫ r) ≫
          (α_ (obj L) (a' 0) Y).hom))) ≫ (α_ W (obj L) (a' 0 ⊗ Y)).inv) ≫
        ((β_ (obj L) W).inv ⊗ₘ 𝟙 (a' 0 ⊗ Y))) ≫ (α_ (obj L) W (a' 0 ⊗ Y)).hom) ≫
      (𝟙 (obj L) ⊗ₘ ((α_ W (a' 0) Y).inv ≫
        ((((α_ (signedObj (v 0)) ((a' 0)ᘁ : C) (a' 0)).hom ≫
          (𝟙 (signedObj (v 0)) ⊗ₘ ε_ (a' 0) ((a' 0)ᘁ : C))) ≫
          (ρ_ (signedObj (v 0))).hom) ⊗ₘ 𝟙 Y)))
    show G (eval θ (loopExpr θ (b 0) ((FreeMonoidalCategory.of (v 0)).tensor (.of (a' 0, false)))))
      (eval θ (insertExpr θ (L.tensor (.of (a' 0, true))) (fun i => v i.succ) (fun i => b i.succ)
        (fun i => a' i.succ) ((α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).hom ≫ h ≫
          (α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).inv))) = _
    have hloop : (eval θ (loopExpr θ (b 0)
        ((FreeMonoidalCategory.of (v 0)).tensor (.of (a' 0, false)))) : W ⟶ W) =
          @Pivotal.encircle C _ _ _ (b 0) ((b 0)ᘁ : C) _ (twistedPairing θ (b 0)) W :=
      eval_loopExpr θ _ _
    have ih' : (eval θ (insertExpr θ (L.tensor (.of (a' 0, true))) (fun i => v i.succ)
          (fun i => b i.succ) (fun i => a' i.succ)
          ((α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).hom ≫ h ≫
            (α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).inv)) :
          (obj L ⊗ a' 0) ⊗ Y ⟶ (obj L ⊗ a' 0) ⊗ Y) =
        (obj L ⊗ a' 0) ◁ eqToHom (obj_slotRow fun i => v i.succ) ≫
          insertSlots θ (fun i => b i.succ) (fun i => signedObj (v i.succ)) (fun i => a' i.succ)
            ((α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).hom ≫ h ≫
              (α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).inv) ≫
            (obj L ⊗ a' 0) ◁ eqToHom (obj_slotRow fun i => v i.succ).symm :=
      ih
    refine (congrArg₂ G hloop ih').trans ?_
    simp only [G, id_tensorHom, tensorHom_id, insertSlot, pastObj, encirclePair, closePair,
      Category.assoc]
    rfl

/-! ### Threading -/

variable {d : Bool}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A loop round a row threads its slots. -/
theorem isThreaded_loopExpr (b : C) {W : MarkedRow C n} (hW : W.IsMarked d) :
    IsThreaded d W W fun a => loopExpr θ b (W.row a) := by
  let B : MarkedRow C n := .fixed (.of (b, true))
  let B' : MarkedRow C n := .fixed (.of (b, false))
  have hB : B.IsMarked d := MarkedRow.isMarked_fixed _
  have hB' : B'.IsMarked d := MarkedRow.isMarked_fixed _
  have h₁ : W.SlotsBefore B := fun i _ j hj => hj.elim
  have h₂ : B.SlotsBefore B' := fun i hi => hi.elim
  have hU : W.SlotsBefore (MarkedRow.fixed .unit : MarkedRow C n) := fun i _ j hj => hj.elim
  have hWB : (W.tensor B).SlotsBefore B' := fun i _ j hj => hj.elim
  have cupT : IsThreaded d (MarkedRow.fixed .unit) (B.tensor B') fun _ =>
      RibbonDiagramB.cup b :=
    isThreaded_const rfl (Set.union_empty _) _ fun _ => rfl
  have capT : IsThreaded d (B.tensor B') (MarkedRow.fixed .unit) fun _ =>
      RibbonDiagramB.coupon ((FreeMonoidalCategory.of (b, true)).tensor (.of (b, false))) .unit
        (@ExactPairing.evaluation C _ _ (bᘁ : C) b (twistedPairing θ b)) :=
    isThreaded_const (Set.union_empty _) rfl (RibbonDiagramB.coupon
      ((FreeMonoidalCategory.of (b, true)).tensor (.of (b, false))) .unit
      (@ExactPairing.evaluation C _ _ (bᘁ : C) b (twistedPairing θ b))).figure fun _ => rfl
  have ha := isThreaded_assoc hW hB hB' h₁ (fun i _ j hj => hj.elim) h₂
  exact ((((((isThreaded_rightUnitor hW).2.comp
    ((isThreaded_id hW).tensor cupT hU)).comp ha.2).comp
    ((((isThreaded_crossing hW hB (Or.inr rfl)).1).comp
      (isThreaded_crossing hB hW (Or.inl rfl)).1).tensor (isThreaded_id hB') hWB)).comp
    ha.1).comp
    ((isThreaded_id hW).tensor capT fun i _ j hj => by simp [MarkedRow.tensor, B, B',
      MarkedRow.fixed] at hj)).comp (isThreaded_rightUnitor hW).1

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The expression of the insertion threads the slots.** -/
theorem isThreaded_insertExpr : ∀ {m : ℕ} (L : FreeMonoidalCategory (C × Bool))
    (b a' : Fin m → C) (h : obj L ⊗ slotsObj a' ⟶ obj L ⊗ slotsObj a') (e : Fin m → Fin n),
    StrictMono e → IsThreaded d ((MarkedRow.fixed L).tensor (slotsMarked d e))
      ((MarkedRow.fixed L).tensor (slotsMarked d e))
      fun a => insertExpr θ L (fun i => (a (e i), d)) b a' h
  | 0, L, b, a', h, e, _ => by
    have h0 : ((MarkedRow.fixed L).tensor (slotsMarked d e) : MarkedRow C n).slots = ∅ :=
      Set.union_empty _
    exact isThreaded_const h0 h0
      (RibbonDiagramB.coupon (L.tensor .unit) (L.tensor .unit) h).figure fun _ => rfl
  | m + 1, L, b, a', h, e, he => by
    have he' : StrictMono fun i : Fin m => e i.succ := fun i j hij =>
      he (Fin.succ_lt_succ_iff.2 hij)
    let F : MarkedRow C n := .fixed L
    let V : MarkedRow C n := .slot d (e 0)
    let A : MarkedRow C n := .fixed (.of (a' 0, false))
    let A' : MarkedRow C n := .fixed (.of (a' 0, true))
    let R : MarkedRow C n := slotsMarked d fun i => e i.succ
    have hF : F.IsMarked d := MarkedRow.isMarked_fixed _
    have hV : V.IsMarked d := MarkedRow.isMarked_slot _
    have hA : A.IsMarked d := MarkedRow.isMarked_fixed _
    have hA' : A'.IsMarked d := MarkedRow.isMarked_fixed _
    have hR : R.IsMarked d := isMarked_slotsMarked d _ he'
    have e0 : ∀ {M N : MarkedRow C n}, M.slots = ∅ → M.SlotsBefore N ∧ N.SlotsBefore M :=
      fun h0 => ⟨fun i hi => by simp [h0] at hi, fun i _ j hj => by simp [h0] at hj⟩
    have eA : A.slots = ∅ := rfl
    have eA' : A'.slots = ∅ := rfl
    have eF : F.slots = ∅ := rfl
    have hP : (V.tensor A).IsMarked d := hV.tensor hA (e0 eA).2
    have hPR : (V.tensor A).SlotsBefore R := by
      intro i hi j hj
      rw [slots_slotsMarked] at hj
      obtain ⟨l, rfl⟩ := hj
      rcases hi with hi | hi
      · obtain rfl : i = e 0 := hi
        exact he (Fin.succ_pos l)
      · exact hi.elim
    have hVR : V.SlotsBefore R := fun i hi => hPR i (Or.inl hi)
    have hPAR : ((V.tensor A).tensor A').SlotsBefore R := fun i hi => by
      rcases hi with hi | hi
      exacts [hPR i hi, hi.elim]
    -- the pair
    have coevT : IsThreaded d (MarkedRow.fixed .unit) (A.tensor A') fun _ =>
        RibbonDiagramB.coupon .unit
          ((FreeMonoidalCategory.of (a' 0, false)).tensor (.of (a' 0, true)))
          (@ExactPairing.coevaluation C _ _ ((a' 0)ᘁ : C) (a' 0) (twistedPairing θ (a' 0))) :=
      isThreaded_const rfl (Set.union_empty _) (RibbonDiagramB.coupon .unit
        ((FreeMonoidalCategory.of (a' 0, false)).tensor (.of (a' 0, true)))
        (@ExactPairing.coevaluation C _ _ ((a' 0)ᘁ : C) (a' 0)
          (twistedPairing θ (a' 0)))).figure fun _ => rfl
    have capT : IsThreaded d (A.tensor A') (MarkedRow.fixed .unit) fun _ =>
        RibbonDiagramB.cap (a' 0) :=
      isThreaded_const (Set.union_empty _) rfl _ fun _ => rfl
    have hAA : (A.tensor A').slots = ∅ := Set.union_empty _
    have a₁ := isThreaded_assoc hV hA hA' (e0 eA).2 (e0 eA').2 (e0 eA).1
    have hopen : IsThreaded d V ((V.tensor A).tensor A') fun a =>
        encirclePairExpr θ (b 0) (a (e 0), d) (a' 0) :=
      (((isThreaded_rightUnitor hV).2.comp ((isThreaded_id hV).tensor coevT
        (fun i _ j hj => hj.elim))).comp a₁.2).comp
        ((isThreaded_loopExpr θ (b 0) hP).tensor (isThreaded_id hA') (e0 eA').2)
    have hclose : IsThreaded d ((V.tensor A).tensor A') V fun a =>
        closePairExpr (a (e 0), d) (a' 0) :=
      (a₁.1.comp ((isThreaded_id hV).tensor capT (e0 hAA).2)).comp (isThreaded_rightUnitor hV).1
    -- the others
    have ih := isThreaded_insertExpr (L.tensor (.of (a' 0, true))) (fun i => b i.succ)
      (fun i => a' i.succ)
      ((α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).hom ≫ h ≫
        (α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).inv) (fun i => e i.succ) he'
    have hs : ((F.tensor A').tensor R).slots =
        ((MarkedRow.fixed (L.tensor (.of (a' 0, true)))).tensor R : MarkedRow C n).slots := by
      simp [MarkedRow.tensor, F, A', MarkedRow.fixed]
    have hp : ∀ j ∈ ((F.tensor A').tensor R).slots, ((F.tensor A').tensor R).place j =
        ((MarkedRow.fixed (L.tensor (.of (a' 0, true)))).tensor R : MarkedRow C n).place j :=
      fun j _ => by
        rw [MarkedRow.place_tensor_of_notMem (by simp [MarkedRow.tensor, F, A', MarkedRow.fixed]),
          MarkedRow.place_tensor_of_notMem (by simp [MarkedRow.fixed])]
    have hrec : IsThreaded d ((F.tensor A').tensor R) ((F.tensor A').tensor R) fun a =>
        insertExpr θ (L.tensor (.of (a' 0, true))) (fun i => (a (e i.succ), d))
          (fun i => b i.succ) (fun i => a' i.succ)
          ((α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).hom ≫ h ≫
            (α_ (obj L) (a' 0) (slotsObj fun i => a' i.succ)).inv) :=
      ih.congr hs hs hp hp
    have a₂ := isThreaded_assoc hF hA' hR (e0 eF).1 (e0 eF).1 (e0 eA').1
    have hmid := (a₂.2.comp hrec).comp a₂.1
    have hAR : (A'.tensor R).IsMarked d := hA'.tensor hR (e0 eA').1
    have hPAR' : (V.tensor A).SlotsBefore (A'.tensor R) := fun i hi j hj => by
      rcases hj with hj | hj
      exacts [hj.elim, hPR i hi j hj]
    have a₃ := isThreaded_assoc hF hP hAR (e0 eF).1 (e0 eF).1 hPAR'
    have a₄ := isThreaded_assoc hP hF hAR (e0 eF).2 hPAR' (e0 eF).1
    have hFP : (F.tensor (V.tensor A)).SlotsBefore (A'.tensor R) := fun i hi => by
      rcases hi with hi | hi
      exacts [hi.elim, hPAR' i hi]
    have hPF : ((V.tensor A).tensor F).SlotsBefore (A'.tensor R) := fun i hi => by
      rcases hi with hi | hi
      exacts [hPAR' i hi, hi.elim]
    have hpast := (((((a₃.2.comp (((isThreaded_crossing hF hP (Or.inl rfl)).1).tensor
        (isThreaded_id hAR) hFP)).comp a₄.1).comp
      ((isThreaded_id hP).tensor hmid (fun i hi j hj => by
        rcases hj with hj | hj
        exacts [hj.elim, hPAR' i hi j hj]))).comp a₄.2).comp
      (((isThreaded_crossing hP hF (Or.inr rfl)).2).tensor (isThreaded_id hAR) hPF)).comp a₃.1
    have a₅ := isThreaded_assoc hP hA' hR (e0 eA').2 hPR (e0 eA').1
    exact (((isThreaded_id hF).tensor ((hopen.tensor (isThreaded_id hR) hVR).comp a₅.1)
      (e0 eF).1).comp hpast).comp
      ((isThreaded_id hF).tensor (a₅.2.comp (hclose.tensor (isThreaded_id hR) hPAR)) (e0 eF).1)

end FieldTheoryResults.Orbifold

end
