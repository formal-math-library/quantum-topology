/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Cancel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.RowTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.BindingWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.PageCoupons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Twist

/-!
# The trace of a book on the closed row

When each letter carries the row at rest closed onto the product of the pipes to the crossing of
its slots and the excursions of a book absorb what closing leaves, the weighted operator of a
book, followed by an operator that closes to one of the product of the pipes, has as trace `φ⁻⁸`
times the weighted trace of the beads at the base slots, the braid of the word and that operator.

## Main results

* `FieldTheoryResults.Orbifold.lettersOp_rowClose`: the first letters on the closed row.
* `FieldTheoryResults.Orbifold.ribbonTrace_bookOp`: **the trace of a book**.
* `FieldTheoryResults.Orbifold.endScalar_bookOp`: its scalar, with the weight of two vertices.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open Braid (strandPerm)
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookWord bookFlips excursion allLetters
  strandPerm_bookWord)
open TangleB.RibbonCat (signedObj)
open ReshetikhinTuraev (Component)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### Braids of words on slots -/

section Concat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {n : ℕ}

/-- **One more letter at the end of a word** crosses first. -/
theorem slotBraid_concat : ∀ (l : List (Fin (n - 1) × Bool)) (x : Fin (n - 1) × Bool)
    (a : Fin n → C) (b : Fin n → C) (hb : ∀ s, b s = a ((strandPerm l).symm (adjSwap n x.1 s)))
    (e : slotsObj (fun s => a ((strandPerm (l ++ [x])).symm s)) = slotsObj b),
    slotBraid (l ++ [x]) a = eqToHom e ≫ slotCross x.1 x.2 hb ≫ slotBraid l a
  | [], x, a, b, hb, e => by
    obtain rfl : b = fun s => a (adjSwap n x.1 s) :=
      funext fun s => (hb s).trans (by rw [Braid.strandPerm_nil]; rfl)
    exact (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  | y :: l, x, a, b, hb, e => by
    have hy : ∀ (m : List (Fin (n - 1) × Bool)) (s : Fin n),
        a (adjSwap n y.1 ((strandPerm m).symm s)) = a ((strandPerm (y :: m)).symm s) :=
      fun m s => by
      refine congrArg a ?_
      rw [Equiv.eq_symm_apply, Braid.strandPerm_cons]
      simp [adjSwap]
    have e' : slotsObj (fun s => a (adjSwap n y.1 ((strandPerm (l ++ [x])).symm s))) =
        slotsObj b :=
      (congrArg slotsObj (funext (hy (l ++ [x])))).trans e
    refine (congrArg (· ≫ slotCross y.1 y.2 fun _ => rfl) (slotBraid_concat l x
      (fun s => a (adjSwap n y.1 s)) b (fun s => (hb s).trans (hy l _).symm) e')).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- Braids of equal words. -/
theorem slotBraid_congr {u v : List (Fin (n - 1) × Bool)} (h : u = v) (a : Fin n → C) :
    slotBraid u a = eqToHom (congrArg (fun l => slotsObj fun s => a ((strandPerm l).symm s)) h) ≫
      slotBraid v a := by
  subst h
  exact (Category.id_comp _).symm

end Concat

/-! ### The letters on the closed row -/

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  [IsIdempotentComplete C] {n : ℕ}

/-- The pipes round the duals of the objects at the slots. -/
abbrev slotPipes (sl : Fin n → C) : Fin n → D.CrossingObject :=
  fun s => pipeObject D ((sl s)ᘁ : C)

omit [IsIdempotentComplete C] in
/-- **A morphism of objects of `C_A` between the lines at the ends** of a closed row. -/
def endsInside {P Q : D.CrossingObject} (f : P ⟶ Q) :
    (D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)))) ⟶
      (D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (Q.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)))) :=
  (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ f.1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C))

omit [IsIdempotentComplete C] in
/-- Nothing between the lines at the ends. -/
theorem endsInside_id (P : D.CrossingObject) : endsInside D (𝟙 P) = 𝟙 _ := by
  simp [endsInside, CrossingObject.id_fst]

omit [IsIdempotentComplete C] in
/-- Two morphisms between the lines at the ends. -/
theorem endsInside_comp {P Q R : D.CrossingObject} (f : P ⟶ Q) (g : Q ⟶ R) :
    endsInside D f ≫ endsInside D g = endsInside D (f ≫ g) := by
  simp only [endsInside, CrossingObject.comp_fst, ← MonoidalCategory.whiskerLeft_comp,
    ← comp_whiskerRight]

/-- Rows of equal objects close alike. -/
theorem cast_rowClose {sl sl' : Fin n → C} (h : sl = sl') :
    (castIso signedObj (congrArg (rowWord D.T) h)).hom ≫ rowClose D sl' =
      rowClose D sl ≫ endsInside D (eqToHom (congrArg (fun t => slotsObj (slotPipes D t)) h)) := by
  subst h
  simp [endsInside_id]

variable {w : List (Fin (n - 1) × Bool)}

/-- **The first letters on the closed row** are the braid of their word on the pipes, when each
letter is the crossing of its slots. -/
theorem lettersOp_rowClose (sl : Fin n → C)
    (hletter : ∀ (a : Fin (n - 1) × Bool) (sl : Fin n → C),
      letterOp θ D.T a sl (windowCoupons D a.2) ≫ rowClose D sl =
        rowClose D (sl ∘ adjSwap n a.1) ≫ endsInside D (slotCross a.1 a.2 (a := slotPipes D sl)
          (b := slotPipes D (sl ∘ adjSwap n a.1)) fun _ => rfl)) :
    ∀ (j : ℕ) (hj : j ≤ (bookWord w).length),
      lettersOp θ D.T sl (pageFlips D w) j hj ≫ rowClose D sl =
        rowClose D (stageSlots w sl j) ≫
          endsInside D (slotBraid ((bookWord w).take j) (slotPipes D sl))
  | 0, _ => by
    rw [lettersOp, cast_rowClose D (stageSlots_zero sl)]
    refine congrArg (fun f => _ ≫ endsInside D f) ?_
    rw [slotBraid_congr List.take_zero]
    exact (Category.comp_id _).symm
  | j + 1, hj => by
    have h₁ := congrArg ((castIso signedObj (congrArg (rowWord D.T)
        (stageSlots_succ sl hj))).hom ≫ ·)
      ((congrArg (fun f => letterOp θ D.T (bookWord w)[j] (stageSlots w sl j) f ≫ _)
        (letterCoupons_pageFlips D hj)).trans (hletter _ _))
    have h₂ := reassoc_of% (cast_rowClose D (stageSlots_succ sl hj))
    rw [lettersOp, Category.assoc, lettersOp_rowClose sl hletter j (Nat.le_of_succ_le hj)]
    simp only [Category.assoc]
    rw [reassoc_of% h₁, h₂]
    erw [endsInside_comp D, endsInside_comp D]
    refine congrArg (fun f => _ ≫ endsInside D f) ?_
    rw [slotBraid_congr (List.take_succ_eq_append_getElem hj) (slotPipes D sl),
      slotBraid_concat _ _ _ (slotPipes D (stageSlots w sl j ∘ adjSwap n (bookWord w)[j].1))
        (fun _ => rfl) (congrArg slotsObj (funext fun s => congrArg
          (fun t : Fin n → C => pipeObject D ((t s)ᘁ : C))
          ((congrArg (fun l => sl ∘ (strandPerm l).symm)
            (List.take_succ_eq_append_getElem hj).symm).trans (stageSlots_succ sl hj))))]
    simp only [eqToHom_trans_assoc]
    rfl

/-- **The excursions drop out of the first letters on the closed row.** -/
theorem lettersOp_excursion_rowClose (hθA : TensorCat.IsRibbon (orbifoldTwist D)) (sl : Fin n → C)
    (hletter : ∀ (a : Fin (n - 1) × Bool) (sl : Fin n → C),
      letterOp θ D.T a sl (windowCoupons D a.2) ≫ rowClose D sl =
        rowClose D (sl ∘ adjSwap n a.1) ≫ endsInside D (slotCross a.1 a.2 (a := slotPipes D sl)
          (b := slotPipes D (sl ∘ adjSwap n a.1)) fun _ => rfl))
    {j : ℕ} (hj : j ≤ (bookWord w).length) {l : List (Fin (n - 1) × Bool)}
    (hl : (bookWord w).take j = excursion (allLetters n) ++ l) (h : sl = stageSlots w sl j)
    (e : slotsObj (slotPipes D sl) = slotsObj fun i => (slotPipes D sl) ((strandPerm l).symm i)) :
    (castIso signedObj (congrArg (rowWord D.T) h)).hom ≫
        lettersOp θ D.T sl (pageFlips D w) j hj ≫ rowClose D sl =
      rowClose D sl ≫ endsInside D (eqToHom e ≫ slotBraid l (slotPipes D sl)) := by
  rw [lettersOp_rowClose D sl hletter j hj, reassoc_of% cast_rowClose D h]
  refine congrArg (_ ≫ ·) ((endsInside_comp D _ _).trans (congrArg (endsInside D) ?_))
  have e₁ : slotsObj (fun i => (slotPipes D sl)
      ((strandPerm (excursion (allLetters n) ++ l)).symm i)) =
      slotsObj fun i => (slotPipes D sl) ((strandPerm l).symm i) := by
    rw [Braid.strandPerm_append, Stages.strandPerm_excursion, mul_one]
  have gen : ∀ {P Q R S U : D.CrossingObject} (a : P = Q) (b : Q = R) (c : R = S) (d : P = S)
      (f : S ⟶ U), eqToHom a ≫ eqToHom b ≫ eqToHom c ≫ f = eqToHom d ≫ f := fun a b c d f => by
    simp
  exact (congrArg (_ ≫ ·) ((slotBraid_congr hl _).trans (congrArg (_ ≫ ·)
    (slotBraid_excursion_append hθA (allLetters n) l (slotPipes D sl) e₁)))).trans (gen _ _ _ _ _)

omit [IsIdempotentComplete C] in
/-- The weighted trace is cyclic. -/
theorem weightedTrace_comm {P Q : D.CrossingObject} (f : P ⟶ Q) (g : Q ⟶ P) :
    TensorCat.ribbonTrace θ ((f ≫ g).1 ≫ P.weightSq) =
      TensorCat.ribbonTrace θ ((g ≫ f).1 ≫ Q.weightSq) := by
  simp only [CrossingObject.comp_fst, Category.assoc]
  rw [TensorCat.ribbonTrace_comm, Category.assoc, ← CrossingObject.weightSq_naturality]

variable {m : ℕ}

/-- **The trace of a book**: `φ⁻⁸` times the weighted trace of the beads at the base slots, the
braid of the word and what the operator behind it closes to. -/
theorem ribbonTrace_bookOp (hθA : TensorCat.IsRibbon (orbifoldTwist D)) (hn : 2 ≤ n)
    (ec : Fin m ≃ Component w) (base : Fin m → Fin n)
    (hec : ∀ i, (strandPerm w).SameCycle (base (ec.symm (Component.mk w i))) i) (x : Fin m → C)
    (hletter : ∀ (a : Fin (n - 1) × Bool) (sl : Fin n → C),
      letterOp θ D.T a sl (windowCoupons D a.2) ≫ rowClose D sl =
        rowClose D (sl ∘ adjSwap n a.1) ≫ endsInside D (slotCross a.1 a.2 (a := slotPipes D sl)
          (b := slotPipes D (sl ∘ adjSwap n a.1)) fun _ => rfl))
    (habs : ∀ (sl : Fin n → C) (hj : (excursion (allLetters n)).length ≤ (bookWord w).length),
      rowClose D (stageSlots w sl (excursion (allLetters n)).length) ≫ rowOpen D _ ≫
          lettersOp θ D.T sl (pageFlips D w) _ hj =
        lettersOp θ D.T sl (pageFlips D w) _ hj)
    (E : listObj signedObj (rowWord D.T fun i => x (ec.symm (Component.mk w i))) ⟶
      listObj signedObj (rowWord D.T fun i => x (ec.symm (Component.mk w i))))
    (F : slotsObj (fun i => pipeObject D ((x (ec.symm (Component.mk w i)))ᘁ : C)) ⟶
      slotsObj fun i => pipeObject D ((x (ec.symm (Component.mk w i)))ᘁ : C))
    (hE : E ≫ rowClose D _ = rowClose D _ ≫ endsInside D F) :
    TensorCat.ribbonTrace θ (bookOp θ D.T (fun i => x (ec.symm (Component.mk w i)))
          (fun i => congrArg (fun c => x (ec.symm c)) (Component.mk_strandPerm w i))
          (pageFlips D w) ≫
        rowLines (bindingWeight w D (rowChoice w fun c => (strandPerm w).symm (base (ec.symm c))))
          (fun i => x (ec.symm (Component.mk w i))) ≫ E) =
      ((D.phi ^ (-8 : ℤ) : kˣ) : k) • TensorCat.ribbonTrace θ
        ((slotsMap (slotBeads (strandPerm w).symm (fun i => ec.symm (Component.mk w i)) base
            (fun i => congrArg ec.symm (mk_strandPerm_symm w i))
            fun j => ⟨pipeObject D ((x j)ᘁ : C), weightEndo (pipeHomEquiv D ((x j)ᘁ : C))⟩) ≫
          slotBraid w (fun i => pipeObject D ((x (ec.symm (Component.mk w i)))ᘁ : C)) ≫ F).1 ≫
        (slotsObj fun i => pipeObject D ((x (ec.symm (Component.mk w i)))ᘁ : C)).weightSq) := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  let sl : Fin (p + 2) → C := fun i => x (ec.symm (Component.mk w i))
  have hsl : ∀ i, sl (strandPerm w i) = sl i := fun i =>
    congrArg (fun c => x (ec.symm c)) (Component.mk_strandPerm w i)
  let a : Fin (p + 2) → D.CrossingObject := slotPipes D sl
  let s : Component w → Fin (p + 2) := fun c => (strandPerm w).symm (base (ec.symm c))
  have hbase : ∀ c, Component.mk w (base (ec.symm c)) = c := fun c => by
    obtain ⟨i, rfl⟩ := Component.mk_surjective w c
    exact (Component.mk_eq_mk_iff w _ _).2 (hec i)
  have hs : ∀ c, Component.mk w (s c) = c := fun c =>
    (mk_strandPerm_symm w _).trans (hbase c)
  let J := (excursion (allLetters (p + 2))).length
  have hJ : J ≤ (bookWord w).length := by
    simp only [J, bookWord, List.length_append]
    omega
  have htake : (bookWord w).take J = excursion (allLetters (p + 2)) := List.take_left' rfl
  -- the row after the excursions has the objects of the row at rest
  have hstage : stageSlots w sl J = sl := by
    funext i
    simp only [stageSlots, htake, Stages.strandPerm_excursion, Function.comp_apply]
    rfl
  have hC : ∀ {u v : Fin (p + 2) → C} (h : u = v),
      (castIso signedObj (congrArg (rowWord D.T) h)).inv =
        (castIso signedObj (congrArg (rowWord D.T) h.symm)).hom := fun h => by
    subst h
    simp
  -- the excursions close to nothing and the whole word to its braid
  have hexc : (castIso signedObj (congrArg (rowWord D.T) hstage.symm)).hom ≫
      lettersOp θ D.T sl (pageFlips D w) J hJ ≫ rowClose D sl = rowClose D sl :=
    (lettersOp_excursion_rowClose D hθA sl hletter hJ (l := [])
      (htake.trans (List.append_nil _).symm) hstage.symm rfl).trans
      ((congrArg (_ ≫ ·) ((congrArg (endsInside D) (Category.id_comp _)).trans
        (endsInside_id D _))).trans (Category.comp_id _))
  have hperm : slotsObj a = slotsObj fun i => a ((strandPerm w).symm i) :=
    congrArg slotsObj (funext fun i => congrArg
      (fun c : Component w => pipeObject D ((x (ec.symm c))ᘁ : C)) (mk_strandPerm_symm w i).symm)
  let β : slotsObj a ⟶ slotsObj a := eqToHom hperm ≫ slotBraid w a
  have hword : (castIso signedObj (congrArg (rowWord D.T) (stageSlots_length hsl).symm)).hom ≫
      lettersOp θ D.T sl (pageFlips D w) _ le_rfl ≫ rowClose D sl =
        rowClose D sl ≫ endsInside D β :=
    lettersOp_excursion_rowClose D hθA sl hletter le_rfl List.take_length
      (stageSlots_length hsl).symm hperm
  -- the letters after the excursions
  obtain ⟨L, hL⟩ : ∃ L, lettersOp θ D.T sl (pageFlips D w) _ le_rfl =
      L ≫ lettersOp θ D.T sl (pageFlips D w) J hJ := by
    have : ∀ j (hj : j ≤ (bookWord w).length), J ≤ j → ∃ L,
        lettersOp θ D.T sl (pageFlips D w) j hj = L ≫ lettersOp θ D.T sl (pageFlips D w) J hJ := by
      intro j hj hJj
      induction j, hJj using Nat.le_induction with
      | base => exact ⟨𝟙 _, (Category.id_comp _).symm⟩
      | succ j hJj ih =>
        obtain ⟨L, hL⟩ := ih (Nat.le_of_succ_le hj)
        exact ⟨_ ≫ L, (congrArg (_ ≫ ·) hL).trans (Category.assoc _ _ _).symm⟩
    exact this _ le_rfl hJ
  let R := restOp D.T θ sl (restCoupons (pageFlips D w))
  let W := rowLines (bindingWeight w D (rowChoice w s)) sl
  let X := (castIso signedObj (congrArg (rowWord D.T) (stageSlots_length hsl).symm)).hom ≫ L ≫
    (castIso signedObj (congrArg (rowWord D.T) hstage)).hom
  let Y := (castIso signedObj (congrArg (rowWord D.T) hstage.symm)).hom ≫
    lettersOp θ D.T sl (pageFlips D w) J hJ
  have hY : Y ≫ rowClose D sl = rowClose D sl := (Category.assoc _ _ _).trans hexc
  have hXY : X ≫ Y = (castIso signedObj (congrArg (rowWord D.T)
      (stageSlots_length hsl).symm)).hom ≫ lettersOp θ D.T sl (pageFlips D w) _ le_rfl := by
    simp only [X, Y, Category.assoc, hL]
    rw [← hC hstage, Iso.hom_inv_id_assoc]
  have hX : X ≫ rowClose D sl = rowClose D sl ≫ endsInside D β := by
    rw [← hY, ← Category.assoc, hXY, Category.assoc, hword, hY]
  have hR : R ≫ rowClose D sl = rowClose D sl ≫
      (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ outerRight D _ ≫ outerLeft D _ := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := restCoupons_pageFlips D (w := w)
    simp only [R, restOp, h₀, h₁, h₂, h₃, Category.assoc]
    rw [leftCornerOp_rowClose D sl, reassoc_of% rightCornerOp_rowClose D sl]
  have hW := bindingWeight_rowClose D hs sl
  let B := slotsMap (pipeBead D sl fun j => decide (s (Component.mk w j) = j))
  have hB : rowClose D sl ≫ rowOpen D sl ≫ Y ≫ R ≫ W = Y ≫ R ≫ W := by
    have habs' : ∀ {u : Fin (p + 2) → C} (h : sl = u)
        (f : listObj signedObj (rowWord D.T u) ⟶ listObj signedObj (rowWord D.T sl)),
        rowClose D u ≫ rowOpen D u ≫ f = f →
        rowClose D sl ≫ rowOpen D sl ≫ (castIso signedObj (congrArg (rowWord D.T) h)).hom ≫ f =
          (castIso signedObj (congrArg (rowWord D.T) h)).hom ≫ f := by
      intro u h f hf
      subst h
      simpa using hf
    have h := habs' hstage.symm _ (habs sl hJ)
    simp only [Y, Category.assoc]
    rw [← Category.assoc _ (lettersOp θ D.T sl (pageFlips D w) J hJ) (R ≫ W),
      ← Category.assoc (rowOpen D sl), ← Category.assoc (rowClose D sl), h]
  have key := ribbonTrace_of_rowClose D sl (B := Y ≫ R ≫ W) (E := E ≫ X) (B ≫ F ≫ β) hB <| by
    simp only [Category.assoc]
    rw [hX, reassoc_of% hE, endsInside_comp D, reassoc_of% hW, endsInside, endsWeight_comp,
      reassoc_of% hR, reassoc_of% hY]
    simp only [CrossingObject.comp_fst, B]
  have hop : bookOp θ D.T sl hsl (pageFlips D w) = X ≫ Y ≫ R := by
    rw [← Category.assoc, hXY, Category.assoc]
    rfl
  refine Eq.trans ?_ (key.trans ?_)
  · change TensorCat.ribbonTrace θ (bookOp θ D.T sl hsl (pageFlips D w) ≫ W ≫ E) = _
    rw [hop, Category.assoc, TensorCat.ribbonTrace_comm]
    simp only [Category.assoc]
  · refine congrArg (_ • ·) ?_
    rw [← Category.assoc B, weightedTrace_comm D]
    refine congrArg (fun f => TensorCat.ribbonTrace θ (Subtype.val f ≫ _)) ?_
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F) ?_
    simp only [β, B, Category.assoc]
    rw [slotBraid_naturality, ← Category.assoc]
    refine congrArg (· ≫ slotBraid w a) ?_
    rw [show eqToHom hperm = slotsMap (a := a) (b := fun i => a ((strandPerm w).symm i))
      (fun i => eqToHom (congrArg (fun c : Component w => pipeObject D ((x (ec.symm c))ᘁ : C))
        (mk_strandPerm_symm w i).symm)) from (slotsMap_eqToHom _).symm, slotsMap_comp]
    refine congrArg slotsMap (funext fun i => ?_)
    have hi : s (Component.mk w ((strandPerm w).symm i)) = (strandPerm w).symm i ↔
        base (ec.symm (Component.mk w i)) = i := by
      simp [s, mk_strandPerm_symm]
    have gen : ∀ {c c' : Component w} (e : c = c'),
        eqToHom (congrArg (fun c => pipeObject D ((x (ec.symm c))ᘁ : C)) e) ≫
            weightEndo (pipeHomEquiv D ((x (ec.symm c'))ᘁ : C)) =
          weightEndo (pipeHomEquiv D ((x (ec.symm c))ᘁ : C)) ≫
            eqToHom (congrArg (fun c => pipeObject D ((x (ec.symm c))ᘁ : C)) e) := fun e => by
      subst e
      simp
    by_cases h : base (ec.symm (Component.mk w i)) = i
    · simp only [pipeBead, slotBeads, hi.2 h, decide_true, cond_true, if_pos h]
      exact gen (mk_strandPerm_symm w i).symm
    · simp [pipeBead, slotBeads, h, mt hi.1 h]
      exact Category.comp_id _

/-- **The scalar of the trace of a book**, with the weights of two vertices. -/
theorem endScalar_bookOp (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hθA : TensorCat.IsRibbon (orbifoldTwist D)) (hn : 2 ≤ n)
    (ec : Fin m ≃ Component w) (base : Fin m → Fin n)
    (hec : ∀ i, (strandPerm w).SameCycle (base (ec.symm (Component.mk w i))) i) (x : Fin m → C)
    (hletter : ∀ (a : Fin (n - 1) × Bool) (sl : Fin n → C),
      letterOp θ D.T a sl (windowCoupons D a.2) ≫ rowClose D sl =
        rowClose D (sl ∘ adjSwap n a.1) ≫ endsInside D (slotCross a.1 a.2 (a := slotPipes D sl)
          (b := slotPipes D (sl ∘ adjSwap n a.1)) fun _ => rfl))
    (habs : ∀ (sl : Fin n → C) (hj : (excursion (allLetters n)).length ≤ (bookWord w).length),
      rowClose D (stageSlots w sl (excursion (allLetters n)).length) ≫ rowOpen D _ ≫
          lettersOp θ D.T sl (pageFlips D w) _ hj =
        lettersOp θ D.T sl (pageFlips D w) _ hj)
    (E : listObj signedObj (rowWord D.T fun i => x (ec.symm (Component.mk w i))) ⟶
      listObj signedObj (rowWord D.T fun i => x (ec.symm (Component.mk w i))))
    (F : slotsObj (fun i => pipeObject D ((x (ec.symm (Component.mk w i)))ᘁ : C)) ⟶
      slotsObj fun i => pipeObject D ((x (ec.symm (Component.mk w i)))ᘁ : C))
    (hE : E ≫ rowClose D _ = rowClose D _ ≫ endsInside D F) :
    ((D.phi ^ 4 : kˣ) : k) ^ 2 * TensorCat.endScalar k (TensorCat.ribbonTrace θ
        (bookOp θ D.T (fun i => x (ec.symm (Component.mk w i)))
            (fun i => congrArg (fun c => x (ec.symm c)) (Component.mk_strandPerm w i))
            (pageFlips D w) ≫
          rowLines (bindingWeight w D (rowChoice w fun c => (strandPerm w).symm (base (ec.symm c))))
            (fun i => x (ec.symm (Component.mk w i))) ≫ E)) =
      TensorCat.endScalar k (TensorCat.ribbonTrace θ
        ((slotsMap (slotBeads (strandPerm w).symm (fun i => ec.symm (Component.mk w i)) base
            (fun i => congrArg ec.symm (mk_strandPerm_symm w i))
            fun j => ⟨pipeObject D ((x j)ᘁ : C), weightEndo (pipeHomEquiv D ((x j)ᘁ : C))⟩) ≫
          slotBraid w (fun i => pipeObject D ((x (ec.symm (Component.mk w i)))ᘁ : C)) ≫ F).1 ≫
        (slotsObj fun i => pipeObject D ((x (ec.symm (Component.mk w i)))ᘁ : C)).weightSq)) := by
  rw [ribbonTrace_bookOp D hθA hn ec base hec x hletter habs E F hE,
    TensorCat.endScalar_smul hbij, ← mul_assoc]
  have h : ((D.phi ^ 4 : kˣ) : k) ^ 2 * ((D.phi ^ (-8 : ℤ) : kˣ) : k) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_mul, ← zpow_natCast, ← zpow_add]
    simp
  rw [h, one_mul]

end FieldTheoryResults.Orbifold

end
