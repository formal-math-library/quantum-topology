import Canon.Bridge.Proofs.SpinModular.LineWeights
import Canon.Other.Proofs.Lemmas.Braid.Closure.ComponentFramingParity
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidingTrace
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleBraidClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ClosureEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso

/-!
# A component shifted by an invertible colour

Let `J` have a scalar self-braiding and double braidings `u j` with the colours of the components
of a framed link.  Tensoring the colour of the component `i` with `J` multiplies the value of the
link by `dim J * θ_J ^ l_ii * ∏ j, u j ^ l_ij`, with `l` the linking matrix.  With the colour of
that component trivial this removes a component coloured by `J`.

## Main results

* `Canon.SpinModular.crossFactor_eq_prod`
* `Canon.SpinModular.endScalar_eval_mark_tensor`
* `Canon.SpinModular.endScalar_eval_update_tensor`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinModular

open SlicedTangle (swapAt closeUp NoCoupon noCouponMap)
open BraidLine (top closedTrace act)
open BraidWord BraidGroup

universe w v u

section Factor

variable {k : Type w} [Field k] {α : Type*} [Fintype α] [DecidableEq α]
  {m : α → α → k} {p : α → Bool} {u : α → k}
  (hu : ∀ j, u j ≠ 0) (hm : ∀ a b, m a b = if p a then u b else 1)

include hm

theorem crossLetterFactor_eq_prod : ∀ (L : List α) (i : ℕ) (o : Bool),
    crossLetterFactor m L i o =
      ∏ j, u j ^ orientedLetter (fun a b => if p a ∧ b = j then 1 else 0) L i o
  | [], i, o => by cases i <;> simp [crossLetterFactor, orientedLetter]
  | [_], 0, o => by simp [crossLetterFactor, orientedLetter]
  | a :: b :: L, 0, o => by
    cases o
    · simp only [crossLetterFactor, letterFactor, orientedLetter, hm, Bool.false_eq_true, if_false]
      cases p b <;> simp [apply_ite]
    · simp only [crossLetterFactor, letterFactor, orientedLetter, hm, if_true]
      cases p a <;> simp [apply_ite]
  | _ :: L, i + 1, o => crossLetterFactor_eq_prod L i o

include hu in
/-- The scalars of a word are powers with oriented crossing sums as exponents. -/
theorem crossFactor_eq_prod : ∀ (L : List α) (v : List (ℕ × Bool)),
    crossFactor m L v =
      ∏ j, u j ^ orientedSum (fun a b => if p a ∧ b = j then 1 else 0) L v
  | L, [] => by simp [crossFactor, orientedSum]
  | L, x :: v => by
    simp only [crossFactor, orientedSum, crossLetterFactor_eq_prod hm, crossFactor_eq_prod _ v,
      zpow_add₀ (hu _), Finset.prod_mul_distrib]

end Factor

theorem markLetter_eq_orientedLetter {α : Type*} (p : α → Bool) : ∀ (L : List α) (i : ℕ)
    (o : Bool), markLetter p L i o =
      orientedLetter (fun a b => if p a ∧ p b then 1 else 0) L i o
  | [], i, o => by cases i <;> rfl
  | [_], 0, o => rfl
  | a :: b :: L, 0, o => by
    cases o <;> cases ha : p a <;> cases hb : p b <;> simp [markLetter, markSign, orientedLetter, ha, hb]
  | _ :: L, i + 1, o => markLetter_eq_orientedLetter p L i o

/-- The exponent of the marked crossings as a crossing sum. -/
theorem markExponent_eq_orientedSum {α : Type*} (p : α → Bool) : ∀ (L : List α)
    (v : List (ℕ × Bool)), markExponent p L v =
      orientedSum (fun a b => if p a ∧ p b then 1 else 0) L v
  | _, [] => rfl
  | L, x :: v => by
    rw [markExponent, orientedSum, markLetter_eq_orientedLetter, markExponent_eq_orientedSum p _ v]

/-- The marked places of a line as a count. -/
theorem markCount_eq_countP {α : Type*} (p : α → Bool) : ∀ L : List α,
    markCount p L = L.countP p
  | [] => rfl
  | a :: L => by
    rw [markCount, markCount_eq_countP p L, List.countP_cons]
    cases p a <;> simp [markSucc]

theorem markCount_ofFn {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α) (i : α) :
    markCount (fun j => decide (j = i)) (List.ofFn (f ∘ Fin.rev)) =
      (Finset.univ.filter fun p => f p = i).card := by
  have h1 : ∀ {n : ℕ} (g : Fin n → α), (List.ofFn g).countP (fun j => decide (j = i)) =
      ∑ x, if g x = i then 1 else 0 := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ n ih =>
      intro g
      rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]
      simp [add_comm]
  rw [markCount_eq_countP, h1, Finset.card_filter]
  exact Equiv.sum_comp Fin.revPerm fun x => if f x = i then 1 else 0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {J : C} {c : k}

/-- **Shifting a component by an invertible colour.** -/
theorem endScalar_eval_mark_tensor (hc0 : c ≠ 0) (hc : (β_ J J).hom = c • 𝟙 (J ⊗ J))
    (hd2 : qdim k J ^ 2 = 1) {F : SpatialFramedLink} (i : Fin F.numComponents)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (col : Fin F.numComponents → C) (u : Fin F.numComponents → k)
    (hu0 : ∀ j, u j ≠ 0)
    (hu : ∀ j, (β_ J (col j)).hom ≫ (β_ (col j) J).hom = u j • 𝟙 (J ⊗ col j)) :
    endScalar k (X := 𝟙_ C) (d.eval
        (fun j => markColour (fun l => decide (l = i)) J j ⊗ col j)
        (noCouponMap fun j => markColour (fun l => decide (l = i)) J j ⊗ col j)) =
      qdim k J * (c * qdim k J) ^ F.framingNumber i * (∏ j, u j ^ F.linkingMatrix i j) *
        endScalar k (X := 𝟙_ C) (d.eval col (noCouponMap col)) := by
  obtain ⟨n, β, f, hl⟩ := exists_isLabelledClosure_succ F i.pos
  obtain ⟨w, rfl, hc', hnum⟩ := hl.exists_isNumberedDiagram
  rw [SlicedTangle.eval_eq_of_equivalent (SlicedTangle.respectsCouponMoves_noCoupon _)
      (hd.equivalent hnum),
    SlicedTangle.eval_eq_of_equivalent (SlicedTangle.respectsCouponMoves_noCoupon col)
      (hd.equivalent hnum),
    BraidLine.eval_closeUp_cutClosure_ofFn, BraidLine.eval_closeUp_cutClosure_ofFn]
  set L := List.ofFn (f ∘ Fin.rev) with hL
  set v := CableFormula.natLetters (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) with hv
  have htop : top L v = L :=
    (BraidLine.top_ofFn_natLetters _ _).trans (congrArg List.ofFn hc')
  set p : Fin F.numComponents → Bool := fun l => decide (l = i) with hp
  set m : Fin F.numComponents → Fin F.numComponents → k := fun a b => if p a then u b else 1
    with hm
  have hm0 : ∀ a b, m a b ≠ 0 := fun a b => by
    simp only [hm]; split_ifs <;> simp [hu0]
  have hmon : ∀ a b, (β_ (markColour p J a) (col b)).hom ≫ (β_ (col b) (markColour p J a)).hom =
      m a b • 𝟙 (markColour p J a ⊗ col b) := fun a b => by
    have key : ∀ x : Bool, (β_ (markObj J x) (col b)).hom ≫ (β_ (col b) (markObj J x)).hom =
        (if x then u b else 1) • 𝟙 (markObj J x ⊗ col b) := fun x => by
      cases x
      · refine Eq.trans ?_ (one_smul k (𝟙 _)).symm
        simp [markObj, braiding_tensorUnit_left, braiding_tensorUnit_right]
      · exact hu b
    exact key (p a)
  show closedTrace k (fun j => markColour p J j ⊗ col j) htop = _ * closedTrace k col htop
  rw [closedTrace_mark_tensor p hc0 hc hm0 hmon htop]
  refine congrArg (· * closedTrace k col htop) ?_
  have hfr : markExponent p L v = F.framingNumber i := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [markExponent_eq_orientedSum, two_mul_orientedSum_eq_linkingMatrix hl _ hL hv htop]
    rw [Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun x _ => by simp [hp, hb])
      (by simp), Finset.sum_eq_single i (fun b _ hb => by simp [hp, hb]) (by simp)]
    simp [hp, SpatialFramedLink.linkingMatrix]
    ring
  have hlk : ∀ j, orientedSum (fun a b => if p a ∧ b = j then 1 else 0) L v =
      F.linkingMatrix i j := fun j => by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [two_mul_orientedSum_eq_linkingMatrix hl _ hL hv htop]
    simp only [hp, decide_eq_true_eq, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hsymm : F.linkingMatrix j i = F.linkingMatrix i j :=
      F.isSymm_linkingMatrix.apply i j
    rw [hsymm]
    ring
  rw [crossFactor_eq_prod hu0 (fun a b => rfl), hfr, Finset.prod_congr rfl fun j _ => by rw [hlk j]]
  have hpar := hl.neg_one_zpow_framingNumber i
  rw [hL, markCount_ofFn]
  obtain ⟨q, hq⟩ := hl.surjective i
  set N := (Finset.univ.filter fun p => f p = i).card with hN
  have hN0 : 0 < N := Finset.card_pos.2 ⟨q, by simp [hq]⟩
  have hd0 : qdim k J ≠ 0 := fun h => by simp [h] at hd2
  have hpow : qdim k J ^ N = qdim k J * qdim k J ^ F.framingNumber i := by
    rcases sq_eq_one_iff.1 hd2 with h | h
    · simp [h]
    · rw [h]
      have h2 := congrArg (fun z : ℤˣ => ((z : ℤ) : k)) hpar
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
        Int.cast_neg, Int.cast_one] at h2
      have h3 : (((-1 : ℤˣ) ^ F.framingNumber i : ℤˣ) : ℤ) = (-1 : ℤ) ^ (F.framingNumber i).natAbs :=
        by rcases Int.even_or_odd (F.framingNumber i) with he | he <;>
          simp [he.neg_one_zpow, Int.natAbs_even.2, Int.natAbs_odd.2, he]
      have h4 : ((-1 : k)) ^ F.framingNumber i = (((-1 : ℤˣ) ^ F.framingNumber i : ℤˣ) : ℤ) := by
        rcases Int.even_or_odd (F.framingNumber i) with he | he <;> simp [he.neg_one_zpow]
      rw [h4, h2, show N = (N - 1) + 1 by omega, pow_succ']
      simp
  rw [hpow, mul_zpow]
  ring

/-- **Shifting one colour of a link.** The value with the colour of `i` tensored by `J`. -/
theorem endScalar_eval_update_tensor (hc0 : c ≠ 0) (hc : (β_ J J).hom = c • 𝟙 (J ⊗ J))
    (hd2 : qdim k J ^ 2 = 1) {F : SpatialFramedLink} (i : Fin F.numComponents)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (col : Fin F.numComponents → C) (u : Fin F.numComponents → k)
    (hu0 : ∀ j, u j ≠ 0)
    (hu : ∀ j, (β_ J (col j)).hom ≫ (β_ (col j) J).hom = u j • 𝟙 (J ⊗ col j))
    (col' : Fin F.numComponents → C) (hi : Nonempty (col' i ≅ J ⊗ col i))
    (hne : ∀ j, j ≠ i → Nonempty (col' j ≅ col j)) :
    endScalar k (X := 𝟙_ C) (d.eval col' (noCouponMap col')) =
      qdim k J * (c * qdim k J) ^ F.framingNumber i * (∏ j, u j ^ F.linkingMatrix i j) *
        endScalar k (X := 𝟙_ C) (d.eval col (noCouponMap col)) := by
  rw [← endScalar_eval_mark_tensor hc0 hc hd2 i hd col u hu0 hu]
  have e : ∀ j, Nonempty (col' j ≅ markColour (fun l => decide (l = i)) J j ⊗ col j) := fun j => by
    by_cases h : j = i
    · subst h
      simpa [markColour, markObj] using hi
    · simpa [markColour, markObj, h] using
        (hne j h).map fun a => a ≪≫ (λ_ (col j)).symm
  exact congrArg _ (SlicedTangle.eval_closed_congr (fun j => (e j).some) d)

end Canon.SpinModular

end
