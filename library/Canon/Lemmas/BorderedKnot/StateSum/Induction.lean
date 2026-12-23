/-
The state sum of a row diagram is the Conway polynomial of its code at `z = T - T⁻¹`.
-/
import Canon.Lemmas.BorderedKnot.StateSum.ClimbingChoice
import Canon.Lemmas.BorderedKnot.StateSum.Skein
import Canon.Lemmas.Knot.CrowellMurasugi.Conway

/-!
# The state sum is the symmetrised Alexander polynomial

Both the value of the state sum and the smoothing sum satisfy the skein relation in
`z = T - T⁻¹`, so on each smoothing their difference does not depend on the upper strands once it
vanishes on the finer ones.  On a climbing choice it is `T ^ k - 1` or zero, and the mirror image
shows `k = 0`: the smoothings that leave one curve all have numbers of crossings of one parity.

## Main results

* `BorderedKnot.StateSum.CodeOf.codeValue_eq_smoothingSum`: the value is the smoothing sum.
* `BorderedKnot.StateSum.CodeOf.value_eq_symmetrizedAlexander`: the value of a diagram is its
  symmetrised Alexander polynomial.
-/

open scoped LaurentPolynomial

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced Knot.CrowellMurasugi LinkPoly LinkPoly.Descent

/-- The variable of the Conway polynomial at the symmetrised Alexander polynomial. -/
noncomputable def skeinVar : ℤ[T;T⁻¹] :=
  ((tUnit : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) - ((tUnit⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹])

/-- Smoothings that leave one curve have numbers of crossings of one parity. -/
theorem even_card_sdiff_of_isTour {X : Type*} [DecidableEq X] [Fintype X]
    {σ : Equiv.Perm (X × Bool)} {S S' : Finset X} {v₀ : X × Bool} {T T' : X × Bool → ℕ}
    (h : IsTour σ S v₀ T) (h' : IsTour σ S' v₀ T') (hsub : S ⊆ S') : Even (S' \ S).card := by
  have hsign : ∀ A : Finset X, Equiv.Perm.sign (succ σ A) = Equiv.Perm.sign σ * (-1) ^ A.card := by
    intro A
    rw [succ, Equiv.Perm.sign_mul]
    congr 1
    induction A using Finset.induction_on with
    | empty =>
      rw [show flipOn (∅ : Finset X) = 1 from Equiv.ext fun v => by simp [flipOn_apply]]
      simp
    | @insert x A hx ih =>
      have : flipOn (insert x A) = flipOn A * Equiv.swap (x, false) (x, true) := by
        refine Equiv.ext fun v => ?_
        obtain ⟨y, b⟩ := v
        rw [Equiv.Perm.mul_apply]
        rcases eq_or_ne y x with rfl | hy
        · cases b <;> simp [flipOn_apply, hx]
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hy]) (by simp [hy])]
          simp [flipOn_apply, hy]
      rw [this, Equiv.Perm.sign_mul, ih, Equiv.Perm.sign_swap (by simp),
        Finset.card_insert_of_notMem hx, pow_succ]
  have hcyc : ∀ {A : Finset X} {T : X × Bool → ℕ}, IsTour σ A v₀ T →
      Equiv.Perm.sign (succ σ A) = -1 := by
    intro A T hT
    have hall : ∀ v, (succ σ A).SameCycle v₀ v := fun v =>
      ⟨(T v : ℤ), by
        rw [zpow_natCast, Equiv.Perm.coe_pow]
        exact hT.injective (hT.iterate (hT.lt_card v))⟩
    have hmove : ∀ v, succ σ A v ≠ v := fun v hv => by
      obtain ⟨n, hn⟩ := ((hall v).symm.trans (hall (v.1, !v.2))).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow, Function.iterate_fixed hv] at hn
      simpa using congrArg Prod.snd hn
    have hc : (succ σ A).IsCycle :=
      ⟨v₀, hmove v₀, fun v _ => hall v⟩
    rw [hc.sign, show (succ σ A).support = Finset.univ from
      Finset.eq_univ_of_forall fun v => Equiv.Perm.mem_support.2 (hmove v),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm, pow_mul]
    simp
  have hS := (hsign S).symm.trans ((hcyc h).trans (hcyc h').symm) |>.trans (hsign S')
  rw [← Finset.card_sdiff_add_card_eq_card hsub, pow_add, ← mul_assoc] at hS
  have h₁ : ((-1 : ℤˣ)) ^ (S' \ S).card = 1 := by
    rw [mul_assoc] at hS
    exact right_eq_mul.1 (mul_left_cancel hS)
  rcases Nat.even_or_odd (S' \ S).card with he | ho
  · exact he
  · rw [ho.neg_one_pow] at h₁
    simp at h₁

variable {w : List (List Elementary)} {o : List (List Bool)} {D : PD} {O : D.Orientation}
variable (C : CodeOf w o D O)

/-- Weights do not see the choice in rows without crossings, and in smoothed rows. -/
theorem value_congr_crossing {R : Type*} [CommRing R] (u : Rˣ) {S : Finset ℕ} {c c' : ℕ → Bool}
    (h : ∀ i < w.length, (turnPiece (layer w i)).isCross = true → i ∉ S → c' i = c i) :
    value u w o S c' = value u w o S c := by
  have key : ∀ j ≤ w.length, weights u w o S c' j = weights u w o S c j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [weights, weights, ih (by omega)]
      by_cases hS : j ∈ S
      · cases turnPiece (layer w j) <;> simp [pieceOp, hS]
      · have := h j (by omega)
        revert this
        cases turnPiece (layer w j) <;> simp_all [pieceOp, Elementary.isCross]
  exact congrFun (key _ (by omega)) _

namespace CodeOf

/-- The smoothing sum of one curve is even in `z`. -/
theorem invert_smoothingSum {v₀ : D.Crossing × Bool} {S : Finset D.Crossing} {T}
    (hT : IsTour (succPerm O) S v₀ T) (oX : D.Crossing → Bool) :
    LaurentPolynomial.invert (smoothingSum v₀ skeinVar (succPerm O) S oX) =
      smoothingSum v₀ skeinVar (succPerm O) S oX := by
  classical
  have hz : LaurentPolynomial.invert skeinVar = -skeinVar := by
    simp [skeinVar, tUnit]
  rw [smoothingSum, map_sum]
  refine Finset.sum_congr rfl fun S' _ => ?_
  split_ifs with h
  · obtain ⟨hsub, T', hT', -⟩ := h
    rw [map_mul, map_intCast, map_pow, hz, (even_card_sdiff_of_isTour hT hT' hsub).neg_pow]
  · exact map_zero _

variable (hd : IsRowDiagram w o)
include hd

/-- A crossing lies above the last row. -/
theorem row_succ_lt (x : D.Crossing) : C.row x + 1 < w.length := by
  by_contra h
  obtain ⟨q, hs⟩ := hd.shape (C.row_lt x)
  have := C.row_lt x
  obtain ⟨-, -, he⟩ := hs.of_last (by omega)
  have h₁ := C.isCross_row x
  rw [he] at h₁
  simp [Elementary.isCross] at h₁

variable {R : Type*} [CommRing R]

/-- The skein relation of the value. -/
theorem codeValue_skein (u : Rˣ) {S : Finset D.Crossing} (oX : D.Crossing → Bool)
    {x : D.Crossing} (hx : x ∉ S) :
    C.codeValue u S oX - C.codeValue u S (Function.update oX x (!oX x)) =
      (crossingSign oX x : R) * ((u : R) - ((u⁻¹ : Rˣ) : R)) * C.codeValue u (insert x S) oX := by
  have h₁ : C.codeValue u S (Function.update oX x (!oX x)) =
      value u w o (C.rows S) (Function.update (C.choice oX) (C.row x) (!C.choice oX (C.row x))) := by
    refine value_congr_crossing u fun i hi hc _ => ?_
    obtain ⟨y, rfl⟩ := C.exists_row i hi hc
    rw [C.choice_row]
    rcases eq_or_ne y x with rfl | hy
    · rw [Function.update_self, Function.update_self, C.choice_row]
      cases oX y <;> cases C.mixed y <;> rfl
    · rw [Function.update_of_ne hy, Function.update_of_ne fun e => hy (C.row_injective e),
        C.choice_row]
  have h₂ : C.rows (insert x S) = insert (C.row x) (C.rows S) := by simp [rows]
  rw [h₁, codeValue, codeValue, h₂]
  refine value_skein u (C.row_succ_lt hd x) (C.isCross_row x)
    (fun h => hx (C.row_mem_rows.1 h)) ?_
  congr 1
  rw [C.choice_row, mixed, crossingSign]
  cases oX x <;> cases dir o (C.row x) (turnAt (layer w (C.row x))) <;>
    cases dir o (C.row x) (turnAt (layer w (C.row x)) + 1) <;> simp

omit hd in
/-- The value of the mirror image. -/
theorem map_codeValue (S : Finset D.Crossing) (oX : D.Crossing → Bool) :
    LaurentPolynomial.invert (C.codeValue tUnit S oX) =
      C.codeValue (tUnit : (ℤ[T;T⁻¹])ˣ) S fun x => !oX x := by
  have h := map_value (w := w) (o := o) (S := C.rows S) (c := C.choice oX)
    (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom (u := tUnit) (u' := tUnit)
    (by simp [tUnit])
  refine Eq.trans h (value_congr_crossing tUnit fun i hi hc _ => ?_).symm
  obtain ⟨y, rfl⟩ := C.exists_row i hi hc
  rw [C.choice_row, C.choice_row]
  cases oX y <;> cases C.mixed y <;> rfl

/-- **The state sum is the smoothing sum.** -/
theorem codeValue_eq_smoothingSum
    (hreach : ∀ g, IsEntering w o g → ∃ n, isCrossEnd w ((Sliced.next w)^[n] g) = true)
    {v₀ : D.Crossing × Bool}
    (hv₀ : ∀ g, IsEntering w o g → g.2.1 = false → levelOf g = w.length - 1 →
      FirstCross w g (C.visitEnd v₀))
    (S : Finset D.Crossing) (oX : D.Crossing → Bool) :
    C.codeValue tUnit S oX =
      smoothingSum v₀ skeinVar (succPerm O) S oX := by
  classical
  induction hn : Sᶜ.card using Nat.strong_induction_on generalizing S oX with
  | _ n ih =>
  subst hn
  set z : ℤ[T;T⁻¹] := skeinVar with hz
  set F : (D.Crossing → Bool) → ℤ[T;T⁻¹] :=
    fun c => C.codeValue tUnit S c - smoothingSum v₀ z (succPerm O) S c with hF
  have hstep : ∀ c x, F (Function.update c x (!c x)) = F c := by
    intro c x
    by_cases hx : x ∈ S
    · have h₁ : C.codeValue tUnit S (Function.update c x (!c x)) = C.codeValue tUnit S c := by
        refine value_congr_crossing tUnit fun i hi hc hiS => ?_
        obtain ⟨y, rfl⟩ := C.exists_row i hi hc
        rw [C.choice_row, C.choice_row,
          Function.update_of_ne fun e : y = x => hiS (C.row_mem_rows.2 (by rw [e]; exact hx))]
      have h₂ : smoothingSum v₀ z (succPerm O) S (Function.update c x (!c x)) =
          smoothingSum v₀ z (succPerm O) S c := by
        have hagree : ∀ S' : Finset D.Crossing, ∀ y ∈ S' \ S,
            Function.update c x (!c x) y = c y :=
          fun S' y hy => Function.update_of_ne
            (fun e : y = x => (Finset.mem_sdiff.1 hy).2 (by rw [e]; exact hx)) _ _
        rw [smoothingSum, smoothingSum]
        refine Finset.sum_congr rfl fun S' _ => ?_
        refine if_congr (and_congr_right fun _ => exists_congr fun T => and_congr_right fun _ =>
          forall₂_congr fun y hy => by rw [hagree S' y hy]) ?_ rfl
        congr 2
        exact Finset.prod_congr rfl fun y hy => by rw [crossingSign, crossingSign, hagree S' y hy]
      simp only [hF, h₁, h₂]
    · have h₁ := C.codeValue_skein hd tUnit c hx
      have h₂ := smoothingSum_skein (σ := succPerm O) v₀ z (o := c) hx
      have h₃ := ih _ (Finset.card_lt_card (Finset.compl_ssubset_compl.2
        (Finset.ssubset_insert hx))) (insert x S) c rfl
      simp only [hF]
      rw [h₃] at h₁
      simp only [hz, skeinVar] at h₂ h₁ ⊢
      linear_combination h₂ - h₁
  have hconst : ∀ c c', F c = F c' := by
    intro c c'
    have : ∀ A : Finset D.Crossing, F (fun x => if x ∈ A then c' x else c x) = F c := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert x A hx ihA =>
        set d : D.Crossing → Bool := fun y => if y ∈ A then c' y else c y with hd'
        have hupd : (fun y => if y ∈ insert x A then c' y else c y) = Function.update d x (c' x) := by
          funext y
          rcases eq_or_ne y x with rfl | hy
          · simp
          · simp [hd', hy]
        rw [hupd]
        rcases Bool.eq_or_eq_not (c' x) (d x) with h | h
        · rw [h, Function.update_eq_self]
          exact ihA
        · rw [h, hstep]
          exact ihA
    have h := this Finset.univ
    simpa using h.symm
  obtain ⟨c₀, hc₀⟩ := C.exists_climbing hd tUnit z hreach hv₀ S
  rcases hc₀ with ⟨⟨T', hT'⟩, ⟨k, hk⟩, hsum⟩ | ⟨hval, hsum⟩
  swap
  · have := hconst oX c₀
    simp only [hF, hval, hsum, sub_self, sub_eq_zero] at this
    exact this
  -- the mirror image fixes the exponent
  have hmirror : C.codeValue tUnit S (fun x => !c₀ x) = LaurentPolynomial.T (-k) := by
    rw [← C.map_codeValue, hk, tUnit_zpow, LaurentPolynomial.invert_T]
  rw [tUnit_zpow] at hk
  have h₁ := hconst (fun x => !c₀ x) c₀
  simp only [hF, hk, hsum, hmirror] at h₁
  have h₂ := congrArg LaurentPolynomial.invert h₁
  simp only [map_sub, map_one, LaurentPolynomial.invert_T, neg_neg, hz, invert_smoothingSum hT'] at h₂
  have h₃ : (LaurentPolynomial.T k : ℤ[T;T⁻¹]) + LaurentPolynomial.T k =
      LaurentPolynomial.T (-k) + LaurentPolynomial.T (-k) := by linear_combination h₂ - h₁
  have hk0 : k = 0 := by
    by_contra hk0
    have h₄ := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff k) h₃
    simp [show -k ≠ k by omega] at h₄
  subst hk0
  have := hconst oX c₀
  simp only [hF, hk, hsum, LaurentPolynomial.T_zero, sub_self, sub_eq_zero] at this
  exact this

include C in
/-- **The state sum of a diagram is its symmetrised Alexander polynomial.** -/
theorem value_eq_symmetrizedAlexander (hn : 0 < D.numCrossings) (hl : D.loops = 0)
    (hp : D.IsPlanar)
    (hreach : ∀ g, IsEntering w o g → ∃ n, isCrossEnd w ((Sliced.next w)^[n] g) = true) :
    value (tUnit : (ℤ[T;T⁻¹])ˣ) w o ∅
        (fun j => decide (turnPiece (layer w j) = Elementary.crossPos)) =
      symmetrizedAlexander D O := by
  classical
  obtain ⟨r, hs₀, huniq⟩ := hd.exists_last
  have hex := hreach _ hs₀
  set m := Nat.find hex with hm
  have hE : IsEntering w o ((Sliced.next w)^[m] (w.length - 2, false, r)) := by
    clear_value m
    clear hm
    induction m with
    | zero => exact hs₀
    | succ m ihm => rw [Function.iterate_succ_apply']; exact ihm.next hd
  obtain ⟨v₀, hv₀⟩ := C.exists_visitEnd_eq hd hE (Nat.find_spec hex)
  have hfirst : ∀ g, IsEntering w o g → g.2.1 = false → levelOf g = w.length - 1 →
      FirstCross w g (C.visitEnd v₀) := fun g hg h₁ h₂ => by
    rw [huniq g hg h₁ h₂, hv₀]
    exact ⟨m, fun i hi => by simpa using Nat.find_min hex hi, Nat.find_spec hex, rfl⟩
  have hmain := C.codeValue_eq_smoothingSum hd hreach hfirst ∅ (upperNorth O)
  rw [smoothingSum_eq_stateSum] at hmain
  have hb : O.out (D.edge (arrival O v₀)) = true := by rw [O.out_edge, out_arrival]; rfl
  have hsym : symmetrizedAlexander D O =
      conway.stateSum skeinVar ⟨D, O⟩ (D.edge (arrival O v₀)) := by
    rw [conway.stateSum_eq_stateSum _ ⟨D, O⟩ hp hl _ _ hb (conway.out_start D O hn),
      ← conway.eval₂_conway _ D O hn hl]
    rfl
  rw [hsym, ← hmain, codeValue, show C.rows ∅ = ∅ from Finset.image_empty _]
  refine value_congr_crossing _ fun i hi hc _ => ?_
  obtain ⟨x, rfl⟩ := C.exists_row i hi hc
  rw [C.choice_row, C.upperNorth_eq hd]
  split_ifs with h <;> simp [h]

end CodeOf

end BorderedKnot.StateSum
