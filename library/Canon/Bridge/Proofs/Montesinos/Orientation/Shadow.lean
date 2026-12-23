/-
The shadow cochain of the fibred ideal boundary for colourings by reversing involutions.
-/
import Canon.Bridge.Proofs.Montesinos.Colouring
import Canon.Lemmas.Montesinos.Orientation.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# The shadow cochain of reversing involutions

On non-empty finite multisets of points of the fibred boundary the average of the invariant cochain
is a shadow cochain for the reversing involutions, the point of an involution being the pair of
its fixed points.  Moving one of the four multisets along the fibres changes the cochain by eight
times the averaged orientation of the other three.

## Main definitions

* `FibredBoundary.Points`, `FibredBoundary.involutions`, `FibredBoundary.shadow`
* `FibredBoundary.Points.union`: the union of multisets of one size.

## Main results

* `FibredBoundary.axisPoint_eq`: the point of an involution is its fixed pair.
* `FibredBoundary.liftInvolution_mem`: the lifts of a reversing projective involution are in the
  class.
* `FibredBoundary.mul_translation_mul`: an involution inverts the translation.
* `FibredBoundary.pairCochain_shift_last` and its three companions.
* `FibredBoundary.axisPoint_shift_mul`: translating an involution by `s` moves its point by
  `s / 2`.
-/

noncomputable section

open scoped LinearAlgebra.Projectivization

namespace FibredBoundary

/-- Non-empty finite multisets of points of the fibred boundary. -/
def Points : Type :=
  {s : Multiset (Line × ℝ) // s ≠ 0}

namespace Points

/-- The multiset of one point. -/
def single (p : Line × ℝ) : Points :=
  ⟨{p}, Multiset.singleton_ne_zero p⟩

/-- The multiset of two points. -/
def pair (p q : Line × ℝ) : Points :=
  ⟨{p, q}, Multiset.cons_ne_zero⟩

/-- The number of points is not zero. -/
theorem card_ne_zero (P : Points) : (P.1.card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => P.2 (Multiset.card_eq_zero.1 h)

/-- The average of a function over the points. -/
def avg (f : Line × ℝ → ℝ) (P : Points) : ℝ :=
  (P.1.map f).sum / P.1.card

/-- The average over one point. -/
theorem avg_single (f : Line × ℝ → ℝ) (p : Line × ℝ) : avg f (single p) = f p := by
  simp [avg, single]

/-- The average over two points. -/
theorem avg_pair (f : Line × ℝ → ℝ) (p q : Line × ℝ) : avg f (pair p q) = (f p + f q) / 2 := by
  simp [avg, pair]

/-- The average of a sum. -/
theorem avg_add (f g : Line × ℝ → ℝ) (P : Points) :
    avg (fun x => f x + g x) P = avg f P + avg g P := by
  rw [avg, avg, avg, Multiset.sum_map_add, add_div]

/-- The average of a difference. -/
theorem avg_sub (f g : Line × ℝ → ℝ) (P : Points) :
    avg (fun x => f x - g x) P = avg f P - avg g P := by
  rw [avg, avg, avg, Multiset.sum_map_sub, sub_div]

/-- The average of a negative. -/
theorem avg_neg (f : Line × ℝ → ℝ) (P : Points) : avg (fun x => -f x) P = -avg f P := by
  rw [avg, avg, Multiset.sum_map_neg, neg_div]

/-- The average of a multiple. -/
theorem avg_const_mul (c : ℝ) (f : Line × ℝ → ℝ) (P : Points) :
    avg (fun x => c * f x) P = c * avg f P := by
  rw [avg, avg, Multiset.sum_map_mul_left, mul_div_assoc]

/-- The average of a constant. -/
theorem avg_const (c : ℝ) (P : Points) : avg (fun _ => c) P = c := by
  rw [avg, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
    mul_div_cancel_left₀ c P.card_ne_zero]

/-- Averages commute. -/
theorem avg_comm (f : Line × ℝ → Line × ℝ → ℝ) (P Q : Points) :
    avg (fun x => avg (f x) Q) P = avg (fun y => avg (fun x => f x y) P) Q := by
  simp only [avg, div_eq_mul_inv, Multiset.sum_map_mul_right]
  rw [Multiset.sum_map_sum_map]
  ring

/-- The average of a function of the base coordinate depends only on the projections. -/
theorem avg_eq_of_map_fst {P Q : Points} (h : P.1.map Prod.fst = Q.1.map Prod.fst)
    (f : Line → ℝ) : avg (fun x => f x.1) P = avg (fun x => f x.1) Q := by
  have h1 : P.1.card = Q.1.card := by simpa using congrArg Multiset.card h
  have h2 : ∀ R : Points, R.1.map (fun x => f x.1) = (R.1.map Prod.fst).map f := fun R => by
    rw [Multiset.map_map]; rfl
  rw [avg, avg, h2, h2, h, h1]

/-- The average over four multisets. -/
def avg₄ (F : Line × ℝ → Line × ℝ → Line × ℝ → Line × ℝ → ℝ) (P Q R S : Points) : ℝ :=
  avg (fun a => avg (fun b => avg (fun c => avg (F a b c) S) R) Q) P

/-- The orientation averaged over three multisets. -/
def orient (P Q R : Points) : ℝ :=
  avg (fun a => avg (fun b => avg (fun c => orientation a.1 b.1 c.1) R) Q) P

/-- Exchanging the first two multisets changes the averaged orientation. -/
theorem orient_swap01 (P Q R : Points) : orient Q P R = -orient P Q R := by
  simp only [orient, ← avg_neg]
  rw [avg_comm]
  exact congrArg (avg · P) (funext fun a => congrArg (avg · Q) (funext fun b =>
    congrArg (avg · R) (funext fun c => orientation_swap01 a.1 b.1 c.1)))

/-- Exchanging the last two multisets changes the averaged orientation. -/
theorem orient_swap12 (P Q R : Points) : orient P R Q = -orient P Q R := by
  simp only [orient, ← avg_neg]
  refine congrArg (avg · P) (funext fun a => ?_)
  rw [avg_comm]
  exact congrArg (avg · Q) (funext fun b => congrArg (avg · R) (funext fun c =>
    orientation_swap12 a.1 b.1 c.1))

/-- A repeated first multiset makes the averaged orientation zero. -/
theorem orient_self_left (P R : Points) : orient P P R = 0 := by
  linarith [orient_swap01 P P R]

/-- The averaged orientation depends only on the projections. -/
theorem orient_eq_of_map_fst {P P' Q Q' R R' : Points}
    (hP : P.1.map Prod.fst = P'.1.map Prod.fst) (hQ : Q.1.map Prod.fst = Q'.1.map Prod.fst)
    (hR : R.1.map Prod.fst = R'.1.map Prod.fst) : orient P Q R = orient P' Q' R' := by
  simp only [orient]
  rw [avg_eq_of_map_fst hP fun a => avg (fun b => avg (fun c => orientation a b.1 c.1) R) Q]
  refine congrArg (avg · P') (funext fun a => ?_)
  rw [avg_eq_of_map_fst hQ fun b => avg (fun c => orientation a.1 b c.1) R]
  exact congrArg (avg · Q') (funext fun b => avg_eq_of_map_fst hR (orientation a.1 b.1))

variable {κ : ℝ} {ξ : Line}

/-- The group acts on the multisets. -/
instance : MulAction (group κ ξ) Points where
  smul g P := ⟨P.1.map (g : Equiv.Perm (Line × ℝ)), fun h => P.2 (Multiset.map_eq_zero.1 h)⟩
  one_smul P := Subtype.ext (by
    show P.1.map ⇑((1 : group κ ξ) : Equiv.Perm (Line × ℝ)) = P.1
    simp)
  mul_smul g g' P := Subtype.ext (by
    show P.1.map ⇑((g * g' : group κ ξ) : Equiv.Perm (Line × ℝ)) =
      (P.1.map ⇑(g' : Equiv.Perm (Line × ℝ))).map ⇑(g : Equiv.Perm (Line × ℝ))
    simp)

/-- The image of a multiset. -/
theorem coe_smul (g : group κ ξ) (P : Points) :
    (g • P).1 = P.1.map (g : Equiv.Perm (Line × ℝ)) :=
  rfl

/-- The image of two points. -/
theorem smul_pair (g : group κ ξ) (p q : Line × ℝ) :
    g • pair p q = pair ((g : Equiv.Perm (Line × ℝ)) p) ((g : Equiv.Perm (Line × ℝ)) q) :=
  Subtype.ext ((coe_smul g _).trans (by simp [pair]))

/-- The image of one point. -/
theorem smul_single (g : group κ ξ) (p : Line × ℝ) :
    g • single p = single ((g : Equiv.Perm (Line × ℝ)) p) :=
  Subtype.ext ((coe_smul g _).trans (by simp [single]))

/-- The average over the image of a multiset. -/
theorem avg_smul (f : Line × ℝ → ℝ) (g : group κ ξ) (P : Points) :
    avg f (g • P) = avg (fun x => f ((g : Equiv.Perm (Line × ℝ)) x)) P := by
  rw [avg, avg, coe_smul, Multiset.map_map, Multiset.card_map]
  rfl

/-- The union of finitely many multisets. -/
def union {n : ℕ} [NeZero n] (P : Fin n → Points) : Points :=
  ⟨∑ i, (P i).1, fun h => (P 0).2 (Multiset.eq_zero_of_forall_notMem fun x hx => by
    have : x ∈ ∑ i, (P i).1 := Multiset.mem_sum.2 ⟨0, Finset.mem_univ _, hx⟩
    rw [h] at this
    exact Multiset.notMem_zero x this)⟩

/-- The average over a union of multisets of one size is the average of the averages. -/
theorem avg_union {n : ℕ} [NeZero n] (P : Fin n → Points)
    (hc : ∀ i j, (P i).1.card = (P j).1.card) (f : Line × ℝ → ℝ) :
    avg f (union P) = (∑ i, avg f (P i)) / n := by
  have hcard : ((union P).1.card : ℝ) = n * (P 0).1.card := by
    simp [union, Multiset.card_sum, fun i => hc i 0]
  have hsum : ((union P).1.map f).sum = ∑ i, ((P i).1.map f).sum :=
    map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)) (fun i => (P i).1)
      Finset.univ
  simp only [avg, hsum, hcard, fun i => hc i 0, ← Finset.sum_div]
  rw [div_div, mul_comm]

end Points

open Points

variable (κ : ℝ) (ξ : Line)

/-- The involutions over orientation reversing projective transformations. -/
def involutions : Canon.InvolutionClass (group κ ξ) where
  carrier := {m | m * m = 1 ∧ IsReversing κ ξ m}
  mul_self _ hx := hx.1
  ne_one x hx h := not_isReversing_one κ ξ (by simpa [h] using hx.2)
  conj_mem x hx g := by
    refine ⟨?_, by simpa using hx.2.conj κ ξ g.2⟩
    calc g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
      _ = 1 := by rw [hx.1]; group

/-- The pair of fixed points of a permutation, the base point when there are not exactly two. -/
def axisPoint (m : group κ ξ) : Points :=
  open Classical in
  if h : ∃ P : Points, P.1.Nodup ∧ ∀ z, (m : Equiv.Perm (Line × ℝ)) z = z ↔ z ∈ P.1 then h.choose
  else single (ξ, 0)

/-- The point of a permutation with exactly the fixed points `p`, `q` is their pair. -/
theorem axisPoint_eq {m : group κ ξ} {p q : Line × ℝ} (hpq : p ≠ q)
    (h : ∀ z, (m : Equiv.Perm (Line × ℝ)) z = z ↔ z = p ∨ z = q) :
    axisPoint κ ξ m = pair p q := by
  have hn : (pair p q).1.Nodup := by simp [pair, hpq]
  have hex : ∃ P : Points, P.1.Nodup ∧ ∀ z, (m : Equiv.Perm (Line × ℝ)) z = z ↔ z ∈ P.1 :=
    ⟨pair p q, hn, fun z => (h z).trans (by simp [pair])⟩
  rw [axisPoint, dif_pos hex]
  refine Subtype.ext ((Multiset.Nodup.ext hex.choose_spec.1 hn).2 fun z => ?_)
  exact ((hex.choose_spec.2 z).symm.trans (h z)).trans (by simp [pair])

/-- The cochain on multisets. -/
def pairCochain (P Q R S : Points) : ℝ :=
  avg₄ (cochain κ ξ) P Q R S

/-- The averaged cochain is antisymmetric in the first two arguments. -/
theorem pairCochain_swap_first (P Q R S : Points) :
    pairCochain κ ξ Q P R S = -pairCochain κ ξ P Q R S := by
  simp only [pairCochain, avg₄, ← avg_neg]
  rw [avg_comm]
  exact congrArg (avg · P) (funext fun a => congrArg (avg · Q) (funext fun b =>
    congrArg (avg · R) (funext fun c => congrArg (avg · S) (funext fun d =>
      cochain_swap_first κ ξ a b c d))))

/-- The averaged cochain is antisymmetric in the middle arguments. -/
theorem pairCochain_swap_middle (P Q R S : Points) :
    pairCochain κ ξ P R Q S = -pairCochain κ ξ P Q R S := by
  simp only [pairCochain, avg₄, ← avg_neg]
  refine congrArg (avg · P) (funext fun a => ?_)
  rw [avg_comm]
  exact congrArg (avg · Q) (funext fun b => congrArg (avg · R) (funext fun c =>
    congrArg (avg · S) (funext fun d => cochain_swap_middle κ ξ a b c d)))

/-- The averaged cochain is antisymmetric in the last two arguments. -/
theorem pairCochain_swap_last (P Q R S : Points) :
    pairCochain κ ξ P Q S R = -pairCochain κ ξ P Q R S := by
  simp only [pairCochain, avg₄, ← avg_neg]
  refine congrArg (avg · P) (funext fun a => congrArg (avg · Q) (funext fun b => ?_))
  rw [avg_comm]
  exact congrArg (avg · R) (funext fun c => congrArg (avg · S) (funext fun d =>
    cochain_swap_last κ ξ a b c d))

/-- The averaged cochain is closed. -/
theorem pairCochain_closed (P Q R S T : Points) :
    pairCochain κ ξ Q R S T - pairCochain κ ξ P R S T + pairCochain κ ξ P Q S T -
      pairCochain κ ξ P Q R T + pairCochain κ ξ P Q R S = 0 := by
  have h : avg (fun a => avg (fun b => avg (fun c => avg (fun d => avg (fun e =>
      cochain κ ξ b c d e - cochain κ ξ a c d e + cochain κ ξ a b d e - cochain κ ξ a b c e +
        cochain κ ξ a b c d) T) S) R) Q) P = 0 := by
    simp only [cochain_closed, avg_const]
  simp only [avg_add, avg_sub, avg_const] at h
  exact h

/-- The averaged cochain is invariant under the group. -/
theorem pairCochain_smul (g : group κ ξ) (P Q R S : Points) :
    pairCochain κ ξ (g • P) (g • Q) (g • R) (g • S) = pairCochain κ ξ P Q R S := by
  obtain ⟨L, hL⟩ := g.2
  simp only [pairCochain, avg₄, avg_smul]
  simp only [hL.cochain_eq κ ξ]

/-- **The shadow cochain** of the reversing involutions on the multisets of points of the fibred
boundary. -/
def shadow : Canon.ShadowCocycle (involutions κ ξ) Points ℝ where
  cochain := pairCochain κ ξ
  closed := pairCochain_closed κ ξ
  invariant := pairCochain_smul κ ξ
  degenerate a b u := by linarith [pairCochain_swap_last κ ξ a b u u]
  degenerate_first a c d := by linarith [pairCochain_swap_first κ ξ a a c d]
  swap_first a b c d := by linarith [pairCochain_swap_first κ ξ a b c d]
  swap_middle a b c d := by linarith [pairCochain_swap_middle κ ξ a b c d]
  swap_last a b c d := by linarith [pairCochain_swap_last κ ξ a b c d]
  base := single (ξ, 0)
  axisPoint := axisPoint κ ξ
  axisPoint_conj m hm g := by
    obtain ⟨p, q, hpq, h⟩ := hm.2.exists_fixed_pair κ ξ
    have hne : p ≠ q := fun e => hpq (congrArg Prod.fst e)
    rw [axisPoint_eq κ ξ hne h, Points.smul_pair]
    refine axisPoint_eq κ ξ (fun e => hne ((g : Equiv.Perm (Line × ℝ)).injective e)) fun z => ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ← Equiv.eq_symm_apply, ← Equiv.Perm.inv_def, h]
    exact or_congr (Equiv.symm_apply_eq _) (Equiv.symm_apply_eq _)

/-- The lift of a projective transformation as an element of the group. -/
def liftInvolution (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (c : ℝ) : group κ ξ :=
  ⟨lift κ ξ L c, L, isOver_lift κ ξ L c⟩

/-- **Lifts of reversing projective involutions** are in the class, for every parameter. -/
theorem liftInvolution_mem (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (hL : ∀ x : Line, L • L • x = x)
    (hd : areaFactor L < 0) (c : ℝ) : liftInvolution κ ξ L c ∈ (involutions κ ξ).carrier :=
  ⟨Subtype.ext (lift_mul_lift_self κ ξ L hL hd c), L, isOver_lift κ ξ L c, hd⟩

/-- The translation of the fibres by `s`, as an element of the group. -/
def shift (s : ℝ) : group κ ξ :=
  ⟨translation s, 1, isOver_translation κ ξ s⟩

/-- The translation by one of the fibres, as an element of the group. -/
def fibre : group κ ξ :=
  shift κ ξ 1

/-- Translations of the fibres add. -/
theorem shift_mul (s t : ℝ) : shift κ ξ s * shift κ ξ t = shift κ ξ (s + t) :=
  Subtype.ext (translation_mul s t)

/-- The inverse of a translation of the fibres. -/
theorem shift_inv (s : ℝ) : (shift κ ξ s)⁻¹ = shift κ ξ (-s) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [shift_mul, add_neg_cancel]
  exact Subtype.ext (Equiv.ext fun z => Prod.ext rfl (add_zero z.2))

/-- A reversing element moves a translation to the opposite one. -/
theorem mul_shift {m : group κ ξ} (hm : IsReversing κ ξ m) (s : ℝ) :
    m * shift κ ξ s = shift κ ξ (-s) * m :=
  Subtype.ext (hm.mul_translation κ ξ s)

/-- An involution of the class inverts the translation of the fibres. -/
theorem mul_translation_mul {m : group κ ξ} (hm : m ∈ (involutions κ ξ).carrier) :
    m * fibre κ ξ * m = (fibre κ ξ)⁻¹ := by
  rw [fibre, mul_shift κ ξ hm.2, mul_assoc, hm.1, mul_one, shift_inv]

/-- A translate of an involution is its conjugate by half the translation. -/
theorem shift_mul_eq_conj {m : group κ ξ} (hm : IsReversing κ ξ m) (s : ℝ) :
    shift κ ξ s * m = shift κ ξ (s / 2) * m * (shift κ ξ (s / 2))⁻¹ := by
  rw [shift_inv, mul_assoc, mul_shift κ ξ hm, ← mul_assoc, shift_mul, neg_neg, add_halves]

/-- Translating an involution by `s` moves its point by `s / 2`. -/
theorem axisPoint_shift_mul {m : group κ ξ} (hm : m ∈ (involutions κ ξ).carrier) (s : ℝ) :
    axisPoint κ ξ (shift κ ξ s * m) = shift κ ξ (s / 2) • axisPoint κ ξ m := by
  rw [shift_mul_eq_conj κ ξ hm.2]
  exact (shadow κ ξ).axisPoint_conj m hm _

/-- The average over a translate. -/
theorem avg_shift (f : Line × ℝ → ℝ) (s : ℝ) (P : Points) :
    avg f (shift κ ξ s • P) = avg (fun x => f (x.1, x.2 + s)) P :=
  avg_smul f _ P

/-- A translate has the same projections. -/
theorem map_fst_shift (s : ℝ) (P : Points) :
    (shift κ ξ s • P).1.map Prod.fst = P.1.map Prod.fst := by
  rw [coe_smul, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => rfl

/-- Moving the last multiset along the fibres. -/
theorem pairCochain_shift_last (s : ℝ) (P Q R S : Points) :
    pairCochain κ ξ P Q R (shift κ ξ s • S) =
      pairCochain κ ξ P Q R S + 8 * s * orient P Q R := by
  simp only [pairCochain, avg₄, avg_shift, cochain_shift_last, avg_add, avg_const_mul, avg_const,
    orient]

/-- Moving the third multiset along the fibres. -/
theorem pairCochain_shift_third (s : ℝ) (P Q R S : Points) :
    pairCochain κ ξ P Q (shift κ ξ s • R) S =
      pairCochain κ ξ P Q R S - 8 * s * orient P Q S := by
  rw [pairCochain_swap_last κ ξ P Q S, pairCochain_shift_last, pairCochain_swap_last κ ξ P Q S R]
  ring

/-- Moving the second multiset along the fibres. -/
theorem pairCochain_shift_second (s : ℝ) (P Q R S : Points) :
    pairCochain κ ξ P (shift κ ξ s • Q) R S =
      pairCochain κ ξ P Q R S + 8 * s * orient P R S := by
  rw [pairCochain_swap_middle κ ξ P R, pairCochain_shift_third, pairCochain_swap_middle κ ξ P R Q]
  ring

end FibredBoundary

end
