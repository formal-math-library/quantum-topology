/-
The terminal module read over F[U,V]/(UV).
-/
import Canon.Lemmas.BorderedKnot.TerminalLaws

/-!
# The terminal module read over `F[U, V] / (U V)`

Multiplying the second generator of the terminal module by `v` makes every coefficient a power of
`v ^ 2`.  Read in `F[U, V] / (U V)` with `V = v ^ 2`, this is a convenient form of the closed up
complex for maps between type D structures with any states; over the middle interval it is the
extension of scalars of the restriction to `F[v ^ 2]`.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.uvActOn_mul`, `BorderedKnot.uvActOn_differential`: the laws of the action.
* `BorderedKnot.closeUpUV_eq`: the link with the closed up complex over `F[v]`.
-/

namespace BorderedKnot

open SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

set_option maxSynthPendingDepth 3

variable {S : Finset ℕ}

/-- The exponent of `V` with which an element of doubled downward weight `w` acts from the state
`x` to `y`. -/
def uvExp (x y : Finset ℕ) (w : ℕ) : ℕ :=
  if x = {1} then w / 2 else if y = {1} then (w + 1) / 2 else w / 2

/-- The coefficient of `y` in `x · a` over `F[U, V] / (U V)`. -/
noncomputable def uvAct (S : Finset ℕ) (x : {x : IdemState 2 1 // IsTerminalState S x})
    (a : PureElement 2 1 S) (y : {x : IdemState 2 1 // IsTerminalState S x}) : UVRing :=
  if a.left = x.1 ∧ a.right = y.1 ∧ a.gens = ∅ ∧ a.weight (terminalUp S) = 0 then
    UVRing.V ^ uvExp x.1.1 y.1.1 (a.weight (terminalDown S))
  else 0

/-- The coefficient of `y` in `x · u`, linearly in `u`. -/
noncomputable def uvActOn (S : Finset ℕ) (x : {x : IdemState 2 1 // IsTerminalState S x})
    (u : SliceAlgebra 2 1 S) (y : {x : IdemState 2 1 // IsTerminalState S x}) : UVRing :=
  extend (fun p => uvAct S x p y) u

/-- The Alexander grading of a generator. -/
def uvAlexander (S : Finset ℕ) (x : {x : IdemState 2 1 // IsTerminalState S x}) : ℚ :=
  if x.1.1 = {1} then 0 else 1 / 2

/-- The parity of the weight at the downward point. -/
theorem weight_down_mod_two (hS : S = {1} ∨ S = {2}) (p : PureElement 2 1 S)
    (hl : IsTerminalState S p.left) (hr : IsTerminalState S p.right) :
    p.weight (terminalDown S) % 2 = if p.left.1 = p.right.1 then 0 else 1 := by
  have := Int.even_iff.1 (p.parity (terminalDown S))
  unfold IsTerminalState at hl hr
  unfold terminalDown at this ⊢
  rcases hS with rfl | rfl <;> rcases hl with hl | hl <;> rcases hr with hr | hr <;>
    rw [hl, hr] at this ⊢ <;> simp [countFrom, Finset.filter_singleton] at this ⊢ <;> omega

/-- The exponents add up. -/
theorem uvExp_add (hS : S = {1} ∨ S = {2}) {x y z : IdemState 2 1} (hx : IsTerminalState S x)
    (hy : IsTerminalState S y) (hz : IsTerminalState S z) {v w : ℕ}
    (hv : v % 2 = if x.1 = y.1 then 0 else 1) (hw : w % 2 = if y.1 = z.1 then 0 else 1) :
    uvExp x.1 y.1 v + uvExp y.1 z.1 w = uvExp x.1 z.1 (v + w) := by
  unfold uvExp
  unfold IsTerminalState at hx hy hz
  rcases hS with rfl | rfl <;> rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rcases hz with hz | hz <;> rw [hx, hy] at hv <;> rw [hy, hz] at hw <;> rw [hx, hy, hz] <;>
    simp at hv hw ⊢ <;> omega

/-- The action respects the idempotents. -/
theorem uvAct_idempotents {x y : {x : IdemState 2 1 // IsTerminalState S x}}
    {a : PureElement 2 1 S} (h : uvAct S x a y ≠ 0) : a.left = x.1 ∧ a.right = y.1 := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := ite_ne_right_iff.1 h
  exact ⟨h1, h2⟩

/-- An idempotent keeps its generator. -/
theorem uvAct_idem_self (x : {x : IdemState 2 1 // IsTerminalState S x}) :
    uvAct S x (PureElement.idem x.1) x = 1 := by
  rw [uvAct, if_pos ⟨rfl, rfl, rfl, rfl⟩]
  simp [uvExp, PureElement.idem]

/-- An idempotent gives no other generator. -/
theorem uvAct_idem_other {x y : {x : IdemState 2 1 // IsTerminalState S x}} (h : x ≠ y) :
    uvAct S x (PureElement.idem x.1) y = 0 := by
  rw [uvAct, if_neg]
  rintro ⟨-, h2, -⟩
  exact h (Subtype.ext h2)

/-- The action is associative. -/
theorem uvAct_assoc (hS : S = {1} ∨ S = {2}) (x : {x : IdemState 2 1 // IsTerminalState S x})
    (a b : PureElement 2 1 S) (z : {x : IdemState 2 1 // IsTerminalState S x}) :
    ∑ y, uvAct S x a y * uvAct S y b z = uvActOn S x (basisElem a * basisElem b) z := by
  rw [uvActOn, mul_def, mulHom_basisElem]
  by_cases hy : IsTerminalState S a.right
  · let y₀ : {x : IdemState 2 1 // IsTerminalState S x} := ⟨a.right, hy⟩
    rw [Finset.sum_eq_single y₀ (fun y _ hne => by
        rw [uvAct, if_neg fun e => hne (Subtype.ext e.2.1.symm), zero_mul]) (by simp)]
    cases hab : PureElement.mul a b with
    | none =>
      rw [ofOption, map_zero]
      by_contra hne
      obtain ⟨ha, hb⟩ := ne_zero_and_ne_zero_of_mul hne
      obtain ⟨⟨ha1, -, ha3, ha4⟩, -⟩ := ite_ne_right_iff.1 ha
      obtain ⟨⟨hb1, hb2, -, hb4⟩, -⟩ := ite_ne_right_iff.1 hb
      have he : SlicePure.mul 2 a.toPure b.toPure = none := by
        rw [← PureElement.map_mul, hab]
        rfl
      rw [SlicePure.mul, if_pos ⟨congrArg Subtype.val (show a.right = b.left from hb1.symm),
        by simp [PureElement.toPure, ha3]⟩, SlicePure.keep] at he
      simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at he
      exact not_vanishes_terminal hS (x := a.left) (z := b.right) (ha1 ▸ x.2) (hb2 ▸ z.2)
        (by simp [PureElement.toPure, ha4, hb4]) he
    | some r =>
      obtain ⟨hmid, -, hl, hr, hw, hg⟩ := PureElement.of_mul_eq_some hab
      rw [ofOption, extend_basisElem]
      by_cases hc : a.left = x.1 ∧ b.right = z.1 ∧ a.gens = ∅ ∧ b.gens = ∅ ∧
          a.weight (terminalUp S) = 0 ∧ b.weight (terminalUp S) = 0
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
        rw [uvAct, if_pos ⟨h1, rfl, h3, h5⟩, uvAct, if_pos ⟨hmid.symm, h2, h4, h6⟩, uvAct,
          if_pos ⟨hl.trans h1, hr.trans h2, by simp [hg, h3, h4], by simp [hw, h5, h6]⟩,
          ← pow_add, hw]
        refine congrArg _ (uvExp_add hS x.2 hy z.2 ?_ ?_)
        · rw [← h1]
          exact weight_down_mod_two hS a (h1 ▸ x.2) hy
        · change _ = if a.right.1 = z.1.1 then 0 else 1
          rw [hmid, ← h2]
          exact weight_down_mod_two hS b (hmid ▸ hy) (h2 ▸ z.2)
      · rw [show uvAct S x r z = 0 from if_neg fun e => hc
          ⟨hl.symm.trans e.1, hr.symm.trans e.2.1, by
            have := e.2.2.1; rw [hg, Finset.union_eq_empty] at this; exact this.1, by
            have := e.2.2.1; rw [hg, Finset.union_eq_empty] at this; exact this.2, by
            have := e.2.2.2; simp only [hw] at this; omega, by
            have := e.2.2.2; simp only [hw] at this; omega⟩]
        by_contra hne
        obtain ⟨ha, hb⟩ := ne_zero_and_ne_zero_of_mul hne
        obtain ⟨⟨ha1, -, ha3, ha4⟩, -⟩ := ite_ne_right_iff.1 ha
        obtain ⟨⟨-, hb2, hb3, hb4⟩, -⟩ := ite_ne_right_iff.1 hb
        exact hc ⟨ha1, hb2, ha3, hb3, ha4, hb4⟩
  · refine (Finset.sum_eq_zero fun y _ => ?_).trans ?_
    · rw [uvAct, if_neg (fun e : a.left = x.1 ∧ a.right = y.1 ∧ a.gens = ∅ ∧
          a.weight (terminalUp S) = 0 => hy (e.2.1.symm ▸ y.2)), zero_mul]
    cases hab : PureElement.mul a b with
    | none => rw [ofOption, map_zero]
    | some r =>
      obtain ⟨-, -, hl, -, hw, -⟩ := PureElement.of_mul_eq_some hab
      rw [ofOption, extend_basisElem, uvAct, if_neg]
      rintro ⟨e1, -, -, e4⟩
      have := one_le_weight_up hS a (by rw [← hl, e1]; exact x.2) hy
      simp only [hw] at e4
      omega

/-- The action is associative on the algebra. -/
theorem uvActOn_mul (hS : S = {1} ∨ S = {2}) (x z : {x : IdemState 2 1 // IsTerminalState S x})
    (u v : SliceAlgebra 2 1 S) :
    ∑ y, uvActOn S x u y * uvActOn S y v z = uvActOn S x (u * v) z := by
  simp only [uvActOn]
  induction u using induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hu']
  | single p r =>
    induction v using induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, mul_add, Finset.sum_add_distrib, hv, hv']
    | single q r' =>
      have h := uvAct_assoc hS x p q z
      simp only [uvActOn] at h
      have hm : r • basisElem p * r' • basisElem q = (r * r') • (basisElem p * basisElem q) := by
        simp only [mul_def, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
      simp only [hm, map_smul, extend_basisElem, ← h, Finset.smul_sum, smul_mul_smul_comm]

/-- A derivative acts by zero. -/
theorem uvActOn_differential (hS : S = {1} ∨ S = {2})
    (x y : {x : IdemState 2 1 // IsTerminalState S x}) (u : SliceAlgebra 2 1 S) :
    uvActOn S x (differential u) y = 0 := by
  refine LinearMap.congr_fun (f := (extend fun p => uvAct S x p y).comp differential) (g := 0)
    (ext_basisElem fun a => ?_) u
  rw [LinearMap.comp_apply, differential_basisElem, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  cases hd : PureElement.deriv j a with
  | none => simp [ofOption]
  | some w =>
    have hju : j = terminalUp S := by
      have hjS := (Finset.mem_inter.1 (a.gens_subset hj)).1
      rcases hS with rfl | rfl <;> simpa [terminalUp] using hjS
    have hu2 : w.weight (terminalUp S) ≠ 0 := by
      unfold PureElement.deriv PureElement.ofData at hd
      rw [if_pos hj] at hd
      split at hd <;> cases hd
      simp [SlicePure.raise, hju]
    rw [ofOption, extend_basisElem, uvAct, if_neg fun e => hu2 e.2.2.2]

/-- The action respects the gradings. -/
theorem uvAct_graded (hS : S = {1} ∨ S = {2}) (x y : {x : IdemState 2 1 // IsTerminalState S x})
    (a : PureElement 2 1 S) :
    Finsupp.single y (uvAct S x a y) ∈
      uvPiece (fun _ => (0 : ℤ)) (uvAlexander S) a.maslov (uvAlexander S x + a.alexander) := by
  unfold uvAct
  split
  case isFalse => rw [Finsupp.single_zero]; exact Submodule.zero_mem _
  case isTrue hc =>
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨hM, hA⟩ := terminal_gradings hS h3 h4
  refine Submodule.subset_span ⟨y, 0, uvExp x.1.1 y.1.1 (a.weight (terminalDown S)), by simp [hM],
    ?_, by rw [pow_zero, one_mul]⟩
  have hpar := weight_down_mod_two hS a (by rw [h1]; exact x.2) (by rw [h2]; exact y.2)
  rw [h1, h2] at hpar
  have hd := Nat.div_add_mod (a.weight (terminalDown S)) 2
  have hd' : (((2 * (a.weight (terminalDown S) / 2) + a.weight (terminalDown S) % 2 : ℕ)) : ℚ) =
      (a.weight (terminalDown S) : ℚ) := by rw [hd]
  push_cast at hd'
  have hne : ({if 2 ∈ S then 0 else 2} : Finset ℕ) ≠ {1} := by split_ifs <;> simp
  simp only [uvAlexander, hA, uvExp, Nat.cast_zero, sub_zero]
  rcases x.2 with hx | hx <;> rcases y.2 with hy | hy <;>
    simp only [hx, hy, if_true, if_false, hne, Ne.symm hne] at hpar ⊢ <;>
    rw [hpar] at hd' <;> push_cast at hd' <;> try linarith
  rw [show (a.weight (terminalDown S) + 1) / 2 = a.weight (terminalDown S) / 2 + 1 by omega]
  push_cast
  linarith

/-- The complex closed up by the action over `F[U, V] / (U V)`. -/
noncomputable def closeUpUV (X : DAOperations 2 1 S 0 0 ∅) : BigradedUVComplex where
  Gen := {p : {x : IdemState 2 1 // IsTerminalState S x} × X.Gen // p.1.1 = X.left p.2}
  fintype := Subtype.fintype _
  maslov p := 0 + X.maslov p.1.2
  alexander p := uvAlexander S p.1.1 + X.alexander p.1.2
  differential := Finsupp.linearCombination UVRing fun p =>
    ∑ q : {p : {x : IdemState 2 1 // IsTerminalState S x} × X.Gen // p.1.1 = X.left p.2},
      Finsupp.single q (uvActOn S p.1.1 (X.op p.1.2 [] q.1.2) q.1.1)

/-- Contracting zero. -/
theorem contract_two_zero : Polynomial.contract 2 (0 : Polynomial (ZMod 2)) = 0 :=
  Polynomial.ext fun n => by simp [Polynomial.coeff_contract]

/-- Between middle intervals the action over `F[U, V] / (U V)` is that over `F[v]`, contracted. -/
theorem ofV_contract_actOn (hS : S = {1} ∨ S = {2})
    (x y : {x : IdemState 2 1 // IsTerminalState S x}) (hx : x.1.1 = {1}) (hy : y.1.1 = {1})
    (u : SliceAlgebra 2 1 S) :
    UVRing.ofV (Polynomial.contract 2 ((terminalModule S hS).actOn x u y)) = uvActOn S x u y := by
  induction u using induction_linear with
  | zero =>
    rw [uvActOn, map_zero, map_zero, Finsupp.zero_apply, contract_two_zero, map_zero]
  | add u u' hu hu' =>
    simp only [uvActOn] at hu hu' ⊢
    rw [map_add, map_add, ← hu, ← hu', Finsupp.add_apply]
    exact (congrArg UVRing.ofV (Polynomial.ext fun n => by
      simp [Polynomial.coeff_contract])).trans (map_add _ _ _)
  | single p r =>
    rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl
    · rw [zero_smul, uvActOn, map_zero, map_zero, Finsupp.zero_apply, contract_two_zero, map_zero]
    rw [one_smul, uvActOn, DifferentialModule.actOn_basisElem, extend_basisElem]
    change UVRing.ofV (Polynomial.contract 2 (terminalAct S x p y)) = uvAct S x p y
    by_cases hc : p.left = x.1 ∧ p.right = y.1 ∧ p.gens = ∅ ∧ p.weight (terminalUp S) = 0
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      have hpar := weight_down_mod_two hS p (h1 ▸ x.2) (h2 ▸ y.2)
      rw [if_pos (by rw [h1, h2, hx, hy])] at hpar
      rw [uvAct, if_pos ⟨h1, h2, h3, h4⟩, terminalAct,
        dif_pos ⟨h1, h2 ▸ y.2, h3, h4⟩,
        show (⟨p.right, h2 ▸ y.2⟩ : {x : IdemState 2 1 // IsTerminalState S x}) = y from
          Subtype.ext h2, Finsupp.single_eq_same,
        show Polynomial.X ^ p.weight (terminalDown S) = Polynomial.expand (ZMod 2) 2
          (Polynomial.X ^ (p.weight (terminalDown S) / 2)) by
            rw [map_pow, Polynomial.expand_X, ← pow_mul]
            congr 1
            omega,
        Polynomial.contract_expand (p := 2) two_ne_zero, map_pow, uvExp, if_pos hx]
      congr 1
      simp [UVRing.ofV]
    · rw [uvAct, if_neg hc]
      have h0 : terminalAct S x p y = 0 := by
        unfold terminalAct
        split
        · rename_i hc'
          refine Finsupp.single_eq_of_ne fun e => hc ⟨hc'.1, ?_, hc'.2.2⟩
          exact (congrArg Subtype.val e).symm
        · rfl
      rw [h0, contract_two_zero, map_zero]

/-- Bigraded complexes on one basis with the same data are equal. -/
theorem uvComplex_eq {G : Type} (F F' : Fintype G) {M M' : G → ℤ} {A A' : G → ℚ}
    {d d' : (G →₀ UVRing) →ₗ[UVRing] G →₀ UVRing} (hM : M = M') (hA : A = A') (hd : d = d') :
    BigradedUVComplex.mk G F M A d = BigradedUVComplex.mk G F' M' A' d' := by
  subst hM hA hd
  obtain rfl : F = F' := Subsingleton.elim _ _
  rfl

/-- **Over the middle interval the complex over `F[U, V] / (U V)` is the extension of scalars of
the closed up complex restricted to `F[v ^ 2]`.** -/
theorem closeUpUV_eq (hS : S = {1} ∨ S = {2}) (X : DAOperations 2 1 S 0 0 ∅)
    (hmid : ∀ g, (X.left g).1 = {1}) :
    (closeUp hS X).restrictToSquare.extendScalars = closeUpUV X := by
  have hX : ∀ p : (closeUp hS X).Gen, p.1.1.1.1 = {1} := fun p =>
    (congrArg Subtype.val p.2).trans (hmid _)
  refine uvComplex_eq _ _ rfl (funext fun p => ?_)
    (congrArg (Finsupp.linearCombination UVRing) (funext fun p => ?_))
  · change (0 : ℚ) + X.alexander p.1.2 = uvAlexander S p.1.1 + X.alexander p.1.2
    rw [uvAlexander, if_pos (hX p)]
  · refine Finset.sum_congr (Finset.ext fun q => by simp) fun q _ => congrArg (Finsupp.single q) ?_
    exact ofV_contract_actOn hS _ _ (hX p) (hX q) _

end BorderedKnot
