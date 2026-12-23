/-
Tests of the terminal module.
-/
import Canon.BorderedKnot.Terminal
import Canon.BorderedKnot.SliceAlgebra.Sanity
import Canon.BorderedKnot.Terminal.SanityRightModule
import Canon.Lemmas.BorderedKnot.BoxAdapted
import Canon.Lemmas.BorderedKnot.BoxBimodule
import Canon.Lemmas.BorderedKnot.OccupiedIntervals
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators
import Canon.Lemmas.BorderedKnot.TerminalLaws
import Canon.Lemmas.BorderedKnot.TerminalValues
import Canon.Lemmas.FurtherTheory.BorderedKnot.FullLine
import Canon.Lemmas.FurtherTheory.BorderedKnot.ScalarExtension
import Mathlib.Tactic.FinCases

/-!
# Tests of the terminal module

* The two generators for either orientation, both of bidegree zero.
* Products: `X L_1 = v Y`, `Y R_1 = v X`, `X U_1 = v ^ 2 X`, while `U_2` and `C_2` act by zero; at
  `v = 1` the formulas of p.96 and at `v = 0` the associated graded module.
* In every differential module without differential a derivative acts by zero, and the action is
  associative.
* Free modules over `B(2, 0, {2})`, of finite or infinite rank, and modules with a differential.
* The laws exclude a unit acting by zero, a differential of non-zero square or of degree zero, and
  an infinite rank in one bidegree.
* `X R_2 = 0`, `X L_1 U_1 ^ t = v ^ (2 t + 1) Y`, the action of `U_2` and `C_2` on the whole
  module, the filtration at `v = 1`, the associated graded module at `v = 0`, and the passage
  between the orientations by a positive crossing.
* A module over a line of two points is adapted exactly when its basis is finite and one of the two
  points is upward: so are the terminal modules and a module on which `C_2` acts, while no module of
  infinite rank is, nor any module over a line with two upward points or with none.
* Over four points it matters which of them the arcs join, and `v` lies on a single arc.
* A right differential module with base `F[v]`, given without a basis, is of this kind exactly when
  `v` acts without torsion and the Alexander grading is bounded below along the powers of `v`; its
  basis is finite exactly when its value at `v = 0` has finite dimension.
* Over a line with half as many occupied intervals as points, a differential module over the field is
  adapted as a type DA bimodule exactly when it is adapted after `v` has been adjoined.  Each of
  finite dimension is a value at `v = 0`, where every adapted module is an adapted bimodule, and so
  are its products with adapted bimodules whose arcs run from line to line.  At `v = 1` the terminal
  module is not graded.
-/

namespace BorderedKnot

namespace TerminalSanity

open SliceState SliceAlgebra SliceAlgebraSanity Polynomial FurtherTheory

set_option maxSynthPendingDepth 3

/-- The orientation with the upward right point. -/
theorem rightUp : ({2} : Finset ℕ) = {1} ∨ ({2} : Finset ℕ) = {2} := Or.inr rfl

/-- The orientation with the upward left point. -/
theorem leftUp : ({1} : Finset ℕ) = {1} ∨ ({1} : Finset ℕ) = {2} := Or.inl rfl

/-- The state `{0}`. -/
def p0 : IdemState 2 1 := ⟨{0}, by decide⟩

/-- The state `{1}`. -/
def p1 : IdemState 2 1 := ⟨{1}, by decide⟩

/-- The state `{2}`. -/
def p2 : IdemState 2 1 := ⟨{2}, by decide⟩

/-- `X`, for an upward right point. -/
def genX : (terminalModule {2} rightUp).Gen := ⟨p1, .inl rfl⟩

/-- `Y`, for an upward right point. -/
def genY : (terminalModule {2} rightUp).Gen := ⟨p0, .inr (by decide)⟩

/-- `X`, for an upward left point. -/
def genX' : (terminalModule {1} leftUp).Gen := ⟨p1, .inl rfl⟩

/-- `Y`, for an upward left point. -/
def genY' : (terminalModule {1} leftUp).Gen := ⟨p2, .inr (by decide)⟩

/-- The generators are `X` and `Y`. -/
theorem gen_cases :
    (∀ x : (terminalModule {2} rightUp).Gen, x = genX ∨ x = genY) ∧
      ∀ x : (terminalModule {1} leftUp).Gen, x = genX' ∨ x = genY' := by
  refine ⟨fun x => x.2.imp (fun h => Subtype.ext (Subtype.ext h)) fun h => ?_,
    fun x => x.2.imp (fun h => Subtype.ext (Subtype.ext h)) fun h => ?_⟩ <;>
    exact Subtype.ext (Subtype.ext (h.trans (by decide)))

/-- Both generators have bidegree zero. -/
theorem grading_values :
    (terminalModule {2} rightUp).alexander genX = 0 ∧
      (terminalModule {2} rightUp).alexander genY = 0 ∧
      (terminalModule {2} rightUp).maslov genX = 0 ∧
      (terminalModule {2} rightUp).maslov genY = 0 ∧
      (terminalModule {1} leftUp).alexander genY' = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The weight `a` at `1` and `b` at `2`. -/
def w12 (a b : ℕ) : ℕ → ℕ := fun t => if t = 1 then a else if t = 2 then b else 0

theorem w12_support (a b : ℕ) : ∀ t, t = 0 ∨ 2 < t → w12 a b t = 0 := fun t h => by
  simp only [w12]; split <;> [omega; split <;> omega]

/-- A pure element. -/
def elem {S : Finset ℕ} (x y : IdemState 2 1) (a b : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed 2 S x.1 y.1 (w12 a b) J) : PureElement 2 1 S :=
  ⟨x, y, w12 a b, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `L_1`. -/
def l1 : PureElement 2 1 {2} :=
  elem p1 p0 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (w12_support 1 0) (by decide) (by decide)
    (by decide))

/-- `R_1`. -/
def r1 : PureElement 2 1 {2} :=
  elem p0 p1 1 0 ∅ (isAllowed_of_bounded _ _ _ _ (w12_support 1 0) (by decide) (by decide)
    (by decide))

/-- `U_1` at `{1}`. -/
def u1 : PureElement 2 1 {2} :=
  elem p1 p1 2 0 ∅ (isAllowed_of_bounded _ _ _ _ (w12_support 2 0) (by decide) (by decide)
    (by decide))

/-- `U_1` at `{0}`. -/
def u1' : PureElement 2 1 {2} :=
  elem p0 p0 2 0 ∅ (isAllowed_of_bounded _ _ _ _ (w12_support 2 0) (by decide) (by decide)
    (by decide))

/-- `U_2` at `{1}`. -/
def u2 : PureElement 2 1 {2} :=
  elem p1 p1 0 2 ∅ (isAllowed_of_bounded _ _ _ _ (w12_support 0 2) (by decide) (by decide)
    (by decide))

/-- `C_2` at `{1}`. -/
def c2 : PureElement 2 1 {2} :=
  elem p1 p1 0 0 {2} (isAllowed_of_bounded _ _ _ _ (w12_support 0 0) (by decide) (by decide)
    (by decide))

/-- `R_2`, for an upward left point. -/
def r2 : PureElement 2 1 {1} :=
  elem p1 p2 0 1 ∅ (isAllowed_of_bounded _ _ _ _ (w12_support 0 1) (by decide) (by decide)
    (by decide))

/-- `L_2`, for an upward left point. -/
def l2 : PureElement 2 1 {1} :=
  elem p2 p1 0 1 ∅ (isAllowed_of_bounded _ _ _ _ (w12_support 0 1) (by decide) (by decide)
    (by decide))

/-- Products that are powers of `v`. -/
theorem act_values :
    (terminalModule {2} rightUp).act genX l1 = Finsupp.single genY X ∧
      (terminalModule {2} rightUp).act genY r1 = Finsupp.single genX X ∧
      (terminalModule {2} rightUp).act genX u1 = Finsupp.single genX (X ^ 2) ∧
      (terminalModule {2} rightUp).act genY u1' = Finsupp.single genY (X ^ 2) := by
  simp +decide [terminalModule, terminalAct, IsTerminalState, terminalDown, genX,
    genY, l1, r1, u1, u1', elem, w12, p0, p1]

/-- Products for an upward left point. -/
theorem act_values' :
    (terminalModule {1} leftUp).act genX' r2 = Finsupp.single genY' X ∧
      (terminalModule {1} leftUp).act genY' l2 = Finsupp.single genX' X := by
  simp +decide [terminalModule, terminalAct, IsTerminalState, terminalDown, genX',
    genY', r2, l2, elem, w12, p1, p2]

/-- The upward point and its exterior generator act by zero, and so does an element at another
state. -/
theorem act_zero :
    (terminalModule {2} rightUp).act genX u2 = 0 ∧ (terminalModule {2} rightUp).act genX c2 = 0 ∧
      (terminalModule {2} rightUp).act genY l1 = 0 := by
  simp +decide

/-- At `v = 1` the products of p.96, at `v = 0` those of the associated graded module, in which
only the idempotents act. -/
theorem specialisations :
    ((terminalModule {2} rightUp).act genX l1 genY).eval 1 = 1 ∧
      ((terminalModule {2} rightUp).act genY r1 genX).eval 1 = 1 ∧
      ((terminalModule {2} rightUp).act genX u1 genX).eval 1 = 1 ∧
      ((terminalModule {2} rightUp).act genX l1 genY).eval 0 = 0 ∧
      ((terminalModule {2} rightUp).act genY r1 genX).eval 0 = 0 ∧
      ((terminalModule {2} rightUp).act genX (PureElement.idem p1) genX).eval 0 = 1 := by
  rw [show PureElement.idem p1 = PureElement.idem ((terminalModule {2} rightUp).state genX) from
    rfl, DifferentialModule.unit, act_values.1, act_values.2.1, act_values.2.2.1]
  simp

/-- A derivative acts by zero without a differential: so does `U_2 = dC_2`. -/
theorem upward_forced :
    ∀ T : DifferentialModule 2 1 {2}, (∀ x, T.diff x = 0) → ∀ x, T.act x u2 = 0 := by
  intro T h0 x
  have h := T.leibniz x c2
  simp only [h0, Finsupp.sum_zero_index, zero_add, smul_zero, Finsupp.sum_fun_zero] at h
  rw [differential_of_gens c2 u2 2 rfl rfl rfl (funext fun t => by
    simp only [u2, c2, elem, w12, SlicePure.raise]
    rcases t with _ | _ | _ | n <;> simp) rfl, extend_basisElem] at h
  exact h

theorem l1_mul_r1 : basisElem l1 * basisElem r1 = basisElem u1 :=
  basisElem_mul l1 r1 u1 rfl (by decide) rfl rfl
    (fun t => by simp [l1, r1, u1, elem, w12]; split_ifs <;> rfl) rfl

/-- The action is associative: `(x L_1) R_1 = x U_1`. -/
theorem assoc_forced :
    ∀ (T : DifferentialModule 2 1 {2}) (x : T.Gen),
      ((T.act x l1).sum fun y r => r • T.act y r1) = T.act x u1 := by
  intro T x
  rw [T.assoc, l1_mul_r1, extend_basisElem]

/-- A step at the downward point raises the Alexander grading by one half. -/
theorem graded_forced :
    ∀ (T : DifferentialModule 2 1 {2}) (x y : T.Gen) (n : ℕ), (T.act x r1 y).coeff n ≠ 0 →
      T.alexander y + (n : ℚ) / 2 = T.alexander x + 1 / 2 ∧ T.maslov y = T.maslov x := by
  intro T x y n h
  obtain ⟨hM, hA⟩ := T.graded x r1 y n h
  have hI : Finset.Icc 1 2 = {1, 2} := by decide
  rw [show r1.alexander = 1 / 2 by
    simp +decide [PureElement.alexander, PureElement.totalWeight, r1, elem, w12, hI]] at hA
  rw [show r1.maslov = 0 by
    decide] at hM
  exact ⟨hA, by omega⟩

/-- Without a differential every derivative acts by zero: so does the variable of each upward
point, with or without a generator `C_j` that acts by zero. -/
theorem varU_upward_forced :
    ∀ (m k : ℕ) (S : Finset ℕ) (T : DifferentialModule m k S), (∀ x, T.diff x = 0) →
      (∀ x u, T.actOn x (differential u) = 0) ∧
        ∀ j ∈ S, j ∈ Finset.Icc 1 m → ∀ x, T.actOn x (varU j) = 0 := by
  intro m k S T h0
  have hd : ∀ x u, T.actOn x (differential u) = 0 := by
    intro x u
    refine LinearMap.congr_fun (f := (T.actOn x).comp differential) (g := 0)
      (ext_basisElem fun p => ?_) u
    have h := T.leibniz x p
    simp only [h0, Finsupp.sum_zero_index, zero_add, smul_zero, Finsupp.sum_fun_zero] at h
    exact h
  exact ⟨hd, fun j hj hj' x => by rw [← differential_genC j hj hj']; exact hd x _⟩

/-- A step across the upward point acts by zero: `X R_2 = 0` for an upward right point, `X L_1 = 0`
for an upward left one. -/
theorem across_values :
    (∀ a : PureElement 2 1 {2}, a.left = p1 → a.right = p2 →
      (terminalModule {2} rightUp).act genX a = 0) ∧
    (∀ a : PureElement 2 1 {1}, a.left = p1 → a.right = p0 →
      (terminalModule {1} leftUp).act genX' a = 0) ∧
    (∃ a : PureElement 2 1 {2}, a.left = p1 ∧ a.right = p2 ∧ a.weight 2 = 1) := by
  refine ⟨fun a _ h => terminalModule_act_across rightUp _ a ?_,
    fun a _ h => terminalModule_act_across leftUp _ a ?_, ?_⟩
  · simp +decide [h, IsTerminalState, p2]
  · simp +decide [h, IsTerminalState, p0]
  · exact ⟨elem p1 p2 0 1 ∅ (isAllowed_of_bounded _ _ _ _ (w12_support 0 1) (by decide)
      (by decide) (by decide)), rfl, rfl, rfl⟩

/-- A monomial at the downward point of the line for an upward right point. -/
def downPow (x y : (terminalModule {2} rightUp).Gen) (n : ℕ)
    (h : Even ((n : ℤ) - (countFrom x.1.1 1 - countFrom y.1.1 1)))
    (h' : ∀ t, t ≠ 1 → countFrom x.1.1 t = countFrom y.1.1 t)
    (hd : |(countFrom x.1.1 1 : ℤ) - countFrom y.1.1 1| ≤ n) : PureElement 2 1 {2} :=
  elem x.1 y.1 n 0 ∅
    ⟨fun t => by
        by_cases ht : t = 1
        · subst ht; exact hd
        · simp [w12, ht, h' t ht],
      fun t => by
        by_cases ht : t = 1
        · subst ht; exact h
        · simp [w12, ht, h' t ht],
      w12_support n 0, Finset.empty_subset _,
      not_vanishes_terminal rightUp x.2 y.2 (by simp [terminalUp, w12])⟩

/-- `X L_1 U_1 ^ t = v ^ (2 t + 1) Y`, `Y R_1 U_1 ^ t = v ^ (2 t + 1) X` and
`X U_1 ^ t = v ^ (2 t) X`. -/
theorem power_values (t : ℕ) :
    (∃ a : PureElement 2 1 {2}, a.weight 1 = 2 * t + 1 ∧ a.weight 2 = 0 ∧
      (terminalModule {2} rightUp).act genX a = Finsupp.single genY (X ^ (2 * t + 1))) ∧
    (∃ a : PureElement 2 1 {2}, a.weight 1 = 2 * t + 1 ∧ a.weight 2 = 0 ∧
      (terminalModule {2} rightUp).act genY a = Finsupp.single genX (X ^ (2 * t + 1))) ∧
    ∃ a : PureElement 2 1 {2}, a.weight 1 = 2 * t ∧ a.weight 2 = 0 ∧
      (terminalModule {2} rightUp).act genX a = Finsupp.single genX (X ^ (2 * t)) := by
  have hc : countFrom p1.1 1 = 1 ∧ countFrom p0.1 1 = 0 := by decide
  have ho : ∀ u, u ≠ 1 → countFrom p1.1 u = countFrom p0.1 u := fun u hu => by
    rcases u with _ | _ | u <;> simp_all [p0, p1, countFrom, Finset.filter_singleton]
  refine ⟨?_, ?_, ?_⟩
  · let a := downPow genX genY (2 * t + 1) (by simp [genX, genY, hc]) ho (by simp [genX, genY, hc])
    exact ⟨a, rfl, rfl, terminalModule_act_monomial rightUp genX genY a rfl rfl rfl rfl⟩
  · let a := downPow genY genX (2 * t + 1) (by simp [genX, genY, hc, parity_simps])
      (fun u hu => (ho u hu).symm) (by simp [genX, genY, hc])
    exact ⟨a, rfl, rfl, terminalModule_act_monomial rightUp genY genX a rfl rfl rfl rfl⟩
  · let a := downPow genX genX (2 * t) (by simp) (fun _ _ => rfl) (by simp)
    exact ⟨a, rfl, rfl, terminalModule_act_monomial rightUp genX genX a rfl rfl rfl rfl⟩

/-- The upward variable and exterior generator act by zero on every element of the module, for
both orientations. -/
theorem upward_values :
    (∀ x : (terminalModule {2} rightUp).Gen,
      (terminalModule {2} rightUp).actOn x (varU 2) = 0 ∧
        (terminalModule {2} rightUp).actOn x (genC 2) = 0) ∧
    ∀ x : (terminalModule {1} leftUp).Gen,
      (terminalModule {1} leftUp).actOn x (varU 1) = 0 ∧
        (terminalModule {1} leftUp).actOn x (genC 1) = 0 :=
  ⟨fun x => ⟨terminalModule_actOn_varU_upward rightUp x, terminalModule_actOn_genC rightUp x⟩,
    fun x => ⟨terminalModule_actOn_varU_upward leftUp x, terminalModule_actOn_genC leftUp x⟩⟩

/-- At `v = 1` the module is filtered: an element that acts without zero has no more weight at the
upward point than at the downward one, and the Alexander grading of the image is at most the sum. -/
theorem filtered_values :
    ∀ (x y : (terminalModule {2} rightUp).Gen) (a : PureElement 2 1 {2}),
      ((terminalModule {2} rightUp).act x a y).eval 1 ≠ 0 →
        a.totalWeight 2 ≤ a.totalWeight 1 ∧
          (terminalModule {2} rightUp).alexander y ≤
            (terminalModule {2} rightUp).alexander x + a.alexander := by
  intro x y a h
  have h0 : (terminalModule {2} rightUp).act x a y ≠ 0 := fun e => h (by rw [e, eval_zero])
  obtain ⟨n, hn⟩ : ∃ n, ((terminalModule {2} rightUp).act x a y).coeff n ≠ 0 := by
    by_contra hne
    exact h0 (Polynomial.ext fun n => by simpa using not_not.1 (not_exists.1 hne n))
  obtain ⟨-, hA⟩ := (terminalModule {2} rightUp).graded x a y n hn
  have hz : (0 : ℚ) ≤ (n : ℚ) / 2 := by positivity
  refine ⟨?_, by linarith⟩
  obtain ⟨hg, hw⟩ : a.gens = ∅ ∧ a.weight 2 = 0 := by
    by_contra hne
    refine h0 (DFunLike.congr_fun (terminalModule_act_upward rightUp x a ?_) y)
    rcases not_and_or.1 hne with e | e
    exacts [Or.inl e, Or.inr (Or.inl (by simpa [terminalUp] using e))]
  simp [PureElement.totalWeight, hg, hw]

/-- At `v = 0` the associated graded module: two generators on which everything but the
idempotents acts by zero. -/
theorem associated_graded :
    ∀ (x y : (terminalModule {2} rightUp).Gen) (a : PureElement 2 1 {2}),
      a ≠ PureElement.idem x.1 → ((terminalModule {2} rightUp).act x a y).eval 0 = 0 := by
  intro x y a hne
  rw [← coeff_zero_eq_eval_zero]
  by_contra hn
  have h0 : (terminalModule {2} rightUp).act x a y ≠ 0 := fun e => hn (by rw [e, coeff_zero])
  obtain ⟨hl, hr⟩ := (terminalModule {2} rightUp).idempotents x a y h0
  obtain ⟨-, hA⟩ := (terminalModule {2} rightUp).graded x a y 0 hn
  obtain ⟨hg, hw⟩ : a.gens = ∅ ∧ a.weight 2 = 0 := by
    by_contra hne
    refine h0 (DFunLike.congr_fun (terminalModule_act_upward rightUp x a ?_) y)
    rcases not_and_or.1 hne with e | e
    exacts [Or.inl e, Or.inr (Or.inl (by simpa [terminalUp] using e))]
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hw1 : a.weight 1 = 0 := by
    have h1 : (0 : ℚ) = (a.weight 1 : ℚ) / 2 := by
      simpa +decide [PureElement.alexander, PureElement.totalWeight, hg, hw, hI] using hA
    exact_mod_cast (show (a.weight 1 : ℚ) = 0 by linarith)
  have hxy : a.right = a.left := by
    refine Subtype.ext (eq_of_countFrom_eq fun t => ?_)
    have := a.min_le t
    have : a.weight t = 0 := by
      rcases t with _ | _ | _ | n
      exacts [a.support _ (Or.inl rfl), hw1, hw, a.support _ (Or.inr (by omega))]
    obtain ⟨h1, h2⟩ := abs_le.1 (a.min_le t)
    omega
  refine hne (PureElement.ext hl (hxy.trans hl) ?_ hg)
  funext t
  rcases t with _ | _ | _ | n
  exacts [a.support _ (Or.inl rfl), hw1, hw, a.support _ (Or.inr (by omega))]

/-- A positive crossing carries the module for an upward left point to the one for an upward right
point, where all generators of diagrams lie. -/
theorem crossing_values (G : CrossingState 2 1 1) (hG : G.corner = .north)
    (xL : (terminalModule (({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1)))
      (Or.inl (by decide))).Gen) (xR : (terminalModule {2} rightUp).Gen)
    (hL : xL.1.1 = {1}) (hR : xR.1.1 = {1}) (a : PureElement 2 1 {2}) (hl : a.left.1 = {1})
    (hr : a.right.1 = {1}) :
    (terminalModule (({2} : Finset ℕ).image (Equiv.swap 1 (1 + 1))) (Or.inl (by decide))).actOn xL
        ((positiveCrossing 2 1 {2} 1).op G [a] G) xL =
      (terminalModule {2} rightUp).act xR a xR :=
  (terminal_crossing_middle G hG xL xR hL hR).2 a hl hr

/-! ### Free modules over `B(2, 0, {2})` -/

/-- The state without occupied intervals. -/
def none20 : IdemState 2 0 := ⟨∅, by decide⟩

theorem eq_none20 (x : IdemState 2 0) : x = none20 :=
  Subtype.ext (Finset.card_eq_zero.1 x.card)

/-- Without occupied intervals the monomial part is trivial. -/
theorem weight_eq_zero (a : PureElement 2 0 {2}) : a.weight = fun _ => 0 := by
  funext t
  by_contra hne
  have hp := a.parity t
  have h0 : ∀ x : IdemState 2 0, ∀ s, countFrom x.1 s = 0 := fun x s => by
    simp [eq_none20 x, none20, countFrom]
  rw [h0, h0, sub_self, sub_zero] at hp
  obtain ⟨c, hc⟩ := (Int.even_coe_nat _).1 hp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact hne (a.support 0 (Or.inl rfl))
  by_cases htm : t ≤ 2
  · exact a.not_vanishes (Or.inr ⟨t - 1, t, by omega, htm, by simp [eq_none20 a.left, none20],
      by simp [eq_none20 a.left, none20], fun s h1 h2 => by
        obtain rfl : s = t := by omega
        exact ⟨by rw [h0, h0], by omega⟩⟩)
  · exact hne (a.support t (Or.inr (by omega)))

/-- A pure element without occupied intervals is given by its exterior generators. -/
theorem pure20_ext (a b : PureElement 2 0 {2}) (h : a.gens = b.gens) : a = b := by
  ext1
  · exact (eq_none20 _).trans (eq_none20 _).symm
  · exact (eq_none20 _).trans (eq_none20 _).symm
  · rw [weight_eq_zero a, weight_eq_zero b]
  · exact h

/-- The only exterior generator is `C_2`. -/
theorem gens20 (a : PureElement 2 0 {2}) : a.gens = ∅ ∨ a.gens = {2} :=
  Finset.subset_singleton_iff.1 (a.gens_subset.trans Finset.inter_subset_left)

theorem differential20 (a : PureElement 2 0 {2}) : differential (basisElem a) = 0 := by
  rw [differential, extend_basisElem]
  refine Finset.sum_eq_zero fun j hj => ?_
  cases hd : PureElement.deriv j a with
  | none => rfl
  | some w =>
    exfalso
    have h0 := congrFun (weight_eq_zero w) j
    unfold PureElement.deriv PureElement.ofData at hd
    rw [if_pos hj] at hd
    split at hd <;> cases hd
    simp [SlicePure.raise] at h0

open Classical in
/-- The action of the free module: `C_2` sends the first vector of a copy to the second. -/
noncomputable def freeAct {ι : Type} (p : ι × Bool) (a : PureElement 2 0 {2}) :
    ι × Bool →₀ Polynomial (ZMod 2) :=
  if a.gens = ∅ then Finsupp.single p 1
  else if p.2 then 0 else Finsupp.single (p.1, true) 1

/-- The products of the algebra without occupied intervals. -/
theorem mul20 (a b : PureElement 2 0 {2}) : basisElem a * basisElem b =
    if a.gens = ∅ then basisElem b else if b.gens = ∅ then basisElem a else 0 := by
  have hab : a.right = b.left := (eq_none20 _).trans (eq_none20 _).symm
  split_ifs with ha hb
  · exact basisElem_mul a b b hab (by simp [ha]) ((eq_none20 _).trans (eq_none20 _).symm)
      rfl (fun t => by rw [congrFun (weight_eq_zero a) t, zero_add]) (by simp [ha])
  · exact basisElem_mul a b a hab (by simp [hb]) rfl ((eq_none20 _).trans (eq_none20 _).symm)
      (fun t => by rw [congrFun (weight_eq_zero b) t, add_zero]) (by simp [hb])
  · rw [mul_def, mulHom_basisElem, PureElement.mul, if_neg]
    · rfl
    · rintro ⟨-, hd⟩
      rw [(gens20 a).resolve_left ha, (gens20 b).resolve_left hb] at hd
      simp at hd

/-- The free module over `B(2, 0, {2})` and `F[v]` on vectors in Maslov gradings `M i` and
Alexander grading `c`, where `(i, b) ↦ M i - b` is injective. -/
noncomputable abbrev freeZero (ι : Type) (M : ι → ℤ) (c : ℚ)
    (hM : Function.Injective fun p : ι × Bool => M p.1 - if p.2 then 1 else 0) :
    DifferentialModule 2 0 {2} where
  Gen := ι × Bool
  state _ := none20
  maslov p := M p.1 - if p.2 then 1 else 0
  alexander p := c - if p.2 then 1 else 0
  diff _ := 0
  act := freeAct
  idempotents _ _ _ _ := ⟨eq_none20 _, eq_none20 _⟩
  diff_idempotents _ _ h := absurd rfl h
  unit p := if_pos rfl
  assoc p a b := by
    rw [mul20]
    rcases gens20 a with ha | ha
    · rw [if_pos ha, extend_basisElem, freeAct, if_pos ha]
      simp
    · rw [if_neg (by simp [ha]), freeAct, if_neg (by simp [ha])]
      by_cases hb : b.gens = ∅
      · rw [if_pos hb, extend_basisElem]
        obtain ⟨i, _ | _⟩ := p <;> simp [freeAct, ha, hb]
      · rw [if_neg hb, map_zero]
        obtain ⟨i, _ | _⟩ := p <;> simp [freeAct, hb]
  diff_sq _ := Finsupp.sum_zero_index
  leibniz p a := by
    rw [differential20]
    simp
  graded p a q n h := by
    classical
    have hI : Finset.Icc 1 2 = {1, 2} := by decide
    rcases gens20 a with ha | ha
    · rw [freeAct, if_pos ha, Finsupp.single_apply] at h
      split at h
      · subst_vars
        obtain rfl : n = 0 := by
          by_contra hn
          simp [coeff_one, hn] at h
        simp [PureElement.maslov, PureElement.alexander, PureElement.totalWeight, ha,
          weight_eq_zero a]
      · simp at h
    · obtain ⟨i, _ | _⟩ := p
      · rw [freeAct, if_neg (by simp [ha]), if_neg (by simp), Finsupp.single_apply] at h
        split at h
        · subst_vars
          obtain rfl : n = 0 := by
            by_contra hn
            simp [coeff_one, hn] at h
          have h1 : a.maslov = -1 := by
            simp +decide [PureElement.maslov, PureElement.totalWeight, ha, weight_eq_zero a]
          have h2 : a.alexander = -1 := by
            simp +decide [PureElement.alexander, PureElement.totalWeight, ha, weight_eq_zero a,
              hI]
          simp [h1, h2]
          constructor <;> ring
        · simp at h
      · simp [freeAct, ha] at h
  diff_graded _ _ n h := absurd (coeff_zero n) h
  finite_pieces d s := by
    refine Set.Finite.subset (Set.Finite.prod
      (s := (fun p : ι × Bool => M p.1 - if p.2 then 1 else 0) ⁻¹' {d})
      (t := Set.Iic ⌈2 * (s - c + 1)⌉₊) ?_ (Set.finite_Iic _)) ?_
    · exact (Set.finite_singleton d).preimage hM.injOn
    · rintro ⟨⟨i, b⟩, n⟩ ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h3 := Nat.le_ceil (2 * (s - c + 1))
      change c - (if b then 1 else 0) + (n : ℚ) / 2 = s at h2
      simp only [Set.mem_Iic]
      have h4 : (n : ℚ) ≤ (⌈2 * (s - c + 1)⌉₊ : ℚ) := by
        cases b <;> simp at h2 <;> linarith
      exact_mod_cast h4

theorem shift_injective : Function.Injective
    fun p : ℕ × Bool => (2 * p.1 : ℤ) - if p.2 then 1 else 0 := by
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp at h ⊢ <;> omega

theorem point_injective : Function.Injective
    fun p : Unit × Bool => (0 : ℤ) - if p.2 then 1 else 0 := by
  rintro ⟨⟨⟩, _ | _⟩ ⟨⟨⟩, _ | _⟩ h <;> simp at h ⊢

/-- The free module of rank one over `B(2, 0, {2})`, in Alexander grading one half. -/
noncomputable abbrev regular : DifferentialModule 2 0 {2} :=
  freeZero Unit (fun _ => 0) (1 / 2) point_injective

/-- A free module of infinite rank with finite pieces. -/
noncomputable abbrev wide : DifferentialModule 2 0 {2} :=
  freeZero ℕ (fun i => 2 * i) 0 shift_injective

/-- The free module of rank one is of the kind: `C_2` carries its generator one Alexander degree
down, and the gradings need not be integers. -/
theorem regular_values :
    regular.alexander ((), false) = 1 / 2 ∧ regular.alexander ((), true) = -1 / 2 ∧
      ∀ a : PureElement 2 0 {2}, a.gens = {2} →
        regular.act ((), false) a = Finsupp.single ((), true) 1 := by
  refine ⟨by norm_num, by norm_num, fun a ha => ?_⟩
  simp [freeAct, ha]

/-- The rank may be infinite. -/
theorem exists_infinite : ∃ T : DifferentialModule 2 0 {2}, Infinite T.Gen :=
  ⟨wide, inferInstanceAs (Infinite (ℕ × Bool))⟩

/-- No bidegree holds infinitely many generators. -/
theorem finite_bidegree :
    ¬ ∃ T : DifferentialModule 0 0 ∅, Infinite T.Gen ∧
      ∀ x, T.maslov x = 0 ∧ T.alexander x = 0 := by
  rintro ⟨T, hT, h⟩
  refine Set.infinite_of_injective_forall_mem (f := fun x : T.Gen => (x, 0))
    (fun a b e => (Prod.mk.inj e).1) (fun x => ?_) (T.finite_pieces 0 0)
  simp [h x]

/-- The unit acts by one, so it cannot act by zero. -/
theorem no_zero_action :
    ¬ ∃ T : DifferentialModule 0 0 ∅, Nonempty T.Gen ∧ ∀ x a, T.act x a = 0 := by
  rintro ⟨T, ⟨x⟩, h⟩
  exact Finsupp.single_ne_zero.2 one_ne_zero ((T.unit x).symm.trans (h x _))

/-- No three generators in a row: the differential squares to zero. -/
theorem diff_sq_forced :
    ∀ (T : DifferentialModule 0 0 ∅) (x y z : T.Gen), T.diff x = Finsupp.single y 1 →
      T.diff y ≠ Finsupp.single z 1 := by
  intro T x y z hx hy
  have := T.diff_sq x
  rw [hx, Finsupp.sum_single_index (by simp), hy, one_smul] at this
  exact Finsupp.single_ne_zero.2 one_ne_zero this

/-- The differential lowers the Maslov grading by one. -/
theorem diff_degree_forced :
    ∀ (T : DifferentialModule 0 0 ∅) (x y : T.Gen), T.diff x = Finsupp.single y 1 →
      T.maslov y = T.maslov x - 1 := fun T x y hx =>
  (T.diff_graded x y 0 (by simp [hx])).1

/-! ### A differential -/

/-- The state of the slice without points. -/
def pt : IdemState 0 0 := ⟨∅, by decide⟩

theorem eq_pt (x : IdemState 0 0) : x = pt := Subtype.ext (Finset.card_eq_zero.1 x.card)

theorem pure_eq_idem (p : PureElement 0 0 ∅) : p = PureElement.idem pt := by
  obtain ⟨hg, hw, -⟩ := SliceAlgebraSanity.zero_zero p
  ext1
  · exact eq_pt _
  · exact eq_pt _
  · exact hw
  · exact hg

/-- Two generators over the slice without points, one the differential of the other. -/
noncomputable abbrev cone : DifferentialModule 0 0 ∅ where
  Gen := Bool
  state _ := pt
  maslov b := if b then 0 else 1
  alexander _ := 0
  diff b := if b then 0 else Finsupp.single true 1
  act b _ := Finsupp.single b 1
  idempotents _ _ _ _ := ⟨eq_pt _, eq_pt _⟩
  diff_idempotents _ _ _ := rfl
  unit _ := rfl
  assoc b p q := by
    rw [pure_eq_idem p, pure_eq_idem q, basisElem_mul _ _ (PureElement.idem pt) rfl (by decide)
      rfl rfl (fun _ => rfl) rfl, extend_basisElem]
    simp
  diff_sq b := by cases b <;> simp
  leibniz b p := by
    rw [pure_eq_idem p]
    cases b <;> simp [differential, PureElement.idem]
  graded b p y n h := by
    rw [Finsupp.single_apply] at h
    split at h
    · subst_vars
      obtain rfl : n = 0 := by
        by_contra hn
        simp [coeff_one, hn] at h
      simp [pure_eq_idem p, PureElement.maslov, PureElement.alexander, PureElement.idem,
        PureElement.totalWeight]
    · simp at h
  diff_graded b y n h := by
    cases b <;> cases y <;> simp [coeff_one] at h ⊢
    simp [h]
  finite_pieces d s := by
    refine (Set.finite_univ.prod (Set.finite_Iic ⌈2 * s⌉₊)).subset fun p hp => ⟨trivial, ?_⟩
    obtain ⟨-, hp⟩ := hp
    have h1 := Nat.le_ceil (2 * s)
    simp only [Set.mem_Iic]
    exact_mod_cast (show (p.2 : ℚ) ≤ ⌈2 * s⌉₊ by linarith)

/-- A module may have a differential. -/
theorem exists_cone : ∃ (T : DifferentialModule 0 0 ∅) (x : T.Gen), T.diff x ≠ 0 :=
  ⟨cone, false, by simp⟩

/-- Two generators over `B(2, 0, {2})`, the differential of the first being `v` times the second.
-/
noncomputable abbrev vCone : DifferentialModule 2 0 {2} where
  Gen := Bool
  state _ := none20
  maslov b := if b then 0 else 1
  alexander b := if b then -1 / 2 else 0
  diff b := if b then 0 else Finsupp.single true X
  act b a := if a.gens = ∅ then Finsupp.single b 1 else 0
  idempotents _ _ _ _ := ⟨eq_none20 _, eq_none20 _⟩
  diff_idempotents _ _ _ := rfl
  unit _ := if_pos rfl
  assoc b p q := by
    rw [mul20]
    rcases gens20 p with hp | hp <;> rcases gens20 q with hq | hq <;>
      simp [hp, hq, extend_basisElem]
  diff_sq b := by cases b <;> simp
  leibniz b p := by
    rw [differential20]
    rcases gens20 p with hp | hp <;> cases b <;> simp [hp]
  graded b p y n h := by
    rcases gens20 p with hp | hp
    · rw [if_pos hp, Finsupp.single_apply] at h
      split at h
      · subst_vars
        obtain rfl : n = 0 := by
          by_contra hn
          simp [coeff_one, hn] at h
        simp [PureElement.maslov, PureElement.alexander, PureElement.totalWeight, hp,
          weight_eq_zero p]
      · simp at h
    · simp [hp] at h
  diff_graded b y n h := by
    cases b <;> cases y <;> simp [coeff_X] at h ⊢
    subst h
    norm_num
  finite_pieces d s := by
    refine (Set.finite_univ.prod (Set.finite_Iic ⌈2 * s + 1⌉₊)).subset fun p hp => ⟨trivial, ?_⟩
    obtain ⟨-, hp⟩ := hp
    have h1 := Nat.le_ceil (2 * s + 1)
    simp only [Set.mem_Iic]
    exact_mod_cast (show (p.2 : ℚ) ≤ ⌈2 * s + 1⌉₊ by
      rcases p with ⟨_ | _, n⟩ <;> simp at hp <;> linarith)

/-! ### Adaptedness to a single interval -/

/-- A module over a line of two points is adapted to the interval that joins them exactly when its
basis is finite and one of the two points is upward. -/
theorem adapted_iff :
    ∀ (k : ℕ) (S : Finset ℕ) (T : DifferentialModule 2 k S),
      T.IsAdapted ↔ Finite T.Gen ∧ (1 ∈ S ↔ 2 ∉ S) :=
  fun _ _ T => ⟨fun h => ⟨h.1, by simpa using h.2.1⟩,
    fun ⟨h, hS⟩ => ⟨h, by simpa using hS, T.diff_graded, T.graded⟩⟩

/-- The two terminal modules are adapted. -/
theorem terminal_adapted :
    (terminalModule {2} rightUp).IsAdapted ∧ (terminalModule {1} leftUp).IsAdapted :=
  ⟨terminalModule_isAdapted rightUp, terminalModule_isAdapted leftUp⟩

/-- A module of rank two on which the exterior generator `C_2` of the upward point acts is adapted.
-/
theorem regular_adapted : regular.IsAdapted :=
  (adapted_iff _ _ _).2 ⟨inferInstanceAs (Finite (Unit × Bool)), by decide⟩

/-- A module of infinite rank is not adapted. -/
theorem infinite_not_adapted :
    ∀ (m k : ℕ) (S : Finset ℕ) (T : DifferentialModule m k S), Infinite T.Gen → ¬ T.IsAdapted :=
  fun _ _ _ _ hT h => not_finite_iff_infinite.2 hT h.1

/-- One end of the arc has to be upward. -/
theorem not_adapted_values :
    (∀ T : DifferentialModule 2 1 {1, 2}, ¬ T.IsAdapted) ∧
      ∀ T : DifferentialModule 2 1 ∅, ¬ T.IsAdapted :=
  ⟨fun T h => by simpa using ((adapted_iff _ _ _).1 h).2,
    fun T h => by simpa using ((adapted_iff _ _ _).1 h).2⟩

/-- The differential of an adapted module may carry a power of `v`, which counts one half. -/
theorem adapted_vCone :
    ∃ (T : DifferentialModule 2 0 {2}) (x y : T.Gen), T.IsAdapted ∧ (T.diff x y).coeff 1 ≠ 0 ∧
      T.alexander x = T.alexander y + 1 / 2 :=
  ⟨vCone, false, true, (adapted_iff _ _ _).2 ⟨inferInstanceAs (Finite Bool), by decide⟩,
    by simp, by norm_num⟩

/-- Two points bound a single one-manifold, the interval that joins them. -/
theorem adapted_unique :
    ∀ (k : ℕ) (S : Finset ℕ) (T : DifferentialModule 2 k S) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ), T.IsAdapted W →
      T.IsAdapted ∧ W (Sum.inr 1) = Sum.inr 2 ∧ W (Sum.inr 2) = Sum.inr 1 := by
  intro k S T W h
  obtain ⟨s, hs, h1, h2, h3⟩ := EmptyLine.exists_ends h.2.1.1
    (show 1 ∈ Finset.Icc 1 2 by decide)
  have hs1 : s ≠ 1 := by
    rintro rfl
    tauto
  obtain rfl : s = 2 := by
    have := Finset.mem_Icc.1 hs
    omega
  exact ⟨(adapted_iff _ _ _).2 ⟨h.1, h3⟩, h1, h2⟩

/-! ### Several intervals -/

/-- The variable `v` lies on a single arc: in an adapted module there is one point whose variable
can multiply basis vectors by `v ^ 2`. -/
theorem marked_forced :
    ∀ (m k : ℕ) (S : Finset ℕ) (T : DifferentialModule m k S) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ), T.IsAdapted W →
      ∃ i, ∀ (x : T.Gen) (a : PureElement m k S) (t : ℕ), a.totalWeight = Pi.single t 2 →
        (T.act x a x).coeff 2 ≠ 0 → t = i := by
  rintro m k S T W ⟨-, ⟨hW, l, hl, gr, -, h⟩, -⟩
  obtain ⟨i, -, h1, -⟩ := EmptyLine.exists_ends hW (Finset.mem_inter.1 hl).2
  refine ⟨i, fun x a t ha hx => ?_⟩
  have := h x [a] x 2 hx l hl i h1
  by_contra hne
  by_cases hl : l = t <;>
    norm_num [DAOperations.inputWeight, congrFun ha, Pi.single_apply, Ne.symm hne, hl] at this

/-- The module over `B(4, 5, {2, 4})` on `x` and `y` with `dx = v ^ 2 y`, on which `U_i` acts by
`v ^ 2` for `i ∈ I` and by zero for the other points, and `C_j` sends `x` to `y` for `j ∈ J`. -/
noncomputable abbrev square (I J : Finset ℕ) (hI : Disjoint I {2, 4} := by decide) :
    DifferentialModule 4 5 {2, 4} where
  Gen := Bool
  state _ := FullLine.full
  maslov x := if x then 0 else 1
  alexander x := if x then 0 else 1
  diff := FullLine.diff
  act := FullLine.act I J
  idempotents _ _ _ _ := ⟨FullLine.state_eq _ _, FullLine.state_eq _ _⟩
  diff_idempotents _ _ _ := rfl
  unit x := FullLine.act_idem x _
  assoc := FullLine.act_assoc
  diff_sq x := by cases x <;> simp [FullLine.diff]
  leibniz := FullLine.act_leibniz hI
  graded _ _ _ _ := FullLine.act_graded hI
  diff_graded _ _ _ := FullLine.diff_graded
  finite_pieces d s := by
    refine (Set.finite_univ.prod (Set.finite_Iic ⌈2 * s⌉₊)).subset fun p hp => ⟨trivial, ?_⟩
    obtain ⟨-, hp⟩ := hp
    have h1 := Nat.le_ceil (2 * s)
    simp only [Set.mem_Iic]
    exact_mod_cast (show (p.2 : ℚ) ≤ ⌈2 * s⌉₊ by split at hp <;> linarith)

/-- The module is adapted to a one-manifold exactly when `v` fits on a single arc: the arc has to
join all points of `I` to one upward point, which is the only one of `J`. -/
theorem square_adapted_iff {I J : Finset ℕ} (hI : Disjoint I {2, 4}) (hI' : I ⊆ Finset.Icc 1 4)
    (hJ : J ⊆ {2, 4}) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    (square I J hI).IsAdapted W ↔ DAOperations.IsOrientedMatching 0 ∅ 4 {2, 4} W ∧
      ∃ j ∈ ({2, 4} : Finset ℕ), (∀ i ∈ I, W (Sum.inr i) = Sum.inr j) ∧ J ⊆ {j} := by
  have hS : ({2, 4} : Finset ℕ) ∩ Finset.Icc 1 4 = {2, 4} := by decide
  have hin : ∀ (a : PureElement 4 5 {2, 4}) t, DAOperations.inputWeight [a] t = a.totalWeight t :=
    fun _ _ => rfl
  constructor
  · rintro ⟨-, ⟨hW, j, hj, gr, -, h⟩, -⟩
    rw [hS] at hj h
    refine ⟨hW, j, hj, fun i hi => ?_, fun l hl => ?_⟩
    · obtain ⟨s, -, h1, h2, h3⟩ := EmptyLine.exists_ends hW (hI' hi)
      have hs : s ∈ ({2, 4} : Finset ℕ) := by
        by_contra hn
        exact Finset.disjoint_left.1 hI hi (h3.2 hn)
      have := h false [FullLine.pointU i (hI' hi)] false 2 (FullLine.coeff_act_pointU _ hi _) s hs
        i h2
      have hne : s ≠ i := fun e => Finset.disjoint_left.1 hI hi (e ▸ hs)
      rw [h1]
      by_contra hn
      simp [hin, show s ≠ j from fun e => hn (by rw [e]), PureElement.totalWeight, FullLine.pointU,
        hne] at this
    · have hl' : l ∈ ({2, 4} : Finset ℕ) ∩ Finset.Icc 1 4 := hS ▸ hJ hl
      obtain ⟨i, -, h1, -, h3⟩ := EmptyLine.exists_ends hW (Finset.mem_inter.1 hl').2
      have e1 := h false [] true 2 FullLine.coeff_diff l (hJ hl) i h1
      have e2 := h false [FullLine.pointC l hl'] true 0 (FullLine.coeff_act_pointC _ hl) l (hJ hl)
        i h1
      have hne : i ≠ l := fun e => h3.1 (hJ hl) (e ▸ hJ hl)
      by_contra hn
      simp [show l ≠ j from fun e => hn (by simp [e]), PureElement.totalWeight, FullLine.pointC,
        hne, DAOperations.inputWeight] at e1 e2
      linarith
  · rintro ⟨hW, j, hj, hI₁, hJ₁⟩
    refine ⟨inferInstanceAs (Finite Bool), ⟨hW, j, by rwa [hS],
      fun x l => if x = false ∧ l = j then 1 else 0, fun x => ?_, fun x as y n h l hl i hi => ?_⟩,
      (square I J hI).diff_graded, (square I J hI).graded⟩
    · rw [hS]
      cases x <;> simp_all
    · match as, h with
      | [], h =>
        obtain ⟨rfl, rfl, rfl⟩ := FullLine.of_coeff_diff h
        simp [DAOperations.inputWeight]
      | [a], h =>
        obtain ⟨ha, hn, hK⟩ := FullLine.of_coeff_act h
        rw [hS] at hl
        obtain ⟨i', -, h1, h2, h3⟩ := EmptyLine.exists_ends hW (Finset.mem_inter.1 (hS ▸ hl)).2
        obtain rfl : i' = i := Sum.inr_injective (h1.symm.trans hi)
        have hw : a.totalWeight i' = if l = j then n else 0 := by
          rw [PureElement.totalWeight, if_neg fun e =>
            h3.1 hl (Finset.mem_inter.1 (a.gens_subset e)).1, add_zero]
          split
          · rw [hn, Finset.sum_eq_single i' (fun t ht hne => absurd ?_ hne) (ha _)]
            subst l
            have := (hW _ (EmptyLine.mem_boundaryPoints.2 ⟨t, hI' ht, rfl⟩)).2.1
            rw [hI₁ t ht, h1] at this
            exact (Sum.inr_injective this).symm
          · exact ha _ fun e => ‹¬ l = j› (Sum.inr_injective (h2.symm.trans (hI₁ _ e)))
        have hw' : a.totalWeight l = if l ∈ a.gens then 2 else 0 := by
          rw [PureElement.totalWeight, ha _ fun e => Finset.disjoint_left.1 hI e hl, zero_add]
        rw [hin, hin, hw, hw']
        rcases hK with ⟨hK, rfl⟩ | ⟨rfl, rfl, j', hj', hK⟩ <;> rw [hK]
        · by_cases e : l = j <;> simp [e]
        · obtain rfl : j' = j := Finset.mem_singleton.1 (hJ₁ hj')
          by_cases e : l = j' <;> simp [e]
          ring
      | _ :: _ :: _, h => exact absurd (coeff_zero n) h

/-- Two intervals side by side. -/
def sideArcs : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim Sum.inl fun t => Sum.inr (if t % 2 = 1 then t + 1 else t - 1)

/-- Two intervals, one inside the other. -/
def nestedArcs : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim Sum.inl fun t => Sum.inr (5 - t)

theorem isOrientedMatching_arcs :
    DAOperations.IsOrientedMatching 0 ∅ 4 {2, 4} sideArcs ∧
      DAOperations.IsOrientedMatching 0 ∅ 4 {2, 4} nestedArcs := by
  constructor <;> intro p hp <;> obtain ⟨t, ht, rfl⟩ := EmptyLine.mem_boundaryPoints.1 hp <;>
    fin_cases ht <;>
    simp +decide [sideArcs, nestedArcs, DAOperations.IsUpward]

/-- It matters which points the arcs join. -/
theorem square_values :
    (square {1} {2}).IsAdapted sideArcs ∧ ¬ (square {1} {2}).IsAdapted nestedArcs ∧
      (square {1} {4}).IsAdapted nestedArcs ∧ ¬ (square {1} {4}).IsAdapted sideArcs := by
  obtain ⟨h1, h2⟩ := isOrientedMatching_arcs
  repeat rw [square_adapted_iff _ (by decide) (by decide)]
  simp only [h1, h2, true_and]
  simp +decide

/-- If both `U_1` and `U_3` act by `v ^ 2`, then `v` would have to lie on two arcs. -/
theorem marked_values : ∀ W, ¬ (square {1, 3} ∅).IsAdapted W := by
  intro W h
  obtain ⟨hW, j, -, hj, -⟩ := (square_adapted_iff _ (by decide) (by decide) W).1 h
  have h1 := (hW (Sum.inr 1) (by decide)).2.1
  have h3 := (hW (Sum.inr 3) (by decide)).2.1
  rw [hj 1 (by decide)] at h1
  rw [hj 3 (by decide), h1] at h3
  simp at h3

/-- Gradings by the arcs are more than their sum, the Alexander grading: no element changes the
degree as both `C_2` and `C_4` do. -/
theorem arcs_forced : ∀ W, ¬ (square ∅ {2, 4}).IsAdapted W := by
  intro W h
  obtain ⟨-, j, -, -, hJ⟩ := (square_adapted_iff _ (by decide) (by decide) W).1 h
  have h2 := Finset.mem_singleton.1 (hJ (show 2 ∈ ({2, 4} : Finset ℕ) by decide))
  have h4 := Finset.mem_singleton.1 (hJ (show 4 ∈ ({2, 4} : Finset ℕ) by decide))
  omega

/-! ### Modules without a chosen basis -/

open FurtherNotions in
/-- Every differential module describes a right differential module with base `F[v]`. -/
theorem right_module_laws {m k : ℕ} {S : Finset ℕ} (T : DifferentialModule m k S) :
    IsRightModule (fun i => RightModule.part T {i}) (RightModule.diff T) (RightModule.act T) ∧
      IsRightModule.IsDescribedBy (fun i => RightModule.part T {i}) (RightModule.diff T)
        (RightModule.act T) T :=
  ⟨RightModule.isRightModule, RightModule.isDescribedBy⟩

section RightModule

variable {m k : ℕ} {S : Finset ℕ} {M : Type} [AddCommGroup M] [Module SliceField M]
  [Module SliceField[X] M] [IsScalarTower SliceField SliceField[X] M]
  {𝓜 : ℤ × ℚ → Submodule SliceField M} {m₁ : M →ₗ[SliceField[X]] M}
  {m₂ : SliceAlgebra m k S →ₗ[SliceField] M →ₗ[SliceField[X]] M}

/-- **A right differential module with base `F[v]` is described in this way exactly when `v` acts
without torsion and the Alexander grading is bounded below along the powers of `v`.** -/
theorem right_module_iff (h : FurtherNotions.IsRightModule 𝓜 m₁ m₂) :
    (∃ T : DifferentialModule m k S, FurtherNotions.IsRightModule.IsDescribedBy 𝓜 m₁ m₂ T) ↔
      (∀ u : M, (X : SliceField[X]) • u = 0 → u = 0) ∧
        ∀ d s, ∃ n : ℕ, 𝓜 (d, s - (n : ℚ) / 2) = ⊥ := by
  refine h.exists_iff.trans (and_congr_right' (Prod.forall.trans ?_))
  simp [FurtherNotions.degV, div_eq_mul_inv]

/-- The basis is finite exactly when the module is finitely generated over `F[v]`, and exactly when
its value at `v = 0` is finite dimensional over the field. -/
theorem right_module_finite {T : DifferentialModule m k S}
    (hT : FurtherNotions.IsRightModule.IsDescribedBy 𝓜 m₁ m₂ T) :
    (Finite T.Gen ↔ Module.Finite SliceField[X] M) ∧
      (Finite T.Gen ↔ Module.Finite SliceField (QuotSMulTop (X : SliceField[X]) M)) :=
  hT.finite_iff

end RightModule

/-! ### Differential modules over the field -/

/-- A type DA bimodule without outgoing points and without operations of several inputs, which is a
finite dimensional differential module over the field, with the variable `v` adjoined. -/
noncomputable abbrev adjoinV {m k : ℕ} {S : Finset ℕ} (X : DAOperations 0 0 ∅ m k S)
    (hX : X.IsDABimodule) (hlong : ∀ x as y, 2 ≤ as.length → X.op x as y = 0) :
    DifferentialModule m k S where
  Gen := X.Gen
  state := X.right
  maslov := X.maslov
  alexander := X.alexander
  diff := ScalarExtension.diff X
  act := ScalarExtension.act X
  idempotents x a y h := by
    have := hX.incoming x [a] y (ScalarExtension.constants_scalar_eq_zero.not.1 h)
    exact this
  diff_idempotents x y h := hX.incoming x [] y (ScalarExtension.constants_scalar_eq_zero.not.1 h)
  unit := ScalarExtension.act_idem hX
  assoc := ScalarExtension.act_assoc hX hlong
  diff_sq := ScalarExtension.diff_diff hX
  leibniz := ScalarExtension.act_leibniz hX
  graded x a y n h := by
    obtain ⟨rfl, h'⟩ := ScalarExtension.coeff_constants_scalar.1 h
    simpa using ScalarExtension.gradings hX h'
  diff_graded x y n h := by
    obtain ⟨rfl, h'⟩ := ScalarExtension.coeff_constants_scalar.1 h
    simpa using ScalarExtension.gradings hX h'
  finite_pieces d s := by
    obtain ⟨b, hb⟩ := (Set.finite_range fun x : X.Gen => 2 * (s - X.alexander x)).bddAbove
    refine (Set.finite_univ.prod (Set.finite_Iic ⌈b⌉₊)).subset fun p hp => ⟨trivial, ?_⟩
    obtain ⟨-, hp⟩ := hp
    have h1 : 2 * (s - X.alexander p.1) ≤ b := hb ⟨p.1, rfl⟩
    have h2 := Nat.le_ceil b
    simp only [Set.mem_Iic]
    exact_mod_cast (show (p.2 : ℚ) ≤ ⌈b⌉₊ by linarith)

/-- **After `v` has been adjoined, a differential module over the field is adapted exactly when it
is adapted as a type DA bimodule**, over a line with half as many occupied intervals as points. -/
theorem adjoinV_adapted {m k : ℕ} {S : Finset ℕ} (hk : 2 * k = m) (X : DAOperations 0 0 ∅ m k S)
    (hX : X.IsDABimodule) (hlong : ∀ x as y, 2 ≤ as.length → X.op x as y = 0)
    (hS : (S ∩ Finset.Icc 1 m).Nonempty) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    (adjoinV X hX hlong).IsAdapted W ↔ X.IsAdapted W := by
  have hop : ∀ x as y n,
      ((adjoinV X hX hlong).op x as y).coeff n ≠ 0 ↔ n = 0 ∧ X.op x as y ≠ 0 := by
    intro x as y n
    match as with
    | [] => exact ScalarExtension.coeff_constants_scalar
    | [a] => exact ScalarExtension.coeff_constants_scalar
    | a :: b :: as =>
      rw [hlong x (a :: b :: as) y (by simp)]
      exact ⟨fun h => absurd (coeff_zero n) h, fun h => absurd rfl h.2⟩
  rw [show X.IsAdapted W ↔ X.IsGradedBy W from ⟨And.left, fun h => h.isAdapted_of_no_outgoing hk⟩,
    EmptyLine.isGradedBy_iff_arcs hX]
  constructor
  · rintro ⟨-, ⟨hW, j₀, -, gr, h1, h2⟩, -⟩
    exact ⟨hW, gr, h1, fun x as y h j hj i hi => by
      simpa using h2 x as y 0 ((hop x as y 0).2 ⟨rfl, h⟩) j hj i hi⟩
  · rintro ⟨hW, gr, h1, h2⟩
    obtain ⟨j₀, hj₀⟩ := hS
    refine ⟨inferInstanceAs (Finite X.Gen), ⟨hW, j₀, hj₀, gr, h1, fun x as y n h j hj i hi => ?_⟩,
      (adjoinV X hX hlong).diff_graded, (adjoinV X hX hlong).graded⟩
    obtain ⟨rfl, h'⟩ := (hop x as y n).1 h
    simpa using h2 x as y h' j hj i hi

/-- The module at `v = 0`, for a finite basis: a type DA bimodule onto the line without points. -/
noncomputable def atZero {m k : ℕ} {S : Finset ℕ} (T : DifferentialModule m k S) [Finite T.Gen] :
    DAOperations 0 0 ∅ m k S where
  Gen := T.Gen
  fintype := Fintype.ofFinite _
  left _ := ⟨∅, by decide⟩
  right := T.state
  maslov := T.maslov
  alexander := T.alexander
  op x as y :=
    match as with
    | [] => (T.diff x y).coeff 0 • 1
    | [a] => (T.act x a y).coeff 0 • 1
    | _ :: _ :: _ => 0

/-- At `v = 0` the laws of a type DA bimodule hold. -/
theorem isDABimodule_atZero {m k : ℕ} {S : Finset ℕ} (T : DifferentialModule m k S)
    [Finite T.Gen] : (atZero T).IsDABimodule :=
  EmptyLine.isDABimodule_constant (inst := _) T.idempotents T.diff_idempotents T.unit
    T.assoc T.diff_sq T.leibniz T.graded T.diff_graded

/-- **Every finite dimensional differential module over the field is the value at `v = 0`** of a
module that is free over `F[v]`. -/
theorem exists_atZero {m k : ℕ} {S : Finset ℕ} (X : DAOperations 0 0 ∅ m k S)
    (hX : X.IsDABimodule) (hlong : ∀ x as y, 2 ≤ as.length → X.op x as y = 0) :
    ∃ (T : DifferentialModule m k S) (_ : Finite T.Gen) (e : T.Gen ≃ X.Gen), ∀ x,
      (T.state x, T.maslov x, T.alexander x) = (X.right (e x), X.maslov (e x), X.alexander (e x)) ∧
        ∀ as y, (atZero T).op x as y = X.op (e x) as (e y) := by
  refine ⟨adjoinV X hX hlong, inferInstanceAs (Finite X.Gen), Equiv.refl _, fun x => ⟨rfl,
    fun as y => ?_⟩⟩
  have h : ∀ u : SliceAlgebra 0 0 ∅, (C (ScalarExtension.scalar u)).coeff 0 • 1 = u := fun u => by
    rw [coeff_C_zero, ← ScalarExtension.eq_scalar_smul]
  match as with
  | [] => exact h _
  | [a] => exact h _
  | a :: b :: l => exact (hlong x _ y (by simp)).symm

/-- At `v = 0` an adapted module is an adapted type DA bimodule, over a line with half as many
occupied intervals as points. -/
theorem atZero_adapted {m k : ℕ} {S : Finset ℕ} (hk : 2 * k = m) (T : DifferentialModule m k S)
    [Finite T.Gen] {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (h : T.IsAdapted W) : (atZero T).IsAdapted W := by
  obtain ⟨-, ⟨hW, j₀, -, gr, h1, h2⟩, -⟩ := h
  refine ((EmptyLine.isGradedBy_iff_arcs (isDABimodule_atZero T)).2
    ⟨hW, gr, h1, fun x as y hn j hj i hi => ?_⟩).isAdapted_of_no_outgoing hk
  have h0 : (T.op x as y).coeff 0 ≠ 0 := fun e => hn (by
    match as with
    | [] => exact (congrArg (· • (1 : SliceAlgebra 0 0 ∅)) e).trans (zero_smul _ _)
    | [a] => exact (congrArg (· • (1 : SliceAlgebra 0 0 ∅)) e).trans (zero_smul _ _)
    | _ :: _ :: _ => rfl)
  simpa using h2 x as y 0 h0 j hj i hi

/-- The value of a finitely generated module at `v = 1`, as operations from the algebra of the line
of two points to that of the line without points, with the given gradings. -/
noncomputable def atOne {S : Finset ℕ} (T : DifferentialModule 2 1 S) [Fintype T.Gen]
    (M : T.Gen → ℤ) (A : T.Gen → ℚ) : DAOperations 0 0 ∅ 2 1 S where
  Gen := T.Gen
  fintype := inferInstance
  left _ := ⟨∅, by decide⟩
  right := T.state
  maslov := M
  alexander := A
  op x as y := (match as with
    | [] => (T.diff x y).eval 1
    | [a] => (T.act x a y).eval 1
    | _ => 0) • 1

/-- At `v = 1` the terminal module is not adapted to any one-manifold, whatever gradings it gets,
as `X U_1 = X`. -/
theorem terminal_atOne_not_adapted (M : (terminalModule {2} rightUp).Gen → ℤ)
    (A : (terminalModule {2} rightUp).Gen → ℚ) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    ¬ (atOne (terminalModule {2} rightUp) M A).IsAdapted W := by
  rintro ⟨⟨hW, -, gr, -, -, h⟩, -⟩
  have hp : DAOperations.boundaryPoints 0 2 = {Sum.inr 1, Sum.inr 2} := by decide
  obtain ⟨hmem, -, hne, -⟩ := hW (Sum.inr 1) (by simp [hp])
  have h2 : W (Sum.inr 1) = Sum.inr 2 := by simpa [hp, hne] using hmem
  have hop : (atOne (terminalModule {2} rightUp) M A).op genX [u1] genX =
      basisElem (PureElement.idem pt) := by
    change ((terminalModule {2} rightUp).act genX u1 genX).eval 1 • 1 = _
    rw [specialisations.2.2.1, one_smul, EmptyLine.one_eq pt]
  have := h genX [u1] genX (PureElement.idem pt) (by
    rw [hop]
    exact (Finsupp.single_eq_same (a := PureElement.idem pt) (b := (1 : ZMod 2))).trans_ne
      one_ne_zero) (Sum.inr 1) (by simp [hp])
  simp [h2, DAOperations.inputWeight, PureElement.totalWeight, u1, elem, w12] at this

/-- At `v = 0` an adapted module may be multiplied with an adapted type DA bimodule whose arcs run
from one line to the other.  The product is a type DA bimodule adapted to the union of the two
one-manifolds, over lines with half as many occupied intervals as points. -/
theorem adapted_box {m₁ k₁ m₂ k₂ : ℕ} {S₁ S₂ : Finset ℕ} (hk₁ : 2 * k₁ = m₁) (hk₂ : 2 * k₂ = m₂)
    (T : DifferentialModule m₂ k₂ S₂) [Finite T.Gen] (W₂ : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (hT : T.IsAdapted W₂)
    (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (W₁ : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (hY : Y.IsDABimodule)
    (hYW : Y.IsAdapted W₁) (hW : DAOperations.RunsThrough m₂ m₁ W₁) :
    (atZero T).IsBoxDefined Y ∧ ((atZero T).box Y).IsDABimodule ∧
      ((atZero T).box Y).IsAdapted (DAOperations.throughArcs W₂ W₁) := by
  have hs : DAOperations.Settled (atZero T) Y := DAOperations.settled_of_through hY hYW.1 hW
  have hB := hs.isDABimodule_box (isDABimodule_atZero T) hY
  exact ⟨hs.isBoxDefined, hB, (DAOperations.isGradedBy_box_of_through (atZero_adapted hk₂ T hT).1
    hYW.1 hW hB).isAdapted_of_no_outgoing hk₁⟩

end TerminalSanity

end BorderedKnot
