import Canon.Skein.Cluster.FockGoncharov.HigherTeichmuller
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The positive real points of a split torus in logarithmic coordinates

The `ℝ_{>0}`-points of a positive torus with character lattice `Λ` are the additive maps
`Λ →+ ℝ`: a point is determined by the logarithms of its values on the characters, and every
additive map occurs, through the evaluation of subtraction-free rational functions. In these
coordinates the value of every positive rational function is a smooth positive function, so
positive birational isomorphisms, and more generally positive maps, are smooth in logarithmic
coordinates.

## Main results

* `AlgebraicGeometry.PositiveTorus.logCharacters_bijective`: the logarithms of the characters
  identify the `ℝ_{>0}`-points with the additive maps `Λ →+ ℝ`.
* `AlgebraicGeometry.PositiveTorus.contDiff_logValue`: the logarithm of the value of a positive
  function is smooth in logarithmic coordinates.
* `AlgebraicGeometry.PositiveTorus.contDiff_logCharacters_map`: so are the transition maps of a
  positive space.
* `AlgebraicGeometry.PositiveSpace.ofChart_expPoint_bijective`: each chart of a positive
  space gives logarithmic coordinates on its `ℝ_{>0}`-points.
-/

noncomputable section

open CategoryTheory
open scoped ContDiff

namespace AlgebraicGeometry.PositiveTorus

open PositiveSpace (instCoefficientSemifieldPosReal)

variable (H : PositiveTorus)

/-- The logarithm of the value at `l` of the character of `v`, as an additive map in `v`. -/
def logCharacters (l : H.Point {x : ℝ // 0 < x}) : H.Λ →+ ℝ :=
  AddMonoidHom.mk' (fun v => Real.log (l.toFun (H.character v) : ℝ)) fun v w => by
    have e : l.toFun (H.character (v + w)) = l.toFun (H.character v) * l.toFun (H.character w) :=
      l.map_mul' _ _ _ (by
        simp only [character, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul])
    rw [e, Positive.val_mul, Real.log_mul (l.toFun (H.character v)).2.ne'
      (l.toFun (H.character w)).2.ne']

/-- Unfolds `logCharacters`: at `v` it is the logarithm of the value of the character of `v`. -/
theorem logCharacters_apply (l : H.Point {x : ℝ // 0 < x}) (v : H.Λ) :
    H.logCharacters l v = Real.log (l.toFun (H.character v) : ℝ) := rfl

variable {H}

/-- Evaluation of Laurent polynomials at the point whose characters have logarithms `φ`. -/
private def expEval (φ : H.Λ →+ ℝ) : AddMonoidAlgebra ℚ H.Λ →+* ℝ :=
  (AddMonoidAlgebra.lift ℚ ℝ H.Λ
    { toFun := fun v => Real.exp (φ v.toAdd)
      map_one' := by simp
      map_mul' := fun v w => by simp [Real.exp_add] }).toRingHom

private theorem expEval_single (φ : H.Λ →+ ℝ) (v : H.Λ) (r : ℚ) :
    expEval φ (.single v r) = (r : ℝ) * Real.exp (φ v) := by
  simp [expEval, AddMonoidAlgebra.lift_single, Rat.smul_def]

private theorem expEval_pos (φ : H.Λ →+ ℝ) {a : AddMonoidAlgebra ℚ H.Λ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) : 0 < expEval φ a := by
  classical
  suffices h : ∀ b : AddMonoidAlgebra ℚ H.Λ, (∀ v, 0 ≤ b.coeff v) → b = 0 ∨ 0 < expEval φ b from
    (h a ha').resolve_left ha
  intro b
  induction b using AddMonoidAlgebra.induction with
  | zero => exact fun _ => .inl rfl
  | single_add m r x hm hr ih =>
    intro hpos
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hr' : 0 < r := by
      have := hpos m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, hxm, add_zero] at this
      exact lt_of_le_of_ne this (Ne.symm hr)
    have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
      by_cases hv : v = m
      · rw [hv, hxm]
      · have := hpos v
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hv, zero_add] at this
    right
    have hm' : 0 < (r : ℝ) * Real.exp (φ m) :=
      mul_pos (Rat.cast_pos.mpr hr') (Real.exp_pos _)
    rw [map_add, expEval_single]
    rcases ih hx with rfl | h
    · rwa [map_zero, add_zero]
    · exact add_pos hm' h

private def expValue (φ : H.Λ →+ ℝ) (f : H.positiveFunctions) : ℝ :=
  expEval φ f.2.choose / expEval φ f.2.choose_spec.choose

private theorem expValue_eq (φ : H.Λ →+ ℝ) (f : H.positiveFunctions)
    (a b : AddMonoidAlgebra ℚ H.Λ) (hb : expEval φ b ≠ 0)
    (h : (f : (torusScheme ℚ H.Λ).functionField) * algebraMap _ _ b = algebraMap _ _ a) :
    expValue φ f = expEval φ a / expEval φ b := by
  obtain ⟨-, hb₀, -, hb₁, h'⟩ := f.2.choose_spec.choose_spec
  have hpos := expEval_pos φ hb₀ hb₁
  have e : f.2.choose * b = a * f.2.choose_spec.choose :=
    IsFractionRing.injective (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField (by
      rw [map_mul, map_mul]
      linear_combination (-(algebraMap (AddMonoidAlgebra ℚ H.Λ)
          (torusScheme ℚ H.Λ).functionField b)) * h' +
        (algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
          f.2.choose_spec.choose) * h)
  have e' := congrArg (expEval φ) e
  rw [map_mul, map_mul] at e'
  rw [expValue, div_eq_div_iff hpos.ne' hb]
  exact e'

private theorem expValue_pos (φ : H.Λ →+ ℝ) (f : H.positiveFunctions) : 0 < expValue φ f := by
  obtain ⟨ha, hb, ha', hb', -⟩ := f.2.choose_spec.choose_spec
  exact div_pos (expEval_pos φ ha ha') (expEval_pos φ hb hb')

/-- The `ℝ_{>0}`-point with logarithmic coordinates `φ`: it evaluates `a / b` at the real point
where the character of `v` is `exp (φ v)`. -/
def expPoint (φ : H.Λ →+ ℝ) : H.Point {x : ℝ // 0 < x} where
  toFun f := ⟨expValue φ f, expValue_pos φ f⟩
  map_add' f g h e := by
    obtain ⟨a₁, b₁, -, hb₁, -, hb₁', h₁⟩ := f.2
    obtain ⟨a₂, b₂, -, hb₂, -, hb₂', h₂⟩ := g.2
    have p₁ := (expEval_pos φ hb₁ hb₁').ne'
    have p₂ := (expEval_pos φ hb₂ hb₂').ne'
    refine Subtype.ext ?_
    change expValue φ h = expValue φ f + expValue φ g
    rw [expValue_eq φ f a₁ b₁ p₁ h₁, expValue_eq φ g a₂ b₂ p₂ h₂,
      expValue_eq φ h (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (by rw [map_mul]; exact mul_ne_zero p₁ p₂) (by
        rw [e, map_mul, map_add, map_mul, map_mul, ← h₁, ← h₂]; ring)]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  map_mul' f g h e := by
    obtain ⟨a₁, b₁, -, hb₁, -, hb₁', h₁⟩ := f.2
    obtain ⟨a₂, b₂, -, hb₂, -, hb₂', h₂⟩ := g.2
    have p₁ := (expEval_pos φ hb₁ hb₁').ne'
    have p₂ := (expEval_pos φ hb₂ hb₂').ne'
    refine Subtype.ext ?_
    change expValue φ h = expValue φ f * expValue φ g
    rw [expValue_eq φ f a₁ b₁ p₁ h₁, expValue_eq φ g a₂ b₂ p₂ h₂,
      expValue_eq φ h (a₁ * a₂) (b₁ * b₂) (by rw [map_mul]; exact mul_ne_zero p₁ p₂) (by
        rw [e, map_mul, map_mul, ← h₁, ← h₂]; ring)]
    rw [map_mul, map_mul, div_mul_div_comm]

/-- The point with logarithmic coordinates `φ` takes the value `exp (φ v)` on the character of
`v`. -/
theorem toFun_expPoint_character (φ : H.Λ →+ ℝ) (v : H.Λ) :
    ((expPoint φ).toFun (H.character v) : ℝ) = Real.exp (φ v) := by
  change expValue φ (H.character v) = _
  rw [expValue_eq φ (H.character v) (.single v 1) 1 (by simp) (by simp [character]),
    expEval_single, map_one]
  simp

/-- The point with logarithmic coordinates `φ` has logarithmic coordinates `φ`. -/
theorem logCharacters_expPoint (φ : H.Λ →+ ℝ) : H.logCharacters (expPoint φ) = φ := by
  ext v
  rw [logCharacters_apply, toFun_expPoint_character, Real.log_exp]

private theorem toFun_congr (l : H.Point {x : ℝ // 0 < x}) {f g : H.positiveFunctions}
    (h : (f : (torusScheme ℚ H.Λ).functionField) = g) : l.toFun f = l.toFun g :=
  congrArg l.toFun (Subtype.ext h)

private theorem mem_positive (a : AddMonoidAlgebra ℚ H.Λ) (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) :
    algebraMap _ (torusScheme ℚ H.Λ).functionField a ∈ H.positiveFunctions :=
  ⟨a, 1, ha, one_ne_zero, ha', fun v => by
    classical
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num, by rw [map_one, mul_one]⟩

private theorem single_pos {v : H.Λ} {r : ℚ} (hr : 0 < r) :
    (AddMonoidAlgebra.single v r : AddMonoidAlgebra ℚ H.Λ) ≠ 0 ∧
      ∀ w, 0 ≤ (AddMonoidAlgebra.single v r : AddMonoidAlgebra ℚ H.Λ).coeff w := by
  classical
  refine ⟨AddMonoidAlgebra.single_ne_zero.mpr hr.ne', fun w => ?_⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  exacts [hr.le, le_rfl]

private def monomial (v : H.Λ) {r : ℚ} (hr : 0 < r) : H.positiveFunctions :=
  ⟨_, mem_positive (.single v r) (single_pos hr).1 (single_pos hr).2⟩

/-- A point takes the value `r` on the constant `r`. -/
private theorem toFun_const (l : H.Point {x : ℝ // 0 < x}) {r : ℚ} (hr : 0 < r) :
    (l.toFun (monomial 0 hr) : ℝ) = r := by
  let c : ∀ {s : ℚ}, 0 < s → ℝ := fun hs => (l.toFun (monomial 0 hs) : ℝ)
  have hmul : ∀ {s t : ℚ} (hs : 0 < s) (ht : 0 < t), c (mul_pos hs ht) = c hs * c ht :=
    fun hs ht => by
      change (l.toFun _ : ℝ) = _
      rw [l.map_mul' (monomial 0 hs) (monomial 0 ht) (monomial 0 (mul_pos hs ht)) (by
        simp only [monomial, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero]),
        Positive.val_mul]
  have hadd : ∀ {s t : ℚ} (hs : 0 < s) (ht : 0 < t), c (add_pos hs ht) = c hs + c ht :=
    fun hs ht => by
      change (l.toFun _ : ℝ) = _
      rw [l.map_add' (monomial 0 hs) (monomial 0 ht) (monomial 0 (add_pos hs ht)) (by
        simp only [monomial, ← map_add, AddMonoidAlgebra.single_add]), Positive.coe_add]
  have h1 : c (one_pos (α := ℚ)) = 1 := by
    have h := hmul (one_pos (α := ℚ)) one_pos
    simp only [mul_one] at h
    exact mul_left_cancel₀ (l.toFun (monomial 0 (one_pos (α := ℚ)))).2.ne'
      (by rw [mul_one]; exact h.symm)
  have hn : ∀ n : ℕ, c (Nat.cast_pos.mpr n.succ_pos : (0 : ℚ) < (n + 1 : ℕ)) = (n + 1 : ℕ) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have h := hadd (Nat.cast_pos.mpr n.succ_pos : (0 : ℚ) < (n + 1 : ℕ)) one_pos
      simp only [← Nat.cast_add_one, ih, h1] at h
      exact h
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero
    (show r.num.natAbs ≠ 0 by simpa using Rat.num_ne_zero.mpr hr.ne')
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero r.den_nz
  have e : r * ((q + 1 : ℕ) : ℚ) = ((p + 1 : ℕ) : ℚ) := by
    rw [show q + 1 = r.den from hq.symm, Rat.mul_den_eq_num,
      show p + 1 = r.num.natAbs from hp.symm, Nat.cast_natAbs,
      abs_of_pos (Rat.num_pos.mpr hr)]
  have h := hmul hr (Nat.cast_pos.mpr q.succ_pos : (0 : ℚ) < (q + 1 : ℕ))
  simp only [e, hn] at h
  change c hr = r
  have e' : (r : ℝ) * ((q + 1 : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) := by exact_mod_cast e
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)) (h.symm.trans e'.symm)

private theorem toFun_eq_expEval (l : H.Point {x : ℝ // 0 < x}) :
    ∀ (a : AddMonoidAlgebra ℚ H.Λ) (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v),
      (l.toFun ⟨_, mem_positive a ha ha'⟩ : ℝ) = expEval (H.logCharacters l) a := by
  classical
  intro a
  induction a using AddMonoidAlgebra.induction with
  | zero => exact fun h => absurd rfl h
  | single_add m r x hm hr ih =>
    intro hne hpos
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hr' : 0 < r := by
      have := hpos m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, hxm, add_zero] at this
      exact lt_of_le_of_ne this (Ne.symm hr)
    have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
      by_cases hv : v = m
      · rw [hv, hxm]
      · have := hpos v
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hv, zero_add] at this
    have hmono : (l.toFun (monomial m hr') : ℝ) = expEval (H.logCharacters l) (.single m r) := by
      rw [l.map_mul' (monomial 0 hr') (H.character m) (monomial m hr') (by
        simp only [monomial, character, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add,
          mul_one]), Positive.val_mul, toFun_const l hr', expEval_single, logCharacters_apply,
        Real.exp_log (l.toFun (H.character m)).2]
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [toFun_congr l (g := monomial m hr') (by simp [monomial]), hmono, add_zero]
    · rw [l.map_add' (monomial m hr') ⟨_, mem_positive x hx0 hx⟩ _ (by simp [monomial]),
        Positive.coe_add, hmono, ih hx0 hx, map_add]

/-- An `ℝ_{>0}`-point is the evaluation at its logarithmic coordinates. -/
theorem expPoint_logCharacters (l : H.Point {x : ℝ // 0 < x}) :
    expPoint (H.logCharacters l) = l := by
  refine Point.ext (funext fun f => Subtype.ext ?_)
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := f.2
  have hbp := expEval_pos (H.logCharacters l) hb hb'
  change expValue _ f = _
  rw [expValue_eq _ f a b hbp.ne' h, div_eq_iff hbp.ne', ← toFun_eq_expEval l a ha ha',
    ← toFun_eq_expEval l b hb hb', ← Positive.val_mul,
    l.map_mul' f ⟨_, mem_positive b hb hb'⟩ ⟨_, mem_positive a ha ha'⟩ h.symm]

/-- The logarithms of the characters identify the `ℝ_{>0}`-points of a positive torus with the
additive maps from its lattice to `ℝ`. -/
theorem logCharacters_bijective (H : PositiveTorus) : Function.Bijective H.logCharacters :=
  ⟨Function.LeftInverse.injective expPoint_logCharacters,
    Function.RightInverse.surjective logCharacters_expPoint⟩

/-- In a basis of the lattice, the logarithms of the coordinate functions identify the
`ℝ_{>0}`-points of a positive torus with `ι → ℝ`. -/
theorem logCharacters_basis_bijective {ι : Type*} (H : PositiveTorus) (b : Module.Basis ι ℤ H.Λ) :
    Function.Bijective fun (l : H.Point {x : ℝ // 0 < x}) i => H.logCharacters l (b i) := by
  refine ⟨fun l l' h => (logCharacters_bijective H).1 ?_, fun y => ⟨expPoint
    (b.constr ℤ y).toAddMonoidHom, funext fun i => ?_⟩⟩
  · exact AddMonoidHom.toIntLinearMap_injective (b.ext fun i => congrFun h i)
  · simp only [logCharacters_expPoint, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In logarithmic coordinates the logarithm of a positive rational function is smooth. -/
theorem contDiff_logValue (φ : E → (H.Λ →+ ℝ)) (hφ : ∀ v, ContDiff ℝ ∞ fun y => φ y v)
    (f : H.positiveFunctions) :
    ContDiff ℝ ∞ fun y => Real.log ((expPoint (φ y)).toFun f : ℝ) := by
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := f.2
  have key : ∀ a : AddMonoidAlgebra ℚ H.Λ, ContDiff ℝ ∞ fun y => expEval (φ y) a := fun a => by
    induction a using AddMonoidAlgebra.induction with
    | zero => simpa using contDiff_const
    | single_add m r x _ _ ih =>
      simp only [map_add, expEval_single]
      exact (contDiff_const.mul (hφ m).exp).add ih
  have e : (fun y => Real.log ((expPoint (φ y)).toFun f : ℝ)) =
      fun y => Real.log (expEval (φ y) a / expEval (φ y) b) :=
    funext fun y => congrArg Real.log
      (expValue_eq (φ y) f a b (expEval_pos (φ y) hb hb').ne' h)
  rw [e]
  exact ((key a).div (key b) fun y => (expEval_pos (φ y) hb hb').ne').log
    fun y => (div_pos (expEval_pos (φ y) ha ha') (expEval_pos (φ y) hb hb')).ne'

/-- A positive birational isomorphism is smooth in logarithmic coordinates. -/
theorem contDiff_logCharacters_map {H₂ : PositiveTorus} (ψ : PositiveBirationalIso H H₂)
    (φ : E → (H.Λ →+ ℝ)) (hφ : ∀ v, ContDiff ℝ ∞ fun y => φ y v) (w : H₂.Λ) :
    ContDiff ℝ ∞ fun y => H₂.logCharacters (Point.map ψ (expPoint (φ y))) w :=
  contDiff_logValue φ hφ _

/-- A positive map is smooth in logarithmic coordinates. -/
theorem contDiff_logCharacters_mapPos {H₂ : PositiveTorus} (ψ : PositiveMap H H₂)
    (φ : E → (H.Λ →+ ℝ)) (hφ : ∀ v, ContDiff ℝ ∞ fun y => φ y v) (w : H₂.Λ) :
    ContDiff ℝ ∞ fun y => H₂.logCharacters (Point.mapPos ψ (expPoint (φ y))) w :=
  contDiff_logValue φ hφ _

end AlgebraicGeometry.PositiveTorus

namespace AlgebraicGeometry.PositiveSpace

/-- Every morphism `α ⟶ α₀` of charts transports the logarithmic coordinates of the chart `α` to
coordinates on the `ℝ_{>0}`-points read at `α₀`. -/
theorem ofChart_expPoint_bijective (X : PositiveSpace.{0}) {α α₀ : X.G} (f : α ⟶ α₀) :
    Function.Bijective fun φ : (X.ψ.obj α).Λ →+ ℝ =>
      (X.ofChart f (PositiveTorus.expPoint φ) : X.points α₀ {x : ℝ // 0 < x}) :=
  (((X.pointsFunctor {x : ℝ // 0 < x}).mapIso (asIso f)).toEquiv.bijective).comp
    ⟨Function.LeftInverse.injective PositiveTorus.logCharacters_expPoint,
      Function.RightInverse.surjective PositiveTorus.expPoint_logCharacters⟩

end AlgebraicGeometry.PositiveSpace
