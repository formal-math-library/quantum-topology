/-
A Drinfeld associator with parameter `1`, evaluated at `t₁₂` and `t₂₃`, is an associator of a Lie
algebra with a symmetric invariant tensor.
-/
import Canon.Lemmas.DrinfeldCategory.AssociatorKZ
import Canon.Lemmas.KZAssociator.Rescale

/-!
# Values of a Drinfeld associator on a Lie algebra with an invariant tensor

Let `k` be a commutative `ℚ`-algebra, `Φ(A, B)` a Drinfeld associator over `k` with parameter
`1`, and `g` a Lie algebra over `k` with a symmetric invariant tensor `t`.  The series
`Φ(t₁₂, t₂₃)` in `U(g)^{⊗ 3}[[ℏ]]` satisfies the axioms of an associator of `(g, t)`: its
coefficients are invariant, its constant term is `1`, the counit in any factor sends it to `1`,
`Φ^{321}` is its inverse, and it satisfies the pentagon relation and the hexagon relation with
`R = exp(ℏ t / 2)`.

The proof works with the values `Associator.eval Φ a b` of the series in an arbitrary algebra.

* The pentagon relation is transferred from the algebra of horizontal chord diagrams on four
  strands along the algebra map given by a family of elements that satisfies the infinitesimal
  braid relations (`Associator.IsDrinfeldAssociator.eval_pentagon`).
* Applied to a family with one nonzero member, the pentagon relation shows that the values
  `Φ(w, 0)` and `Φ(0, w)` are equal to their squares, hence equal to `1`
  (`Associator.IsDrinfeldAssociator.eval_left`, `Associator.IsDrinfeldAssociator.eval_right`).
* A group-like series is multiplicative on sums of commuting pairs
  (`Associator.IsGroupLike.eval_add_add`), so the value of a Drinfeld associator does not change
  when an element that commutes with both arguments is added to one of them
  (`Associator.IsDrinfeldAssociator.eval_add_left`,
  `Associator.IsDrinfeldAssociator.eval_add_right`).
* The hexagon relation of the free algebra, with `C = -A - B`, is evaluated at two of three
  elements whose sum commutes with each of them and then inverted
  (`Associator.IsDrinfeldAssociator.eval_hexagon`).

## Main result

* `Associator.IsDrinfeldAssociator.isAlgAssociator_eval`: the series `Φ(t₁₂, t₂₃)` is an
  associator of `(g, t)`.
-/

open scoped TensorProduct

universe u v

namespace Associator

open PowerSeries ChordDiagram

section Eval

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- The coefficient of `T ^ d` in the value of a series in two noncommuting variables on two
elements `a`, `b` of an algebra is the part of degree `d` of the series with `a` and `b` put for
the two variables. -/
theorem coeff_eval (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a b : S) (d : ℕ) :
    coeff d (eval Φ a b) = FreeAlgebra.lift k ![a, b]
      (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d Φ) := by
  rw [eval, coeff_map]
  rfl

/-- Every noncommutative polynomial in two elements of a subalgebra lies in the subalgebra. -/
theorem lift_pair_mem (S' : Subalgebra k S) {a b : S} (ha : a ∈ S') (hb : b ∈ S')
    (x : FreeAlgebra k (Fin 2)) : FreeAlgebra.lift k ![a, b] x ∈ S' := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact S'.algebraMap_mem r
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply]
    fin_cases i
    · exact ha
    · exact hb
  | mul x y hx hy =>
    rw [map_mul]
    exact S'.mul_mem hx hy
  | add x y hx hy =>
    rw [map_add]
    exact S'.add_mem hx hy

/-- The coefficients of the value of a series on two elements of a subalgebra lie in the
subalgebra. -/
theorem coeff_eval_mem (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (S' : Subalgebra k S) {a b : S} (ha : a ∈ S') (hb : b ∈ S') (d : ℕ) :
    coeff d (eval Φ a b) ∈ S' := by
  rw [coeff_eval]
  exact lift_pair_mem S' ha hb _

/-- A noncommutative polynomial that is homogeneous of positive degree vanishes when `0` is put
for both variables. -/
theorem lift_zero_zero_of_mem_gradedPart {d : ℕ} {x : FreeAlgebra k (Fin 2)}
    (hx : x ∈ FreeAlgebra.gradedPart k (Fin 2) (d + 1)) :
    FreeAlgebra.lift k ![(0 : S), 0] x = 0 := by
  have h1 : ∀ m ∈ Submodule.span k (Set.range (FreeAlgebra.ι k (X := Fin 2))),
      FreeAlgebra.lift k ![(0 : S), 0] m = 0 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      rw [FreeAlgebra.lift_ι_apply]
      fin_cases i <;> rfl
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  rw [FreeAlgebra.gradedPart, pow_succ'] at hx
  refine Submodule.mul_induction_on hx (fun m hm n _ => ?_) fun x y hx hy => ?_
  · rw [map_mul, h1 m hm, zero_mul]
  · rw [map_add, hx, hy, add_zero]

/-- The value at `(0, 0)` of a series with constant term `1` is `1`. -/
theorem eval_zero_zero {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h0 : GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 0 Φ = 1) :
    eval Φ (0 : S) 0 = 1 := by
  ext d
  rw [coeff_eval, coeff_one]
  rcases d with _ | d
  · rw [h0, map_one, if_pos rfl]
  · rw [lift_zero_zero_of_mem_gradedPart (GradedCompletion.component_mem (d + 1) Φ),
      if_neg (Nat.succ_ne_zero d)]

/-- A power series with constant term `1` over a ring that is equal to its square is `1`. -/
theorem eq_one_of_eq_mul_self {Ψ : PowerSeries S} (h0 : coeff 0 Ψ = 1) (h : Ψ = Ψ * Ψ) :
    Ψ = 1 := by
  have hN : Ψ - 1 = -((Ψ - 1) * (Ψ - 1)) := by
    linear_combination (norm := noncomm_ring) -h
  have key : ∀ d, coeff d (Ψ - 1) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rw [hN, map_neg, coeff_mul, neg_eq_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rcases Nat.lt_or_ge p.2 d with hlt | hge
      · rw [ih p.2 hlt, mul_zero]
      · have hp1 : p.1 = 0 := by omega
        rw [hp1, map_sub, h0, coeff_zero_one, sub_self, zero_mul]
  ext d
  have := key d
  rwa [map_sub, sub_eq_zero] at this

/-- Noncommutative polynomials in `x`, `y` commute with noncommutative polynomials in `w`, `w'`
when `x` and `y` commute with `w` and `w'`. -/
theorem commute_lift_pair {x y w w' : S} (h1 : Commute x w) (h2 : Commute x w')
    (h3 : Commute y w) (h4 : Commute y w') (p q : FreeAlgebra k (Fin 2)) :
    Commute (FreeAlgebra.lift k ![x, y] p) (FreeAlgebra.lift k ![w, w'] q) := by
  have hq : FreeAlgebra.lift k ![w, w'] q ∈ Subalgebra.centralizer k ({x, y} : Set S) := by
    refine lift_pair_mem _ ?_ ?_ q
    · rw [Subalgebra.mem_centralizer_iff]
      rintro z (rfl | rfl)
      · exact h1.eq
      · exact h3.eq
    · rw [Subalgebra.mem_centralizer_iff]
      rintro z (rfl | rfl)
      · exact h2.eq
      · exact h4.eq
  rw [Subalgebra.mem_centralizer_iff] at hq
  have hp : FreeAlgebra.lift k ![x, y] p ∈
      Subalgebra.centralizer k ({FreeAlgebra.lift k ![w, w'] q} : Set S) := by
    refine lift_pair_mem _ ?_ ?_ p
    · rw [Subalgebra.mem_centralizer_iff]
      rintro z rfl
      exact (hq x (Or.inl rfl)).symm
    · rw [Subalgebra.mem_centralizer_iff]
      rintro z rfl
      exact (hq y (Or.inr rfl)).symm
  rw [Subalgebra.mem_centralizer_iff] at hp
  exact (hp _ rfl).symm

/-- A group-like series is multiplicative on sums of commuting pairs:
`Φ(x + w, y + w') = Φ(x, y) Φ(w, w')` when `x` and `y` commute with `w` and `w'`. -/
theorem IsGroupLike.eval_add_add (hΦ : IsGroupLike Φ) {x y w w' : S} (h1 : Commute x w)
    (h2 : Commute x w') (h3 : Commute y w) (h4 : Commute y w') :
    eval Φ (x + w) (y + w') = eval Φ x y * eval Φ w w' := by
  have hm : (Algebra.TensorProduct.lift (FreeAlgebra.lift k ![x, y]) (FreeAlgebra.lift k ![w, w'])
      (commute_lift_pair h1 h2 h3 h4)).comp (freeComul k (Fin 2)) =
        FreeAlgebra.lift k ![x + w, y + w'] := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp [freeComul]
  ext d
  rw [coeff_eval, ← hm, AlgHom.comp_apply, hΦ.comul_component d, map_sum, coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.TensorProduct.lift_tmul, coeff_eval, coeff_eval]

end Eval

section Drinfeld

variable {k : Type*} [CommRing k] [Algebra ℚ k] {S : Type*} [Ring S] [Algebra k S]
  {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- The value of a Drinfeld associator begins with `1`. -/
theorem IsDrinfeldAssociator.coeff_zero_eval (hΦ : IsDrinfeldAssociator μ Φ) (a b : S) :
    coeff 0 (eval Φ a b) = 1 := by
  rw [coeff_eval, hΦ.groupLike.component_zero, map_one]

/-- Exchanging the two elements inverts the value of a Drinfeld associator:
`Φ(b, a) Φ(a, b) = 1`. -/
theorem IsDrinfeldAssociator.eval_swap_mul (hΦ : IsDrinfeldAssociator μ Φ) (a b : S) :
    eval Φ b a * eval Φ a b = 1 := by
  have h := congrArg (PowerSeries.map (FreeAlgebra.lift k ![a, b]).toRingHom) hΦ.swap_mul
  simpa only [map_mul, map_eval, map_one, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

/-- The pentagon equation for the values of a Drinfeld associator on a symmetric family `u i j`
of elements of an algebra that satisfies the infinitesimal braid relations on four strands. -/
theorem IsDrinfeldAssociator.eval_pentagon (hΦ : IsDrinfeldAssociator μ Φ)
    (u : Fin 4 → Fin 4 → S) (hsymm : ∀ i j, u i j = u j i)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → u i j * (u i l + u j l) = (u i l + u j l) * u i j)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      u i j * u l m = u l m * u i j) :
    eval Φ (u 1 2) (u 2 3) * eval Φ (u 0 1 + u 0 2) (u 1 3 + u 2 3) * eval Φ (u 0 1) (u 1 2) =
      eval Φ (u 0 1) (u 1 2 + u 1 3) * eval Φ (u 0 2 + u 1 2) (u 2 3) := by
  have h := congrArg
    (PowerSeries.map (HorizontalAlgebra.liftFamily (k := k) u hsymm h4T hcomm).toRingHom)
    hΦ.pentagon
  simp only [map_mul, map_eval, map_add, HorizontalAlgebra.liftFamily_chord] at h
  exact h.symm

/-- The pentagon equation for a symmetric family of pairwise commuting elements. -/
theorem IsDrinfeldAssociator.eval_pentagon_of_commute (hΦ : IsDrinfeldAssociator μ Φ)
    (u : Fin 4 → Fin 4 → S) (hsymm : ∀ i j, u i j = u j i)
    (hc : ∀ i j l m, Commute (u i j) (u l m)) :
    eval Φ (u 1 2) (u 2 3) * eval Φ (u 0 1 + u 0 2) (u 1 3 + u 2 3) * eval Φ (u 0 1) (u 1 2) =
      eval Φ (u 0 1) (u 1 2 + u 1 3) * eval Φ (u 0 2 + u 1 2) (u 2 3) :=
  hΦ.eval_pentagon u hsymm (fun i j l _ _ _ => ((hc i j i l).add_right (hc i j j l)).eq)
    fun i j l m _ _ _ _ _ _ => (hc i j l m).eq

/-- The value of a Drinfeld associator at `(w, 0)` is `1`. -/
theorem IsDrinfeldAssociator.eval_left (hΦ : IsDrinfeldAssociator μ Φ) (w : S) :
    eval Φ w 0 = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → Fin 4 → S,
      u = ![![0, w, 0, 0], ![w, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := ⟨_, rfl⟩
  have hsymm : ∀ i j, u i j = u j i := by
    intro i j
    rw [hu]
    fin_cases i <;> fin_cases j <;> rfl
  have hval : ∀ i j, u i j = 0 ∨ u i j = w := by
    intro i j
    rw [hu]
    fin_cases i <;> fin_cases j <;> simp
  have hw : ∀ i j, Commute (u i j) w := by
    intro i j
    rcases hval i j with h | h
    · rw [h]
      exact Commute.zero_left w
    · rw [h]
  have hc : ∀ i j l m, Commute (u i j) (u l m) := by
    intro i j l m
    rcases hval l m with h | h
    · rw [h]
      exact Commute.zero_right _
    · rw [h]
      exact hw i j
  have h := hΦ.eval_pentagon_of_commute u hsymm hc
  have e01 : u 0 1 = w := by rw [hu]; rfl
  have e02 : u 0 2 = 0 := by rw [hu]; rfl
  have e12 : u 1 2 = 0 := by rw [hu]; rfl
  have e13 : u 1 3 = 0 := by rw [hu]; rfl
  have e23 : u 2 3 = 0 := by rw [hu]; rfl
  simp only [e01, e02, e12, e13, e23, add_zero] at h
  rw [eval_zero_zero hΦ.groupLike.component_zero, one_mul, mul_one] at h
  exact eq_one_of_eq_mul_self (hΦ.coeff_zero_eval w 0) h.symm

/-- The value of a Drinfeld associator at `(0, w)` is `1`. -/
theorem IsDrinfeldAssociator.eval_right (hΦ : IsDrinfeldAssociator μ Φ) (w : S) :
    eval Φ 0 w = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → Fin 4 → S,
      u = ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, w], ![0, 0, w, 0]] := ⟨_, rfl⟩
  have hsymm : ∀ i j, u i j = u j i := by
    intro i j
    rw [hu]
    fin_cases i <;> fin_cases j <;> rfl
  have hval : ∀ i j, u i j = 0 ∨ u i j = w := by
    intro i j
    rw [hu]
    fin_cases i <;> fin_cases j <;> simp
  have hw : ∀ i j, Commute (u i j) w := by
    intro i j
    rcases hval i j with h | h
    · rw [h]
      exact Commute.zero_left w
    · rw [h]
  have hc : ∀ i j l m, Commute (u i j) (u l m) := by
    intro i j l m
    rcases hval l m with h | h
    · rw [h]
      exact Commute.zero_right _
    · rw [h]
      exact hw i j
  have h := hΦ.eval_pentagon_of_commute u hsymm hc
  have e01 : u 0 1 = 0 := by rw [hu]; rfl
  have e02 : u 0 2 = 0 := by rw [hu]; rfl
  have e12 : u 1 2 = 0 := by rw [hu]; rfl
  have e13 : u 1 3 = 0 := by rw [hu]; rfl
  have e23 : u 2 3 = w := by rw [hu]; rfl
  simp only [e01, e02, e12, e13, e23, add_zero, zero_add] at h
  rw [eval_zero_zero hΦ.groupLike.component_zero, one_mul, mul_one] at h
  exact eq_one_of_eq_mul_self (hΦ.coeff_zero_eval 0 w) h.symm

/-- The value of a Drinfeld associator does not change when an element that commutes with both
arguments is added to the first one. -/
theorem IsDrinfeldAssociator.eval_add_left (hΦ : IsDrinfeldAssociator μ Φ) {x y w : S}
    (h1 : Commute x w) (h3 : Commute y w) : eval Φ (x + w) y = eval Φ x y := by
  have h := hΦ.groupLike.eval_add_add h1 (Commute.zero_right x) h3 (Commute.zero_right y)
  rwa [add_zero, hΦ.eval_left, mul_one] at h

/-- The value of a Drinfeld associator does not change when an element that commutes with both
arguments is added to the second one. -/
theorem IsDrinfeldAssociator.eval_add_right (hΦ : IsDrinfeldAssociator μ Φ) {x y w : S}
    (h1 : Commute x w) (h3 : Commute y w) : eval Φ x (y + w) = eval Φ x y := by
  have h := hΦ.groupLike.eval_add_add (Commute.zero_right x) h1 (Commute.zero_right y) h3
  rwa [add_zero, hΦ.eval_right, mul_one] at h

/-- The exponential series with parameter `1 / 2` is the series `exp(ℏ a / 2)`. -/
theorem expSeries_half (a : S) :
    expSeries ((2⁻¹ : ℚ) • (1 : k)) a = PowerSeries.halfExp k a := by
  have h2 : (2⁻¹ : ℚ) • (1 : k) = algebraMap ℚ k 2⁻¹ := by rw [Algebra.smul_def, mul_one]
  ext n
  rw [PowerSeries.coeff_halfExp, expSeries, coeff_mk, h2, ← map_pow, ← map_mul]
  congr 2
  rw [mul_inv, inv_pow, mul_comm]

/-- In a ring, if a product of six elements is `1` and the first four of them have left
inverses, then the product of the last two and the first one is the product of the left
inverses of the fourth, the third and the second one. -/
theorem mul_eq_of_six_mul_eq_one {R : Type*} [Ring R] {X₁ X₂ X₃ X₄ X₅ X₆ Y₁ Y₂ Y₃ Y₄ : R}
    (H : X₁ * X₂ * X₃ * X₄ * X₅ * X₆ = 1) (h1 : Y₁ * X₁ = 1) (h2 : Y₂ * X₂ = 1)
    (h3 : Y₃ * X₃ = 1) (h4 : Y₄ * X₄ = 1) : Y₄ * Y₃ * Y₂ = X₅ * X₆ * X₁ := by
  calc Y₄ * Y₃ * Y₂ = Y₄ * Y₃ * Y₂ * (Y₁ * (X₁ * X₂ * X₃ * X₄ * X₅ * X₆) * X₁) := by
        rw [H, mul_one, h1, mul_one]
    _ = Y₄ * (Y₃ * (Y₂ * (Y₁ * X₁) * X₂) * X₃) * X₄ * (X₅ * X₆ * X₁) := by
        simp only [mul_assoc]
    _ = X₅ * X₆ * X₁ := by rw [h1, mul_one, h2, mul_one, h3, mul_one, h4, one_mul]

/-- The hexagon equation for the values of a Drinfeld associator with parameter `1` on three
elements `a`, `b`, `c` of an algebra whose sum commutes with each of them:
`Φ(b, c) exp(ℏ (a + c) / 2) Φ(a, b) = exp(ℏ c / 2) Φ(a, c) exp(ℏ a / 2)`. -/
theorem IsDrinfeldAssociator.eval_hexagon (hΦ : IsDrinfeldAssociator (1 : k) Φ) (a b c : S)
    (ha : Commute (a + b + c) a) (hb : Commute (a + b + c) b) (hc : Commute (a + b + c) c) :
    eval Φ b c * PowerSeries.halfExp k (a + c) * eval Φ a b =
      PowerSeries.halfExp k c * eval Φ a c * PowerSeries.halfExp k a := by
  -- the hexagon relation of the free algebra at the two elements `a`, `c`
  have H := congrArg (PowerSeries.map (FreeAlgebra.lift k ![a, c]).toRingHom) hΦ.hexagon
  simp only [map_mul, map_eval, expSeries_half, PowerSeries.map_halfExp, map_one, map_sub,
    map_neg, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at H
  -- the third element is `b` up to a summand that commutes with `a`, `b` and `c`
  have e : -a - c = b + -(a + b + c) := by abel
  rw [e, hΦ.eval_add_left hb.symm.neg_right ha.symm.neg_right,
    hΦ.eval_add_right hc.symm.neg_right hb.symm.neg_right, ← e,
    show -a - c = -(a + c) by abel] at H
  exact mul_eq_of_six_mul_eq_one H (PowerSeries.halfExp_neg_mul k a) (hΦ.eval_swap_mul b a)
    (PowerSeries.halfExp_mul_neg k (a + c)) (hΦ.eval_swap_mul c b)

end Drinfeld

section LieAlgebra

open UniversalEnvelopingAlgebra LieAlgebra LieAlgebra.KZSeries

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- For a symmetric tensor `t`, exchanging the first and the last factor sends `Φ(t₁₂, t₂₃)` to
`Φ(t₂₃, t₁₂)`. -/
theorem map_swap_eval_legPair (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    {t : g ⊗[k] g} (ht : TensorProduct.comm k g g t = t) :
    PowerSeries.map
        (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
        (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) =
      eval Φ (legPair k g 3 1 2 t) (legPair k g 3 0 1 t) := by
  have h1 : tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (legPair k g 3 0 1 t) = legPair k g 3 1 2 t :=
    (tensorPowerMap_legPair k g _ 0 1 t (s := {2}) (s' := {1}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton, legPair_symm k g ht 2 1])
  have h2 : tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (legPair k g 3 1 2 t) = legPair k g 3 0 1 t :=
    (tensorPowerMap_legPair k g _ 1 2 t (s := {1}) (s' := {0}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton, legPair_symm k g ht 1 0])
  rw [map_eval, h1, h2]

variable [Algebra ℚ k] {μ : k}

/-- The counit applied in any factor sends the value `Φ(t₁₂, t₂₃)` of a Drinfeld associator to
`1`. -/
theorem IsDrinfeldAssociator.counitAt_eval_legPair (hΦ : IsDrinfeldAssociator μ Φ)
    (t : g ⊗[k] g) (i : Fin 3) :
    PowerSeries.map (counitAt k g i).toRingHom
      (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) = 1 := by
  rw [map_eval]
  fin_cases i
  · have h : counitAt k g (0 : Fin 3) (legPair k g 3 0 1 t) = 0 :=
      (tensorPowerMap_legPair k g _ 0 1 t (s := ∅) (s' := {0}) (by decide) (by decide)).trans
        Finset.sum_empty
    change eval Φ (counitAt k g (0 : Fin 3) (legPair k g 3 0 1 t)) _ = 1
    rw [h]
    exact hΦ.eval_right _
  · have h : counitAt k g (1 : Fin 3) (legPair k g 3 0 1 t) = 0 :=
      (tensorPowerMap_legPair k g _ 0 1 t (s := {0}) (s' := ∅) (by decide) (by decide)).trans
        (by rw [Finset.sum_singleton, Finset.sum_empty])
    change eval Φ (counitAt k g (1 : Fin 3) (legPair k g 3 0 1 t)) _ = 1
    rw [h]
    exact hΦ.eval_right _
  · have h : counitAt k g (2 : Fin 3) (legPair k g 3 1 2 t) = 0 :=
      (tensorPowerMap_legPair k g _ 1 2 t (s := {1}) (s' := ∅) (by decide) (by decide)).trans
        (by rw [Finset.sum_singleton, Finset.sum_empty])
    change eval Φ _ (counitAt k g (2 : Fin 3) (legPair k g 3 1 2 t)) = 1
    rw [h]
    exact hΦ.eval_left _

/-- The pentagon relation for the value `Φ(t₁₂, t₂₃)` of a Drinfeld associator, for a symmetric
invariant tensor `t`. -/
theorem IsDrinfeldAssociator.pentagon_eval_legPair (hΦ : IsDrinfeldAssociator μ Φ)
    {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom
          (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) *
        PowerSeries.map (comulAt k g 1).toRingHom
          (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) =
      PowerSeries.map (comulAt k g 2).toRingHom
          (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) *
        PowerSeries.map (comulAt k g 0).toRingHom
          (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) := by
  obtain ⟨hsym, hinv⟩ := ht
  have c1a : comulAt k g (1 : Fin 3) (legPair k g 3 0 1 t) =
      legPair k g 4 0 1 t + legPair k g 4 0 2 t :=
    (tensorPowerMap_legPair k g _ 0 1 t (s := {0}) (s' := {1, 2}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_pair (by decide)])
  have c1b : comulAt k g (1 : Fin 3) (legPair k g 3 1 2 t) =
      legPair k g 4 1 3 t + legPair k g 4 2 3 t :=
    (tensorPowerMap_legPair k g _ 1 2 t (s := {1, 2}) (s' := {3}) (by decide) (by decide)).trans
      (by rw [Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton])
  have c2a : comulAt k g (2 : Fin 3) (legPair k g 3 0 1 t) = legPair k g 4 0 1 t :=
    (tensorPowerMap_legPair k g _ 0 1 t (s := {0}) (s' := {1}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton])
  have c2b : comulAt k g (2 : Fin 3) (legPair k g 3 1 2 t) =
      legPair k g 4 1 2 t + legPair k g 4 1 3 t :=
    (tensorPowerMap_legPair k g _ 1 2 t (s := {1}) (s' := {2, 3}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_pair (by decide)])
  have c0a : comulAt k g (0 : Fin 3) (legPair k g 3 0 1 t) =
      legPair k g 4 0 2 t + legPair k g 4 1 2 t :=
    (tensorPowerMap_legPair k g _ 0 1 t (s := {0, 1}) (s' := {2}) (by decide) (by decide)).trans
      (by rw [Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton])
  have c0b : comulAt k g (0 : Fin 3) (legPair k g 3 1 2 t) = legPair k g 4 2 3 t :=
    (tensorPowerMap_legPair k g _ 1 2 t (s := {2}) (s' := {3}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton])
  rw [map_eval, map_eval, map_eval, map_eval, map_eval, legs_apply_legPair, legs_apply_legPair,
    legs_apply_legPair, legs_apply_legPair, c1a, c1b, c2a, c2b, c0a, c0b]
  exact hΦ.eval_pentagon (fun i j : Fin 4 => legPair k g 4 i j t)
    (fun i j => legPair_symm k g hsym i j)
    (fun i j l hij hil hjl => (commute_legPair_add k g hinv hij hil hjl t).eq)
    (fun i j l m _ _ hil him hjl hjm => (commute_legPair_legPair k g hil him hjl hjm t t).eq)

/-- The hexagon relation for the value `Φ(t₁₂, t₂₃)` of a Drinfeld associator with parameter `1`
and `R = exp(ℏ t / 2)`, for a symmetric invariant tensor `t`. -/
theorem IsDrinfeldAssociator.hexagon_eval_legPair (hΦ : IsDrinfeldAssociator (1 : k) Φ)
    {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) *
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) *
        eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  obtain ⟨hsym, hinv⟩ := ht
  have p1 : tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
      (legPair k g 3 0 1 t) = legPair k g 3 1 2 t :=
    (tensorPowerMap_legPair k g _ 0 1 t (s := {1}) (s' := {2}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton])
  have p2 : tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
      (legPair k g 3 1 2 t) = legPair k g 3 0 2 t :=
    (tensorPowerMap_legPair k g _ 1 2 t (s := {2}) (s' := {0}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton, legPair_symm k g hsym 2 0])
  have q1 : tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
      (legPair k g 3 0 1 t) = legPair k g 3 0 1 t :=
    (tensorPowerMap_legPair k g _ 0 1 t (s := {1}) (s' := {0}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton, legPair_symm k g hsym 1 0])
  have q2 : tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
      (legPair k g 3 1 2 t) = legPair k g 3 0 2 t :=
    (tensorPowerMap_legPair k g _ 1 2 t (s := {0}) (s' := {2}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton])
  -- the sum `t₁₂ + t₂₃ + t₁₃` commutes with its three terms
  have r1 : Commute (legPair k g 3 0 1 t) (legPair k g 3 0 2 t + legPair k g 3 1 2 t) :=
    commute_legPair_add k g hinv (by decide) (by decide) (by decide) t
  have r2 : Commute (legPair k g 3 1 2 t) (legPair k g 3 0 1 t + legPair k g 3 0 2 t) := by
    have h := commute_legPair_add k g hinv (i := (1 : Fin 3)) (j := 2) (l := 0) (by decide)
      (by decide) (by decide) t
    rwa [legPair_symm k g hsym 1 0, legPair_symm k g hsym 2 0] at h
  have r3 : Commute (legPair k g 3 0 2 t) (legPair k g 3 0 1 t + legPair k g 3 1 2 t) := by
    have h := commute_legPair_add k g hinv (i := (0 : Fin 3)) (j := 2) (l := 1) (by decide)
      (by decide) (by decide) t
    rwa [legPair_symm k g hsym 2 1] at h
  have hA : Commute (legPair k g 3 0 1 t + legPair k g 3 1 2 t + legPair k g 3 0 2 t)
      (legPair k g 3 0 1 t) := by
    have e : legPair k g 3 0 1 t + legPair k g 3 1 2 t + legPair k g 3 0 2 t =
        legPair k g 3 0 1 t + (legPair k g 3 0 2 t + legPair k g 3 1 2 t) := by abel
    rw [e]
    exact (Commute.refl _).add_left r1.symm
  have hB : Commute (legPair k g 3 0 1 t + legPair k g 3 1 2 t + legPair k g 3 0 2 t)
      (legPair k g 3 1 2 t) := by
    have e : legPair k g 3 0 1 t + legPair k g 3 1 2 t + legPair k g 3 0 2 t =
        legPair k g 3 1 2 t + (legPair k g 3 0 1 t + legPair k g 3 0 2 t) := by abel
    rw [e]
    exact (Commute.refl _).add_left r2.symm
  have hC : Commute (legPair k g 3 0 1 t + legPair k g 3 1 2 t + legPair k g 3 0 2 t)
      (legPair k g 3 0 2 t) := by
    have e : legPair k g 3 0 1 t + legPair k g 3 1 2 t + legPair k g 3 0 2 t =
        legPair k g 3 0 2 t + (legPair k g 3 0 1 t + legPair k g 3 1 2 t) := by abel
    rw [e]
    exact (Commute.refl _).add_left r3.symm
  rw [map_eval, map_eval, p1, p2, q1, q2, map_legs_expHalf, map_legs_expHalf,
    expHalf_eq_halfExp, PowerSeries.map_halfExp, comulAt_one_apply_legPair]
  exact hΦ.eval_hexagon _ _ _ hA hB hC

/-- **A Drinfeld associator with parameter `1` gives an associator of a Lie algebra with an
invariant tensor.**  For a Drinfeld associator `Φ(A, B)` with parameter `1` over a commutative
`ℚ`-algebra `k` and a symmetric invariant tensor `t` of a Lie algebra `g` over `k`, the series
`Φ(t₁₂, t₂₃)` satisfies the axioms of an associator of `(g, t)`. -/
theorem IsDrinfeldAssociator.isAlgAssociator_eval {k : Type u} [CommRing k] [Algebra ℚ k]
    {g : Type v} [LieRing g] [LieAlgebra k g]
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) {t : g ⊗[k] g}
    (ht : LieAlgebra.IsSymmInvariantTensor k t) :
    LieAlgebra.IsAlgAssociator k g t (Associator.eval Φ
      (UniversalEnvelopingAlgebra.legPair k g 3 0 1 t)
      (UniversalEnvelopingAlgebra.legPair k g 3 1 2 t)) where
  invariant := coeff_eval_mem Φ (invariants k g 3) (legPair_mem_invariants k g 3 0 1 ht.2)
    (legPair_mem_invariants k g 3 1 2 ht.2)
  coeff_zero := hΦ.coeff_zero_eval _ _
  counit := hΦ.counitAt_eval_legPair t
  mul_swap := by
    rw [map_swap_eval_legPair Φ ht.1]
    exact hΦ.eval_swap_mul _ _
  swap_mul := by
    rw [map_swap_eval_legPair Φ ht.1]
    exact hΦ.eval_swap_mul _ _
  pentagon := hΦ.pentagon_eval_legPair ht
  hexagon := hΦ.hexagon_eval_legPair ht

end LieAlgebra

end Associator
