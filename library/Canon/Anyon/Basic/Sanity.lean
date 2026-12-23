/-
Tests for the pentagon and hexagon equations and for the Ising data.
-/
import Canon.Anyon.Basic
import Canon.Anyon.Witnesses.Semion
import Canon.Lemmas.Anyon.Congr
import Canon.Lemmas.Anyon.FSymbol
import Canon.Lemmas.Anyon.Fibonacci
import Canon.Lemmas.Anyon.Gauge
import Canon.Lemmas.Anyon.Pointed
import Canon.Lemmas.Anyon.Ising.Sixteen
import Canon.Lemmas.Anyon.Ising.Solution
import Mathlib.Data.Fintype.Perm

/-!
# Tests for the pentagon and hexagon equations and for the Ising data

* For the fusion rules of a finite group the pentagon equation is the 3-cocycle equation
  (Kitaev's Eq. (183)); the semion cocycle on the group of order two satisfies it, and the
  hexagon equations then force the exchange of two semions to be `±i`. A group that is not
  commutative admits no braiding, and on a commutative group with trivial associativity
  relations the braidings are the bicharacters.
* Exchanges are invertible: R-symbols that vanish at an allowed vertex are no braiding, and the
  exchange with the vacuum is trivial. For exchange scalars of absolute value `1` the hexagon
  equations take the source's form for unitary exchanges.
* The Ising F-symbols satisfy the pentagon equation exactly for `κ² = 1`. For arbitrary
  R-symbols the hexagon equations are Kitaev's relations (89), (90), and for the R-symbols
  `kitaevR θ α κ` they hold exactly when `θ² = κ e^{iαπ/4}`, that is, for the data of Kitaev's
  Eq. (96) indexed by the odd integers; then `(R^{σσ}_1 + R^{σσ}_ε) / √2 = θ`, Eq. (95).
* The Fibonacci anyons, with the golden ratio in their associativity relations, satisfy the
  pentagon and hexagon equations.
* The pentagon and hexagon equations only read admissible entries of the F- and R-symbols, and
  are invariant under changes of the basis vectors of the fusion spaces.
* The Ising sectors, their fusion rules and the values of the F- and R-symbols are those of
  Kitaev's Table 1.
-/

namespace Anyon

open Complex Real ComplexConjugate

/-! ### The pentagon equation -/

/-- For the fusion rules of a finite group and F-symbols given by a function `f` of the three
upper labels, the pentagon equation is the 3-cocycle equation. -/
theorem pentagon_group_iff_cocycle {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (f : G → G → G → ℂ) :
    Pentagon (fun a b c : G => a * b = c) (fun a b c _ _ _ => f a b c) ↔
      ∀ x y z w : G, f (x * y) z w * f x y (z * w) = f x y z * f x (y * z) w * f y z w :=
  pentagon_group_iff f

/-- The fusion rules of a finite group with trivial associativity relations satisfy the pentagon
equation. -/
theorem pentagon_group_trivial {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Pentagon (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) :=
  pentagon_group_one

/-- The semion F-symbols on the group of order two satisfy the pentagon equation. -/
theorem pentagon_semion : Pentagon (fun a b c : ℤˣ => a * b = c) semionF :=
  pentagon_semionF

/-- With `f(-1,-1,-1) = i` instead of `-1` the pentagon equation fails. -/
theorem not_pentagon_semion_imaginary :
    ¬ Pentagon (fun a b c : ℤˣ => a * b = c)
      (fun a b c _ _ _ => if a = -1 ∧ b = -1 ∧ c = -1 then I else 1) :=
  not_pentagon_semion_I

/-- The Ising F-symbols satisfy the pentagon equation if and only if `κ² = 1`. -/
theorem pentagon_ising_iff (κ : ℂ) : Pentagon Ising.fusion (Ising.kitaevF κ) ↔ κ ^ 2 = 1 :=
  Ising.pentagon_kitaevF_iff κ

/-- The Ising F-symbols with `κ = 1` satisfy the pentagon equation. -/
theorem pentagon_ising_one : Pentagon Ising.fusion (Ising.kitaevF 1) :=
  Ising.pentagon_kitaevF (by norm_num)

/-- The Ising F-symbols with `κ = -1` satisfy the pentagon equation. -/
theorem pentagon_ising_neg_one : Pentagon Ising.fusion (Ising.kitaevF (-1)) :=
  Ising.pentagon_kitaevF (by norm_num)

/-- The Ising F-symbols with `κ = 2` violate the pentagon equation. -/
theorem not_pentagon_ising_two : ¬ Pentagon Ising.fusion (Ising.kitaevF 2) := by
  rw [Ising.pentagon_kitaevF_iff]
  norm_num

/-- The Fibonacci anyons, with labels `false` (the vacuum) and `true` (the particle `τ`):
`τ × τ = 1 + τ`, and the F-move of `τ τ τ` with total charge `τ` is the matrix
`[[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` in the inner labels `1`, `τ`, where `φ` is the golden ratio.
These F-symbols satisfy the pentagon equation. -/
theorem pentagon_fibonacci :
    (∀ c, fibN true true c) ∧
      fibF true true true true false false = (Real.goldenRatio : ℂ)⁻¹ ∧
      fibF true true true true false true = ((√Real.goldenRatio : ℝ) : ℂ)⁻¹ ∧
      fibF true true true true true false = ((√Real.goldenRatio : ℝ) : ℂ)⁻¹ ∧
      fibF true true true true true true = -(Real.goldenRatio : ℂ)⁻¹ ∧
      Pentagon fibN fibF :=
  ⟨fibN_ττ, fibF_ττττ.1, fibF_ττττ.2.1, fibF_ττττ.2.2.1, fibF_ττττ.2.2.2, pentagon_fibF⟩

/-- With trivial associativity relations the fusion rules of the Fibonacci anyons violate the
pentagon equation. -/
theorem not_pentagon_fibonacci_trivial :
    ¬ Pentagon fibN (fun a b c u e f =>
      if fibN a b e ∧ fibN e c u ∧ fibN b c f ∧ fibN a f u then (1 : ℂ) else 0) :=
  not_pentagon_fibN_one

/-- The pentagon equation only reads the admissible entries of the F-symbols. -/
theorem pentagon_iff_of_admissible {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F F' : M → M → M → M → M → M → ℂ}
    (hF : ∀ a b c u e f, N a b e → N e c u → N b c f → N a f u →
      F a b c u e f = F' a b c u e f) :
    Pentagon N F ↔ Pentagon N F' :=
  pentagon_congr hF

/-- The pentagon equation does not read the inadmissible entries: the Ising F-symbols with the
value `1` in place of `0` at the inadmissible entries still satisfy it. -/
theorem pentagon_ising_junk :
    Pentagon Ising.fusion (fun a b c u e f =>
      if Ising.fusion a b e ∧ Ising.fusion e c u ∧ Ising.fusion b c f ∧ Ising.fusion a f u then
        Ising.kitaevF 1 a b c u e f else 1) :=
  (pentagon_congr fun a b c u e f h1 h2 h3 h4 => by rw [if_pos ⟨h1, h2, h3, h4⟩]).1
    pentagon_ising_one

/-- The pentagon equation is invariant under a change of the basis vectors of the fusion
spaces: if the vector of `a b → c` is multiplied by `g a b c ≠ 0`, the F-symbols are multiplied
by `g a b e * g e c u / (g b c f * g a f u)`. -/
theorem pentagon_gauge {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F : M → M → M → M → M → M → ℂ} {g : M → M → M → ℂ}
    (hg : ∀ a b c, N a b c → g a b c ≠ 0) :
    Pentagon N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) ↔
      Pentagon N F :=
  pentagon_gauge_iff hg

/-- For F-symbols that vanish at the inadmissible entries, the pentagon equation is the
unconditional pentagon equation `FSymbol.Pentagon` of `Canon.Lemmas.FSymbol`, an equation
between all nine labels without conditions. -/
theorem pentagon_iff_fSymbol {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F : M → M → M → M → M → M → ℂ}
    (hF : ∀ a b c u e f, F a b c u e f ≠ 0 → N a b e ∧ N e c u ∧ N b c f ∧ N a f u) :
    (Pentagon N F ↔ FSymbol.Pentagon F) ∧
      (FSymbol.Pentagon F ↔ ∀ s t u w v x y q p : M,
        F x u w v y q * F s t q v x p = ∑ r : M, F s t u y x r * F s r w v y p * F t u w p r q) :=
  ⟨pentagon_iff_fSymbol_pentagon hF, Iff.rfl⟩

/-! ### The hexagon equations -/

/-- For the fusion rules of a finite commutative group, F-symbols given by `f` and R-symbols
given by `c`, the hexagon equations say that `c` has no zeros and satisfies two equations
with `f`. -/
theorem hexagon_commGroup_iff_cocycle {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (f : G → G → G → ℂ) (c : G → G → ℂ) :
    Hexagon (fun a b c : G => a * b = c) (fun a b c _ _ _ => f a b c) (fun a b _ => c a b) ↔
      (∀ x y : G, c x y ≠ 0) ∧
      (∀ x y z : G, c x z * f y x z * c x y = f y z x * c x (y * z) * f x y z) ∧
      (∀ x y z : G, (c z x)⁻¹ * f y x z * (c y x)⁻¹ = f y z x * (c (y * z) x)⁻¹ * f x y z) :=
  hexagon_commGroup_iff f c

/-- On a finite commutative group with trivial associativity relations, the hexagon equations
say that the exchange is a bicharacter: it has no zeros and is multiplicative in each
argument. -/
theorem hexagon_commGroup_trivial_iff_bicharacter {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (c : G → G → ℂ) :
    Hexagon (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) (fun a b _ => c a b) ↔
      (∀ x y : G, c x y ≠ 0) ∧ (∀ x y z : G, c x (y * z) = c x y * c x z) ∧
        ∀ x y z : G, c (x * y) z = c x z * c y z := by
  rw [hexagon_commGroup_iff (fun _ _ _ => (1 : ℂ)) c]
  refine and_congr_right fun h0 => and_congr ?_ ?_
  · exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
      ⟨fun e => by linear_combination -e, fun e => by linear_combination -e⟩
  · constructor
    · intro e x y z
      have := e z x y
      rw [mul_one, one_mul, mul_one, ← mul_inv, inv_inj] at this
      rw [← this, mul_comm]
    · intro e x y z
      rw [mul_one, one_mul, mul_one, ← mul_inv, inv_inj, e, mul_comm]

/-- A finite group whose fusion rules admit a braiding is commutative. -/
theorem commute_of_hexagon_group {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {F : G → G → G → G → G → G → ℂ} {R : G → G → G → ℂ}
    (h : Hexagon (fun a b c : G => a * b = c) F R) (x y : G) :
    x * y = y * x :=
  mul_comm_of_hexagon_group h x y

/-- Braiding with the vacuum is trivial (Kitaev's Eq. (210)): for the fusion rules of a finite
group with trivial associativity relations, R-symbols that satisfy the hexagon equations are
`1` on the exchanges with the vacuum. -/
theorem hexagon_group_vacuum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {R : G → G → G → ℂ}
    (h : Hexagon (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) R) (x : G) :
    R x 1 x = 1 ∧ R 1 x x = 1 :=
  vacuum_of_hexagon_group_one h x

/-- Braiding with the vacuum is trivial (Kitaev's Eq. (210)) in every theory: when the vacuum
`one` is a unit of the fusion rules and every F-move on a tree with a vacuum leg is trivial,
R-symbols that satisfy the hexagon equations are `1` on the exchanges of a label `a` with the
vacuum. -/
theorem hexagon_vacuum {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
    {one : M} (hl : ∀ b c, N one b c ↔ c = b) (hr : ∀ a c, N a one c ↔ c = a)
    (hF : ∀ x w u, N x w u → F x one w u x w = 1 ∧ F one x w u x u = 1 ∧ F x w one u u w = 1)
    (h : Hexagon N F R) (a : M) :
    R a one a = 1 ∧ R one a a = 1 := by
  have hl' : N one a a := (hl a a).2 rfl
  have hr' : N a one a := (hr a a).2 rfl
  have h11 : N one one one := (hl one one).2 rfl
  have ha : R a one a ≠ 0 ∧ R one a a ≠ 0 := ⟨(h.1 a one a hr').2, (h.1 one a a hl').2⟩
  have f1 : F one a one a a a = 1 := (hF a one a hr').2.1
  have f2 : F one one a a one a = 1 := (hF one a a hl').2.1
  have f3 : F a one one a a one = 1 := (hF a one a hr').1
  have e1 := h.2.1 a one one a a a hr' hr' hl' hl'
  have e2 := h.2.2 a one one a a a hr' hr' hl' hl'
  rw [Finset.sum_eq_single one
    (fun r _ hne => if_neg fun hh => hne ((hl one r).1 hh.1))
    (fun hne => absurd (Finset.mem_univ one) hne), if_pos ⟨h11, hr'⟩, f1, f2, f3] at e1 e2
  constructor
  · exact mul_left_cancel₀ ha.1 (by linear_combination e1)
  · have h0 : (R one a a)⁻¹ ≠ 0 := inv_ne_zero ha.2
    have : (R one a a)⁻¹ = 1 := mul_left_cancel₀ h0 (by linear_combination e2)
    exact inv_eq_one.1 this

/-- On the group of order two with trivial associativity relations, the exchange that is `-1`
when the vacuum passes the nontrivial particle and `1` otherwise violates the hexagon equations,
although it is multiplicative in its second argument. -/
theorem not_hexagon_vacuum_exchange :
    ¬ Hexagon (fun a b c : ℤˣ => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ))
      (fun a b _ => if a = 1 ∧ b = -1 then -1 else 1) := by
  intro h
  have e := (vacuum_of_hexagon_group_one h (-1)).2
  norm_num at e

/-- The symmetric group on three letters admits no braiding, whatever the associativity
relations. -/
theorem not_hexagon_perm_three (F : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → ℂ)
    (R : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → ℂ) :
    ¬ Hexagon (fun a b c : Equiv.Perm (Fin 3) => a * b = c) F R := by
  intro h
  have e := mul_comm_of_hexagon_group h (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert e
  decide

/-- Exchanges are invertible: R-symbols that vanish at an allowed vertex do not satisfy the
hexagon equations. -/
theorem not_hexagon_of_eq_zero {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
    {a b c : M} (hN : N a b c) (hR : R a b c = 0) : ¬ Hexagon N F R :=
  fun h => (h.1 a b c hN).2 hR

/-- The R-symbols that vanish identically are no braiding of the Ising sectors, although both
sides of each of the two equations then vanish. -/
theorem not_hexagon_ising_zero (κ : ℂ) :
    ¬ Hexagon Ising.fusion (Ising.kitaevF κ) (fun _ _ _ => 0) :=
  not_hexagon_of_eq_zero (a := Ising.one) (b := Ising.one) (c := Ising.one) (by decide) rfl

/-- The hexagon equations for unitary exchanges: when every exchange scalar of an allowed vertex
has absolute value `1`, the hexagon equations hold if and only if the fusion rules are symmetric,
the first equation holds, and the second equation holds with the conjugate of each exchange
scalar as its inverse. -/
theorem hexagon_iff_of_norm_eq_one {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
    (hR : ∀ a b c, N a b c → ‖R a b c‖ = 1) :
    Hexagon N F R ↔ (∀ a b c, N a b c → N b a c) ∧
      (∀ x y z u p q : M, N x y p → N p z u → N z x q → N y q u →
        R x z q * F y x z u p q * R x y p =
          ∑ r : M, if N y z r ∧ N x r u then F y z x u r q * R x r u * F x y z u p r else 0) ∧
      (∀ x y z u p q : M, N x y p → N p z u → N z x q → N y q u →
        conj (R z x q) * F y x z u p q * conj (R y x p) =
          ∑ r : M, if N y z r ∧ N x r u then
            F y z x u r q * conj (R r x u) * F x y z u p r else 0) := by
  have hinv : ∀ a b c, N a b c → (R a b c)⁻¹ = conj (R a b c) := fun a b c h =>
    Complex.inv_eq_conj (hR a b c h)
  have h0 : ∀ a b c, N a b c → R a b c ≠ 0 := fun a b c h e => by
    have := hR a b c h
    rw [e, norm_zero] at this
    exact zero_ne_one this
  constructor
  · rintro ⟨k0, k1, k2⟩
    have hs : ∀ a b c, N a b c → N b a c := fun a b c h => (k0 a b c h).1
    refine ⟨hs, k1, fun x y z u p q a1 a2 a3 a4 => ?_⟩
    rw [← hinv _ _ _ a3, ← hinv _ _ _ (hs _ _ _ a1), k2 x y z u p q a1 a2 a3 a4]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · rw [hinv _ _ _ (hs _ _ _ hr.2)]
    · rfl
  · rintro ⟨hs, k1, k2⟩
    refine ⟨fun a b c h => ⟨hs a b c h, h0 a b c h⟩, k1, fun x y z u p q a1 a2 a3 a4 => ?_⟩
    rw [hinv _ _ _ a3, hinv _ _ _ (hs _ _ _ a1), k2 x y z u p q a1 a2 a3 a4]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · rw [hinv _ _ _ (hs _ _ _ hr.2)]
    · rfl

/-- For the semion F-symbols the hexagon equations hold exactly when the exchange `s` of two
semions satisfies `s² = -1`. -/
theorem hexagon_semion_iff (s : ℂ) :
    Hexagon (fun a b c : ℤˣ => a * b = c) semionF (semionR s) ↔ s ^ 2 = -1 :=
  hexagon_semionF_iff s

/-- The semion F-symbols with exchange `i` satisfy the hexagon equations. -/
theorem hexagon_semion_I : Hexagon (fun a b c : ℤˣ => a * b = c) semionF (semionR I) :=
  (hexagon_semionF_iff I).2 (by simp)

/-- The semion F-symbols with exchange `1` violate the hexagon equations. -/
theorem not_hexagon_semion_one :
    ¬ Hexagon (fun a b c : ℤˣ => a * b = c) semionF (semionR 1) := by
  rw [hexagon_semionF_iff]
  norm_num

/-- For the group of order two with trivial associativity relations the hexagon equations hold
exactly when the exchange `s` of two nontrivial particles satisfies `s² = 1`. -/
theorem hexagon_boson_fermion_iff (s : ℂ) :
    Hexagon (fun a b c : ℤˣ => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) (semionR s) ↔
      s ^ 2 = 1 :=
  hexagon_units_one_iff s

/-- Two particles `τ` of the Fibonacci anyons are exchanged with `R^{ττ}_1 = e^{-4πi/5}` and
`R^{ττ}_τ = e^{3πi/5}`; with these R-symbols the F-symbols of the Fibonacci anyons satisfy the
hexagon equations. -/
theorem hexagon_fibonacci :
    fibR true true false = cexp (-(4 * π * I / 5)) ∧ fibR true true true = cexp (3 * π * I / 5) ∧
      Hexagon fibN fibF fibR :=
  ⟨fibR_ττ.1, fibR_ττ.2, hexagon_fibF⟩

/-- For the Ising F-symbols with `κ² = 1` and arbitrary R-symbols with trivial exchange with
the vacuum, the two hexagon equations are Kitaev's relations (89), (90), written out in
`braidingRelations_ising_iff`, for the counterclockwise exchanges `R^{ab}_c` and for the
clockwise exchanges `(R^{ba}_c)⁻¹`. -/
theorem hexagon_ising_iff_relations {κ : ℂ} (hκ : κ ^ 2 = 1)
    {R : Ising → Ising → Ising → ℂ} (hR1 : ∀ b, R .one b b = 1) (hR2 : ∀ a, R a .one a = 1) :
    Hexagon Ising.fusion (Ising.kitaevF κ) R ↔
      Ising.BraidingRelations κ R ∧ Ising.BraidingRelations κ fun a b c => (R b a c)⁻¹ :=
  Ising.hexagon_kitaevF_iff hκ hR1 hR2

/-- Kitaev's relations (89), (90) between the exchange scalars of the Ising sectors, written
out: the four equations (89) that come from the F-matrix of three vortices, and the six
equations (90). -/
theorem braidingRelations_ising_iff (κ : ℂ) (R : Ising → Ising → Ising → ℂ) :
    Ising.BraidingRelations κ R ↔
      (1 + R .σ .ε .σ = κ * √2 * R .σ .σ .one ^ 2 ∧
          1 - R .σ .ε .σ = κ * √2 * (R .σ .σ .one * R .σ .σ .ε) ∧
          1 + R .σ .ε .σ = -(κ * √2 * R .σ .σ .ε ^ 2) ∧
          R .ε .ε .one ^ 2 = 1) ∧
        R .σ .ε .σ * R .σ .σ .ε = R .σ .σ .one ∧
        R .ε .σ .σ ^ 2 = R .ε .ε .one ∧
        R .σ .ε .σ * R .σ .σ .one = -R .σ .σ .ε ∧
        -(R .ε .σ .σ ^ 2) = 1 ∧
        R .ε .ε .one = -1 ∧
        -(R .σ .ε .σ ^ 2) = 1 :=
  Iff.rfl

/-- The Ising F-symbols `kitaevF κ` and R-symbols `kitaevR θ α κ` with signs `α`, `κ` satisfy
the hexagon equations if and only if `θ² = κ e^{iαπ/4}`. -/
theorem hexagon_ising_iff {θ α κ : ℂ} (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1) :
    Hexagon Ising.fusion (Ising.kitaevF κ) (Ising.kitaevR θ α κ) ↔
      θ ^ 2 = κ * cexp (I * α * π / 4) := by
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  rw [← Ising.pentagon_hexagon_iff hα hκ]
  exact (and_iff_right (Ising.pentagon_kitaevF hκ2)).symm

/-- Kitaev's general solution (91), (92) of the braiding relations: for the Ising F-symbols with
a sign `κ`, R-symbols with trivial exchange with the vacuum satisfy the hexagon equations if and
only if they agree on all admissible triples with `kitaevR θ α κ` for a sign `α` and a number
`θ` with `θ² = κ e^{iαπ/4}`. -/
theorem hexagon_ising_iff_exists {κ : ℂ} (hκ : κ = 1 ∨ κ = -1)
    {R : Ising → Ising → Ising → ℂ} (hR1 : ∀ b, R .one b b = 1) (hR2 : ∀ a, R a .one a = 1) :
    Hexagon Ising.fusion (Ising.kitaevF κ) R ↔
      ∃ θ α : ℂ, (α = 1 ∨ α = -1) ∧ θ ^ 2 = κ * cexp (I * α * π / 4) ∧
        ∀ a b c, Ising.fusion a b c → R a b c = Ising.kitaevR θ α κ a b c := by
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  rw [Ising.hexagon_kitaevF_iff_exists hκ2 hR1 hR2]
  constructor
  · rintro ⟨θ, α, hα, hθ, hR⟩
    have hα' := Ising.eq_one_or_eq_neg_one_of_sq_eq hα
    exact ⟨θ, α, hα', by rw [Ising.cexp_quarter hα', ← mul_div_assoc]; exact hθ, hR⟩
  · rintro ⟨θ, α, hα, hθ, hR⟩
    refine ⟨θ, α, by rcases hα with rfl | rfl <;> norm_num, ?_, hR⟩
    rw [hθ, Ising.cexp_quarter hα, ← mul_div_assoc]

/-- The Ising data with `θ = e^{iπ/8}`, `α = 1`, `κ = 1` satisfy the hexagon equations. -/
theorem hexagon_ising_example :
    Hexagon Ising.fusion (Ising.kitaevF 1) (Ising.kitaevR (cexp (I * π / 8)) 1 1) := by
  refine (hexagon_ising_iff (Or.inl rfl) (Or.inl rfl)).2 ?_
  rw [← Complex.exp_nat_mul, one_mul]
  congr 1
  push_cast
  ring

/-- The Ising data with `θ = 1`, `α = 1`, `κ = 1` violate the hexagon equations. -/
theorem not_hexagon_ising_one :
    ¬ Hexagon Ising.fusion (Ising.kitaevF 1) (Ising.kitaevR 1 1 1) := by
  rw [hexagon_ising_iff (Or.inl rfl) (Or.inl rfl), Ising.cexp_quarter (Or.inl rfl)]
  intro h
  have hs := Ising.sqrt_two_mul_self
  have h0 := Ising.sqrt_two_ne_zero
  have hI := I_mul_I
  grind

/-- Kitaev's Eq. (96): for signs `α`, `κ` the Ising data satisfy the hexagon equations if and
only if `θ = e^{iπν/8}`, `α = (-1)^((ν-1)/2)` and `κ = (-1)^((ν²-1)/8)` for an odd integer `ν`;
so the odd integers represent all eight cases of table (93). -/
theorem hexagon_ising_iff_exists_odd {θ α κ : ℂ} (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1) :
    Hexagon Ising.fusion (Ising.kitaevF κ) (Ising.kitaevR θ α κ) ↔
      ∃ ν : ℤ, Odd ν ∧ θ = cexp (I * π * ν / 8) ∧ α = (-1) ^ ((ν - 1) / 2) ∧
        κ = (-1) ^ ((ν ^ 2 - 1) / 8) := by
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  rw [← Ising.mem_solutions_iff_exists, Ising.mem_solutions_iff,
    ← Ising.pentagon_hexagon_iff hα hκ]
  exact ⟨fun h => ⟨hα, hκ, Ising.pentagon_kitaevF hκ2, h⟩, fun h => h.2.2.2⟩

/-- The Ising data of Eq. (96) for `ν = 3`, that is `θ = e^{3iπ/8}`, `α = -1`, `κ = -1`, satisfy
the hexagon equations. -/
theorem hexagon_ising_three :
    Hexagon Ising.fusion (Ising.kitaevF (-1)) (Ising.kitaevR (cexp (I * π * 3 / 8)) (-1) (-1)) :=
  (hexagon_ising_iff_exists_odd (Or.inr rfl) (Or.inr rfl)).2
    ⟨3, by decide, by norm_num, by norm_num, by norm_num⟩

/-- The hexagon equations are invariant under a change of the basis vectors of the fusion
spaces: if the vector of `a b → c` is multiplied by `g a b c ≠ 0`, the F-symbols are multiplied
by `g a b e * g e c u / (g b c f * g a f u)` and the R-symbols by `g a b c / g b a c`. -/
theorem hexagon_gauge {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
    {g : M → M → M → ℂ} (hg : ∀ a b c, N a b c → g a b c ≠ 0) :
    Hexagon N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f)
        (fun a b c => g a b c * (g b a c)⁻¹ * R a b c) ↔
      Hexagon N F R :=
  hexagon_gauge_iff hg

/-- For commutative fusion rules and F- and R-symbols that vanish at the inadmissible entries,
the first hexagon equation is the unconditional equation `FSymbol.HexagonForward` of
`Canon.Lemmas.FSymbol`, an equation between all six labels without conditions. -/
theorem hexagon_fst_iff_fSymbol {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ}
    (hN : ∀ a b c, N a b c → N b a c)
    (hF : ∀ a b c u e f, F a b c u e f ≠ 0 → N a b e ∧ N e c u ∧ N b c f ∧ N a f u)
    (hR : ∀ a b c, R a b c ≠ 0 → N a b c) (h : Hexagon N F R) :
    FSymbol.HexagonForward F R ∧
      (FSymbol.HexagonForward F R ↔ ∀ s t u v x z : M,
        ∑ y : M, F s t u v x y * R s y v * F t u s v y z = R s t x * F t s u v x z * R s u z) :=
  ⟨(hexagon_fst_iff_fSymbol_hexagonForward hN hF hR).1 (hexagon_iff_ite.1 h).2.1, Iff.rfl⟩

/-- The hexagon equations only read the admissible entries of the F- and R-symbols. -/
theorem hexagon_iff_of_admissible {M : Type*} [Fintype M] {N : M → M → M → Prop}
    [∀ a b c, Decidable (N a b c)] {F F' : M → M → M → M → M → M → ℂ} {R R' : M → M → M → ℂ}
    (hF : ∀ a b c u e f, N a b e → N e c u → N b c f → N a f u →
      F a b c u e f = F' a b c u e f)
    (hR : ∀ a b c, N a b c → R a b c = R' a b c) :
    Hexagon N F R ↔ Hexagon N F' R' :=
  hexagon_congr hF hR

namespace Ising

/-! ### The Ising sectors -/

/-- There are exactly three Ising sectors. -/
theorem card_ising : Fintype.card Ising = 3 :=
  rfl

/-- Every Ising sector is the vacuum, the fermion or the vortex. -/
theorem eq_one_or_eq_ε_or_eq_σ (a : Ising) : a = one ∨ a = ε ∨ a = σ := by
  cases a <;> simp

/-! ### The fusion rules -/

/-- Fusion with the vacuum on the left is trivial: `1 × b = b`. -/
theorem fusion_one_left (b c : Ising) : fusion one b c ↔ c = b := by
  cases b <;> cases c <;> decide

/-- Fusion with the vacuum on the right is trivial: `a × 1 = a`. -/
theorem fusion_one_right (a c : Ising) : fusion a one c ↔ c = a := by
  cases a <;> cases c <;> decide

/-- The fusion rules are commutative. -/
theorem fusion_comm (a b c : Ising) : fusion a b c ↔ fusion b a c := by
  cases a <;> cases b <;> cases c <;> decide

/-- The fusion rules are associative: the number of inner labels `e` of the trees `(a b) c`
with total charge `u` equals the number of inner labels `f` of the trees `a (b c)`. -/
theorem fusion_assoc (a b c u : Ising) :
    (Finset.univ.filter fun e => fusion a b e ∧ fusion e c u).card =
      (Finset.univ.filter fun f => fusion b c f ∧ fusion a f u).card := by
  cases a <;> cases b <;> cases c <;> cases u <;> decide

/-- Every Ising sector is its own antiparticle: the vacuum occurs in `a × b` exactly when
`b = a`. -/
theorem fusion_one_iff (a b : Ising) : fusion a b one ↔ b = a := by
  cases a <;> cases b <;> decide

/-- The space of the two trees of `σ σ σ` with total charge `σ` is two-dimensional: the inner
label is `1` or `ε`. -/
theorem card_fusion_σσσσ :
    (Finset.univ.filter fun e => fusion σ σ e ∧ fusion e σ σ).card = 2 := by
  decide

/-! ### The quantum dimensions -/

/-- The quantum dimensions of the Ising sectors: a function `d` on the sectors is positive and
multiplicative for the fusion rules, `d a * d b` being the sum of the `d c` over the sectors `c`
occurring in `a × b`, exactly when `d 1 = d ε = 1` and `d σ = √2`. -/
theorem dimension_iff (d : Ising → ℝ) :
    ((∀ a, 0 < d a) ∧ ∀ a b, d a * d b = ∑ c, if fusion a b c then d c else 0) ↔
      d one = 1 ∧ d ε = 1 ∧ d σ = √2 := by
  constructor
  · rintro ⟨hpos, hd⟩
    have h1 := hd one one
    have h2 := hd ε ε
    have h3 := hd σ σ
    rw [sum_univ] at h1 h2 h3
    simp only [show fusion one one one from by decide, show ¬ fusion one one ε from by decide,
      show ¬ fusion one one σ from by decide, show fusion ε ε one from by decide,
      show ¬ fusion ε ε ε from by decide, show ¬ fusion ε ε σ from by decide,
      show fusion σ σ one from by decide, show fusion σ σ ε from by decide,
      show ¬ fusion σ σ σ from by decide, if_true, if_false, add_zero] at h1 h2 h3
    have e1 : d one = 1 := by
      have := hpos one
      nlinarith
    have e2 : d ε = 1 := by
      have := hpos ε
      nlinarith
    refine ⟨e1, e2, ?_⟩
    have h4 : d σ ^ 2 = 2 := by rw [sq, h3, e1, e2]; norm_num
    rw [← Real.sqrt_sq (hpos σ).le, h4]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => by cases a <;> simp [h1, h2, h3], fun a b => ?_⟩
    rw [sum_univ]
    cases a <;> cases b <;> simp [fusion, h1, h2, h3]
    norm_num

/-- The global dimension of the Ising sectors: the squares of the quantum dimensions add up
to `4`. -/
theorem sum_sq_dimension {d : Ising → ℝ} (hpos : ∀ a, 0 < d a)
    (hd : ∀ a b, d a * d b = ∑ c, if fusion a b c then d c else 0) : ∑ a, d a ^ 2 = 4 := by
  obtain ⟨h1, h2, h3⟩ := (dimension_iff d).1 ⟨hpos, hd⟩
  rw [sum_univ, h1, h2, h3, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### The F-symbols -/

/-- The F-symbol vanishes when a vertex of one of the two trees is not allowed. -/
theorem kitaevF_eq_zero (κ : ℂ) {a b c u e f : Ising}
    (h : ¬(fusion a b e ∧ fusion e c u ∧ fusion b c f ∧ fusion a f u)) :
    kitaevF κ a b c u e f = 0 := by
  simp only [kitaevF, if_neg h]

/-- Splitting off the vacuum is trivial: an admissible F-symbol with a vacuum among its three
upper labels is `1`. -/
theorem kitaevF_eq_one_of_vacuum (κ : ℂ) {a b c u e f : Ising}
    (h : fusion a b e ∧ fusion e c u ∧ fusion b c f ∧ fusion a f u)
    (h1 : a = one ∨ b = one ∨ c = one) : kitaevF κ a b c u e f = 1 := by
  cases a <;> cases b <;> cases c <;> simp at h1 <;> cases u <;> cases e <;> cases f <;>
    first | exact absurd h (by decide) | simp [kitaevF, fusion]

/-! ### The R-symbols -/

/-- The exchange with the vacuum is trivial. -/
theorem kitaevR_vacuum (θ α κ : ℂ) (a : Ising) :
    kitaevR θ α κ one a a = 1 ∧ kitaevR θ α κ a one a = 1 := by
  cases a <;> simp [kitaevR]

/-- For the Ising F-symbols, all R-symbols that satisfy the hexagon equations are `1` on the
exchanges with the vacuum, as the braiding rules `kitaevR` are. -/
theorem hexagon_kitaevF_vacuum {κ : ℂ} {R : Ising → Ising → Ising → ℂ}
    (h : Hexagon fusion (kitaevF κ) R) (a : Ising) :
    R a one a = 1 ∧ R one a a = 1 :=
  hexagon_vacuum fusion_one_left fusion_one_right (fun x w u hN =>
    ⟨kitaevF_eq_one_of_vacuum κ
        ⟨(fusion_one_right x x).2 rfl, hN, (fusion_one_left w w).2 rfl, hN⟩ (Or.inr (Or.inl rfl)),
      kitaevF_eq_one_of_vacuum κ
        ⟨(fusion_one_left x x).2 rfl, hN, hN, (fusion_one_left u u).2 rfl⟩ (Or.inl rfl),
      kitaevF_eq_one_of_vacuum κ
        ⟨hN, (fusion_one_right u u).2 rfl, (fusion_one_right w w).2 rfl, hN⟩
        (Or.inr (Or.inr rfl))⟩) h a

/-- The R-symbol vanishes on triples that the fusion rules do not allow. -/
theorem kitaevR_eq_zero (θ α κ : ℂ) {a b c : Ising} (h : ¬fusion a b c) :
    kitaevR θ α κ a b c = 0 := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact absurd (by decide) h

/-- The R-symbols are symmetric in the two exchanged labels. -/
theorem kitaevR_comm (θ α κ : ℂ) (a b c : Ising) :
    kitaevR θ α κ a b c = kitaevR θ α κ b a c := by
  cases a <;> cases b <;> cases c <;> simp [kitaevR]

/-- For a solution `θ² = κ e^{iαπ/4}` with signs `α`, `κ`, the exchanges of two vortices have
the form of Kitaev's Eq. (92): `R^{σσ}_1 = θ e^{-iαπ/4}` and `R^{σσ}_ε = θ e^{iαπ/4}`, and
`θ⁸ = -1`. -/
theorem kitaevR_σσ_of_sq_eq {θ α κ : ℂ} (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (hθ : θ ^ 2 = κ * cexp (I * α * π / 4)) :
    kitaevR θ α κ σ σ one = θ * cexp (-(I * α * π / 4)) ∧
      kitaevR θ α κ σ σ ε = θ * cexp (I * α * π / 4) ∧ θ ^ 8 = -1 := by
  have h := of_mem_solutions (mem_solutions_iff.2 ⟨hα, hκ, hθ⟩)
  exact ⟨h.2.1, h.2.2.1, h.1⟩

/-- Kitaev's Eq. (95) with `d_σ = √2`: for a solution `θ² = κ e^{iαπ/4}` with signs `α`, `κ`,
the sum of the two exchanges of a pair of vortices, divided by `√2`, is `θ`. -/
theorem kitaevR_σσ_add_div_sqrt_two {θ α κ : ℂ} (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (hθ : θ ^ 2 = κ * cexp (I * α * π / 4)) :
    (kitaevR θ α κ σ σ one + kitaevR θ α κ σ σ ε) / √2 = θ := by
  obtain ⟨-, h1, h2, -⟩ := of_mem_solutions (mem_solutions_iff.2 ⟨hα, hκ, hθ⟩)
  have hα' : -α = 1 ∨ -α = -1 := by rcases hα with rfl | rfl <;> norm_num
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  rw [h1, h2, show -(I * α * (π : ℂ) / 4) = I * (-α) * π / 4 by ring, cexp_quarter hα,
    cexp_quarter hα', div_eq_iff h0]
  field_simp
  linear_combination (-θ) * hs

/-- For a solution `θ² = κ e^{iαπ/4}` with signs `α`, `κ`, all admissible R-symbols are
phases. -/
theorem norm_kitaevR_of_sq_eq {θ α κ : ℂ} (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (hθ : θ ^ 2 = κ * cexp (I * α * π / 4)) {a b c : Ising} (h : fusion a b c) :
    ‖kitaevR θ α κ a b c‖ = 1 := by
  have hθn := norm_eq_one_of_sq_eq hα hκ hθ
  have hκn : ‖κ‖ = 1 := by rcases hκ with rfl | rfl <;> simp
  have hαn : ‖α‖ = 1 := by rcases hα with rfl | rfl <;> simp
  cases a <;> cases b <;> cases c <;>
    first | exact absurd h (by decide) | simp [kitaevR, hθn, hκn, hαn]

end Ising

end Anyon
