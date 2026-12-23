/-
Tests for the quantum dimension, the Frobenius–Schur indicator and the topological spin.
-/
import Canon.Anyon.Basic
import Canon.Anyon.Invariants
import Canon.Anyon.Witnesses.Semion
import Canon.Lemmas.Anyon.Abelian
import Canon.Lemmas.Anyon.Antiparticle
import Canon.Lemmas.Anyon.Fibonacci
import Canon.Lemmas.Anyon.Gauge
import Canon.Lemmas.Anyon.Invariants
import Canon.Lemmas.Anyon.Ising.Sixteen
import Canon.Lemmas.Anyon.Ising.Spin
import Canon.Lemmas.Anyon.MultiplicityFree
import Canon.Lemmas.Anyon.NoVacuum
import Canon.Lemmas.Anyon.Normalise
import Canon.Lemmas.Anyon.Spin
import Canon.Lemmas.Anyon.Unitary
import Canon.Lemmas.Anyon.UnitaryExchange
import Canon.Lemmas.Anyon.VacuumExchange
import Canon.Lemmas.Anyon.Vafa
import Canon.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Examples
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Tests for the quantum dimension, the Frobenius–Schur indicator and the topological spin

Unitarity of the F-symbols is checked for the Ising, Fibonacci and semion theories and is
characterised for group-like theories. The three invariants are computed for the Ising anyons,
where Kitaev finds `d_σ = √2`, `κ_σ = κ` and `θ_σ = θ`, for the Fibonacci anyons, where `d_τ` is
the golden ratio and `θ_τ = e^{4πi/5}`, for the semion theory and for group-like theories, among
them the Abelian anyons of Kitaev's Tables 2 and 3. Their general properties from Kitaev's
Appendix E are proved for every theory: the vacuum and the antiparticle of a label are unique
(Lemma E.3 and Corollary E.4), the legs of a vertex may be raised and lowered (§E.2.3),
`d_a ≥ 1` with `d_a = 1` exactly for Abelian particles, `d_ā = d_a`,
`d_a d_b = ∑_c N_{ab}^c d_c`, the absolute values of the bending amplitudes (Theorem E.6),
`u = κ_a / d_a`, `κ_a = ±1`, `κ_1 = 1`, trivial braiding with the vacuum and `θ_1 = 1`,
`|θ_a| = 1`, `θ_ā = θ_a`, `θ_a R^{aā}_1 = d_a u_a`, `R^{aa}_1 = θ_a^* κ_a`,
`R^{ba}_c R^{ab}_c = θ_c / (θ_a θ_b)` and Vafa's theorem; the spins of the Ising and Fibonacci
anyons are sixteenth and fifth roots of unity. The value `0` is checked where the vacuum fuses
with a label to another label, where unitarity, the pentagon equation, the duality axiom or the
hexagon equations fail, where the exchanges vanish and so are not unitary, and for the
Frobenius–Schur indicator of a label that is not its own antiparticle, and for the indicator
and the topological spin of F-symbols that fail the triangle equations; the invariants do not
depend on the unit basis vectors of the fusion spaces, the indicator and the topological spin as
long as the triangle equations hold. For data that form a fusion theory, the quantum dimension
and the indicator are those read off from that theory, in which fusion multiplicities are
allowed, and the topological spin is that of the theory with its braiding, where (211) takes the
trace of the exchange on every channel. The spins of all sixteen theories are computed: `θ = ±1`,
`θ = ±i` and `θ⁴ = -1` for the Abelian vortices of even Chern number.
-/

namespace Anyon

open Ising Complex Real goldenRatio

/-! ### Unitarity -/

/-- The Ising F-symbols are unitary for both signs `κ`. -/
theorem unitary_ising (κ : ℂ) (hκ : κ = 1 ∨ κ = -1) : Unitary fusion (kitaevF κ) :=
  unitary_kitaevF (by rcases hκ with rfl | rfl <;> norm_num)

/-- For `κ = 2` the Ising F-symbols are not unitary: the row of the F-move of three vortices
with inner label `1` has norm `2`. -/
theorem not_unitary_ising_two : ¬ Unitary fusion (kitaevF 2) := by
  intro h
  have e := h.1 σ σ σ σ one (by decide) (by decide)
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  simp [sum_univ, kitaevF, fusion] at e
  field_simp at e
  rw [sq, hs] at e
  norm_num at e
  rw [map_ofNat] at e
  norm_num at e

/-- The F-symbols of the Fibonacci anyons and of the semion theory are unitary. -/
theorem unitary_fibonacci_semion :
    Unitary fibN fibF ∧ Unitary (fun a b c : ℤˣ => a * b = c) semionF :=
  ⟨unitary_fibF, unitary_semionF⟩

/-- For the fusion rules of a finite group, where every F-move is a single number, F-symbols
given by a function `f` are unitary exactly when `f` has values of absolute value one. -/
theorem unitary_group_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] (f : G → G → G → ℂ) :
    Unitary (fun a b c : G => a * b = c) (fun a b c _ _ _ => f a b c) ↔
      ∀ a b c, ‖f a b c‖ = 1 := by
  refine ⟨fun h a b c => ?_, unitary_group f⟩
  have e := h.1 a b c (a * b * c) (a * b) rfl rfl
  rw [Finset.sum_eq_single (b * c) (fun g _ hg => if_neg fun hh => hg hh.2.symm)
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨(mul_assoc a b c).symm, rfl⟩,
    Complex.star_def, Complex.mul_conj'] at e
  have e' : ‖f a b c‖ ^ 2 = 1 := by exact_mod_cast e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e'

/-- Unitarity says that the rows and the columns of every F-move are orthonormal: their inner
products are Kronecker deltas. -/
theorem unitary_iff {M : Type*} [Fintype M] [DecidableEq M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) :
    Unitary N F ↔
      (∀ a b c u e e', N a b e → N e c u → N a b e' → N e' c u →
        (∑ f, if N a f u ∧ N b c f then F a b c u e f * (starRingEnd ℂ) (F a b c u e' f)
          else 0) = if e = e' then 1 else 0) ∧
      (∀ a b c u f f', N a f u → N b c f → N a f' u → N b c f' →
        (∑ e, if N a b e ∧ N e c u then (starRingEnd ℂ) (F a b c u e f) * F a b c u e f'
          else 0) = if f = f' then 1 else 0) := by
  refine ⟨fun h => ⟨fun a b c u e e' h1 h2 h3 h4 => ?_, fun a b c u f f' h1 h2 h3 h4 => ?_⟩,
    fun h => unitary_of_labels h.1 h.2⟩
  · by_cases he : e = e'
    · rw [← he, if_pos rfl]
      exact h.1 a b c u e h1 h2
    · rw [if_neg he]
      exact h.2.1 a b c u e e' he h1 h2 h3 h4
  · by_cases hf : f = f'
    · rw [← hf, if_pos rfl]
      exact h.2.2.1 a b c u f h1 h2
    · rw [if_neg hf]
      exact h.2.2.2 a b c u f f' hf h1 h2 h3 h4

/-- Unitarity in terms of matrices: for all labels `a b c u` the matrix of the F-move, with rows
the inner labels `e` of the admissible trees `(a b) c` and columns the inner labels `f` of the
admissible trees `a (b c)`, has its conjugate transpose as a two-sided inverse. -/
theorem unitary_iff_matrix {M : Type*} [Fintype M] [DecidableEq M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) :
    Unitary N F ↔ ∀ a b c u : M,
      let A : Matrix {e // N a b e ∧ N e c u} {f // N a f u ∧ N b c f} ℂ :=
        Matrix.of fun e f => F a b c u e f
      A * A.conjTranspose = 1 ∧ A.conjTranspose * A = 1 := by
  have hsum : ∀ (P : M → Prop) [DecidablePred P] (G : M → ℂ),
      (∑ x : {x // P x}, G x) = ∑ x, if P x then G x else 0 := fun P _ G => by
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter P) (p := P) (by simp) G]
  rw [unitary_iff]
  constructor
  · rintro ⟨hrow, hcol⟩ a b c u
    refine ⟨?_, ?_⟩
    · ext e e'
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine (hsum (fun f => N a f u ∧ N b c f)
        (fun f => F a b c u e f * star (F a b c u e' f))).trans
        ((hrow a b c u e e' e.2.1 e.2.2 e'.2.1 e'.2.2).trans ?_)
      simp only [Subtype.ext_iff]
    · ext f f'
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine (hsum (fun e => N a b e ∧ N e c u)
        (fun e => star (F a b c u e f) * F a b c u e f')).trans
        ((hcol a b c u f f' f.2.1 f.2.2 f'.2.1 f'.2.2).trans ?_)
      simp only [Subtype.ext_iff]
  · intro h
    refine ⟨fun a b c u e e' h1 h2 h3 h4 => ?_, fun a b c u f f' h1 h2 h3 h4 => ?_⟩
    · have e1 := congrFun (congrFun (h a b c u).1 ⟨e, h1, h2⟩) ⟨e', h3, h4⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at e1
      refine ((hsum (fun f => N a f u ∧ N b c f)
        (fun f => F a b c u e f * star (F a b c u e' f))).symm.trans e1).trans ?_
      simp only [Subtype.ext_iff]
    · have e1 := congrFun (congrFun (h a b c u).2 ⟨f, h1, h2⟩) ⟨f', h3, h4⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at e1
      refine ((hsum (fun e => N a b e ∧ N e c u)
        (fun e => star (F a b c u e f) * F a b c u e f')).symm.trans e1).trans ?_
      simp only [Subtype.ext_iff]

/-- The F-moves of unitary F-symbols are square matrices: three labels fuse to a fourth one
through as many inner labels on the left as on the right. -/
theorem card_eq_of_unitary {M : Type*} [Fintype M] [DecidableEq M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (hU : Unitary N F)
    (a b c u : M) :
    Fintype.card {e // N a b e ∧ N e c u} = Fintype.card {f // N a f u ∧ N b c f} :=
  Matrix.square_of_invertible _ _ ((unitary_iff_matrix N F).1 hU a b c u).1
    ((unitary_iff_matrix N F).1 hU a b c u).2

/-- The entries of unitary F-moves have absolute value at most one. -/
theorem norm_entry_le_one {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (hU : Unitary N F)
    (a b c u e f : M) (h1 : N a b e) (h2 : N e c u) (h3 : N a f u) (h4 : N b c f) :
    ‖F a b c u e f‖ ≤ 1 :=
  norm_le_one_of_unitary hU h1 h2 h3 h4

/-- Unitarity does not depend on the choice of the unit basis vectors of the fusion spaces: a
change by phases `g a b c`, which multiplies the F-symbols by
`g a b e * g e c u / (g b c f * g a f u)`, preserves it. -/
theorem unitary_gauge_phase {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (g : M → M → M → ℂ)
    (hg : ∀ a b c, ‖g a b c‖ = 1) :
    Unitary N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) ↔
      Unitary N F :=
  unitary_gauge_iff hg

/-! ### Quantum dimension -/

/-- The quantum dimensions of the Ising anyons are `d_1 = d_ε = 1` and `d_σ = √2`. -/
theorem quantumDim_ising (κ : ℂ) (hκ : κ = 1 ∨ κ = -1) :
    quantumDim fusion (kitaevF κ) one id one = 1 ∧ quantumDim fusion (kitaevF κ) one id ε = 1 ∧
      quantumDim fusion (kitaevF κ) one id σ = √2 := by
  have h : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  exact ⟨quantumDim_one h, quantumDim_ε h, quantumDim_σ h⟩

/-- The amplitude of Kitaev's process (186) for the vortex is `κ/√2`, of absolute value
`1/√2`, whence `d_σ = √2` for both signs `κ`. -/
theorem quantumDim_ising_σ (κ : ℂ) (hκ : κ = 1 ∨ κ = -1) :
    kitaevF κ σ σ σ σ one one = κ / √2 ∧ quantumDim fusion (kitaevF κ) one id σ = √2 :=
  ⟨by simp [kitaevF, fusion], (quantumDim_ising κ hκ).2.2⟩

/-- The quantum dimensions of the Ising anyons are multiplicative under fusion:
`d_a d_b = ∑_c N_{ab}^c d_c`. -/
theorem quantumDim_ising_mul (κ : ℂ) (hκ : κ = 1 ∨ κ = -1) (a b : Ising) :
    quantumDim fusion (kitaevF κ) one id a * quantumDim fusion (kitaevF κ) one id b =
      ∑ c : Ising, if fusion a b c then quantumDim fusion (kitaevF κ) one id c else 0 := by
  obtain ⟨h1, h2, h3⟩ := quantumDim_ising κ hκ
  have hs : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  cases a <;> cases b <;> simp [sum_univ, fusion, h1, h2, h3, hs]; norm_num

/-- An Ising anyon has quantum dimension `1` exactly when it is Abelian, that is, when it fuses
with itself to the vacuum only; otherwise its quantum dimension is greater than `1`. -/
theorem quantumDim_ising_eq_one_iff (κ : ℂ) (hκ : κ = 1 ∨ κ = -1) (a : Ising) :
    (quantumDim fusion (kitaevF κ) one id a = 1 ↔ ∀ c, fusion a a c → c = one) ∧
      1 ≤ quantumDim fusion (kitaevF κ) one id a := by
  obtain ⟨h1, h2, h3⟩ := quantumDim_ising κ hκ
  have hs : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  cases a
  · exact ⟨⟨fun _ c hc => by revert hc; revert c; decide, fun _ => h1⟩, h1.ge⟩
  · exact ⟨⟨fun _ c hc => by revert hc; revert c; decide, fun _ => h2⟩, h2.ge⟩
  · refine ⟨⟨fun h => absurd (h3 ▸ h) hs.ne', fun h => ?_⟩, h3 ▸ hs.le⟩
    exact absurd (h ε (by decide)) (by decide)

/-- The squares of the quantum dimensions of the Ising anyons add up to `4`. -/
theorem sum_sq_quantumDim_ising (κ : ℂ) (hκ : κ = 1 ∨ κ = -1) :
    ∑ a : Ising, quantumDim fusion (kitaevF κ) one id a ^ 2 = 4 := by
  obtain ⟨h1, h2, h3⟩ := quantumDim_ising κ hκ
  rw [sum_univ, h1, h2, h3, Real.sq_sqrt (by norm_num)]
  norm_num

/-- For `κ = 2` the Ising F-symbols fail the pentagon equation, and the quantum dimension of
every sector takes the value `0`. -/
theorem quantumDim_ising_two (a : Ising) : quantumDim fusion (kitaevF 2) one id a = 0 := by
  refine quantumDim_of_not_pentagon (fun h => ?_) one id a
  have h2 := (pentagon_kitaevF_iff 2).1 h
  norm_num at h2

/-- The Fibonacci anyons, with labels `false` (the vacuum) and `true` (the particle `τ`):
`τ × τ = 1 + τ`, and the F-move of `τ τ τ` with total charge `τ` is the matrix
`[[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` in the inner labels `1`, `τ`. Its entry between the vacuum
channels is the amplitude `φ⁻¹`, so `τ` has quantum dimension the golden ratio `φ`; the vacuum
has quantum dimension `1`. -/
theorem quantumDim_fibonacci :
    (∀ c, fibN true true c) ∧
      fibF true true true true false false = (φ : ℂ)⁻¹ ∧
      fibF true true true true false true = ((√φ : ℝ) : ℂ)⁻¹ ∧
      fibF true true true true true false = ((√φ : ℝ) : ℂ)⁻¹ ∧
      fibF true true true true true true = -(φ : ℂ)⁻¹ ∧
      quantumDim fibN fibF false id true = φ ∧ quantumDim fibN fibF false id false = 1 := by
  refine ⟨fibN_ττ, fibF_ττττ.1, fibF_ττττ.2.1, fibF_ττττ.2.2.1, fibF_ττττ.2.2.2, ?_, ?_⟩
  · rw [quantumDim_eq pentagon_fibF unitary_fibF fibF_duality, id, fibF_amplitude, norm_inv,
      inv_inv, Complex.norm_real, Real.norm_of_nonneg Real.goldenRatio_pos.le]
  · rw [quantumDim_eq pentagon_fibF unitary_fibF fibF_duality, id, fibF, if_pos (by decide),
      if_neg (by decide), norm_one, inv_one]

/-- The quantum dimension of the Fibonacci particle obeys its fusion rule `τ × τ = 1 + τ`:
`d_τ² = d_1 + d_τ`. -/
theorem quantumDim_fibonacci_mul :
    quantumDim fibN fibF false id true * quantumDim fibN fibF false id true =
      ∑ c : Bool, if fibN true true c then quantumDim fibN fibF false id c else 0 := by
  obtain ⟨-, -, -, -, -, d1, d0⟩ := quantumDim_fibonacci
  rw [Fintype.sum_bool, if_pos (by decide), if_pos (by decide), d1, d0]
  linear_combination Real.goldenRatio_sq

/-- Both particles of the semion theory have quantum dimension `1`. -/
theorem quantumDim_semion (a : ℤˣ) :
    quantumDim (fun a b c : ℤˣ => a * b = c) semionF 1 (fun a => a⁻¹) a = 1 := by
  rw [quantumDim_eq pentagon_semionF unitary_semionF semionF_duality]
  unfold semionF
  split_ifs <;> norm_num

/-- In a theory whose labels form a finite group and whose F-symbols are a 3-cocycle `f` with
values of absolute value one, every label has quantum dimension `1`. -/
theorem quantumDim_group {G : Type*} [Group G] [Fintype G] [DecidableEq G] (f : G → G → G → ℂ)
    (hf : ∀ a b c, ‖f a b c‖ = 1)
    (h : ∀ x y z w : G, f (x * y) z w * f x y (z * w) = f x y z * f x (y * z) w * f y z w)
    (a : G) :
    quantumDim (fun a b c : G => a * b = c) (fun a b c _ _ _ => f a b c) 1 (fun a => a⁻¹) a =
      1 := by
  rw [quantumDim_eq ((pentagon_group_iff f).2 h) (unitary_group f hf)
    (duality_group fun b => norm_ne_zero_iff.1 (by simp [hf]))]
  simp [hf]

/-- The F-symbols on the group of order two that are `1` on the vacuum alone and `0` elsewhere
satisfy the pentagon equation but fail the duality axiom for the nontrivial particle, whose
amplitude vanishes, and the quantum dimension takes the value `0`, also for the vacuum, whose
amplitude is `1`. -/
theorem quantumDim_vacuum_only :
    Pentagon (fun a b c : ℤˣ => a * b = c)
        (fun a b c _ _ _ => if a = 1 ∧ b = 1 ∧ c = 1 then (1 : ℂ) else 0) ∧
      ∀ a : ℤˣ, quantumDim (fun a b c : ℤˣ => a * b = c)
        (fun a b c _ _ _ => if a = 1 ∧ b = 1 ∧ c = 1 then (1 : ℂ) else 0) 1 (fun a => a⁻¹) a =
          0 := by
  refine ⟨(pentagon_group_iff fun a b c : ℤˣ => if a = 1 ∧ b = 1 ∧ c = 1 then (1 : ℂ) else 0).2
    fun x y z w => ?_, fun a => quantumDim_of_not_duality
      (fun h => (h.2 (-1)).2.2.2.2 (by norm_num)) a⟩
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    rcases Int.units_eq_one_or z with rfl | rfl <;>
    rcases Int.units_eq_one_or w with rfl | rfl <;> norm_num [Units.ext_iff]

/-- On the cyclic group of order three with trivial associativity relations, the identity is
not the antiparticle map: the generator does not fuse with itself to the vacuum, the duality
axiom fails, and the quantum dimension takes the value `0`; with the inverse as antiparticle map
it is `1`. -/
theorem quantumDim_zmod_three (a : Multiplicative (ZMod 3)) :
    quantumDim (fun a b c : Multiplicative (ZMod 3) => a * b = c)
        (fun _ _ _ _ _ _ => (1 : ℂ)) 1 id a = 0 ∧
      quantumDim (fun a b c : Multiplicative (ZMod 3) => a * b = c)
        (fun _ _ _ _ _ _ => (1 : ℂ)) 1 (fun a => a⁻¹) a = 1 := by
  constructor
  · exact quantumDim_of_not_duality
      (fun h => absurd (h.2 (Multiplicative.ofAdd 1)).1 (by decide)) a
  · rw [quantumDim_eq (one := 1) (dual := fun a => a⁻¹)
      (pentagon_group_one (G := Multiplicative (ZMod 3)))
      (unitary_group (fun _ _ _ => (1 : ℂ)) fun _ _ _ => norm_one)
      (duality_group (f := fun _ _ _ => (1 : ℂ)) fun _ => one_ne_zero)]
    norm_num

/-- The condition on the vacuum cannot be dropped. On the group of order two, let every two
labels fuse to every label, with the F-symbols `fullF`, which carry the tree `(a b) c` with inner
label `e` and total charge `u` to the tree `a (b c)` with inner label `b * e * u`. They are
unitary and satisfy the pentagon equation, and every label `b` has the amplitude
`F b b b b 1 1 = 1`; but the label `1` fuses with `1` to `-1` as well, so that it is not a
vacuum, and the quantum dimension takes the value `0`. -/
theorem quantumDim_fullF (a : ℤˣ) :
    Pentagon (fun _ _ _ : ℤˣ => True) fullF ∧ Unitary (fun _ _ _ : ℤˣ => True) fullF ∧
      (∀ b : ℤˣ, fullF b b b b 1 1 = 1) ∧
      quantumDim (fun _ _ _ : ℤˣ => True) fullF 1 id a = 0 :=
  ⟨pentagon_fullF, unitary_fullF, fullF_amplitude,
    quantumDim_of_not_duality (fun h => absurd (h.1 1 (-1) trivial) (by decide)) a⟩

/-- The quantum dimension is positive exactly when the F-symbols are unitary and satisfy the
pentagon equation and the duality axiom: the vacuum fuses with a label `x` to `x` only, and for
every label `b` the vertices `b (dual b) → one`, `(dual b) b → one`, `b one → b`, `one b → b`
are allowed and the amplitude `F b (dual b) b b one one` is not `0`. That the vacuum is then a
unit on the right as well follows and cuts off no further data. -/
theorem quantumDim_pos_iff {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (a : M) :
    0 < quantumDim N F one dual a ↔
      Pentagon N F ∧ Unitary N F ∧ (∀ x s, N one x s → s = x) ∧
        ∀ b, N b (dual b) one ∧ N (dual b) b one ∧ N b one b ∧ N one b b ∧
          F b (dual b) b b one one ≠ 0 := by
  constructor
  · intro h
    exact guard_of_quantumDim_ne_zero h.ne'
  · intro h
    rw [quantumDim_eq h.1 h.2.1 h.2.2]
    exact inv_pos.2 (norm_pos_iff.2 (h.2.2.2 a).2.2.2.2)

/-- A vacuum that is a unit on one side only gives no quantum dimension: if a label fuses with
the vacuum on the right, or on the left, to another label, both the quantum dimension and the
Frobenius–Schur indicator of every label are `0`. -/
theorem invariants_eq_zero_of_not_unit {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (x s : M) (h : N x one s ∨ N one x s) (hs : s ≠ x) (a : M) :
    quantumDim N F one dual a = 0 ∧ frobeniusSchur N F one dual a = 0 := by
  constructor
  · rw [quantumDim, if_neg]
    rintro ⟨-, -, hD, hr⟩
    exact h.elim (fun h => hs (hr x s h)) fun h => hs (hD.1 x s h)
  · rw [frobeniusSchur, if_neg]
    rintro ⟨-, -, -, hD, hr, -⟩
    exact h.elim (fun h => hs (hr x s h)) fun h => hs (hD.1 x s h)

/-- The duality axiom does not depend on the choice of the basis vectors of the fusion spaces:
a change by phases `g a b c`, which multiplies the F-symbols by
`g a b e * g e c u / (g b c f * g a f u)`, preserves it. -/
theorem duality_gauge {M : Type*} (N : M → M → M → Prop) (F : M → M → M → M → M → M → ℂ)
    (g : M → M → M → ℂ) (hg : ∀ a b c, ‖g a b c‖ = 1) (one : M) (dual : M → M) :
    Duality N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one dual ↔
      Duality N F one dual := by
  have hn : ∀ b, ‖g b (dual b) one * g one b b * (g (dual b) b one)⁻¹ * (g b one b)⁻¹ *
      F b (dual b) b b one one‖ = ‖F b (dual b) b b one one‖ := fun b => by simp [hg]
  exact and_congr_right fun _ => forall_congr' fun b => by
    rw [← norm_ne_zero_iff, hn, norm_ne_zero_iff]

/-- The quantum dimension does not change under a change of the unit basis vectors of the fusion
spaces, that is, by phases `g a b c`, which multiplies the F-symbols by
`g a b e * g e c u / (g b c f * g a f u)`: the absolute value of the amplitude is uniquely
defined. -/
theorem quantumDim_gauge {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (g : M → M → M → ℂ)
    (hg : ∀ a b c, ‖g a b c‖ = 1) (one : M) (dual : M → M) (a : M) :
    quantumDim N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one dual a =
      quantumDim N F one dual a := by
  have hg0 : ∀ a b c, N a b c → g a b c ≠ 0 := fun a b c _ h0 => by
    have := hg a b c
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hn : ‖g a (dual a) one * g one a a * (g (dual a) a one)⁻¹ * (g a one a)⁻¹ *
      F a (dual a) a a one one‖ = ‖F a (dual a) a a one one‖ := by simp [hg]
  have hD := duality_gauge N F g hg one dual
  by_cases h : Pentagon N F ∧ Unitary N F ∧ Duality N F one dual
  · rw [quantumDim_eq h.1 h.2.1 h.2.2, quantumDim_eq ((pentagon_gauge_iff hg0).2 h.1)
      (unitary_gauge hg h.2.1) (hD.2 h.2.2), hn]
  · have h' : ¬ (Pentagon N F ∧ Unitary N F ∧ Duality N F one dual ∧
        ∀ x s, N x one s → s = x) := fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    rw [quantumDim, quantumDim, if_neg h', if_neg]
    rintro ⟨h1, h2, h3, -⟩
    exact h ⟨(pentagon_gauge_iff hg0).1 h1, (unitary_gauge_iff hg).1 h2, hD.1 h3⟩

/-- The quantum dimension does not change under any change of the basis vectors of the fusion
spaces, by nonzero factors `g a b c`, after which the F-symbols are still unitary. -/
theorem quantumDim_gauge_of_unitary {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (g : M → M → M → ℂ)
    (hg : ∀ a b c, g a b c ≠ 0) (one : M) (dual : M → M) (hP : Pentagon N F)
    (hU : Unitary N F) (hD : Duality N F one dual)
    (hU' : Unitary N (fun a b c u e f =>
      g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f)) (a : M) :
    quantumDim N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one dual a =
      quantumDim N F one dual a := by
  have hD' : Duality N (fun a b c u e f =>
      g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one dual :=
    ⟨hD.1, fun b => ⟨(hD.2 b).1, (hD.2 b).2.1, (hD.2 b).2.2.1, (hD.2 b).2.2.2.1,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hg _ _ _) (hg _ _ _))
        (inv_ne_zero (hg _ _ _))) (inv_ne_zero (hg _ _ _))) (hD.2 b).2.2.2.2⟩⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hD.2 a
  rw [quantumDim_eq ((pentagon_gauge_iff fun a b c _ => hg a b c).2 hP) hU' hD',
    quantumDim_eq hP hU hD,
    norm_gauge_of_unitary (fun a b c _ => hg a b c) hU hU' h1 h4 h3 h2]

/-- The basis vectors must be unit vectors: on the group of order two with trivial associativity
relations, multiplying the basis vector of the space of `1 (-1) → -1` by `2` preserves the
pentagon equation and the duality axiom and changes the amplitude of the nontrivial particle
from `1` to `2`; the new F-symbols are not unitary, and the quantum dimension takes the
value `0`. -/
theorem quantumDim_rescaled :
    let F' : ℤˣ → ℤˣ → ℤˣ → ℤˣ → ℤˣ → ℤˣ → ℂ := fun a b c _ _ _ =>
      (if a = 1 ∧ b = -1 then 2 else 1) * (if a * b = 1 ∧ c = -1 then 2 else 1) *
        (if b = 1 ∧ c = -1 then 2 else 1)⁻¹ * (if a = 1 ∧ b * c = -1 then 2 else 1)⁻¹
    Pentagon (fun a b c : ℤˣ => a * b = c) F' ∧
      Duality (fun a b c : ℤˣ => a * b = c) F' 1 (fun a => a⁻¹) ∧
      F' (-1) (-1) (-1) (-1) 1 1 = 2 ∧ ¬ Unitary (fun a b c : ℤˣ => a * b = c) F' ∧
      ∀ a : ℤˣ, quantumDim (fun a b c : ℤˣ => a * b = c) F' 1 (fun a => a⁻¹) a = 0 := by
  intro F'
  have hU : ¬ Unitary (fun a b c : ℤˣ => a * b = c) F' := by
    intro h
    have e := h.1 1 (-1) (-1) 1 (-1) (by decide) (by decide)
    rw [Finset.sum_eq_single 1 (fun g _ hg => if_neg fun hh => hg (by simpa using hh.1))
      (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨by decide, by decide⟩] at e
    simp only [F'] at e
    simp +decide at e
    norm_num at e
  refine ⟨?_, ⟨fun x s h => by rw [← h, one_mul], fun b =>
    ⟨mul_inv_cancel b, inv_mul_cancel b, mul_one b, one_mul b, ?_⟩⟩, ?_, hU,
    fun a => quantumDim_of_not_unitary hU _ _ a⟩
  · refine (pentagon_group_iff fun a b c : ℤˣ =>
      (if a = 1 ∧ b = -1 then (2 : ℂ) else 1) * (if a * b = 1 ∧ c = -1 then 2 else 1) *
        (if b = 1 ∧ c = -1 then 2 else 1)⁻¹ * (if a = 1 ∧ b * c = -1 then 2 else 1)⁻¹).2
      fun x y z w => ?_
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
      rcases Int.units_eq_one_or z with rfl | rfl <;>
      rcases Int.units_eq_one_or w with rfl | rfl <;> simp +decide
  · rcases Int.units_eq_one_or b with rfl | rfl <;> simp +decide [F']
  · simp +decide [F']

/-- The function on the group of order two with `f(-1,-1,-1) = i` and the other seven values `1`
gives unitary F-symbols that satisfy the duality axiom but fail the pentagon equation, and the
quantum dimension takes the value `0`. -/
theorem quantumDim_semion_I (a : ℤˣ) :
    quantumDim (fun a b c : ℤˣ => a * b = c)
      (fun a b c _ _ _ => if a = -1 ∧ b = -1 ∧ c = -1 then I else 1) 1 (fun a => a⁻¹) a = 0 :=
  quantumDim_of_not_pentagon not_pentagon_semion_I _ _ a

/-- Kitaev's remark after (186): the quantum dimension is at least `1`, and it is `1` for an
Abelian particle, that is, a label that fuses with its antiparticle to the vacuum only. -/
theorem quantumDim_abelian {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual) (a : M) :
    1 ≤ quantumDim N F one dual a ∧
      ((∀ e, N a (dual a) e → e = one) → quantumDim N F one dual a = 1) :=
  ⟨one_le_quantumDim hP hU hD a, quantumDim_eq_one_of_abelian hP hU hD⟩

/-- Kitaev's remark after (186), in full: the quantum dimension is `1` exactly for the Abelian
particles, the labels that fuse with their antiparticle to the vacuum only, and it is greater
than `1` for every other label; an Abelian particle fuses with every label to a single label. -/
theorem quantumDim_eq_one_iff_abelian {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual) (a : M) :
    (quantumDim N F one dual a = 1 ↔ ∀ e, N a (dual a) e → e = one) ∧
      ((∃ e, N a (dual a) e ∧ e ≠ one) → 1 < quantumDim N F one dual a) ∧
      (quantumDim N F one dual a = 1 → ∀ x u u', N a x u → N a x u' → u = u') :=
  ⟨quantumDim_eq_one_iff hP hU hD a, fun ⟨_, he, hne⟩ => one_lt_quantumDim hP hU hD he hne,
    fun h _ _ _ hu hu' => fusion_unique_of_quantumDim_eq_one hP hU hD h hu hu'⟩

/-- Wherever the quantum dimension is defined, that is, it does not vanish for some label `c`,
the vacuum fuses with a label `x` to `x` only, on both sides. -/
theorem fusion_vacuum_iff {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (c : M) (h : quantumDim N F one dual c ≠ 0) (x s : M) :
    (N one x s ↔ s = x) ∧ (N x one s ↔ s = x) := by
  obtain ⟨-, hU, hD⟩ := guard_of_quantumDim_ne_zero h
  exact ⟨⟨hD.1 x s, fun h => h ▸ (hD.2 x).2.2.2.1⟩,
    ⟨eq_of_fusion_vacuum_right hU hD, fun h => h ▸ (hD.2 x).2.2.1⟩⟩

/-- Kitaev's Lemma E.3 and Corollary E.4: wherever the quantum dimension is defined, that is,
it does not vanish for some label `c`, the antiparticle of a label `a` is unique, `a` fuses to
the vacuum with `dual a` only, in either order, the vacuum is its own antiparticle, and the
antiparticle of the antiparticle of `a` is `a`. -/
theorem antiparticle_unique {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (c : M) (h : quantumDim N F one dual c ≠ 0) (a : M) :
    (∀ b, N a b one ↔ b = dual a) ∧ (∀ b, N b a one ↔ b = dual a) ∧ dual one = one ∧
      dual (dual a) = a := by
  obtain ⟨hP, hU, hD⟩ := guard_of_quantumDim_ne_zero h
  exact ⟨fun _ => ⟨eq_dual_of_fusion_vacuum hP hU hD, fun h => h ▸ (hD.2 a).1⟩,
    fun _ => ⟨eq_dual_of_fusion_vacuum_left hP hU hD, fun h => h ▸ (hD.2 a).2.1⟩,
    (hD.1 _ _ (hD.2 one).1).symm, dual_dual hP hU hD a⟩

/-- The vacuum and the antiparticles are no choices: if the quantum dimension is defined, that
is, does not vanish for some label, both with the vacuum `one` and the antiparticle map `dual`
and with the vacuum `one'` and the antiparticle map `dual'`, then `one' = one` and
`dual' = dual`. -/
theorem vacuum_antiparticle_unique {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one one' : M)
    (dual dual' : M → M) (c c' : M) (h : quantumDim N F one dual c ≠ 0)
    (h' : quantumDim N F one' dual' c' ≠ 0) : one' = one ∧ dual' = dual := by
  obtain ⟨hP, hU, hD⟩ := guard_of_quantumDim_ne_zero h
  obtain ⟨-, -, hD'⟩ := guard_of_quantumDim_ne_zero h'
  have h1 : one' = one := (hD.1 one' one (hD'.2 one).2.2.1).symm
  subst h1
  exact ⟨rfl, funext fun a => eq_dual_of_fusion_vacuum hP hU hD (hD'.2 a).1⟩

/-- A label and its antiparticle have the same quantum dimension: their amplitudes have the same
absolute value, and they are complex conjugates when the triangle equations hold. -/
theorem quantumDim_antiparticle {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual) (a : M) :
    quantumDim N F one dual (dual a) = quantumDim N F one dual a ∧
      (Triangle N F one →
        F a (dual a) a a one one =
          (starRingEnd ℂ) (F (dual a) a (dual a) (dual a) one one)) :=
  ⟨quantumDim_dual hP hU hD a, fun hT => amplitude_dual hP hU hT hD a⟩

/-- Fusion rules and F-symbols without multiplicities that form a fusion theory (the vacuum is a
unit, every label has an antiparticle, the F-matrices are unitary and satisfy the triangle and
pentagon equations and the duality axiom) have the quantum dimensions `FusionTheory.qdim` of that
fusion theory. -/
theorem quantumDim_eq_qdim {M : Type*} [Fintype M] [DecidableEq M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hunitL : ∀ a, N a one a) (hunitR : ∀ a, N one a a) (hcup : ∀ a, N a (dual a) one)
    (hcupRev : ∀ a, N (dual a) a one) (hright : ∀ a b, N a one b → a = b)
    (hleft : ∀ a b, N one a b → a = b)
    (hrow : ∀ a b c u e e', N a b e → N e c u → N a b e' → N e' c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) =
        if e = e' then 1 else 0)
    (hcol : ∀ a b c u f f', N a f u → N b c f → N a f' u → N b c f' →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) =
        if f = f' then 1 else 0)
    (htri : ∀ x w u, N x w u → F x one w u x w = 1) (hpent : Pentagon N F)
    (hdual : ∀ a, F a (dual a) a a one one ≠ 0) (a : M) :
    quantumDim N F one dual a =
      (FusionTheory.ofMultiplicityFree N F one dual hunitL hunitR hcup hcupRev hright hleft hrow
        hcol htri hpent hdual).qdim a := by
  rw [quantumDim_eq hpent (unitary_of_labels hrow hcol)
    ⟨fun x s h => (hleft x s h).symm, fun b => ⟨hcup b, hcupRev b, hunitL b, hunitR b, hdual b⟩⟩]
  rfl

/-! ### Frobenius–Schur indicator -/

/-- The Frobenius–Schur indicators of the Ising anyons are `κ_1 = κ_ε = 1` and `κ_σ = κ`. -/
theorem frobeniusSchur_ising (κ : ℂ) (hκ : κ = 1 ∨ κ = -1) :
    frobeniusSchur fusion (kitaevF κ) one id one = 1 ∧
      frobeniusSchur fusion (kitaevF κ) one id ε = 1 ∧
      frobeniusSchur fusion (kitaevF κ) one id σ = κ := by
  have h : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  exact ⟨frobeniusSchur_one h, frobeniusSchur_ε h, frobeniusSchur_σ h⟩

/-- The nontrivial particle of the group of order two has Frobenius–Schur indicator `-1` for the
semion associativity relations and `1` for the trivial ones. -/
theorem frobeniusSchur_semion :
    frobeniusSchur (fun a b c : ℤˣ => a * b = c) semionF 1 (fun a => a⁻¹) (-1) = -1 ∧
      frobeniusSchur (fun a b c : ℤˣ => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) 1
        (fun a => a⁻¹) (-1) = 1 := by
  constructor
  · rw [frobeniusSchur_eq pentagon_semionF unitary_semionF semionF_triangle semionF_duality
      (by decide)]
    norm_num [semionF]
  · rw [frobeniusSchur_eq (one := 1) (dual := fun a => a⁻¹) (pentagon_group_one (G := ℤˣ))
      (unitary_group (fun _ _ _ => (1 : ℂ)) fun _ _ _ => norm_one)
      (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
      (duality_group (f := fun _ _ _ => (1 : ℂ)) fun _ => one_ne_zero) (by decide)]
    norm_num

/-- The particle `τ` of the Fibonacci anyons has Frobenius–Schur indicator `1`. -/
theorem frobeniusSchur_fibonacci : frobeniusSchur fibN fibF false id true = 1 := by
  have h0 := fib_goldenRatio_ne_zero
  rw [frobeniusSchur_eq pentagon_fibF unitary_fibF fibF_triangle fibF_duality (id_eq true),
    fibF_amplitude, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg Real.goldenRatio_pos.le, Complex.ofReal_inv,
    div_self (inv_ne_zero h0)]

/-- In the group-like theory of the cyclic group of order three with trivial associativity
relations the vacuum has Frobenius–Schur indicator `1`, and the generator, whose antiparticle is
its inverse and not itself, gets the value `0`. -/
theorem frobeniusSchur_zmod_three :
    frobeniusSchur (fun a b c : Multiplicative (ZMod 3) => a * b = c)
        (fun _ _ _ _ _ _ => (1 : ℂ)) 1 (fun a => a⁻¹) 1 = 1 ∧
      frobeniusSchur (fun a b c : Multiplicative (ZMod 3) => a * b = c)
        (fun _ _ _ _ _ _ => (1 : ℂ)) 1 (fun a => a⁻¹) (Multiplicative.ofAdd 1) = 0 := by
  constructor
  · rw [frobeniusSchur_eq (one := 1) (dual := fun a => a⁻¹)
      (pentagon_group_one (G := Multiplicative (ZMod 3)))
      (unitary_group (fun _ _ _ => (1 : ℂ)) fun _ _ _ => norm_one)
      (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
      (duality_group (f := fun _ _ _ => (1 : ℂ)) fun _ => one_ne_zero) (by decide)]
    norm_num
  · exact frobeniusSchur_of_dual_ne _ _ _ (by decide)

/-- The vacuum has Frobenius–Schur indicator `1`, as in each of Kitaev's tables of the sixteen
theories (`κ_1 = 1`). -/
theorem frobeniusSchur_vacuum {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one) (hD : Duality N F one dual) :
    frobeniusSchur N F one dual one = 1 := by
  rw [frobeniusSchur_eq hP hU hT hD (hD.1 _ _ (hD.2 one).1).symm,
    (hT one one one (hD.2 one).2.2.1).1, norm_one, Complex.ofReal_one, div_one]

/-- In a theory whose labels form a finite group and whose F-symbols are a 3-cocycle `f` with
values of absolute value one that is trivial on the trees with a vacuum leg, the Frobenius–Schur
indicator of a label `a` that is its own inverse is `f a a a`, and every other label gets the
value `0`. -/
theorem frobeniusSchur_group {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (f : G → G → G → ℂ) (hf : ∀ a b c, ‖f a b c‖ = 1)
    (h : ∀ x y z w : G, f (x * y) z w * f x y (z * w) = f x y z * f x (y * z) w * f y z w)
    (h1 : ∀ x w : G, f x 1 w = 1 ∧ f 1 x w = 1 ∧ f x w 1 = 1) (a : G) :
    frobeniusSchur (fun a b c : G => a * b = c) (fun a b c _ _ _ => f a b c) 1 (fun a => a⁻¹) a =
      if a⁻¹ = a then f a a a else 0 := by
  by_cases ha : a⁻¹ = a
  · rw [if_pos ha, frobeniusSchur_eq ((pentagon_group_iff f).2 h) (unitary_group f hf)
      (fun x w _ _ => h1 x w) (duality_group fun b => norm_ne_zero_iff.1 (by simp [hf])) ha, hf,
      Complex.ofReal_one, div_one]
  · rw [if_neg ha]
    exact frobeniusSchur_of_dual_ne _ _ _ ha

/-- For `κ = 2` the Ising F-symbols fail the pentagon equation, and the Frobenius–Schur indicator
of the vortex takes the value `0`. -/
theorem frobeniusSchur_ising_two : frobeniusSchur fusion (kitaevF 2) one id σ = 0 := by
  refine frobeniusSchur_of_not_pentagon (fun h => ?_) one id σ
  have h2 := (pentagon_kitaevF_iff 2).1 h
  norm_num at h2

/-- Kitaev's Eq. (187): the amplitude `u` of a label that is its own antiparticle is
`κ_a / d_a`. -/
theorem amplitude_eq_frobeniusSchur_div_quantumDim {M : Type*} [Fintype M]
    (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ)
    (one : M) (dual : M → M) (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) (a : M) (h : dual a = a) :
    F a a a a one one = frobeniusSchur N F one dual a / quantumDim N F one dual a := by
  have h0 : F a a a a one one ≠ 0 := by
    have := (hD.2 a).2.2.2.2
    rwa [h] at this
  have h' : ((‖F a a a a one one‖ : ℝ) : ℂ) ≠ 0 := by simpa using h0
  rw [frobeniusSchur_eq hP hU hT hD h, quantumDim_eq hP hU hD, h, Complex.ofReal_inv]
  field_simp

/-- The Frobenius–Schur indicator does not change under a change of the basis vectors of the
fusion spaces, by arbitrary nonzero factors, after which the F-symbols are still unitary and the
triangle equations still hold: the amplitude of a label that is its own antiparticle has an
invariant meaning. -/
theorem frobeniusSchur_gauge {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (g : M → M → M → ℂ)
    (one : M) (dual : M → M) (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) (hg : ∀ a b c, g a b c ≠ 0) (a : M) (h : dual a = a)
    (hU' : Unitary N (fun a b c u e f =>
      g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f))
    (hT' : Triangle N (fun a b c u e f =>
      g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one) :
    frobeniusSchur N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one dual a =
      frobeniusSchur N F one dual a := by
  have hN : N a a one := by
    have := (hD.2 a).1
    rwa [h] at this
  have e1 : g a one a * g a a one * (g one a a)⁻¹ * (g a a one)⁻¹ * F a one a one a a = 1 :=
    (hT' a a one hN).1
  rw [(hT a a one hN).1, mul_one] at e1
  have e2 : g a one a = g one a a := by
    have h1 := hg a a one
    have h2 := hg one a a
    field_simp at e1
    exact e1
  have e : g a a one * g one a a * (g a a one)⁻¹ * (g a one a)⁻¹ * F a a a a one one =
      F a a a a one one := by
    rw [e2]
    field_simp [hg a a one, hg one a a]
  have hD' : Duality N (fun a b c u e f =>
      g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one dual :=
    ⟨hD.1, fun b => ⟨(hD.2 b).1, (hD.2 b).2.1, (hD.2 b).2.2.1, (hD.2 b).2.2.2.1,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hg _ _ _) (hg _ _ _))
        (inv_ne_zero (hg _ _ _))) (inv_ne_zero (hg _ _ _))) (hD.2 b).2.2.2.2⟩⟩
  rw [frobeniusSchur_eq ((pentagon_gauge_iff fun a b c _ => hg a b c).2 hP) hU' hT' hD' h, e,
    frobeniusSchur_eq hP hU hT hD h]

/-- The triangle equations cannot be dropped: multiplying the basis vectors of the spaces of
`1 b → b` of the Ising anyons by `i`, which gives vectors of norm one that are not the canonical
ones, preserves the pentagon equation, unitarity and the duality axiom and violates the triangle
equations; the amplitude of the vortex becomes `iκ/√2`, whose phase is not a sign, and the
Frobenius–Schur indicator takes the value `0`. -/
theorem frobeniusSchur_ising_regauged (κ : ℂ) (hκ : κ = 1 ∨ κ = -1) :
    let F' : Ising → Ising → Ising → Ising → Ising → Ising → ℂ := fun a b c u e f =>
      (if e = one then I else 1) * (if b = one then I else 1)⁻¹ * kitaevF κ a b c u e f
    Pentagon fusion F' ∧ Unitary fusion F' ∧ Duality fusion F' one id ∧
      ¬ Triangle fusion F' one ∧ F' σ σ σ σ one one = I * κ / √2 ∧
      frobeniusSchur fusion F' one id σ = 0 := by
  intro F'
  have h : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at h
  have hg : ∀ a : Ising, (if a = one then I else (1 : ℂ)) ≠ 0 := by
    intro a
    split_ifs
    · exact I_ne_zero
    · exact one_ne_zero
  have hF' : F' = fun a b c u e f =>
      (fun a _ _ => if a = one then I else (1 : ℂ)) a b e *
        (fun a _ _ => if a = one then I else (1 : ℂ)) e c u *
        ((fun a _ _ => if a = one then I else (1 : ℂ)) b c f)⁻¹ *
        ((fun a _ _ => if a = one then I else (1 : ℂ)) a f u)⁻¹ * kitaevF κ a b c u e f := by
    funext a b c u e f
    have ha := hg a
    simp only [F']
    field_simp
  have hT : ¬ Triangle fusion F' one := by
    intro hT
    have e : F' σ one σ one σ σ = 1 := (hT σ σ one (by decide)).1
    simp [F', kitaevF, fusion] at e
    have hI := I_mul_I
    rw [show I = -1 by linear_combination -e] at hI
    norm_num at hI
  refine ⟨?_, ?_, ⟨(kitaevF_duality hκ0).1, fun b => ?_⟩, hT, ?_,
    frobeniusSchur_of_not_triangle hT id σ⟩
  · rw [hF']
    exact (pentagon_gauge_iff fun a _ _ _ => hg a).2 (pentagon_kitaevF h)
  · rw [hF']
    refine unitary_gauge (fun a _ _ => ?_) (unitary_kitaevF h)
    split_ifs
    · exact Complex.norm_I
    · exact norm_one
  · obtain ⟨h1, h2, h3, h4, h5⟩ := (kitaevF_duality hκ0).2 b
    exact ⟨h1, h2, h3, h4, mul_ne_zero (mul_ne_zero (hg _) (inv_ne_zero (hg _))) h5⟩
  · simp [F', kitaevF, fusion]
    ring

/-- The Frobenius–Schur indicator of a label that is its own antiparticle is a phase. -/
theorem norm_frobeniusSchur {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one) (hD : Duality N F one dual)
    (a : M) (h : dual a = a) :
    ‖frobeniusSchur N F one dual a‖ = 1 := by
  have h0 : F a a a a one one ≠ 0 := by
    have := (hD.2 a).2.2.2.2
    rwa [h] at this
  have h' : ‖F a a a a one one‖ ≠ 0 := by simpa using h0
  rw [frobeniusSchur_eq hP hU hT hD h]
  simp [h']

/-- Kitaev's remark after (187): the Frobenius–Schur indicator of a label that is its own
antiparticle is `1` or `-1`: the amplitude is a real number. -/
theorem frobeniusSchur_sign {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one) (hD : Duality N F one dual)
    (a : M) (h : dual a = a) :
    frobeniusSchur N F one dual a = 1 ∨ frobeniusSchur N F one dual a = -1 :=
  frobeniusSchur_eq_one_or_neg_one hP hU hT hD h

/-- The Frobenius–Schur indicator has no other values than the signs `1` and `-1` of the labels
for which it is defined and the value `0` everywhere else. -/
theorem frobeniusSchur_values {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (a : M) :
    frobeniusSchur N F one dual a = 0 ∨ frobeniusSchur N F one dual a = 1 ∨
      frobeniusSchur N F one dual a = -1 := by
  by_cases hg : Pentagon N F ∧ Unitary N F ∧ Triangle N F one ∧ Duality N F one dual ∧
      (∀ x s, N x one s → s = x) ∧ dual a = a
  · exact Or.inr (frobeniusSchur_eq_one_or_neg_one hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.2)
  · exact Or.inl (by rw [frobeniusSchur, if_neg hg])

/-- For a real amplitude `r` the Frobenius–Schur indicator of a label that is its own
antiparticle is the sign of `r`. -/
theorem frobeniusSchur_of_real {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one) (hD : Duality N F one dual)
    (a : M) (h : dual a = a) (r : ℝ) (hF : F a a a a one one = r) :
    (0 < r → frobeniusSchur N F one dual a = 1) ∧
      (r < 0 → frobeniusSchur N F one dual a = -1) := by
  rw [frobeniusSchur_eq hP hU hT hD h]
  constructor
  · intro hr
    have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [hF, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self h0]
  · intro hr
    have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne
    rw [hF, Complex.norm_real, Real.norm_of_nonpos hr.le, Complex.ofReal_neg,
      div_neg, div_self h0]

/-! ### Topological spin -/

/-- The topological spin of the vortex for Ising data satisfying the hexagon equations: the sum
(211) is `(d_1 R^{σσ}_1 + d_ε R^{σσ}_ε) / d_σ = κ (θ⁻¹ + θ³) / √2`. -/
theorem topologicalSpin_ising_σ_eq (θ α κ : ℂ) (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (h : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) :
    topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ =
      (κ * θ⁻¹ + κ * θ ^ 3) / √2 := by
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  exact topologicalSpin_σ_eq hα2 hκ2 h

/-- When the hexagon equations hold for the Ising data, the topological spins are `θ_1 = 1`,
`θ_ε = -1` and `θ_σ = θ`. -/
theorem topologicalSpin_ising (θ α κ : ℂ) (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (h : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) :
    topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) one = 1 ∧
      topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) ε = -1 ∧
      topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ = θ := by
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  exact ⟨topologicalSpin_one hα2 hκ2 h, topologicalSpin_ε hα2 hκ2 h,
    topologicalSpin_σ hα2 hκ2 ((hexagon_kitaevR_iff hα2 hκ2).1 h)⟩

/-- For `θ = e^{iπ/8}`, `α = κ = 1` the vortex has topological spin `e^{iπ/8}`. -/
theorem topologicalSpin_ising_example :
    topologicalSpin fusion (kitaevF 1) one id (kitaevR (cexp (I * π / 8)) 1 1) σ =
      cexp (I * π / 8) := by
  have hθ : cexp (I * π / 8) ^ 2 = 1 * (1 + I * 1) / ((√2 : ℝ) : ℂ) := by
    rw [cexp_eighth_sq, mul_one, one_mul]
  exact topologicalSpin_σ (by norm_num) (by norm_num) hθ

/-- For every odd `ν` the Ising data (96) give the vortex the topological spin `e^{iπν/8}` of
Kitaev's Eq. (62); for `ν = 1` and `ν = -1` these are `e^{iπ/8}` and `e^{-iπ/8}`. -/
theorem topologicalSpin_ising_chern (ν : ℤ) (hν : Odd ν) :
    topologicalSpin fusion (kitaevF ((-1) ^ ((ν ^ 2 - 1) / 8))) one id
        (kitaevR (cexp (I * π * ν / 8)) ((-1) ^ ((ν - 1) / 2)) ((-1) ^ ((ν ^ 2 - 1) / 8))) σ =
      cexp (I * π * ν / 8) :=
  (of_mem_solutions (mem_solutions_iff_exists.2 ⟨ν, hν, rfl, rfl, rfl⟩)).2.2.2

/-- For `θ = α = κ = 1` the hexagon equations fail, and the topological spin of every sector
takes the value `0`. -/
theorem topologicalSpin_ising_one (a : Ising) :
    topologicalSpin fusion (kitaevF 1) one id (kitaevR 1 1 1) a = 0 := by
  refine topologicalSpin_of_not_hexagon (fun h => ?_) one id a
  have h2 := (hexagon_kitaevR_iff (θ := 1) (α := 1) (κ := 1) (by norm_num) (by norm_num)).1 h
  have h0 := sqrt_two_ne_zero
  have h3 : ((√2 : ℝ) : ℂ) = 1 + I := by
    field_simp at h2
    linear_combination h2
  have h4 := congrArg Complex.im h3
  simp at h4

/-- Kitaev's Eq. (213) for the Ising anyons: the topological spins are phases. -/
theorem norm_topologicalSpin_ising (θ α κ : ℂ) (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (h : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) (a : Ising) :
    ‖topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) a‖ = 1 := by
  obtain ⟨h1, h2, h3⟩ := topologicalSpin_ising θ α κ hα hκ h
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hθ := (hexagon_kitaevR_iff hα2 hκ2).1 h
  rw [mul_div_assoc, ← cexp_quarter hα] at hθ
  cases a
  · simp [h1]
  · simp [h2]
  · rw [h3]
    exact norm_eq_one_of_sq_eq hα hκ hθ

/-- Kitaev's Eq. (215) for the Ising anyons: `R^{aa}_1 = θ_a^* κ_a` for `a = ε` and `a = σ`. -/
theorem kitaevR_eq_conj_topologicalSpin_mul_frobeniusSchur (θ α κ : ℂ) (hα : α = 1 ∨ α = -1)
    (hκ : κ = 1 ∨ κ = -1) (h : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) :
    kitaevR θ α κ ε ε one =
        (starRingEnd ℂ) (topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) ε) *
          frobeniusSchur fusion (kitaevF κ) one id ε ∧
      kitaevR θ α κ σ σ one =
        (starRingEnd ℂ) (topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) σ) *
          frobeniusSchur fusion (kitaevF κ) one id σ := by
  obtain ⟨-, h2, h3⟩ := topologicalSpin_ising θ α κ hα hκ h
  obtain ⟨-, k2, k3⟩ := frobeniusSchur_ising κ hκ
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hθ := (hexagon_kitaevR_iff hα2 hκ2).1 h
  rw [mul_div_assoc, ← cexp_quarter hα] at hθ
  have hn := norm_eq_one_of_sq_eq hα hκ hθ
  rw [h2, h3, k2, k3]
  refine ⟨by simp [kitaevR], ?_⟩
  rw [← Complex.inv_eq_conj hn]
  simp [kitaevR, mul_comm]

/-- Kitaev's Eq. (216) for the Ising anyons: `R^{ba}_c R^{ab}_c = θ_c / (θ_a θ_b)` whenever `c`
occurs in `a × b`. -/
theorem kitaevR_mul_kitaevR (θ α κ : ℂ) (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (h : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) (a b c : Ising) (hc : fusion a b c) :
    kitaevR θ α κ b a c * kitaevR θ α κ a b c =
      topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) c /
        (topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) a *
          topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) b) := by
  obtain ⟨h1, h2, h3⟩ := topologicalSpin_ising θ α κ hα hκ h
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hθ := (hexagon_kitaevR_iff hα2 hκ2).1 h
  have hθ0 := ne_zero_of_sq_eq hα2 hκ2 hθ
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := I_mul_I
  cases a <;> cases b <;> cases c <;> simp [fusion] at hc <;>
    simp only [h1, h2, h3, kitaevR] <;> grind

/-- Vafa's theorem for the Ising anyons: the topological spins are sixteenth roots of unity. -/
theorem topologicalSpin_ising_pow (θ α κ : ℂ) (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (h : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) (a : Ising) :
    topologicalSpin fusion (kitaevF κ) one id (kitaevR θ α κ) a ^ 16 = 1 := by
  obtain ⟨h1, h2, h3⟩ := topologicalSpin_ising θ α κ hα hκ h
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hθ := (hexagon_kitaevR_iff hα2 hκ2).1 h
  have hs := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have hI := I_mul_I
  cases a
  · simp [h1]
  · rw [h2]; norm_num
  · rw [h3]; grind

/-- Two particles `τ` of the Fibonacci anyons are exchanged with `R^{ττ}_1 = e^{-4πi/5}` and
`R^{ττ}_τ = e^{3πi/5}`, and `τ` has topological spin `e^{4πi/5}`: the sum (211) is
`(d_1 R^{ττ}_1 + d_τ R^{ττ}_τ) / d_τ = (e^{-4πi/5} + φ e^{3πi/5}) / φ`. -/
theorem topologicalSpin_fibonacci :
    fibR true true false = cexp (-(4 * π * I / 5)) ∧ fibR true true true = cexp (3 * π * I / 5) ∧
      topologicalSpin fibN fibF false id fibR true = cexp (4 * π * I / 5) := by
  refine ⟨fibR_ττ.1, fibR_ττ.2, ?_⟩
  have hφ := fib_goldenRatio_sq
  have h0 := fib_goldenRatio_ne_zero
  have hω := fib_cexp_sq
  obtain ⟨-, -, -, -, -, d1, d0⟩ := quantumDim_fibonacci
  have r1 : fibR true true true = cexp (π * I / 5) ^ 3 := by
    rw [fibR, if_pos (by decide), if_pos (by decide), if_neg (by decide), fib_cexp_three]
  have r0 : fibR true true false = -cexp (π * I / 5) := by
    rw [fibR, if_pos (by decide), if_pos (by decide), if_pos rfl, fib_cexp_neg_four]
  rw [topologicalSpin,
    if_pos ⟨pentagon_fibF, unitary_fibF, fibF_triangle, fibF_duality,
      right_unit_of_exchange fibF_duality fibR_unitary, fibR_unitary, hexagon_fibF⟩,
    Fintype.sum_bool, if_pos (by decide),
    if_pos (by decide), d1, d0, r1, r0, fib_cexp_four, Complex.ofReal_one]
  generalize cexp (π * I / 5) = ω at hω
  generalize ((φ : ℝ) : ℂ) = g at hφ h0 hω
  grind

/-- Kitaev's Eq. (215) for the Fibonacci anyons: `R^{ττ}_1 = θ_τ^* κ_τ`. -/
theorem fibR_eq_conj_topologicalSpin_mul_frobeniusSchur :
    fibR true true false =
      (starRingEnd ℂ) (topologicalSpin fibN fibF false id fibR true) *
        frobeniusSchur fibN fibF false id true := by
  rw [topologicalSpin_fibonacci.2.2, frobeniusSchur_fibonacci, mul_one, ← Complex.exp_conj, fibR,
    if_pos (by decide), if_pos (by decide), if_pos rfl]
  congr 1
  rw [show (4 * π * I / 5 : ℂ) = ((4 * π / 5 : ℝ) : ℂ) * I by push_cast; ring, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Vafa's theorem for the Fibonacci anyons: the topological spin of `τ` is a fifth root of
unity. -/
theorem topologicalSpin_fibonacci_pow :
    topologicalSpin fibN fibF false id fibR true ^ 5 = 1 := by
  rw [topologicalSpin_fibonacci.2.2, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  exact ⟨2, by push_cast; ring⟩

/-- The triangle equations are preserved by a change of the basis vectors of the fusion spaces,
by nonzero factors `g a b c`, that keeps the canonical vectors of the spaces of `a 1 → a` and
`1 a → a`: the factors `g a one a` and `g one a a` are `1`. -/
theorem triangle_gauge_iff {M : Type*} (N : M → M → M → Prop) (F : M → M → M → M → M → M → ℂ)
    (g : M → M → M → ℂ) (hg : ∀ a b c, g a b c ≠ 0) (one : M)
    (hg1 : ∀ x, g x one x = 1 ∧ g one x x = 1) :
    Triangle N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one ↔
      Triangle N F one := by
  have e : ∀ x w u : M,
      (g x one x * g x w u * (g one w w)⁻¹ * (g x w u)⁻¹ * F x one w u x w = 1 ∧
        g one x x * g x w u * (g x w u)⁻¹ * (g one u u)⁻¹ * F one x w u x u = 1 ∧
        g x w u * g u one u * (g w one w)⁻¹ * (g x w u)⁻¹ * F x w one u u w = 1) ↔
      (F x one w u x w = 1 ∧ F one x w u x u = 1 ∧ F x w one u u w = 1) := by
    intro x w u
    have h0 := hg x w u
    rw [(hg1 x).1, (hg1 w).2, (hg1 x).2, (hg1 u).2, (hg1 u).1, (hg1 w).1]
    simp [h0]
  exact forall_congr' fun x => forall_congr' fun w => forall_congr' fun u =>
    imp_congr_right fun _ => e x w u

/-- The topological spin does not change under a change of the basis vectors of the fusion
spaces by phases `g a b c` that keeps the canonical vectors of the spaces of `a 1 → a` and
`1 a → a`; it multiplies the F-symbols by `g a b e * g e c u / (g b c f * g a f u)` and the
R-symbols by `g a b c / g b a c`. -/
theorem topologicalSpin_gauge {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (R : M → M → M → ℂ)
    (g : M → M → M → ℂ) (hg : ∀ a b c, ‖g a b c‖ = 1) (one : M)
    (hg1 : ∀ x, g x one x = 1 ∧ g one x x = 1) (dual : M → M) (a : M) :
    topologicalSpin N (fun a b c u e f =>
        g a b e * g e c u * (g b c f)⁻¹ * (g a f u)⁻¹ * F a b c u e f) one dual
        (fun a b c => g a b c * (g b a c)⁻¹ * R a b c) a =
      topologicalSpin N F one dual R a := by
  have hg0 : ∀ a b c, g a b c ≠ 0 := fun a b c h0 => by
    have := hg a b c
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hP := pentagon_gauge_iff (F := F) fun a b c (_ : N a b c) => hg0 a b c
  have hT := triangle_gauge_iff N F g hg0 one hg1
  have hD := duality_gauge N F g hg one dual
  have hH := hexagon_gauge_iff (F := F) (R := R) fun a b c (_ : N a b c) => hg0 a b c
  have hn : ∀ a b c, ‖g a b c * (g b a c)⁻¹ * R a b c‖ = ‖R a b c‖ := fun a b c => by
    simp [hg]
  by_cases h : Pentagon N F ∧ Unitary N F ∧ Triangle N F one ∧ Duality N F one dual ∧
      (∀ x s, N x one s → s = x) ∧ (∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) ∧
      Hexagon N F R
  · rw [topologicalSpin, if_pos ⟨hP.2 h.1, unitary_gauge hg h.2.1, hT.2 h.2.2.1,
      hD.2 h.2.2.2.1, h.2.2.2.2.1,
      fun a b c hN => ⟨(h.2.2.2.2.2.1 a b c hN).1,
        (hn a b c).trans (h.2.2.2.2.2.1 a b c hN).2⟩,
      hH.2 h.2.2.2.2.2.2⟩, topologicalSpin, if_pos h]
    simp only [quantumDim_gauge N F g hg, mul_inv_cancel₀ (hg0 _ _ _), one_mul]
  · rw [topologicalSpin, topologicalSpin, if_neg h, if_neg]
    rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact h ⟨hP.1 h1, (unitary_gauge_iff hg).1 h2, hT.1 h3, hD.1 h4, h5,
      fun a b c hN => ⟨(h6 a b c hN).1, (hn a b c).symm.trans (h6 a b c hN).2⟩, hH.1 h7⟩

/-- The triangle equations cannot be dropped from the topological spin: multiply the basis
vectors of the spaces of `1 b → b` of the Ising anyons by `i`, for Ising data that satisfy the
hexagon equations. The new associativity relations and exchanges still satisfy the pentagon
equation, unitarity, the duality axiom and the hexagon equations, and the exchanges are still
unitary, but the triangle equations fail: the canonical vectors are lost, the data are no fusion
theory, and the topological spin of the vortex takes the value `0` in place of `θ`. -/
theorem topologicalSpin_ising_regauged (θ α κ : ℂ) (hα : α = 1 ∨ α = -1) (hκ : κ = 1 ∨ κ = -1)
    (h : Hexagon fusion (kitaevF κ) (kitaevR θ α κ)) :
    let F' : Ising → Ising → Ising → Ising → Ising → Ising → ℂ := fun a b c u e f =>
      (if e = one then I else 1) * (if b = one then I else 1)⁻¹ * kitaevF κ a b c u e f
    let R' : Ising → Ising → Ising → ℂ := fun a b c =>
      (if a = one then I else 1) * (if b = one then I else 1)⁻¹ * kitaevR θ α κ a b c
    Pentagon fusion F' ∧ Unitary fusion F' ∧ Duality fusion F' one id ∧
      (∀ a b c, fusion a b c → fusion b a c ∧ ‖R' a b c‖ = 1) ∧ Hexagon fusion F' R' ∧
      ¬ Triangle fusion F' one ∧ topologicalSpin fusion F' one id R' σ = 0 := by
  intro F' R'
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hκ2 : κ ^ 2 = 1 := by rcases hκ with rfl | rfl <;> norm_num
  obtain ⟨hP, hU, hD, hT, -, -⟩ := frobeniusSchur_ising_regauged κ hκ
  have hg : ∀ a : Ising, (if a = one then I else (1 : ℂ)) ≠ 0 := by
    intro a
    split_ifs
    · exact I_ne_zero
    · exact one_ne_zero
  have hgn : ∀ a : Ising, ‖(if a = one then I else (1 : ℂ))‖ = 1 := by
    intro a
    split_ifs
    · exact Complex.norm_I
    · exact norm_one
  have hF' : F' = fun a b c u e f =>
      (fun a _ _ => if a = one then I else (1 : ℂ)) a b e *
        (fun a _ _ => if a = one then I else (1 : ℂ)) e c u *
        ((fun a _ _ => if a = one then I else (1 : ℂ)) b c f)⁻¹ *
        ((fun a _ _ => if a = one then I else (1 : ℂ)) a f u)⁻¹ * kitaevF κ a b c u e f := by
    funext a b c u e f
    have ha := hg a
    simp only [F']
    field_simp
  have hR' : R' = fun a b c =>
      (fun a _ _ => if a = one then I else (1 : ℂ)) a b c *
        ((fun a _ _ => if a = one then I else (1 : ℂ)) b a c)⁻¹ * kitaevR θ α κ a b c := rfl
  have hH : Hexagon fusion F' R' := by
    rw [hF', hR']
    exact (hexagon_gauge_iff fun a _ _ _ => hg a).2 h
  refine ⟨hP, hU, hD, fun a b c hN => ?_, hH, hT, topologicalSpin_of_not_triangle hT id R' σ⟩
  obtain ⟨h1, h2⟩ := kitaevR_unitary_of_hexagon hα2 hκ2 h a b c hN
  refine ⟨h1, ?_⟩
  simp only [R', norm_mul, norm_inv, hgn, h2, inv_one, mul_one]

/-- The condition on fusion with the vacuum on the right excludes nothing from the definition of
the topological spin: unitary exchanges make fusion commutative, and a label then fuses with the
vacuum on the right as it does on the left, by the first clause of the duality axiom. -/
theorem fusion_vacuum_right {M : Type*} (N : M → M → M → Prop)
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (R : M → M → M → ℂ)
    (hD : Duality N F one dual) (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (x s : M)
    (h : N x one s) : s = x :=
  right_unit_of_exchange hD hR x s h

/-- The topological spin takes a value other than `0` only on a braided fusion theory with
duality: there the pentagon, triangle and hexagon equations and the duality axiom hold, the
F-symbols and the exchanges are unitary, and a label fuses with the vacuum to itself only. -/
theorem axioms_of_topologicalSpin_ne_zero {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (R : M → M → M → ℂ) (a : M) (h : topologicalSpin N F one dual R a ≠ 0) :
    Pentagon N F ∧ Unitary N F ∧ Triangle N F one ∧ Duality N F one dual ∧
      (∀ x s, N x one s → s = x) ∧ (∀ x s, N one x s → s = x) ∧
      (∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) ∧ Hexagon N F R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := guard_of_topologicalSpin_ne_zero h
  exact ⟨h1, h2, h3, h4, h5, h4.1, h6, h7⟩

/-- Kitaev's (210), in the form that does not depend on the basis vectors of the fusion spaces:
braiding with the vacuum is trivial. Wherever the topological spin is defined, the exchange of a
label `a` with the vacuum followed by the exchange of the vacuum with `a` is the identity, and
the topological spin of the vacuum is `1`. -/
theorem topologicalSpin_vacuum {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (R : M → M → M → ℂ) (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1)
    (hH : Hexagon N F R) :
    topologicalSpin N F one dual R one = 1 ∧ ∀ a, R one a a * R a one a = 1 := by
  refine ⟨?_, fun a => exchange_vacuum_mul hU hH hD.1 (hD.2 a).2.2.1 (hD.2 a).2.2.2.1⟩
  have h11 : N one one one := (hD.2 one).2.2.1
  have hd : ((‖F one (dual one) one one one one‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (hD.2 one).2.2.2.2))
  rw [topologicalSpin_eq hP hU hT hD hR hH, Finset.sum_eq_single one
    (fun c _ hc => if_neg fun h => hc (hD.1 one c h))
    (fun h => absurd (Finset.mem_univ _) h), if_pos h11,
    exchange_vacuum_vacuum hP hU hH hD.1 h11, mul_one, inv_mul_cancel₀ hd]

/-- R-symbols that vanish identically are not exchanges: the topological spin of every label
takes the value `0`, where the source defines no spin. -/
theorem topologicalSpin_exchange_zero {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (a : M) : topologicalSpin N F one dual (fun _ _ _ => 0) a = 0 := by
  unfold topologicalSpin
  split_ifs <;> simp

/-- The nontrivial particle of the semion theory with exchange `s` has topological spin `s` when
`s = ±i`, and for other `s` the hexagon equations fail and the topological spin takes the
value `0`. -/
theorem topologicalSpin_semion (s : ℂ) :
    (s = I ∨ s = -I →
        topologicalSpin (fun a b c : ℤˣ => a * b = c) semionF 1 (fun a => a⁻¹) (semionR s)
          (-1) = s) ∧
      (¬ (s = I ∨ s = -I) →
        topologicalSpin (fun a b c : ℤˣ => a * b = c) semionF 1 (fun a => a⁻¹) (semionR s)
          (-1) = 0) := by
  have key : s ^ 2 = -1 ↔ s = I ∨ s = -I := by
    constructor
    · intro hs
      have : (s - I) * (s + I) = 0 := by linear_combination hs - Complex.I_sq
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    · rintro (rfl | rfl) <;> simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs : ‖s‖ = 1 := by rcases h with rfl | rfl <;> simp
    rw [topologicalSpin_eq pentagon_semionF unitary_semionF semionF_triangle semionF_duality
      (semionR_unitary hs) ((hexagon_semionF_iff s).2 (key.2 h))]
    simp [semionR, semionF]
  · exact topologicalSpin_of_not_hexagon
      (fun hh => h (key.1 ((hexagon_semionF_iff s).1 hh))) _ _ _

/-- With trivial associativity relations the nontrivial particle of the group of order two is a
boson or a fermion: its topological spin is its exchange `s = ±1`. -/
theorem topologicalSpin_units_one (s : ℂ) (hs : s = 1 ∨ s = -1) :
    topologicalSpin (fun a b c : ℤˣ => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) 1
      (fun a => a⁻¹) (semionR s) (-1) = s := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsn : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  rw [topologicalSpin_eq (one := 1) (dual := fun a => a⁻¹) (pentagon_group_one (G := ℤˣ))
    (unitary_group (fun _ _ _ => (1 : ℂ)) fun _ _ _ => norm_one)
    (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    (duality_group (f := fun _ _ _ => (1 : ℂ)) fun _ => one_ne_zero)
    (semionR_unitary hsn) ((hexagon_units_one_iff s).2 hs2)]
  simp [semionR]

/-- In a theory whose labels form a finite commutative group, with trivial associativity
relations and R-symbols that are phases and satisfy the hexagon equations, the topological spin
of `x` is the exchange of two copies of `x`. -/
theorem topologicalSpin_group {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (R : G → G → G → ℂ) (hR : ∀ a b, ‖R a b (a * b)‖ = 1)
    (h : Hexagon (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) R) (x : G) :
    topologicalSpin (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) 1
      (fun a => a⁻¹) R x = R x x (x * x) := by
  rw [topologicalSpin_eq (one := 1) (dual := fun a => a⁻¹) pentagon_group_one
    (unitary_group (fun _ _ _ => (1 : ℂ)) fun _ _ _ => norm_one)
    (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩)
    (duality_group (f := fun _ _ _ => (1 : ℂ)) fun _ => one_ne_zero)
    (fun a b c hc => ⟨by rw [mul_comm, hc], by rw [← hc]; exact hR a b⟩) h]
  simp

/-- A bicharacter `c` on a finite commutative group with trivial associativity relations: the
topological spin of `x` is `c x x`, and a label and its antiparticle have the same topological
spin, as in Kitaev's Eq. (213). -/
theorem topologicalSpin_bicharacter {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (c : G → G → ℂ) (h0 : ∀ x y, c x y ≠ 0) (hl : ∀ x y z, c (x * y) z = c x z * c y z)
    (hr : ∀ x y z, c x (y * z) = c x y * c x z) (x : G) :
    topologicalSpin (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) 1
        (fun a => a⁻¹) (fun a b _ => c a b) x = c x x ∧
      topologicalSpin (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) 1
          (fun a => a⁻¹) (fun a b _ => c a b) x⁻¹ =
        topologicalSpin (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) 1
          (fun a => a⁻¹) (fun a b _ => c a b) x := by
  have hH : Hexagon (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ))
      (fun a b _ => c a b) := by
    refine (hexagon_commGroup_iff (fun _ _ _ => (1 : ℂ)) c).2
      ⟨h0, fun x y z => ?_, fun x y z => ?_⟩
    · rw [hr]
      ring
    · rw [hl, mul_inv]
      ring
  have h1l : ∀ y, c 1 y = 1 := fun y => by
    have h := hl 1 1 y
    rw [mul_one] at h
    exact mul_left_cancel₀ (h0 1 y) (by rw [← h, mul_one])
  have hpow : ∀ (n : ℕ) (y z : G), c (y ^ n) z = c y z ^ n := fun n y z => by
    induction n with
    | zero => rw [pow_zero, pow_zero, h1l]
    | succ n ih => rw [pow_succ, pow_succ, hl, ih]
  have hnorm : ∀ y z, ‖c y z‖ = 1 := fun y z => by
    have h : ‖c y z‖ ^ Fintype.card G = 1 := by
      rw [← norm_pow, ← hpow, pow_card_eq_one, h1l, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h
  have key : ∀ y : G, topologicalSpin (fun a b c : G => a * b = c)
      (fun _ _ _ _ _ _ => (1 : ℂ)) 1 (fun a => a⁻¹) (fun a b _ => c a b) y = c y y :=
    fun y => topologicalSpin_group _ (fun a b => hnorm a b) hH y
  have h1r : ∀ y, c y 1 = 1 := fun y => by
    have h := hr y 1 1
    rw [mul_one] at h
    exact mul_left_cancel₀ (h0 y 1) (by rw [← h, mul_one])
  have hil : ∀ y z, c y⁻¹ z = (c y z)⁻¹ := fun y z =>
    eq_inv_of_mul_eq_one_left (by rw [← hl, inv_mul_cancel, h1l])
  have hir : ∀ y z, c y z⁻¹ = (c y z)⁻¹ := fun y z =>
    eq_inv_of_mul_eq_one_left (by rw [← hr, inv_mul_cancel, h1r])
  refine ⟨key x, ?_⟩
  rw [key, key, hil, hir, inv_inv]

/-! ### General properties of the three invariants (Kitaev's Appendix E) -/

/-- Raising and lowering of indices (Kitaev's §E.2.3), for every unitary fusion theory with
duality: the vertices `a b → c`, `ā c → b` and `c b̄ → a` are allowed together. -/
theorem fusion_rotate_iff {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual) (a b c : M) :
    (N a b c ↔ N (dual a) c b) ∧ (N a b c ↔ N c (dual b) a) := by
  refine ⟨⟨fusion_dual_left hP hU hD, fun h => ?_⟩, ⟨fusion_dual_right hP hU hD, fun h => ?_⟩⟩
  · have h' := fusion_dual_left hP hU hD h
    rwa [dual_dual hP hU hD] at h'
  · have h' := fusion_dual_right hP hU hD h
    rwa [dual_dual hP hU hD] at h'

/-- Kitaev's key identity (201), `d_a d_b = ∑_c N_{ab}^c d_c`, for every fusion theory: no
hypothesis is needed, as all quantum dimensions are `0` where the axioms fail. -/
theorem quantumDim_mul_general {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (a b : M) :
    quantumDim N F one dual a * quantumDim N F one dual b =
      ∑ c, if N a b c then quantumDim N F one dual c else 0 :=
  quantumDim_mul_quantumDim N F one dual a b

/-- Kitaev's Theorem E.6 for fusion spaces of dimension at most one: the F-symbols that bend a
leg of a vertex `a b → c` to the right or to the left have squared absolute value
`d_c / (d_a d_b)`. -/
theorem norm_sq_bend_general {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (hP : Pentagon N F) (hU : Unitary N F) (hD : Duality N F one dual) {a b c : M}
    (h : N a b c) :
    ‖F a b (dual b) a c one‖ ^ 2 =
        quantumDim N F one dual c / (quantumDim N F one dual a * quantumDim N F one dual b) ∧
      ‖F (dual a) a b b one c‖ ^ 2 =
        quantumDim N F one dual c / (quantumDim N F one dual a * quantumDim N F one dual b) :=
  ⟨norm_sq_vacuum_right hP hU hD h, norm_sq_vacuum_left hP hU hD h⟩

/-- Kitaev's (213) for every braided fusion theory with duality: the topological spin of every
label has absolute value `1`. -/
theorem norm_topologicalSpin_general {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (R : M → M → M → ℂ) (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1)
    (hH : Hexagon N F R) (a : M) : ‖topologicalSpin N F one dual R a‖ = 1 :=
  norm_topologicalSpin hP hU hT hD hR hH a

/-- Kitaev's (213): a label and its antiparticle have the same topological spin, for all data
(both spins are `0` where the axioms fail). -/
theorem topologicalSpin_antiparticle {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (R : M → M → M → ℂ) (a : M) :
    topologicalSpin N F one dual R (dual a) = topologicalSpin N F one dual R a :=
  topologicalSpin_dual N F one dual R a

/-- Kitaev's (214) for fusion spaces of dimension at most one: `θ_a R^{aā}_1 = d_a u_a`, where
`u_a = F a ā a a 1 1` is the amplitude of the duality axiom. -/
theorem topologicalSpin_mul_exchange_general {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (R : M → M → M → ℂ) (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1)
    (hH : Hexagon N F R) (a : M) :
    topologicalSpin N F one dual R a * R a (dual a) one =
      (quantumDim N F one dual a : ℂ) * F a (dual a) a a one one :=
  topologicalSpin_mul_exchange hP hU hT hD hR hH a

/-- Kitaev's (215) for every braided fusion theory with duality: `R^{aa}_1 = θ_a^* κ_a` for a
label that is its own antiparticle. -/
theorem exchange_eq_conj_topologicalSpin_mul_frobeniusSchur {M : Type*} [Fintype M]
    (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ)
    (one : M) (dual : M → M) (R : M → M → M → ℂ) (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) {a : M}
    (ha : dual a = a) :
    R a a one = (starRingEnd ℂ) (topologicalSpin N F one dual R a) *
      frobeniusSchur N F one dual a :=
  exchange_self_vacuum hP hU hT hD hR hH ha

/-- Kitaev's (216) for every braided fusion theory with duality: moving one particle around
another is characterised by the topological spins, `R^{ba}_c R^{ab}_c = θ_c / (θ_a θ_b)`. -/
theorem exchange_mul_exchange_general {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (R : M → M → M → ℂ) (hP : Pentagon N F) (hU : Unitary N F) (hT : Triangle N F one)
    (hD : Duality N F one dual) (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1)
    (hH : Hexagon N F R) {a b c : M} (h : N a b c) :
    R b a c * R a b c =
      topologicalSpin N F one dual R c /
        (topologicalSpin N F one dual R a * topologicalSpin N F one dual R b) :=
  exchange_mul_exchange hP hU hT hD hR hH h

/-- Vafa's theorem (Kitaev's Theorem E.10) for every theory: for given fusion rules there is a
positive number `n` such that the topological spin of every label, in every braided fusion
theory with duality on these fusion rules, is an `n`-th root of unity. The spin `0`, the value
where the data are not such a theory, is excluded. -/
theorem topologicalSpin_pow_eq_one_general {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
      (R : M → M → M → ℂ) (a : M), topologicalSpin N F one dual R a ≠ 0 →
        topologicalSpin N F one dual R a ^ n = 1 :=
  exists_pow_topologicalSpin_eq_one N

/-- The Frobenius–Schur indicator in a fusion theory with multiplicities: fusion rules and
F-symbols without multiplicities that form a fusion theory `T` (the vacuum is a unit, the
F-symbols are unitary and satisfy the triangle and pentagon equations and the duality axiom)
give a label `a` that is its own antiparticle the indicator `d_a u_a`, for the quantum dimension
`d_a` of `T` and the amplitude `u_a` of its duality axiom, the entry of the matrix `F a ā a a`
of `T` between the left tree of `cup a` and `unitR a` and the right tree of `unitL a` and
`cupRev a`. -/
theorem frobeniusSchur_eq_qdim_mul_amplitude {M : Type*} [Fintype M] [DecidableEq M]
    (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ)
    (one : M) (dual : M → M)
    (hunitL : ∀ a, N a one a) (hunitR : ∀ a, N one a a) (hcup : ∀ a, N a (dual a) one)
    (hcupRev : ∀ a, N (dual a) a one) (hright : ∀ a b, N a one b → a = b)
    (hleft : ∀ a b, N one a b → a = b)
    (hrow : ∀ a b c u e e', N a b e → N e c u → N a b e' → N e' c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) =
        if e = e' then 1 else 0)
    (hcol : ∀ a b c u f f', N a f u → N b c f → N a f' u → N b c f' →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) =
        if f = f' then 1 else 0)
    (htri : Triangle N F one) (hpent : Pentagon N F)
    (hdual : ∀ a, F a (dual a) a a one one ≠ 0) (T : FusionTheory M)
    (hT : T = FusionTheory.ofMultiplicityFree N F one dual hunitL hunitR hcup hcupRev hright hleft
      hrow hcol (fun x w u h => (htri x w u h).1) hpent hdual) {a : M} (ha : dual a = a) :
    frobeniusSchur N F one dual a =
      (T.qdim a : ℂ) *
        T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩ := by
  subst hT
  rw [frobeniusSchur, if_pos ⟨hpent, unitary_of_labels hrow hcol, htri,
    ⟨fun x s h => (hleft x s h).symm, fun b => ⟨hcup b, hcupRev b, hunitL b, hunitR b, hdual b⟩⟩,
    fun x s h => (hright x s h).symm, ha⟩, quantumDim_eq_qdim N F one dual hunitL hunitR hcup hcupRev hright hleft hrow hcol
    (fun x w u h => (htri x w u h).1) hpent hdual a]
  change _ * F a a a a one one = _ * F a (dual a) a a one one
  rw [ha]

/-! ### Unit bases and fusion multiplicities -/

/-- Normalising the vacuum legs loses nothing: wherever the quantum dimension is defined, a change
of the unit basis vectors of the fusion spaces by phases gives F-symbols that satisfy the triangle
equations, so that they form a fusion theory, and every quantum dimension is unchanged. -/
theorem quantumDim_normalised {M : Type*} [Fintype M] (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
    (c : M) (h : quantumDim N F one dual c ≠ 0) :
    ∃ F' : M → M → M → M → M → M → ℂ, Pentagon N F' ∧ Unitary N F' ∧ Triangle N F' one ∧
      Duality N F' one dual ∧ ∀ a, quantumDim N F' one dual a = quantumDim N F one dual a := by
  obtain ⟨hP, hU, hD⟩ := guard_of_quantumDim_ne_zero h
  obtain ⟨g, hg, hT⟩ := exists_gauge_triangle hP hU hD
  have hg0 : ∀ a b c, N a b c → g a b c ≠ 0 := fun a b c _ h0 => by
    have := hg a b c
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact ⟨_, (pentagon_gauge_iff hg0).2 hP, unitary_gauge hg hU, hT,
    (duality_gauge N F g hg one dual).2 hD, fun a => quantumDim_gauge N F g hg one dual a⟩

/-- Kitaev's (211) in a fusion theory with multiplicities: F- and R-symbols without
multiplicities form a braided fusion theory, whose exchange on each allowed vertex is the
R-symbol, and whose topological spins `d_a⁻¹ ∑_c d_c Tr R^{aa}_c`, with the trace over a space
of any dimension, are those of the symbols. -/
theorem topologicalSpin_eq_fusionTheory {M : Type*} [Fintype M] [DecidableEq M]
    (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)] (F : M → M → M → M → M → M → ℂ)
    (one : M) (dual : M → M) (R : M → M → M → ℂ) (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) :
    ∃ B : (FusionTheory.ofLabels hP hU hT hD).Braiding,
      (∀ a b c i j, B.R a b c i j = R a b c) ∧
        ∀ a, topologicalSpin N F one dual R a =
          (FusionTheory.ofLabels hP hU hT hD).topologicalSpin B a :=
  ⟨FusionTheory.Braiding.ofLabels hP hU hT hD hR hH, fun _ _ _ _ _ => rfl,
    fun a => (FusionTheory.topologicalSpin_ofLabels hP hU hT hD hR hH a).symm⟩

/-! ### Even Chern numbers -/

end Anyon
