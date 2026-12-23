import Canon.AlgebraicGeometry.Stack.Cotangent.Isotropic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

open MvPolynomial AlgebraicGeometry AlgebraicGeometry.Cotangent

namespace AlgebraicGeometry.Cotangent.Sanity

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem vanishingIdeal_univ_eq_bot (σ : Type) :
    vanishingIdeal K (Set.univ : Set (σ → K)) = ⊥ :=
  Ideal.ext fun p => ⟨fun hp => Ideal.mem_bot.2 (MvPolynomial.funext fun x => by
    simpa using (mem_vanishingIdeal_iff.1 hp) x trivial), fun hp => by
    rw [Ideal.mem_bot.1 hp]; exact Ideal.zero_mem _⟩

theorem ringKrullDim_univ (σ : Type) [Finite σ] :
    ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K (Set.univ : Set (σ → K))) =
      Nat.card σ := by
  rw [vanishingIdeal_univ_eq_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

theorem conormal_bot {σ : Type} [Finite σ] (y : σ → K) :
    conormal (⊥ : Ideal (MvPolynomial σ K)) y = ⊥ :=
  Submodule.span_eq_bot.2 fun ν ⟨g, hg, hν⟩ => by
    rw [hν, Ideal.mem_bot.1 hg]; funext i; simp

theorem mem_zeroLocus_span_range {σ : Type} {c : ℕ} (f : Fin c → MvPolynomial σ K)
    (x : σ → K) : x ∈ zeroLocus K (Ideal.span (Set.range f)) ↔ ∀ i, eval x (f i) = 0 := by
  refine ⟨fun h i => by simpa using h (f i) (Ideal.subset_span ⟨i, rfl⟩), fun h p hp => ?_⟩
  have hle : Ideal.span (Set.range f) ≤ RingHom.ker (eval x) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => RingHom.mem_ker.2 (h i))
  simpa using RingHom.mem_ker.1 (hle hp)

@[simp]
theorem zeroLocus_span_range_fin_zero {σ : Type} (f : Fin 0 → MvPolynomial σ K) :
    zeroLocus K (Ideal.span (Set.range f)) = Set.univ :=
  Set.eq_univ_of_forall fun x => (mem_zeroLocus_span_range f x).2 fun i => i.elim0

theorem span_range_fin_zero {σ : Type} (f : Fin 0 → MvPolynomial σ K) :
    Ideal.span (Set.range f) = ⊥ := by
  rw [Set.range_eq_empty, Ideal.span_empty]

/-- The chain rule for `pderiv` (no `Mathlib` lemma found). -/
theorem pderiv_bind₁ {σ τ : Type} [Fintype τ] [DecidableEq τ] (φ : τ → MvPolynomial σ K)
    (g : MvPolynomial τ K) (i : σ) :
    pderiv i (bind₁ φ g) = ∑ j, bind₁ φ (pderiv j g) * pderiv i (φ j) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, bind₁_X_right, Derivation.leibniz, hp, smul_eq_mul, pderiv_X,
      map_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (bind₁ φ), map_one,
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.mul_sum]
    simp only [mul_assoc]

theorem eval_bind₁' {σ τ : Type} (φ : τ → MvPolynomial σ K) (x : σ → K)
    (g : MvPolynomial τ K) : eval x (bind₁ φ g) = eval (fun j => eval x (φ j)) g := by
  induction g using MvPolynomial.induction_on <;> simp_all

theorem bind₁_mem_of_forall {σ τ : Type} {c d : ℕ} (f : Fin c → MvPolynomial τ K)
    (e : Fin d → MvPolynomial σ K) (φ : τ → MvPolynomial σ K)
    (h : ∀ j, bind₁ φ (f j) ∈ Ideal.span (Set.range e)) :
    ∀ g ∈ Ideal.span (Set.range f), bind₁ φ g ∈ Ideal.span (Set.range e) := fun g hg =>
  (Ideal.span_le (I := (Ideal.span (Set.range e)).comap (bind₁ φ).toRingHom)).2
    (Set.range_subset_iff.2 h) hg

/-- The squaring map `𝔸^1 → 𝔸^1`. -/
noncomputable def sq : Fin 1 → MvPolynomial (Fin 1) K := fun _ => X 0 ^ 2

/-- The zero section `{ξ = 0}` of `T*𝔸^1`. -/
def zeroSection : Set (Fin 1 ⊕ Fin 1 → K) := {p | p (Sum.inr 0) = 0}

/-- The cross `{xξ = 0} ⊆ T*𝔸^1`: the union of two Lagrangian lines. -/
def cross : Set (Fin 1 ⊕ Fin 1 → K) := {p | p (Sum.inl 0) * p (Sum.inr 0) = 0}

/-- The unit tangent vectors `e_x`, `e_ξ` of `T*𝔸^1`. -/
def ex : Fin 1 ⊕ Fin 1 → K := Pi.single (Sum.inl 0) 1
/-- See `ex`. -/
def eξ : Fin 1 ⊕ Fin 1 → K := Pi.single (Sum.inr 0) 1

/-- The restriction of a polynomial on `T*𝔸^1` to the coordinate axis of `s`. -/
noncomputable def restrictAxis (s : Fin 1 ⊕ Fin 1) :
    MvPolynomial (Fin 1 ⊕ Fin 1) K →+* Polynomial K :=
  eval₂Hom Polynomial.C fun t => if t = s then Polynomial.X else 0

/-- `θ_p(v) = ∑ᵢ ξᵢ(p) vₓᵢ`. -/
theorem tautologicalForm_apply {ι : Type} [Fintype ι] [DecidableEq ι] (p v : ι ⊕ ι → K) :
    tautologicalForm ι K p v = ∑ i, p (Sum.inr i) * v (Sum.inl i) := by
  simp [tautologicalForm, Matrix.toLinearMap₂'_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- `θ_p(v) = ξ(π_* v)` with Mathlib's pairing `toLinearMap₂' 1`. -/
theorem tautologicalForm_eq_pairing {ι : Type} [Fintype ι] [DecidableEq ι]
    (p v : ι ⊕ ι → K) : tautologicalForm ι K p v =
      Matrix.toLinearMap₂' K (1 : Matrix ι ι K) (p ∘ Sum.inr) (v ∘ Sum.inl) := by
  rw [tautologicalForm_apply]
  simp [Matrix.toLinearMap₂'_apply, Matrix.one_apply]

/-- On `T*𝔸^1`, `θ_{(x, ξ)}(v) = ξ vₓ`. -/
theorem tautologicalForm_apply_fin1 (p v : Fin 1 ⊕ Fin 1 → K) :
    tautologicalForm (Fin 1) K p v = p (Sum.inr 0) * v (Sum.inl 0) := by
  simp [tautologicalForm_apply]

/-- `θ_{(x, ξ)}(v) = ξ · vₓ`: at `(x, ξ) = (5, 2)`, `v = (3, 7)`, the value is `6` (`-x dξ`,
another primitive of `±ω`, gives `-35`). -/
theorem tautologicalForm_apply_example :
    tautologicalForm (Fin 1) K (Sum.elim (fun _ => 5) fun _ => 2)
      (Sum.elim (fun _ => 3) fun _ => 7) = 6 := by
  rw [tautologicalForm_apply_fin1]; norm_num

/-- Degenerate case: `θ` vanishes identically on the zero section `ξ = 0`. -/
theorem tautologicalForm_zeroSection {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι ⊕ ι → K) (hp : ∀ i, p (Sum.inr i) = 0) : tautologicalForm ι K p = 0 :=
  LinearMap.ext fun v => by simp [tautologicalForm_apply, hp]

/-- The sign-twisted identification sends `(1, 1, 1, 1)` to `((1, 1), (1, -1))`: the
`κ`-covector is negated. -/
theorem cotangentProdEquiv_apply_example :
    (cotangentProdEquiv (Fin 1) (Fin 1) K fun _ => 1).2 (Sum.inr 0) = -1 := by
  simp [cotangentProdEquiv]

/-- Under `T*𝔸^(ι ⊕ κ) ≅ T*𝔸^ι × T*𝔸^κ`, `θ_{ι ⊕ κ}` becomes `θ_ι - θ_κ` (Ginzburg's
`p₁dq₁ - p₂dq₂`). -/
theorem tautologicalForm_cotangentProdEquiv {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p v : (ι ⊕ κ) ⊕ (ι ⊕ κ) → K) :
    tautologicalForm (ι ⊕ κ) K p v =
      tautologicalForm ι K (cotangentProdEquiv ι κ K p).1 (cotangentProdEquiv ι κ K v).1 -
        tautologicalForm κ K (cotangentProdEquiv ι κ K p).2 (cotangentProdEquiv ι κ K v).2 := by
  simp [tautologicalForm_apply, cotangentProdEquiv, Fintype.sum_sum_type]

/-- `ω(a, b) = ∑ᵢ (aₓᵢ b_ξᵢ - a_ξᵢ bₓᵢ)`. -/
theorem symplecticForm_apply {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι ⊕ ι → K) :
    symplecticForm ι K a b =
      ∑ i, (a (Sum.inl i) * b (Sum.inr i) - a (Sum.inr i) * b (Sum.inl i)) := by
  simp only [symplecticForm, LinearMap.sub_apply, LinearMap.flip_apply, tautologicalForm_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- On `T*𝔸^1`, `ω(a, b) = aₓ b_ξ - a_ξ bₓ`. -/
theorem symplecticForm_apply_fin1 (a b : Fin 1 ⊕ Fin 1 → K) :
    symplecticForm (Fin 1) K a b =
      a (Sum.inl 0) * b (Sum.inr 0) - a (Sum.inr 0) * b (Sum.inl 0) := by
  simp [symplecticForm_apply]

/-- `ω(e_x, e_ξ) = 1`: the BZSV normalisation `ω = -dθ = dx ∧ dξ`. -/
theorem symplecticForm_single : symplecticForm (Fin 1) K ex eξ = 1 := by
  simp [symplecticForm_apply_fin1, ex, eξ]

/-- `ω` is alternating. -/
theorem symplecticForm_self {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι ⊕ ι → K) :
    symplecticForm ι K a a = 0 := by
  simp [symplecticForm_apply, mul_comm]

/-- `ω` is nondegenerate. -/
theorem symplecticForm_nondegenerate {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι ⊕ ι → K)
    (h : ∀ b, symplecticForm ι K a b = 0) : a = 0 := by
  funext s
  rcases s with i | i
  · simpa [symplecticForm_apply, Pi.single_apply] using h (Pi.single (Sum.inr i) 1)
  · simpa [symplecticForm_apply, Pi.single_apply] using h (Pi.single (Sum.inl i) 1)

/-- `ω` is minus Mathlib's canonical skew form `Matrix.J` (which is `dθ`), for every `ι`. -/
theorem symplecticForm_eq_neg_J {ι : Type} [Fintype ι] [DecidableEq ι] :
    symplecticForm ι K = -Matrix.toLinearMap₂' K (Matrix.J ι K) := by
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  simp [symplecticForm_apply, Matrix.toLinearMap₂'_apply, Matrix.J, Fintype.sum_sum_type,
    Matrix.one_apply, Finset.sum_sub_distrib]
  ring

/-- The Zariski tangent space of all of `T*𝔸^1` is everything. -/
theorem tangentSpace_univ (z : Fin 1 ⊕ Fin 1 → K) : tangentSpace Set.univ z = ⊤ :=
  eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun g => (Submodule.mem_iInf _).2 fun hg => by
    rw [vanishingIdeal_univ_eq_bot, Ideal.mem_bot] at hg
    subst hg; simp [Fintype.linearCombination_apply]

/-- Tangent vectors to the zero section have no `ξ`-component. -/
theorem tangentSpace_zeroSection_le (z : Fin 1 ⊕ Fin 1 → K) :
    tangentSpace zeroSection z ≤ LinearMap.ker (LinearMap.proj (Sum.inr 0)) := fun v hv => by
  have hX : (X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 1) K) ∈
      vanishingIdeal K (zeroSection (K := K)) :=
    mem_vanishingIdeal_iff.2 fun x hx => by simpa [zeroSection] using hx
  have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv (X (Sum.inr 0))) hX
  simpa [Fintype.linearCombination_apply, pderiv_X, Pi.single_apply, Fintype.sum_sum_type]
    using this

/-- `ω` vanishes on the tangent spaces of the zero section. -/
theorem symplecticForm_zeroSection (z v w : Fin 1 ⊕ Fin 1 → K)
    (hv : v ∈ tangentSpace zeroSection z) (hw : w ∈ tangentSpace zeroSection z) :
    symplecticForm (Fin 1) K v w = 0 := by
  have h1 := tangentSpace_zeroSection_le z hv
  have h2 := tangentSpace_zeroSection_le z hw
  simp only [LinearMap.mem_ker, LinearMap.coe_proj, Function.eval] at h1 h2
  rw [symplecticForm_apply_fin1, h1, h2]; ring

/-- The zero section of `T*𝔸^1` is strongly isotropic. -/
theorem isStronglyIsotropic_zeroSection : IsStronglyIsotropic (zeroSection (K := K)) :=
  fun z _ v hv w hw => symplecticForm_zeroSection z v w hv hw

/-- All of `T*𝔸^1` is not strongly isotropic. -/
theorem not_isStronglyIsotropic_univ :
    ¬ IsStronglyIsotropic (Set.univ : Set (Fin 1 ⊕ Fin 1 → K)) := fun h => by
  have := h 0 trivial ex (by rw [tangentSpace_univ]; trivial) eξ
    (by rw [tangentSpace_univ]; trivial)
  rw [symplecticForm_single] at this; exact one_ne_zero this

/-- Degenerate case: `∅` is strongly isotropic (vacuously). -/
theorem isStronglyIsotropic_empty : IsStronglyIsotropic (∅ : Set (Fin 1 ⊕ Fin 1 → K)) :=
  fun _ hz => hz.elim

/-- Degenerate case: `∅` is isotropic (`g = 1`). -/
theorem isIsotropic_empty : IsIsotropic (∅ : Set (Fin 1 ⊕ Fin 1 → K)) :=
  ⟨1, fun _ _ _ hz => hz.elim, fun _ hz => hz.elim⟩

/-- The zero section of `T*𝔸^1` is isotropic. -/
theorem isIsotropic_zeroSection : IsIsotropic (zeroSection (K := K)) :=
  ⟨1, fun _ hf z hz => hf z hz (by simp),
    fun z _ _ v hv w hw => symplecticForm_zeroSection z v w hv hw⟩

/-- All of `T*𝔸^1` is not isotropic. -/
theorem not_isIsotropic_univ : ¬ IsIsotropic (Set.univ : Set (Fin 1 ⊕ Fin 1 → K)) := by
  rintro ⟨g, hdense, hω⟩
  by_cases hz : ∃ z, eval z g ≠ 0
  · obtain ⟨z, hz⟩ := hz
    have := hω z trivial hz ex (by rw [tangentSpace_univ]; trivial) eξ
      (by rw [tangentSpace_univ]; trivial)
    rw [symplecticForm_single] at this; exact one_ne_zero this
  · have := hdense 1 (fun z _ hgz => absurd ⟨z, hgz⟩ hz) 0 trivial
    simp at this

/-- `restrictAxis s g` evaluated at `a` is `g` at the point `a` of the `s`-axis. -/
theorem eval_restrictAxis (s : Fin 1 ⊕ Fin 1) (g : MvPolynomial (Fin 1 ⊕ Fin 1) K) (a : K) :
    (restrictAxis s g).eval a = eval (Pi.single s a) g := by
  have : (Polynomial.evalRingHom a).comp (restrictAxis s) = eval (Pi.single s a) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [restrictAxis]) fun t => ?_
    by_cases h : t = s <;> simp [restrictAxis, h, Pi.single_apply]
  exact RingHom.congr_fun this g

/-- Restricting to the `s`-axis commutes with `∂/∂s`. -/
theorem derivative_restrictAxis (s : Fin 1 ⊕ Fin 1) (g : MvPolynomial (Fin 1 ⊕ Fin 1) K) :
    Polynomial.derivative (restrictAxis s g) = restrictAxis s (pderiv s g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [restrictAxis]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp =>
    by_cases h : t = s
    · subst h; simp only [restrictAxis, coe_eval₂Hom] at hp
      simp [restrictAxis, Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, hp]; ring
    · simp [restrictAxis, Derivation.leibniz, pderiv_X, Pi.single_apply, h, Ne.symm h]

/-- A polynomial vanishing on the `s`-axis away from the origin has `∂g/∂s = 0` and `g = 0`
at the origin. -/
theorem axis_vanish (s : Fin 1 ⊕ Fin 1) (g : MvPolynomial (Fin 1 ⊕ Fin 1) K)
    (hg : ∀ a : K, a ≠ 0 → eval (Pi.single s a) g = 0) :
    eval 0 g = 0 ∧ eval 0 (pderiv s g) = 0 := by
  have hz : restrictAxis s g = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (s := {0}ᶜ)
      (fun a ha => ?_) (Set.finite_singleton 0).infinite_compl)
    simpa [Polynomial.IsRoot, eval_restrictAxis] using hg a ha
  have h0 := eval_restrictAxis s g 0
  have h1 := eval_restrictAxis s (pderiv s g) 0
  rw [hz, Polynomial.eval_zero, Pi.single_zero] at h0
  rw [← derivative_restrictAxis, hz, Polynomial.derivative_zero, Polynomial.eval_zero,
    Pi.single_zero] at h1
  exact ⟨h0.symm, h1.symm⟩

/-- The points of the two axes lie on the cross. -/
theorem single_mem_cross (s : Fin 1 ⊕ Fin 1) (a : K) : Pi.single s a ∈ cross (K := K) := by
  rcases s with i | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;> simp [cross]

/-- The Zariski tangent space of the cross at the node is 2-dimensional. -/
theorem tangentSpace_cross_zero : tangentSpace cross (0 : Fin 1 ⊕ Fin 1 → K) = ⊤ :=
  eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun g => (Submodule.mem_iInf _).2 fun hg => by
    have hd : ∀ s, eval 0 (pderiv s g) = 0 := fun s => (axis_vanish s g fun a _ =>
      mem_vanishingIdeal_iff.1 hg _ (single_mem_cross s a)).2
    simp at hd
    simp [Fintype.linearCombination_apply, hd]

/-- The cross `{xξ = 0}` is not strongly isotropic (its tangent space at the node is
everything). -/
theorem not_isStronglyIsotropic_cross : ¬ IsStronglyIsotropic (cross (K := K)) := fun h => by
  have := h 0 (by simp [cross]) ex (by rw [tangentSpace_cross_zero]; trivial) eξ
    (by rw [tangentSpace_cross_zero]; trivial)
  rw [symplecticForm_single] at this; exact one_ne_zero this

/-- The cross `{xξ = 0}` is isotropic: `ω` vanishes on its tangent spaces off the node. -/
theorem isIsotropic_cross : IsIsotropic (cross (K := K)) := by
  have hxξ : (X (Sum.inl 0) * X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 1) K) ∈
      vanishingIdeal K cross :=
    mem_vanishingIdeal_iff.2 fun (x : Fin 1 ⊕ Fin 1 → K) (hx : x ∈ cross) => by
      simp only [map_mul, aeval_X]; exact hx
  have htan : ∀ z v : Fin 1 ⊕ Fin 1 → K, v ∈ tangentSpace (cross (K := K)) z →
      v (Sum.inl 0) * z (Sum.inr 0) + v (Sum.inr 0) * z (Sum.inl 0) = 0 := fun z v hv => by
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv _) hxξ
    simpa [Fintype.linearCombination_apply, Derivation.leibniz, pderiv_X, Pi.single_apply,
      Fintype.sum_sum_type, add_comm, mul_comm] using this
  refine ⟨X (Sum.inl 0) + X (Sum.inr 0), fun f hf z hz => ?_, fun z hz hg v hv w hw => ?_⟩
  · by_cases hgz : eval z (X (Sum.inl 0) + X (Sum.inr 0)) = 0
    · have hz0 : z = 0 := by
        have h1 : z (Sum.inl 0) * z (Sum.inr 0) = 0 := hz
        have h2 : z (Sum.inl 0) + z (Sum.inr 0) = 0 := by simpa using hgz
        have h3 : z (Sum.inr 0) = 0 := by
          have : z (Sum.inr 0) ^ 2 = 0 := by linear_combination -h1 + z (Sum.inr 0) * h2
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
        funext s; rcases s with i | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _
        · simpa [h3] using h2
        · exact h3
      subst hz0
      exact (axis_vanish (Sum.inl 0) f fun a ha => hf _ (single_mem_cross _ a)
        (by simpa using ha)).1
    · exact hf z hz hgz
  · have hv' := htan z v hv
    have hw' := htan z w hw
    have hz' : z (Sum.inl 0) * z (Sum.inr 0) = 0 := hz
    have hg' : z (Sum.inl 0) + z (Sum.inr 0) ≠ 0 := by simpa using hg
    rw [symplecticForm_apply_fin1]
    rcases mul_eq_zero.1 hz' with h | h
    · have hξ : z (Sum.inr 0) ≠ 0 := by simpa [h] using hg'
      have a1 : v (Sum.inl 0) = 0 := by simpa [h, hξ] using hv'
      have a2 : w (Sum.inl 0) = 0 := by simpa [h, hξ] using hw'
      rw [a1, a2]; ring
    · have hx : z (Sum.inl 0) ≠ 0 := by simpa [h] using hg'
      have a1 : v (Sum.inr 0) = 0 := by simpa [h, hx] using hv'
      have a2 : w (Sum.inr 0) = 0 := by simpa [h, hx] using hw'
      rw [a1, a2]; ring

/-- Degenerate case: `∅` is semi-strongly isotropic. -/
theorem isSemiStronglyIsotropic_empty :
    IsSemiStronglyIsotropic (∅ : Set (Fin 1 ⊕ Fin 1 → K)) :=
  fun _ _ _ _ hmap x hx => (hmap x hx).elim

/-- All of `T*𝔸^1` is not semi-strongly isotropic (test with `Z' = 𝔸^2`, `φ = id`). -/
theorem not_isSemiStronglyIsotropic_univ :
    ¬ IsSemiStronglyIsotropic (Set.univ : Set (Fin 1 ⊕ Fin 1 → K)) := fun h => by
  have := h 2 0 Fin.elim0 (Sum.elim (fun _ => X 0) fun _ => X 1) (fun _ _ => trivial) 0
    (by simp [Set.range_eq_empty]) (fun y => ⟨0, Subsingleton.elim _ _⟩)
    (Pi.single 0 1) (Subsingleton.elim _ _) (Pi.single 1 1) (Subsingleton.elim _ _)
  simp [differential, symplecticForm_apply_fin1, pderiv_X] at this

/-- The zero section of `T*𝔸^1` is half-dimensional (`dim ≤ 1`). -/
theorem isHalfDimensional_zeroSection : IsHalfDimensional (zeroSection (K := K)) := by
  let ψ : MvPolynomial (Fin 1) K →+*
      MvPolynomial (Fin 1 ⊕ Fin 1) K ⧸ vanishingIdeal K (zeroSection (K := K)) :=
    (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom
  have hψ : Function.Surjective ψ := fun q => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨bind₁ (Sum.elim X fun _ => 0) q, Ideal.Quotient.eq.2 ?_⟩
    refine mem_vanishingIdeal_iff.2 fun z hz => ?_
    have hz' : (fun i => aeval (z ∘ Sum.inl) (Sum.elim X (fun _ => 0) i :
        MvPolynomial (Fin 1) K)) = z := by
      funext i; rcases i with a | a
      · simp
      · obtain rfl : a = 0 := Subsingleton.elim _ _
        simpa [zeroSection, eq_comm] using hz
    rw [map_sub, sub_eq_zero]
    change aeval z (rename Sum.inl _) = aeval z q
    rw [aeval_rename, aeval_bind₁, hz']
  refine (ringKrullDim_le_of_surjective ψ hψ).trans ?_
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]

/-- All of `T*𝔸^1` (dimension `2`) is not half-dimensional. -/
theorem not_isHalfDimensional_univ :
    ¬ IsHalfDimensional (Set.univ : Set (Fin 1 ⊕ Fin 1 → K)) := by
  rw [IsHalfDimensional, ringKrullDim_univ]
  simp

/-- `d(x²)*` at `x = 3` is multiplication by `6`. -/
theorem codifferential_sq :
    codifferential sq (fun _ => (3 : K)) = Fintype.linearCombination K fun _ _ => (6 : K) := by
  unfold codifferential; congr 1; funext j i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [sq, Derivation.leibniz_pow, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one,
    map_mul, map_pow, eval_X, map_natCast]
  norm_num

/-- `d(x²)` at `x = 3` is multiplication by `6`. -/
theorem differential_sq :
    differential sq (fun _ => (3 : K)) = Fintype.linearCombination K fun _ _ => (6 : K) := by
  unfold differential; congr 1; funext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [sq, Derivation.leibniz_pow, pderiv_X, Pi.single_eq_same, smul_eq_mul, mul_one,
    map_mul, map_pow, eval_X, map_natCast]
  norm_num

/-- The codifferential of the identity is the identity. -/
theorem codifferential_X {σ : Type} [Fintype σ] [DecidableEq σ] (x ξ : σ → K) :
    codifferential (X : σ → MvPolynomial σ K) x ξ = ξ := by
  funext i; simp [codifferential, Fintype.linearCombination_apply, pderiv_X, Pi.single_apply]

/-- The differential of the identity is the identity. -/
theorem differential_X {σ : Type} [Fintype σ] [DecidableEq σ] (x v : σ → K) :
    differential (X : σ → MvPolynomial σ K) x v = v := by
  funext i; simp [differential, Fintype.linearCombination_apply, pderiv_X, Pi.single_apply]

/-- The covector `1` over the critical point `0` of `x²` lies in `K_f`. -/
theorem critical_mem_codifferentialKernel :
    ((fun _ => 0), fun _ => 1) ∈
      codifferentialKernel (⊥ : Ideal (MvPolynomial (Fin 1) K)) sq := by
  refine ⟨by simp, ?_⟩
  convert Submodule.zero_mem _
  funext i; obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [codifferential, Fintype.linearCombination_apply, sq]

/-- The covector `1` over the regular point `1` of `x²` is not in `K_f`. -/
theorem one_not_mem_codifferentialKernel :
    ((fun _ => 1), fun _ => 1) ∉
      codifferentialKernel (⊥ : Ideal (MvPolynomial (Fin 1) K)) sq := by
  rintro ⟨-, h⟩
  rw [conormal_bot, Submodule.mem_bot] at h
  have := congrFun h 0
  simp [codifferential, Fintype.linearCombination_apply, sq] at this

/-- On `S = {x₁ = 0} ⊆ 𝔸^2`, `K_{S ↪ 𝔸^2}` is the conormal bundle: `(0, dx₁) ∈ K`. -/
theorem conormal_mem_codifferentialKernel :
    ((0 : Fin 2 → K), Pi.single 1 1) ∈
      codifferentialKernel (Ideal.span {(X 1 : MvPolynomial (Fin 2) K)}) X := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hg; simp
  · rw [codifferential_X]
    exact Submodule.subset_span ⟨X 1, Ideal.mem_span_singleton_self _, by
      funext i; simp [pderiv_X, Pi.single_apply, eq_comm]⟩

/-- `T*_1 𝔸^1`, the cotangent fibre over `x = 1`. -/
def fibreAtOne : Set (Fin 1 ⊕ Fin 1 → K) := {q | q (Sum.inl 0) = 1}

/-- Pulling `T*_1 𝔸^1` back along `x ↦ x²` gives covectors over `x = -1` (`φ(-1) = 1`). -/
theorem neg_one_mem_cotangentPullback :
    Sum.elim (fun _ => -1) (fun _ => 5) ∈ cotangentPullback ⊥ sq (fibreAtOne (K := K)) := by
  refine ⟨by simp, fun _ => -5 / 2, by simp [fibreAtOne, sq], ?_⟩
  convert Submodule.zero_mem _
  funext i; obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [codifferential, Fintype.linearCombination_apply, sq]

/-- Nothing over `x = 0` comes from `T*_1 𝔸^1` along `x ↦ x²`. -/
theorem zero_not_mem_cotangentPullback :
    Sum.elim (fun _ => 0) (fun _ => 5) ∉ cotangentPullback ⊥ sq (fibreAtOne (K := K)) := by
  rintro ⟨-, ξ, h, -⟩; simp [fibreAtOne, sq] at h

/-- The pullback of the zero section of `T*𝔸^2` to `S = {x₁ = 0}` is saturated by `dx₁`. -/
theorem conormal_mem_cotangentPullback :
    Sum.elim (0 : Fin 2 → K) (Pi.single 1 1) ∈
      cotangentPullback (Ideal.span {(X 1 : MvPolynomial (Fin 2) K)}) X
        {q | q ∘ Sum.inr = 0} := by
  refine ⟨fun g hg => ?_, 0, by funext i; simp, ?_⟩
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hg; simp
  · rw [codifferential_X]
    simp only [Sum.elim_comp_inr, Sum.elim_comp_inl, sub_zero]
    exact Submodule.subset_span ⟨X 1, Ideal.mem_span_singleton_self _, by
      funext i; simp [pderiv_X, Pi.single_apply, eq_comm]⟩

/-- Pulling back along the identity chart with no equations changes nothing. -/
theorem cotangentPullback_bot_X (n : ℕ) (N : Set (Fin n ⊕ Fin n → K)) :
    cotangentPullback ⊥ X N = N := by
  ext p
  have hp : Sum.elim (fun j => eval (p ∘ Sum.inl) (X j : MvPolynomial (Fin n) K))
      (p ∘ Sum.inr) = p := by
    funext i; rcases i with a | a <;> simp
  refine ⟨fun ⟨_, ξ, h, hξ⟩ => ?_, fun h => ⟨by simp, p ∘ Sum.inr, by rwa [hp], ?_⟩⟩
  · rw [conormal_bot, Submodule.mem_bot, codifferential_X, sub_eq_zero] at hξ
    subst hξ; rwa [hp] at h
  · rw [codifferential_X, sub_self]; exact Submodule.zero_mem _

/-- The codifferential of a map of zero loci carries conormal covectors to conormal covectors
(chain rule). -/
theorem codifferential_mem_conormal {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ K)) (φ : τ → MvPolynomial σ K)
    (hφ : ∀ g ∈ J, bind₁ φ g ∈ I) (x : σ → K) (ξ : τ → K)
    (hξ : ξ ∈ conormal J fun j => eval x (φ j)) : codifferential φ x ξ ∈ conormal I x := by
  induction hξ using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem ν hν =>
    obtain ⟨g, hg, rfl⟩ := hν
    refine Submodule.subset_span ⟨bind₁ φ g, hφ g hg, funext fun i => ?_⟩
    simp [codifferential, Fintype.linearCombination_apply, pderiv_bind₁, eval_bind₁']

/-- The saturated zero section `{(x, ξ) : x ∈ V(J), ξ ∈ conormal}` pulls back to the saturated
zero section. -/
theorem cotangentPullback_zero {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (I : Ideal (MvPolynomial σ K)) (J : Ideal (MvPolynomial τ K)) (φ : τ → MvPolynomial σ K)
    (hφ : ∀ g ∈ J, bind₁ φ g ∈ I) :
    cotangentPullback I φ {p | p ∘ Sum.inl ∈ zeroLocus K J ∧
        p ∘ Sum.inr ∈ conormal J (p ∘ Sum.inl)} =
      {q | q ∘ Sum.inl ∈ zeroLocus K I ∧ q ∘ Sum.inr ∈ conormal I (q ∘ Sum.inl)} := by
  ext q
  refine ⟨fun ⟨hq, ξ, ⟨_, hξ⟩, h⟩ => ⟨hq, ?_⟩, fun ⟨hq, h⟩ => ⟨hq, 0, ⟨fun g hg => ?_, ?_⟩, ?_⟩⟩
  · have := codifferential_mem_conormal I J φ hφ _ ξ (by simpa using hξ)
    simpa using Submodule.add_mem _ h this
  · have := hq _ (hφ g hg)
    simpa [eval_bind₁', Function.comp_def] using this
  · simpa using Submodule.zero_mem _
  · simpa using h

/-- The saturated zero section of `T*(Y) ×_Y U`: the conormal of `U`. -/
def zeroSectionSet (Y : SmoothCharts K) : Set (Fin Y.n ⊕ Fin Y.n → K) :=
  {p | p ∘ Sum.inl ∈ zeroLocus K (Ideal.span (Set.range Y.eqU)) ∧
    p ∘ Sum.inr ∈ conormal (Ideal.span (Set.range Y.eqU)) (p ∘ Sum.inl)}

/-- A subset of the saturated `T*𝔸^n|_U` lying over `U` lies in its saturation. -/
theorem subset_cotangentPullback_X {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (N : Set (Fin n ⊕ Fin n → K)) (p : Fin n ⊕ Fin n → K) (hp : p ∈ N)
    (hU : p ∘ Sum.inl ∈ zeroLocus K I) : p ∈ cotangentPullback I X N := by
  refine ⟨hU, p ∘ Sum.inr, ?_, by rw [codifferential_X, sub_self]; exact Submodule.zero_mem _⟩
  convert hp; funext s; rcases s with s | s <;> simp

/-- The zero section of `T*Y`, a subset of `T*Y` for every presented `Y`. -/
noncomputable def zeroSectionSubset (Y : SmoothCharts K) : Y.CotangentSubset where
  sets := zeroSectionSet Y
  sets_subset p hp := by
    refine ⟨hp.1, 0, ⟨by simpa [Function.comp_def] using hp.1, fun v _ _ => by simp⟩, ?_⟩
    simpa using hp.2
  saturated := by
    have := cotangentPullback_zero (K := K) (Ideal.span (Set.range Y.eqU))
      (Ideal.span (Set.range Y.eqU)) X (fun g hg => by simpa using hg)
    exact this
  compat := by
    rw [zeroSectionSet, cotangentPullback_zero _ _ _ (bind₁_mem_of_forall _ _ _ Y.src_mem),
      cotangentPullback_zero _ _ _ (bind₁_mem_of_forall _ _ _ Y.tgt_mem)]

/-- `𝔸^1` presented by its trivial groupoid (`R = U = 𝔸^1`, all structure maps the identity). -/
noncomputable abbrev affineLine : SmoothCharts K where
  n := 1
  c := 0
  eqU := ![]
  m := 1
  d := 0
  eqR := ![]
  src := X
  tgt := X
  unit := X
  inv := X
  comp i := X (Sum.inr i)
  src_mem j := j.elim0
  tgt_mem j := j.elim0
  unit_mem j := j.elim0
  inv_mem _ _ := by simp
  comp_mem _ _ _ _ := by simp
  unit_src _ _ _ := by simp
  unit_tgt _ _ _ := by simp
  inv_src _ _ _ := by simp
  inv_tgt _ _ _ := by simp
  comp_src _ _ _ _ _ := by simp
  comp_tgt _ _ _ h j := by simpa using (congrFun h j).symm
  unit_comp _ _ _ := by simp
  comp_unit _ _ _ := by simp
  inv_comp _ _ _ := by simp
  comp_inv _ _ _ := by simp
  assoc _ _ _ _ _ _ _ _ _ := by simp
  smooth_U _ _ _ := ⟨0, Subsingleton.elim _ _⟩
  smooth_R _ _ _ := ⟨0, Subsingleton.elim _ _⟩
  smooth_src r _ w _ := ⟨w, Subsingleton.elim _ _, differential_X r w⟩
  smooth_tgt r _ w _ := ⟨w, Subsingleton.elim _ _, differential_X r w⟩

/-- `B𝔾_m = [pt/𝔾_m]`: `U = 𝔸^0`, `R = 𝔾_m = {ty = 1} ⊆ 𝔸^2`, multiplication as composition. -/
noncomputable abbrev classifyingGm : SmoothCharts K where
  n := 0
  c := 0
  eqU := ![]
  m := 2
  d := 1
  eqR := ![X 0 * X 1 - 1]
  src := ![]
  tgt := ![]
  unit := ![1, 1]
  inv := ![X 1, X 0]
  comp := ![X (Sum.inl 0) * X (Sum.inr 0), X (Sum.inl 1) * X (Sum.inr 1)]
  src_mem j := j.elim0
  tgt_mem j := j.elim0
  unit_mem j := by fin_cases j; simp
  inv_mem r hr := by
    rw [mem_zeroLocus_span_range] at hr ⊢
    intro i; fin_cases i; have := hr 0; simp at this ⊢; linear_combination this
  comp_mem p h1 h2 _ := by
    rw [mem_zeroLocus_span_range] at h1 h2 ⊢
    intro i; fin_cases i; have a := h1 0; have b := h2 0; simp at a b ⊢
    linear_combination (p (Sum.inr 0) * p (Sum.inr 1)) * a + b
  unit_src _ _ j := j.elim0
  unit_tgt _ _ j := j.elim0
  inv_src _ _ j := j.elim0
  inv_tgt _ _ j := j.elim0
  comp_src _ _ _ _ j := j.elim0
  comp_tgt _ _ _ _ j := j.elim0
  unit_comp _ _ i := by fin_cases i <;> simp
  comp_unit _ _ i := by fin_cases i <;> simp
  inv_comp r hr i := by
    rw [mem_zeroLocus_span_range] at hr; have := hr 0; simp at this
    fin_cases i <;> simp <;> linear_combination this
  comp_inv r hr i := by
    rw [mem_zeroLocus_span_range] at hr; have := hr 0; simp at this
    fin_cases i <;> simp <;> linear_combination this
  assoc _ _ _ _ _ _ _ _ i := by fin_cases i <;> simp <;> ring
  smooth_U _ _ _ := ⟨0, Subsingleton.elim _ _⟩
  smooth_R r hr w := by
    rw [mem_zeroLocus_span_range] at hr; have := hr 0; simp at this
    refine ⟨![0, w 0 * r 1], funext fun j => ?_⟩
    fin_cases j
    simp [differential, Fintype.linearCombination_apply, Derivation.leibniz, pderiv_X,
      Pi.single_apply]
    linear_combination (w 0) * this
  smooth_src _ _ _ _ := ⟨0, map_zero _, Subsingleton.elim _ _⟩
  smooth_tgt _ _ _ _ := ⟨0, map_zero _, Subsingleton.elim _ _⟩

/-- `[𝔸^1/𝔾_m]`, `𝔾_m` scaling `𝔸^1`: `R = 𝔾_m × 𝔸^1 ∋ (t, y, x)` (`ty = 1`), an arrow
`x → tx`; the target is a non-identity chart map. -/
noncomputable abbrev scalingLine : SmoothCharts K where
  n := 1
  c := 0
  eqU := ![]
  m := 3
  d := 1
  eqR := ![X 0 * X 1 - 1]
  src := ![X 2]
  tgt := ![X 0 * X 2]
  unit := ![1, 1, X 0]
  inv := ![X 1, X 0, X 0 * X 2]
  comp := ![X (Sum.inl 0) * X (Sum.inr 0), X (Sum.inl 1) * X (Sum.inr 1), X (Sum.inr 2)]
  src_mem j := j.elim0
  tgt_mem j := j.elim0
  unit_mem j := by fin_cases j; simp
  inv_mem r hr := by
    rw [mem_zeroLocus_span_range] at hr ⊢
    intro i; fin_cases i; have := hr 0; simp at this ⊢; linear_combination this
  comp_mem p h1 h2 _ := by
    rw [mem_zeroLocus_span_range] at h1 h2 ⊢
    intro i; fin_cases i; have a := h1 0; have b := h2 0; simp at a b ⊢
    linear_combination (p (Sum.inr 0) * p (Sum.inr 1)) * a + b
  unit_src _ _ j := by fin_cases j; simp
  unit_tgt _ _ j := by fin_cases j; simp
  inv_src _ _ j := by fin_cases j; simp
  inv_tgt r hr j := by
    rw [mem_zeroLocus_span_range] at hr; have := hr 0; simp at this
    fin_cases j; simp; linear_combination (r 2) * this
  comp_src _ _ _ _ j := by fin_cases j; simp
  comp_tgt p _ _ h j := by
    have h0 := congrFun h 0; simp at h0
    fin_cases j; simp; rw [h0]; ring
  unit_comp _ _ i := by fin_cases i <;> simp
  comp_unit _ _ i := by fin_cases i <;> simp
  inv_comp r hr i := by
    rw [mem_zeroLocus_span_range] at hr; have := hr 0; simp at this
    fin_cases i <;> simp <;> linear_combination this
  comp_inv r hr i := by
    rw [mem_zeroLocus_span_range] at hr; have := hr 0; simp at this
    fin_cases i <;> simp <;> linear_combination this
  assoc _ _ _ _ _ _ _ _ i := by fin_cases i <;> simp <;> ring
  smooth_U _ _ _ := ⟨0, Subsingleton.elim _ _⟩
  smooth_R r hr w := by
    rw [mem_zeroLocus_span_range] at hr; have := hr 0; simp at this
    refine ⟨![0, w 0 * r 1, 0], funext fun j => ?_⟩
    fin_cases j
    simp [differential, Fintype.linearCombination_apply, Derivation.leibniz, pderiv_X,
      Pi.single_apply, Fin.sum_univ_three]
    linear_combination (w 0) * this
  smooth_src r _ w _ := by
    refine ⟨![0, 0, w 0], funext fun j => ?_, funext fun j => ?_⟩ <;> fin_cases j <;>
      simp [differential, Fintype.linearCombination_apply, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Fin.sum_univ_three]
  smooth_tgt r hr w _ := by
    rw [mem_zeroLocus_span_range] at hr; have := hr 0; simp at this
    refine ⟨![0, 0, w 0 * r 1], funext fun j => ?_, funext fun j => ?_⟩ <;> fin_cases j <;>
      simp [differential, Fintype.linearCombination_apply, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Fin.sum_univ_three]
    linear_combination (w 0) * this

/-- Over an atlas with no equations the saturated zero section is `{ξ = 0}`. -/
theorem zeroSectionSet_eq {Y : SmoothCharts K} (h : Ideal.span (Set.range Y.eqU) = ⊥) :
    zeroSectionSet Y = {p | p ∘ Sum.inr = 0} := by
  ext p; simp [zeroSectionSet, h, conormal_bot]

/-- `T*(𝔸^1) ×_{𝔸^1} 𝔸^1` is all of `T*𝔸^1`. -/
theorem cotangent_affineLine : (affineLine (K := K)).cotangent = Set.univ := by
  refine Set.eq_univ_of_forall fun p => subset_cotangentPullback_X _ _ p ⟨by simp, ?_⟩ (by simp)
  intro v _ hv
  have : v = 0 := by simpa [differential_X] using hv
  simp [this]

/-- A computation of `SmoothCharts.cotangent` at a non-identity chart map: on `[𝔸^1/𝔾_m]`,
`T*Y ×_Y 𝔸^1 = {xξ = 0}` omits `(x, ξ) = (1, 1)` (it would be everything without the orbit
condition). -/
theorem not_mem_cotangent_scalingLine :
    (Sum.elim (fun _ => 1) fun _ => 1) ∉ (scalingLine (K := K)).cotangent := by
  rintro ⟨-, ξ, ⟨-, hker⟩, hξ⟩
  have hξ1 : ξ = fun _ => 1 := by
    rw [span_range_fin_zero, conormal_bot, Submodule.mem_bot, codifferential_X, sub_eq_zero]
      at hξ
    exact hξ.symm
  subst hξ1
  have := hker ![1, -1, 0] (funext fun j => by
      fin_cases j; simp [differential, Fintype.linearCombination_apply, Derivation.leibniz,
        pderiv_X, Pi.single_apply, Fin.sum_univ_three])
    (funext fun j => by
      fin_cases j; simp [differential, Fintype.linearCombination_apply, pderiv_X,
        Pi.single_apply, Fin.sum_univ_three])
  simp [differential, Fintype.linearCombination_apply, Derivation.leibniz, pderiv_X,
    Pi.single_apply, Fin.sum_univ_three] at this

/-- The zero section of `T*[𝔸^1/𝔾_m]`; its compatibility along the non-identity target
`(t, x) ↦ tx` is the chain-rule argument of `zeroSectionSubset`. -/
noncomputable def scalingLineZero : (scalingLine (K := K)).CotangentSubset :=
  zeroSectionSubset scalingLine

/-- A point of `T*𝔸^1` off the fixed locus is not `𝔾_m`-stable: `{(1, 0)}` fails the
compatibility along `src, tgt` of `[𝔸^1/𝔾_m]`. -/
theorem not_compat_scalingLine :
    cotangentPullback (Ideal.span (Set.range (scalingLine (K := K)).eqR)) scalingLine.src
        {p | p (Sum.inl 0) = 1 ∧ p (Sum.inr 0) = 0} ≠
      cotangentPullback (Ideal.span (Set.range (scalingLine (K := K)).eqR)) scalingLine.tgt
        {p | p (Sum.inl 0) = 1 ∧ p (Sum.inr 0) = 0} := by
  intro h
  have hmem : Sum.elim ![2, 1 / 2, 1] 0 ∈
      cotangentPullback (Ideal.span (Set.range (scalingLine (K := K)).eqR)) scalingLine.src
        {p | p (Sum.inl 0) = 1 ∧ p (Sum.inr 0) = 0} := by
    refine ⟨(mem_zeroLocus_span_range _ _).2 fun i => by fin_cases i; norm_num, 0,
      by simp, by simpa using Submodule.zero_mem _⟩
  rw [h] at hmem
  obtain ⟨-, ξ, ⟨h1, -⟩, -⟩ := hmem
  simp [Function.comp_def] at h1 <;> norm_num at h1

/-- The whole of `T*𝔸^1`, a subset of `T*𝔸^1`. -/
noncomputable def fullSubset : (affineLine (K := K)).CotangentSubset where
  sets := Set.univ
  sets_subset := by rw [cotangent_affineLine]
  saturated := by
    rw [show Ideal.span (Set.range (affineLine (K := K)).eqU) = ⊥ from span_range_fin_zero _]
    exact cotangentPullback_bot_X 1 _
  compat := rfl

/-- `T*𝔸^1` minus its zero section. -/
noncomputable def puncturedSubset : (affineLine (K := K)).CotangentSubset where
  sets := zeroSectionᶜ
  sets_subset := by rw [cotangent_affineLine]; exact Set.subset_univ _
  saturated := by
    rw [show Ideal.span (Set.range (affineLine (K := K)).eqU) = ⊥ from span_range_fin_zero _]
    exact cotangentPullback_bot_X 1 _
  compat := rfl

/-- The zero section of `T*𝔸^1`, as a subset of `T*Y`, is `{ξ = 0}`. -/
theorem zeroSectionSubset_affineLine_sets :
    (zeroSectionSubset (affineLine (K := K))).sets = zeroSection := by
  have h : Ideal.span (Set.range (affineLine (K := K)).eqU) = ⊥ := span_range_fin_zero _
  change zeroSectionSet affineLine = _
  rw [zeroSectionSet_eq h]
  ext p; simp [zeroSection, funext_iff]

/-- The zero section of `T*𝔸^1` is closed. -/
theorem isClosed_zeroSectionSubset : (zeroSectionSubset (affineLine (K := K))).IsClosed :=
  ⟨{(X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 1) K)}, by
    rw [zeroSectionSubset_affineLine_sets]; ext p; simp [zeroSection]⟩

/-- `T*𝔸^1 ∖ 0` is locally closed. -/
theorem isLocallyClosed_puncturedSubset : (puncturedSubset (K := K)).IsLocallyClosed :=
  ⟨∅, {(X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 1) K)}, by
    ext p; simp [puncturedSubset, zeroSection]⟩

/-- `T*𝔸^1 ∖ 0` is not closed. -/
theorem not_isClosed_puncturedSubset : ¬ (puncturedSubset (K := K)).IsClosed := fun h => by
  obtain ⟨s, hs⟩ := h
  have h0 : (0 : Fin 1 ⊕ Fin 1 → K) ∉ puncturedSubset.sets := by
    simp [puncturedSubset, zeroSection]
  rw [hs] at h0
  have h0' : ¬ ∀ g ∈ s, eval 0 g = 0 := h0
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ s, eval 0 g ≠ 0 := by
    by_contra hc; exact h0' fun g hg => by_contra fun hne => hc ⟨g, hg, hne⟩
  have hprod : g * X (Sum.inr 0) = 0 := MvPolynomial.funext fun x => by
    by_cases hx : x (Sum.inr 0) = 0
    · simp [hx]
    · have : x ∈ puncturedSubset.sets := by simpa [puncturedSubset, zeroSection] using hx
      rw [hs] at this; simp [this g hg]
  rcases mul_eq_zero.1 hprod with hg' | hX
  · exact hg0 (by simp [hg'])
  · exact X_ne_zero _ hX

/-- The zero section of `T*𝔸^1` is isotropic, as a subset of `T*Y`. -/
theorem zeroSectionSubset_isIsotropic : (zeroSectionSubset (affineLine (K := K))).IsIsotropic := by
  show IsIsotropic (zeroSectionSubset affineLine).sets
  rw [zeroSectionSubset_affineLine_sets]; exact isIsotropic_zeroSection

/-- The zero section of `T*𝔸^1` is strongly isotropic, as a subset of `T*Y`. -/
theorem zeroSectionSubset_isStronglyIsotropic :
    (zeroSectionSubset (affineLine (K := K))).IsStronglyIsotropic := by
  show IsStronglyIsotropic (zeroSectionSubset affineLine).sets
  rw [zeroSectionSubset_affineLine_sets]; exact isStronglyIsotropic_zeroSection

/-- On a stack, the zero section of `T*(𝔸^1)` is half-dimensional. -/
theorem zeroSectionSubset_isHalfDimensional :
    (zeroSectionSubset (affineLine (K := K))).IsHalfDimensional := by
  show IsHalfDimensional (zeroSectionSubset affineLine).sets
  rw [zeroSectionSubset_affineLine_sets]; exact isHalfDimensional_zeroSection

/-- On `[𝔸^1/𝔾_m]`: its zero section is half-dimensional. -/
theorem zeroSectionSubset_scalingLine_isHalfDimensional :
    (zeroSectionSubset (scalingLine (K := K))).IsHalfDimensional := by
  have h : Ideal.span (Set.range (scalingLine (K := K)).eqU) = ⊥ := span_range_fin_zero _
  change IsHalfDimensional (zeroSectionSet scalingLine)
  rw [zeroSectionSet_eq h]
  convert isHalfDimensional_zeroSection (K := K) using 2
  ext p; simp [zeroSection, funext_iff]

/-- `T*𝔸^1` is not isotropic, as a subset of `T*Y`. -/
theorem not_holds_isIsotropic_fullSubset : ¬ (fullSubset (K := K)).Holds fun _ => IsIsotropic :=
  fun h => not_isIsotropic_univ h

/-- `T*𝔸^1` is not strongly isotropic, as a subset of `T*Y`. -/
theorem not_isStronglyIsotropic_fullSubset : ¬ (fullSubset (K := K)).IsStronglyIsotropic :=
  fun h => not_isStronglyIsotropic_univ h

/-- `T*𝔸^1` is not half-dimensional, as a subset of `T*Y`. -/
theorem not_isHalfDimensional_fullSubset : ¬ (fullSubset (K := K)).IsHalfDimensional :=
  fun h => not_isHalfDimensional_univ h

/-- The relative dimension of `𝔸^1 → 𝔸^1` is `0`. -/
theorem affineLine_relDim (u : Fin 1 → K) : (affineLine (K := K)).relDim u = 0 := by
  rw [SmoothCharts.relDim, Submodule.finrank_eq_zero, eq_bot_iff]
  rintro v ⟨-, hv⟩
  exact (Submodule.mem_bot _).2 (by simpa [differential_X] using hv)

/-- `𝔸^1` is good. -/
theorem affineLine_isGood : (affineLine (K := K)).IsGood := fun u _ => by
  rw [cotangent_affineLine, affineLine_relDim, ringKrullDim_univ]
  erw [zeroLocus_span_range_fin_zero, ringKrullDim_univ]
  norm_num

/-- The relative dimension of `pt → B𝔾_m` is `dim 𝔾_m = 1`, computed from the groupoid. -/
theorem classifyingGm_relDim : (classifyingGm (K := K)).relDim 0 = 1 := by
  set f := differential (classifyingGm (K := K)).eqR
    fun i => eval (0 : Fin 0 → K) ((classifyingGm (K := K)).unit i) with hf
  have hmem : (fun i => eval (0 : Fin 0 → K) ((classifyingGm (K := K)).unit i)) ∈
      zeroLocus K (Ideal.span (Set.range (classifyingGm (K := K)).eqR)) :=
    (mem_zeroLocus_span_range _ _).2 fun i => by fin_cases i; simp
  have hsurj := (classifyingGm (K := K)).smooth_R _ hmem
  have htop : LinearMap.ker (differential (classifyingGm (K := K)).src
      fun i => eval (0 : Fin 0 → K) ((classifyingGm (K := K)).unit i)) = ⊤ :=
    LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrn
  have e : 1 + Module.finrank K (LinearMap.ker f) = 2 := hrn
  rw [SmoothCharts.relDim, htop, inf_top_eq]
  change Module.finrank K (LinearMap.ker f) = 1
  omega

/-- `relDim` agrees with `Module.finrank` of the Lie algebra `K` of `𝔾_m`. -/
theorem classifyingGm_relDim_eq_finrank :
    (classifyingGm (K := K)).relDim 0 = Module.finrank K (Fin 1 → K) := by
  rw [classifyingGm_relDim, Module.finrank_fin_fun]

/-- `B𝔾_m` is not good: `dim T*B𝔾_m = -1 ≠ -2 = 2 dim B𝔾_m`. -/
theorem not_classifyingGm_isGood : ¬ (classifyingGm (K := K)).IsGood := fun h => by
  have hc : (classifyingGm (K := K)).cotangent = Set.univ :=
    Set.eq_univ_of_forall fun p => subset_cotangentPullback_X _ _ p
      ⟨by simp, fun v _ _ => by simp⟩ (by simp)
  have := h 0 (by simp)
  rw [hc, classifyingGm_relDim, ringKrullDim_univ] at this
  erw [zeroLocus_span_range_fin_zero, ringKrullDim_univ] at this
  norm_num at this

end AlgebraicGeometry.Cotangent.Sanity
