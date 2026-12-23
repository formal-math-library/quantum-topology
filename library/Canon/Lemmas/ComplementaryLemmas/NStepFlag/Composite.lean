import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Moving a line between two blocks of a flag

A flag of vector bundles gives a family of total Chern classes, one for each block, which we read as
power series with constant coefficient `1`.  A step moves a line with first Chern class `x` from
one block to another: the first series is divided by `1 + x X`, the second is multiplied by it.
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open PowerSeries

section Lines

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The total Chern class `1 + x X` of a line. -/
def lin (x : R) : R⟦X⟧ := 1 + C x * X

/-- The inverse of `1 + x X`. -/
def linInv (x : R) : R⟦X⟧ := mk fun n => (-x) ^ n

/-- The series `linInv x` is the inverse of the class of the line. -/
theorem lin_mul_linInv (x : R) : lin x * linInv x = 1 := by
  ext n
  rw [lin, add_mul, one_mul, map_add, mul_assoc, coeff_C_mul]
  cases n with
  | zero => simp [linInv]
  | succ n => simp [linInv, coeff_succ_X_mul, pow_succ, coeff_one]; ring

/-- A map of rings takes the class of a line to the class of its image. -/
theorem map_lin (φ : R →+* S) (x : R) : (lin x).map φ = lin (φ x) := by
  simp [lin]

/-- The inverse class of a line is natural in the ring. -/
theorem map_linInv (φ : R →+* S) (x : R) : (linInv x).map φ = linInv (φ x) := by
  ext n; simp [linInv]

/-- The coefficients of a class times the class of a line. -/
theorem coeff_mul_lin (c : R⟦X⟧) (x : R) (a : ℕ) :
    coeff (a + 1) (c * lin x) = coeff (a + 1) c + x * coeff a c := by
  rw [lin, mul_add, mul_one, map_add, ← mul_assoc, coeff_succ_mul_X, mul_comm c, coeff_C_mul]

/-- The coefficients of `c` vanish from `n` on. -/
def Below (n : ℕ) (c : R⟦X⟧) : Prop := ∀ a, n ≤ a → coeff a c = 0

/-- The vanishing of the coefficients from `n` on is kept by maps of rings. -/
theorem Below.map {n : ℕ} {c : R⟦X⟧} (h : Below n c) (φ : R →+* S) : Below n (c.map φ) :=
  fun a ha => by rw [coeff_map, h a ha, map_zero]

/-- Adding a line to a bundle raises its rank by at most one. -/
theorem Below.mul_lin {n : ℕ} {c : R⟦X⟧} (h : Below (n - 1) c) (x : R) : Below n (c * lin x)
  | 0, ha => by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      h 0 (by omega), zero_mul]
  | a + 1, ha => by
    rw [coeff_mul_lin, h _ (by omega), h _ (by omega), mul_zero, add_zero]

variable {β : Type*} [DecidableEq β]

/-- The factor by which the class of the block `b` changes when a line of class `x` moves from the
block `f` to the block `t`. -/
def factor (f t : β) (x : R) (b : β) : R⟦X⟧ :=
  if b = t then lin x else if b = f then linInv x else 1

/-- The change of the classes in a step is natural in the ring. -/
theorem map_factor (φ : R →+* S) (f t : β) (x : R) (b : β) :
    (factor f t x b).map φ = factor f t (φ x) b := by
  unfold factor
  split_ifs <;> simp only [map_lin, map_linInv, map_one]

end Lines

variable {β : Type*} [DecidableEq β] {B S T P : Type} [CommRing B] [CommRing S] [CommRing T]
  [CommRing P]

/-- The ring `S` is the universal one over the ring `B`, with blocks of the ranks `n` and of the
classes `u`, in which a line of class `x₂` moves from the block `f₂` to `t₂` and then a line of
class `x₁` from `f₁` to `t₁`; the map `l` gives the classes of the blocks afterwards. -/
structure IsComposite (v : β → P⟦X⟧) (n : β → ℕ) (u : β → B⟦X⟧) (f₁ t₁ f₂ t₂ : β) (l : P →+* S)
    (r : B →+* S) (x₁ x₂ : S) : Prop where
  left (b : β) : (v b).map l = (u b).map r * factor f₂ t₂ x₂ b * factor f₁ t₁ x₁ b
  root₂ : Below (n f₂) ((u f₂).map r * linInv x₂)
  root₁ : Below (if f₁ = t₂ then n f₁ + 1 else if f₁ = f₂ then n f₁ - 1 else n f₁)
    ((u f₁).map r * factor f₂ t₂ x₂ f₁ * linInv x₁)
  lift {R : Type} [CommRing R] (φ : B →+* R) (y₁ y₂ : R) :
    Below (n f₂) ((u f₂).map φ * linInv y₂) →
    Below (if f₁ = t₂ then n f₁ + 1 else if f₁ = f₂ then n f₁ - 1 else n f₁)
      ((u f₁).map φ * factor f₂ t₂ y₂ f₁ * linInv y₁) →
    ∃ ψ : S →+* R, ψ.comp r = φ ∧ ψ x₁ = y₁ ∧ ψ x₂ = y₂

variable {v : β → P⟦X⟧} {n : β → ℕ} {u : β → B⟦X⟧} {f₁ t₁ f₂ t₂ : β} {l : P →+* S} {r : B →+* S}
  {x₁ x₂ : S} {l' : P →+* T} {r' : B →+* T} {y₁ y₂ : T}

/-- The steps in the other order: a map of rings, if the second line doesn't come from a block that
the first step changes. -/
theorem IsComposite.exists_ringHom
    (hP : ∀ {R : Type} [CommRing R] (φ ψ : P →+* R), (∀ b, (v b).map φ = (v b).map ψ) → φ = ψ)
    (hS : IsComposite v n u f₁ t₁ f₂ t₂ l r x₁ x₂) (hT : IsComposite v n u f₂ t₂ f₁ t₁ l' r' y₂ y₁)
    (h₁ : f₂ ≠ t₁) (h₂ : f₂ ≠ f₁) :
    ∃ ψ : S →+* T, ψ.comp r = r' ∧ ψ.comp l = l' ∧ ψ x₁ = y₁ ∧ ψ x₂ = y₂ := by
  have e₂ : Below (n f₂) ((u f₂).map r' * linInv y₂) := by
    have := hT.root₁
    rwa [if_neg h₁, if_neg h₂, factor, if_neg h₁, if_neg h₂, mul_one] at this
  have e₁ : Below (if f₁ = t₂ then n f₁ + 1 else if f₁ = f₂ then n f₁ - 1 else n f₁)
      ((u f₁).map r' * factor f₂ t₂ y₂ f₁ * linInv y₁) := by
    have := hT.root₂
    by_cases h : f₁ = t₂
    · rw [if_pos h, factor, if_pos h, mul_right_comm]
      exact Below.mul_lin (n := n f₁ + 1) this y₂
    · rwa [if_neg h, if_neg h₂.symm, factor, if_neg h, if_neg h₂.symm, mul_one]
  obtain ⟨ψ, hr, hx₁, hx₂⟩ := hS.lift r' y₁ y₂ e₂ e₁
  refine ⟨ψ, hr, hP _ _ fun b => ?_, hx₁, hx₂⟩
  have : (v b).map (ψ.comp l) = ((v b).map l).map ψ := by
    rw [PowerSeries.map_comp]; rfl
  rw [this, hS.left, hT.left, map_mul, map_mul, map_factor, map_factor, hx₁, hx₂,
    mul_right_comm]
  congr 2
  rw [← hr, PowerSeries.map_comp]; rfl

/-- The steps in the other order: if the second line comes from the block to which the first one
goes, multiplication by the difference of the lines descends to a map. -/
theorem IsComposite.exists_mul
    (hP : ∀ {R : Type} [CommRing R] (φ ψ : P →+* R), (∀ b, (v b).map φ = (v b).map ψ) → φ = ψ)
    (hS : IsComposite v n u f₁ t₁ f₂ t₂ l r x₁ x₂) (hT : IsComposite v n u f₂ t₂ f₁ t₁ l' r' y₂ y₁)
    (h₁ : f₂ = t₁) (h₂ : f₁ ≠ f₂) (h₃ : f₁ ≠ t₂) (hu : Below (n f₂ + 1) (u f₂)) :
    ∃ g : S →+ T, (∀ p s, g (l p * s) = l' p * g s) ∧ (∀ b s, g (r b * s) = r' b * g s) ∧
      ∀ a b, g (x₁ ^ a * x₂ ^ b) = (y₁ - y₂) * (y₁ ^ a * y₂ ^ b) := by
  let J : Ideal T := Ideal.torsionOf T T (y₁ - y₂)
  let π : T →+* T ⧸ J := Ideal.Quotient.mk J
  let m : (T ⧸ J) →ₗ[T] T := (Submodule.span T {y₁ - y₂}).subtype ∘ₗ
    (Ideal.quotTorsionOfEquivSpanSingleton T T (y₁ - y₂)).toLinearMap
  have hm (t : T) : m (π t) = t * (y₁ - y₂) :=
    congrArg Subtype.val (Ideal.quotTorsionOfEquivSpanSingleton_apply_mk (y₁ - y₂) t)
  have e₁ : Below (n f₁) ((u f₁).map r' * linInv y₁) := hT.root₂
  have e₂ : Below (n f₂ + 1) ((u f₂).map r' * lin y₁ * linInv y₂) := by
    have := hT.root₁
    rwa [if_pos h₁, factor, if_pos h₁] at this
  have e₃ : Below (n f₂) ((u f₂).map (π.comp r') * linInv (π y₂)) := fun a ha => by
    rw [PowerSeries.map_comp, RingHom.comp_apply, ← map_linInv, ← map_mul, coeff_map,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_torsionOf_iff, smul_eq_mul]
    set c := (u f₂).map r' * linInv y₂ with hc
    have c₁ : coeff (a + 1) (c * lin y₂) = 0 := by
      rw [hc, mul_assoc, mul_comm (linInv y₂), lin_mul_linInv, mul_one]
      exact (hu.map r') _ (by omega)
    have c₂ : coeff (a + 1) (c * lin y₁) = 0 := by
      rw [hc, mul_right_comm]
      exact e₂ _ (by omega)
    rw [coeff_mul_lin] at c₁ c₂
    linear_combination c₂ - c₁
  have e₄ : Below (if f₁ = t₂ then n f₁ + 1 else if f₁ = f₂ then n f₁ - 1 else n f₁)
      ((u f₁).map (π.comp r') * factor f₂ t₂ (π y₂) f₁ * linInv (π y₁)) := by
    rw [if_neg h₃, if_neg h₂, factor, if_neg h₃, if_neg h₂, mul_one, ← map_linInv,
      PowerSeries.map_comp, RingHom.comp_apply, ← map_mul]
    exact e₁.map π
  obtain ⟨ψ, hr, hx₁, hx₂⟩ := hS.lift (π.comp r') (π y₁) (π y₂) e₃ e₄
  have hl : ψ.comp l = π.comp l' := hP _ _ fun b => by
    rw [PowerSeries.map_comp, RingHom.comp_apply, PowerSeries.map_comp, RingHom.comp_apply,
      hS.left, hT.left, map_mul, map_mul, map_mul, map_mul, map_factor, map_factor, map_factor,
      map_factor, hx₁, hx₂, mul_right_comm, ← RingHom.comp_apply, ← PowerSeries.map_comp, hr,
      PowerSeries.map_comp, RingHom.comp_apply]
  have hmul (t : T) (q : T ⧸ J) : m (π t * q) = t * m q := m.map_smul t q
  refine ⟨m.toAddMonoidHom.comp ψ.toAddMonoidHom, fun p s => ?_, fun b s => ?_, fun a b => ?_⟩
  · change m (ψ (l p * s)) = l' p * m (ψ s)
    rw [map_mul, ← hmul]
    exact congrArg (fun q => m (q * ψ s)) (RingHom.congr_fun hl p)
  · change m (ψ (r b * s)) = r' b * m (ψ s)
    rw [map_mul, ← hmul]
    exact congrArg (fun q => m (q * ψ s)) (RingHom.congr_fun hr b)
  · change m (ψ (x₁ ^ a * x₂ ^ b)) = _
    rw [map_mul, map_pow, map_pow, hx₁, hx₂, ← map_pow, ← map_pow, ← map_mul, hm, mul_comm]

/-- The divided difference of the monomial `x ^ a * y ^ b`. -/
def divDiff (x y : S) (a b : ℕ) : S :=
  ∑ i ∈ Finset.range a, x ^ (a + b - 1 - i) * y ^ i -
    ∑ i ∈ Finset.range b, x ^ (a + b - 1 - i) * y ^ i

/-- The divided difference of a power of the second variable, step by step. -/
theorem divDiff_zero_succ (x y : S) (b : ℕ) :
    divDiff x y 0 (b + 1) = x * divDiff x y 0 b - y ^ b := by
  have (i : ℕ) (hi : i ∈ Finset.range b) :
      x * (x ^ (b - 1 - i) * y ^ i) = x ^ (b - i) * y ^ i := by
    rw [Finset.mem_range] at hi
    rw [← mul_assoc, ← pow_succ', show b - 1 - i + 1 = b - i by omega]
  simp only [divDiff, Finset.range_zero, Finset.sum_empty, zero_sub, zero_add, mul_neg,
    Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum,
    Finset.sum_congr rfl this]
  ring

/-- The divided difference after multiplication by the first variable. -/
theorem divDiff_succ (x y : S) (a b : ℕ) :
    divDiff x y (a + 1) b = y * divDiff x y a b + x ^ a * y ^ b := by
  have h (n : ℕ) : y * ∑ i ∈ Finset.range n, x ^ (a + b - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, x ^ (a + b - (i + 1)) * y ^ (i + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show a + b - 1 - i = a + b - (i + 1) by omega]; ring
  have h₁ := Finset.sum_range_succ' (fun i => x ^ (a + b - i) * y ^ i) b
  rw [Finset.sum_range_succ, show a + b - b = a by omega] at h₁
  rw [divDiff, divDiff, mul_sub, h, h, show a + 1 + b - 1 = a + b by omega, Finset.sum_range_succ']
  linear_combination -h₁

/-- Two lines that move from the block `f` to the block `t`: the divided difference. -/
theorem IsComposite.exists_dividedDifference {f t : β}
    (hP : ∀ {R : Type} [CommRing R] (φ ψ : P →+* R), (∀ b, (v b).map φ = (v b).map ψ) → φ = ψ)
    (hS : IsComposite v n u f t f t l r x₁ x₂) (h : f ≠ t) :
    ∃ g : S →+ S, (∀ p s, g (l p * s) = l p * g s) ∧ (∀ b s, g (r b * s) = r b * g s) ∧
      ∀ a b, g (x₁ ^ a * x₂ ^ b) = divDiff x₁ x₂ a b := by
  let ι : S →+* QuadraticAlgebra S 0 (x₁ - x₂) := algebraMap S _
  let ω : QuadraticAlgebra S 0 (x₁ - x₂) := ⟨0, 1⟩
  have hω : (ι x₁ - ω) * (ι x₂ + ω) = ι x₁ * ι x₂ := by
    ext
    · simp [ι, ω]
    · simp [ι, ω]; ring
  have hlin : lin (ι x₁ - ω) * lin (ι x₂ + ω) = lin (ι x₁) * lin (ι x₂) := by
    have h₁ : (C (ι x₁ - ω) * C (ι x₂ + ω) : (QuadraticAlgebra S 0 (x₁ - x₂))⟦X⟧) =
        C (ι x₁) * C (ι x₂) := by rw [← map_mul, hω, map_mul]
    simp only [lin, map_sub, map_add] at h₁ ⊢
    linear_combination X * X * h₁
  have hinv : linInv (ι x₂ + ω) * linInv (ι x₁ - ω) = linInv (ι x₂) * linInv (ι x₁) := by
    have e₁ := lin_mul_linInv (ι x₁)
    have e₂ := lin_mul_linInv (ι x₂)
    have e₃ := lin_mul_linInv (ι x₁ - ω)
    have e₄ := lin_mul_linInv (ι x₂ + ω)
    calc linInv (ι x₂ + ω) * linInv (ι x₁ - ω)
        = (lin (ι x₁) * linInv (ι x₁)) * (lin (ι x₂) * linInv (ι x₂)) *
            (linInv (ι x₂ + ω) * linInv (ι x₁ - ω)) := by rw [e₁, e₂, one_mul, one_mul]
      _ = (lin (ι x₁) * lin (ι x₂)) * (linInv (ι x₂) * linInv (ι x₁)) *
            (linInv (ι x₂ + ω) * linInv (ι x₁ - ω)) := by ring
      _ = (lin (ι x₁ - ω) * linInv (ι x₁ - ω)) * (lin (ι x₂ + ω) * linInv (ι x₂ + ω)) *
            (linInv (ι x₂) * linInv (ι x₁)) := by rw [← hlin]; ring
      _ = _ := by rw [e₃, e₄, one_mul, one_mul]
  have e₁ : Below (n f - 1)
      ((u f).map (ι.comp r) * factor f t (ι x₂ + ω) f * linInv (ι x₁ - ω)) := by
    have := hS.root₁
    rw [if_neg h, if_pos rfl, factor, if_neg h, if_pos rfl] at this
    rw [factor, if_neg h, if_pos rfl, mul_assoc, hinv, PowerSeries.map_comp, RingHom.comp_apply,
      ← map_linInv, ← map_linInv, ← map_mul, ← map_mul, ← mul_assoc]
    exact this.map ι
  have e₂ : Below (n f) ((u f).map (ι.comp r) * linInv (ι x₂ + ω)) := by
    have := e₁.mul_lin (ι x₁ - ω)
    rwa [factor, if_neg h, if_pos rfl, mul_assoc _ (linInv (ι x₁ - ω)),
      mul_comm (linInv (ι x₁ - ω)), lin_mul_linInv, mul_one] at this
  obtain ⟨ψ, hr, hx₁, hx₂⟩ := hS.lift (ι.comp r) (ι x₁ - ω) (ι x₂ + ω) e₂ (by
    rw [if_neg h, if_pos rfl]; exact e₁)
  have hfac (b : β) : factor f t (ι x₂ + ω) b * factor f t (ι x₁ - ω) b =
      factor f t (ι x₂) b * factor f t (ι x₁) b := by
    unfold factor
    split_ifs
    · rw [mul_comm, hlin, mul_comm]
    · exact hinv
    · rfl
  have hl : ψ.comp l = ι.comp l := hP _ _ fun b => by
    rw [PowerSeries.map_comp, RingHom.comp_apply, PowerSeries.map_comp, RingHom.comp_apply,
      hS.left, map_mul, map_mul, map_mul, map_mul, map_factor, map_factor, map_factor, map_factor,
      hx₁, hx₂, mul_assoc, hfac, mul_assoc, ← RingHom.comp_apply, ← PowerSeries.map_comp, hr,
      PowerSeries.map_comp, RingHom.comp_apply]
  let g : S →+ S := -((AddMonoidHom.mk' QuadraticAlgebra.im fun _ _ => rfl).comp ψ.toAddMonoidHom)
  have hg (s : S) : g s = -(ψ s).im := rfl
  have hmul (a : S) (z : QuadraticAlgebra S 0 (x₁ - x₂)) : (ι a * z).im = a * z.im := by
    simp [ι]
  refine ⟨g, fun p s => ?_, fun b s => ?_, fun a b => ?_⟩
  · have : ψ (l p) = ι (l p) := RingHom.congr_fun hl p
    rw [hg, hg, map_mul, this, hmul, mul_neg]
  · have : ψ (r b) = ι (r b) := RingHom.congr_fun hr b
    rw [hg, hg, map_mul, this, hmul, mul_neg]
  · have re₁ (z : QuadraticAlgebra S 0 (x₁ - x₂)) : ((ι x₁ - ω) * z).re = x₁ * z.re := by
      simp [ι, ω]
    have im₁ (z : QuadraticAlgebra S 0 (x₁ - x₂)) :
        ((ι x₁ - ω) * z).im = x₂ * z.im - z.re := by
      simp [ι, ω]; ring
    have re₂ (z : QuadraticAlgebra S 0 (x₁ - x₂)) : ((ι x₂ + ω) * z).re = x₂ * z.re := by
      simp [ι, ω]
    have im₂ (z : QuadraticAlgebra S 0 (x₁ - x₂)) :
        ((ι x₂ + ω) * z).im = x₁ * z.im + z.re := by
      simp [ι, ω]; ring
    have hre₂ (b : ℕ) : ((ι x₂ + ω) ^ b).re = x₂ ^ b := by
      induction b with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ b ih => rw [pow_succ', re₂, ih, pow_succ']
    have hre (a b : ℕ) : ((ι x₁ - ω) ^ a * (ι x₂ + ω) ^ b).re = x₁ ^ a * x₂ ^ b := by
      induction a with
      | zero => rw [pow_zero, pow_zero, one_mul, one_mul, hre₂]
      | succ a ih => rw [pow_succ', mul_assoc, re₁, ih, pow_succ', mul_assoc]
    rw [hg, map_mul, map_pow, map_pow, hx₁, hx₂]
    induction a with
    | zero =>
      rw [pow_zero, one_mul]
      induction b with
      | zero =>
        rw [pow_zero, divDiff, Finset.range_zero, Finset.sum_empty, sub_zero]
        exact neg_eq_zero.2 rfl
      | succ b ih =>
        rw [divDiff_zero_succ, ← ih, pow_succ', im₂, hre₂]
        ring
    | succ a ih =>
      rw [divDiff_succ, ← ih, pow_succ', mul_assoc, im₁, hre]
      ring

end ComplementaryLemmas.NStepFlag
