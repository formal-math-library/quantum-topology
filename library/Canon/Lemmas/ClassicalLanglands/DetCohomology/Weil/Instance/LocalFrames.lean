import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Local frames with cleared denominators

A finitely presented module whose localisation at `h` is free has elements and linear forms which
are a frame up to a power of `h`. If that happens near every prime, finitely many such frames
have multipliers generating the unit ideal.

## Main statements

* `DetCohomology.Weil.exists_frame_powers`.
* `DetCohomology.Weil.exists_finite_frames`.
-/

open Module

universe u

namespace DetCohomology.Weil

variable {B : Type u} [CommRing B] {M L : Type u} [AddCommGroup M] [Module B M] [AddCommGroup L]
  [Module B L] {r : ℕ}

/-- Elements `e` and forms `φ` that are a frame of `M` up to the multiplier `f`. -/
structure IsScaledFrame (f : B) (e : Fin r → M) (φ : Fin r → M →ₗ[B] B) : Prop where
  φ_e : ∀ i j, φ i (e j) = if i = j then f else 0
  smul_eq : ∀ x, f • x = ∑ i, φ i x • e i

/-- A frame stays one after scaling its forms. -/
theorem IsScaledFrame.smul {f : B} {e : Fin r → M} {φ : Fin r → M →ₗ[B] B}
    (h : IsScaledFrame f e φ) (a : B) : IsScaledFrame (a * f) e fun i => a • φ i where
  φ_e i j := by simp [h.φ_e]
  smul_eq x := by
    rw [mul_smul, h.smul_eq, Finset.smul_sum]
    simp [mul_smul]

/-- A finitely presented module free after inverting `h` has a frame up to a power of `h`. -/
theorem exists_frame_powers [Module.FinitePresentation B M] (h : B) {B' M' : Type u} [CommRing B']
    [Algebra B B'] [IsLocalization.Away h B'] [AddCommGroup M'] [Module B M'] [Module B' M']
    [IsScalarTower B B' M'] (ρ : M →ₗ[B] M') [IsLocalizedModule.Away h ρ]
    (b : Basis (Fin r) B' M') :
    ∃ (n : ℕ) (e : Fin r → M) (φ : Fin r → M →ₗ[B] B), IsScaledFrame (h ^ n) e φ := by
  classical
  let P := Submonoid.powers h
  choose x hx using fun j => IsLocalizedModule.surj P ρ (b j)
  let sx : P := ∏ j, (x j).2
  let e : Fin r → M := fun j => (∏ l ∈ Finset.univ.erase j, (x l).2 : P) • (x j).1
  have he : ∀ j, ρ (e j) = (sx : B) • b j := fun j => by
    simp only [e, sx, Submonoid.smul_def, map_smul, ← hx, smul_smul, ← Submonoid.coe_mul,
      Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  let c : Fin r → M →ₗ[B] B' := fun i => ((b.coord i).restrictScalars B).comp ρ
  choose ψ s hψ using fun i =>
    Module.FinitePresentation.exists_lift_of_isLocalizedModule P (Algebra.linearMap B B') (c i)
  let t : P := ∏ i, s i
  let φ : Fin r → M →ₗ[B] B := fun i => (∏ l ∈ Finset.univ.erase i, s l : P) • ψ i
  have hφ : ∀ i m, algebraMap B B' (φ i m) = (t : B) • c i m := fun i m => by
    have e := LinearMap.congr_fun (hψ i) m
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.smul_apply] at e
    simp only [φ, t, LinearMap.smul_apply, Submonoid.smul_def, smul_eq_mul, map_mul, e,
      ← Algebra.smul_def, smul_smul, ← Submonoid.coe_mul,
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  let f₀ : P := t * sx
  have h₁ : ∀ p : Fin r × Fin r, ∃ u : P,
      (u : B) * φ p.1 (e p.2) = u * if p.1 = p.2 then (f₀ : B) else 0 := fun p => by
    refine IsLocalization.exists_of_eq (M := P) (S := B') ?_
    rw [hφ]
    simp only [c, LinearMap.comp_apply, LinearMap.restrictScalars_apply, he,
      Basis.coord_apply]
    rw [← IsScalarTower.algebraMap_smul B' (sx : B) (b p.2), map_smul]
    by_cases hp : p.1 = p.2
    · simp [hp, f₀, Algebra.smul_def]
    · simp [hp, Algebra.smul_def, Finsupp.single_eq_of_ne hp]
  choose u hu using h₁
  have h₂ : ρ.comp ((f₀ : B) • LinearMap.id) =
      ρ.comp (∑ i, (φ i).smulRight (e i)) := by
    refine LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply, map_sum, he]
    conv_lhs => rw [← b.sum_repr (ρ m), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← IsScalarTower.algebraMap_smul B' (φ i m), hφ, Algebra.smul_def (t : B),
      ← IsScalarTower.algebraMap_smul B' (f₀ : B), ← IsScalarTower.algebraMap_smul B' (sx : B),
      smul_smul, smul_smul]
    simp only [f₀, Submonoid.coe_mul, map_mul, c, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, Basis.coord_apply]
    congr 1
    ring
  obtain ⟨v, hv⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule P ρ _ _ h₂
  let U : P := v * ∏ p, u p
  obtain ⟨n, hn⟩ := (U * f₀).2
  refine ⟨n, e, fun i => (U : B) • φ i, ?_⟩
  rw [show h ^ n = (U : B) * f₀ from hn]
  refine ⟨fun i j => ?_, fun m => ?_⟩
  · have hd : (U : B) = (v * ∏ p ∈ Finset.univ.erase (i, j), u p : P) * u (i, j) := by
      simp only [U]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j))]
      simp only [Submonoid.coe_mul, mul_assoc]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hd, mul_assoc, hu]
    split <;> ring
  · have hd : (U : B) = (∏ p, u p : P) * v := by simp only [U, Submonoid.coe_mul, mul_comm]
    have e₁ := congrArg (fun w : M →ₗ[B] M => ((∏ p, u p : P) : B) • w m) hv
    simp only [LinearMap.smul_apply, Submonoid.smul_def, LinearMap.id_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smulRight_apply, smul_smul] at e₁
    rw [hd, mul_assoc]
    refine e₁.trans ?_
    simp [Finset.smul_sum, mul_smul]

/-- Finitely many pieces with frames of a bundle of rank `r` and of a line bundle, when these
exist near every prime. -/
theorem exists_finite_frames
    (hM : ∀ p : PrimeSpectrum B, ∃ f ∉ p.asIdeal, ∃ (e : Fin r → M) (φ : Fin r → M →ₗ[B] B),
      IsScaledFrame f e φ)
    (hL : ∀ p : PrimeSpectrum B, ∃ f ∉ p.asIdeal, ∃ (l : Fin 1 → L) (ψ : Fin 1 → L →ₗ[B] B),
      IsScaledFrame f l ψ) :
    ∃ (N : ℕ) (f : Fin N → B) (e : Fin N → Fin r → M) (φ : Fin N → Fin r → M →ₗ[B] B)
      (l : Fin N → Fin 1 → L) (ψ : Fin N → Fin 1 → L →ₗ[B] B),
      Ideal.span (Set.range f) = ⊤ ∧ (∀ i, IsScaledFrame (f i) (e i) (φ i)) ∧
        ∀ i, IsScaledFrame (f i) (l i) (ψ i) := by
  classical
  choose f hf e φ hφ using hM
  choose g hg l ψ hψ using hL
  have hs : (1 : B) ∈ Ideal.span (Set.range fun p => f p * g p) := by
    rw [← Ideal.eq_top_iff_one]
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    let p : PrimeSpectrum B := ⟨m, hm.isPrime⟩
    rcases hm.isPrime.mem_or_mem (hle (Ideal.subset_span ⟨p, rfl⟩)) with h | h
    exacts [hf p h, hg p h]
  obtain ⟨T, hT, h1⟩ := Submodule.mem_span_finite_of_mem_span hs
  choose q hq using fun i : T => hT i.2
  let o : Fin T.card → PrimeSpectrum B := fun i => q (T.equivFin.symm i)
  refine ⟨T.card, fun i => f (o i) * g (o i), fun i => e (o i), fun i j => g (o i) • φ (o i) j,
    fun i => l (o i), fun i j => f (o i) • ψ (o i) j, ?_, fun i => ?_, fun i => (hψ _).smul _⟩
  · rw [Ideal.eq_top_iff_one]
    refine Ideal.span_mono (fun b hb => ?_) h1
    exact ⟨T.equivFin ⟨b, hb⟩, by simp [o, hq]⟩
  · show IsScaledFrame (f (o i) * g (o i)) _ _
    rw [mul_comm]
    exact (hφ _).smul _

end DetCohomology.Weil
