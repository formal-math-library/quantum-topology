import Canon.Lemmas.ComplementaryLemmas.Almost.Elements
import Canon.RingTheory.Almost.Etale
import Mathlib.LinearAlgebra.Trace

/-!
# The almost trace

Let `𝔪` be a flat ideal of `V` with `𝔪² = 𝔪`, let `A` be a `V`-algebra and let `P` be an `A`-module
such that multiplication by each element of `𝔪` on `P` factors through a finite free module (an
almost finite projective module). The traces of these factorizations fit together to one almost
linear form on the endomorphisms of `P`: a `V`-linear map from `𝔪` to the linear forms. The almost
elements are indexed by the ideal `𝔪` of the base ring `V` and not by its image in `A`.
-/

open TensorProduct

namespace ComplementaryLemmas.Almost

section Factor

variable {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]

/-- The linear form `φ ↦ tr(s φ t)` on the endomorphisms of `P`, for maps `s` from `P` to a finite
free module and `t` back. -/
noncomputable def factorTrace {n : ℕ} (s : P →ₗ[A] Fin n → A) (t : (Fin n → A) →ₗ[A] P) :
    Module.End A P →ₗ[A] A where
  toFun φ := LinearMap.trace A (Fin n → A) (s ∘ₗ φ ∘ₗ t)
  map_add' φ ψ := by rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
  map_smul' c φ := by rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, RingHom.id_apply]

theorem factorTrace_apply {n : ℕ} (s : P →ₗ[A] Fin n → A) (t : (Fin n → A) →ₗ[A] P)
    (φ : Module.End A P) :
    factorTrace s t φ = LinearMap.trace A (Fin n → A) (s ∘ₗ φ ∘ₗ t) := rfl

/-- The traces of factorizations of multiplication by `a` and by `b` are related by
`b tr_a = a tr_b`. -/
theorem smul_factorTrace {n m : ℕ} {s : P →ₗ[A] Fin n → A} {t : (Fin n → A) →ₗ[A] P}
    {s' : P →ₗ[A] Fin m → A} {t' : (Fin m → A) →ₗ[A] P} {a b : A}
    (h : t ∘ₗ s = a • LinearMap.id) (h' : t' ∘ₗ s' = b • LinearMap.id) :
    b • factorTrace s t = a • factorTrace s' t' := by
  ext φ
  have h1 : b • (s ∘ₗ φ ∘ₗ t) = (s ∘ₗ φ ∘ₗ t') ∘ₗ (s' ∘ₗ t) := by
    have : b • t = t' ∘ₗ s' ∘ₗ t := by
      rw [← LinearMap.comp_assoc, h', LinearMap.smul_comp, LinearMap.id_comp]
    rw [← LinearMap.comp_smul, ← LinearMap.comp_smul, this]
    rfl
  have h2 : (s' ∘ₗ t) ∘ₗ (s ∘ₗ φ ∘ₗ t') = a • (s' ∘ₗ φ ∘ₗ t') := by
    have : t ∘ₗ s ∘ₗ φ ∘ₗ t' = a • (φ ∘ₗ t') := by
      rw [← LinearMap.comp_assoc, h, LinearMap.smul_comp, LinearMap.id_comp]
    rw [LinearMap.comp_assoc, this, LinearMap.comp_smul]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, factorTrace_apply, factorTrace_apply, ← map_smul,
    h1, LinearMap.trace_comp_comm', h2, map_smul]

/-- If multiplication by `a` and by `b` on `P` factor through finite free modules, so does
multiplication by `a + b`. -/
theorem exists_factor_add {a b : A}
    (ha : ∃ (n : ℕ) (s : P →ₗ[A] Fin n → A) (t : (Fin n → A) →ₗ[A] P), t ∘ₗ s = a • LinearMap.id)
    (hb : ∃ (n : ℕ) (s : P →ₗ[A] Fin n → A) (t : (Fin n → A) →ₗ[A] P), t ∘ₗ s = b • LinearMap.id) :
    ∃ (n : ℕ) (s : P →ₗ[A] Fin n → A) (t : (Fin n → A) →ₗ[A] P),
      t ∘ₗ s = (a + b) • LinearMap.id := by
  obtain ⟨n, s, t, h⟩ := ha
  obtain ⟨m, s', t', h'⟩ := hb
  let e : (Fin (n + m) → A) ≃ₗ[A] (Fin n → A) × (Fin m → A) :=
    LinearEquiv.funCongrLeft A A finSumFinEquiv ≪≫ₗ LinearEquiv.sumArrowLequivProdArrow _ _ A A
  refine ⟨n + m, e.symm.toLinearMap ∘ₗ s.prod s', t.coprod t' ∘ₗ e.toLinearMap, ?_⟩
  ext x
  have h1 := LinearMap.congr_fun h x
  have h2 := LinearMap.congr_fun h' x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.smul_apply, LinearMap.id_apply] at h1 h2 ⊢
  exact (congrArg₂ (· + ·) h1 h2).trans (add_smul a b x).symm

/-- An almost finite projective module: multiplication by each element of `I²` factors through a
finite free module. -/
theorem exists_factor {I : Ideal A} (hP : Module.AlmostFiniteProjective I P) {a : A}
    (ha : a ∈ I * I) :
    ∃ (n : ℕ) (s : P →ₗ[A] Fin n → A) (t : (Fin n → A) →ₗ[A] P), t ∘ₗ s = a • LinearMap.id := by
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem ε hε δ hδ =>
    obtain ⟨s, hs⟩ := hP.1 ε hε
    obtain ⟨Q, hQ, f, -, hf⟩ := hP.2 δ hδ
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' A Q
    choose q hq using hf
    choose r hr using hg
    refine ⟨n, Finsupp.linearCombination A (fun x : P => r (q x)) ∘ₗ s, f ∘ₗ g, ?_⟩
    have h1 : (f ∘ₗ g) ∘ₗ Finsupp.linearCombination A (fun x : P => r (q x)) =
        δ • Finsupp.linearCombination A id := by
      ext x
      simp [hr, hq]
    rw [← LinearMap.comp_assoc, h1, LinearMap.smul_comp, hs, smul_smul, mul_comm]
  | add x hx y hy hx' hy' => exact exists_factor_add hx' hy'

end Factor

variable {V : Type*} [CommRing V] {𝔪 : Ideal V} {A : Type*} [CommRing A] [Algebra V A]

section Module

variable {P : Type*} [AddCommGroup P] [Module A P]

/-- The almost trace of an almost finite projective module exists and is unique: there is one
`V`-linear family of linear forms `τ ε` on the endomorphisms of `P`, for `ε ∈ 𝔪`, such that `τ ε φ`
and `tr(s φ t)` agree up to elements killed by `𝔪` whenever `t s` is multiplication by `ε`. -/
theorem existsUnique_almostTrace [Module.Flat V 𝔪] (h𝔪 : IsIdempotentElem 𝔪)
    (hP : ∀ ε : 𝔪, ∃ (n : ℕ) (s : P →ₗ[A] Fin n → A) (t : (Fin n → A) →ₗ[A] P),
      t ∘ₗ s = algebraMap V A ε • LinearMap.id) :
    ∃! τ : 𝔪 →ₗ[V] Module.End A P →ₗ[A] A, ∀ (ε : 𝔪) (n : ℕ) (s : P →ₗ[A] Fin n → A)
      (t : (Fin n → A) →ₗ[A] P), t ∘ₗ s = algebraMap V A ε • LinearMap.id →
        ∀ (φ : Module.End A P), ∀ δ ∈ 𝔪,
          δ • (τ ε φ - LinearMap.trace A (Fin n → A) (s ∘ₗ φ ∘ₗ t)) = 0 := by
  choose n s t h using hP
  have key : ∀ ε δ : 𝔪, (δ : V) • factorTrace (s ε) (t ε) = (ε : V) • factorTrace (s δ) (t δ) :=
    fun ε δ => by
      rw [← algebraMap_smul A (δ : V), ← algebraMap_smul A (ε : V)]
      exact smul_factorTrace (h ε) (h δ)
  let b : 𝔪 →ₗ[V] 𝔪 →ₗ[V] Module.End A P →ₗ[A] A :=
    LinearMap.mk₂ V (fun ε δ => (δ : V) • factorTrace (s ε) (t ε))
      (fun ε ε' δ => by
        rw [key, key ε, key ε', ← add_smul]
        rfl)
      (fun c ε δ => by
        rw [key, key ε, smul_smul]
        rfl)
      (fun ε δ δ' => add_smul _ _ _)
      fun c ε δ => mul_smul c (δ : V) _
  obtain ⟨τ, hτ⟩ := exists_hom_of_bilinear h𝔪 b
  have hb : ∀ ε δ : 𝔪, b ε δ = (ε : V) • factorTrace (s δ) (t δ) := fun ε δ => key ε δ
  refine ⟨τ, fun ε m s' t' h' φ δ hδ => ?_, fun τ' hτ' => hom_ext h𝔪 fun δ ε => ?_⟩
  · have h1 := LinearMap.congr_fun ((hτ ⟨δ, hδ⟩ ε).trans (hb ⟨δ, hδ⟩ ε)) φ
    have h2 := LinearMap.congr_fun (smul_factorTrace (h ⟨δ, hδ⟩) (h' : _ = _)) φ
    have h3 := LinearMap.congr_fun (key ⟨δ, hδ⟩ ε) φ
    simp only [LinearMap.smul_apply, algebraMap_smul, factorTrace_apply] at h1 h2 h3
    rw [smul_sub, h1, ← h3, h2, sub_self]
  · ext φ
    have h1 := LinearMap.congr_fun ((hτ δ ε).trans (hb δ ε)) φ
    have h2 := hτ' ε _ _ _ (h ε) φ δ δ.2
    simp only [LinearMap.smul_apply, factorTrace_apply] at h1 ⊢
    rw [smul_sub, sub_eq_zero] at h2
    rw [h1, h2]

end Module

end ComplementaryLemmas.Almost
