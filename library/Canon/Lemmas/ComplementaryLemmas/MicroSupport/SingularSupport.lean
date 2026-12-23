import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Constructible
import Canon.Lemmas.ComplementaryLemmas.MicroSupport.Embedding

/-!
# The singular support of a constructible sheaf exists and does not depend on an embedding

## Main results

* `ComplementaryLemmas.AffineScheme.mem_microSupport_of_codifferential_eq`
* `ComplementaryLemmas.AffineScheme.singularSupport`
-/

universe w u

open CategoryTheory MvPolynomial Topology MicrolocalSheaf AlgebraicGeometry
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.AffineScheme

section Derivative

variable {τ : Type*} [Fintype τ]

/-- The derivative of a polynomial function. -/
theorem exists_hasFDerivAt_eval (P : MvPolynomial τ ℂ) (y : τ → ℂ) :
    ∃ L : (τ → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun v => eval v P) L y ∧
      ∀ v, L v = ∑ t, eval y (pderiv t P) * v t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simpa only [eval_C] using hasFDerivAt_const a y, by simp⟩
  | add p q hp hq =>
    obtain ⟨L, hL, hL'⟩ := hp
    obtain ⟨M, hM, hM'⟩ := hq
    exact ⟨L + M, by simpa only [map_add] using hL.fun_add hM, fun v => by
      simp [hL', hM', add_mul, Finset.sum_add_distrib]⟩
  | mul_X p n hp =>
    obtain ⟨L, hL, hL'⟩ := hp
    refine ⟨_, by simpa only [map_mul, eval_X] using hL.fun_mul (hasFDerivAt_apply n y),
      fun v => ?_⟩
    simp [hL', Derivation.leibniz, pderiv_X, Pi.single_apply, Finset.sum_add_distrib,
      Finset.mul_sum, add_mul, mul_assoc, apply_ite]

end Derivative

/-- Polynomial functions are smooth. -/
theorem contDiff_eval {τ : Type*} [Fintype τ] (P : MvPolynomial τ ℂ) :
    ContDiff ℝ 1 fun v : τ → ℂ => eval v P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p n hp => simpa only [map_mul, eval_X] using hp.mul (contDiff_apply ℝ ℂ n)

/-- The value of the real covector of a complex one. -/
theorem realCovector_apply {τ : Type u} [Fintype τ] (ξ v : τ → ℂ) :
    realCovector ξ v = (∑ t, ξ t * v t).re := by
  simp [realCovector]

/-- The real covector of the zero covector. -/
theorem realCovector_zero {τ : Type u} [Fintype τ] : realCovector (0 : τ → ℂ) = 0 := by
  ext
  simp [realCovector_apply]

variable {σ : Type u} [Finite σ] {I : Ideal (MvPolynomial σ ℂ)}

/-- A conormal covector is the differential of one function that vanishes on `Y`. -/
theorem exists_of_mem_conormal {y ν : σ → ℂ} (h : ν ∈ conormal I y) :
    ∃ P ∈ I, ν = fun i => eval y (pderiv i P) := by
  induction h using Submodule.span_induction with
  | mem ν h => exact h
  | zero => exact ⟨0, I.zero_mem, by ext; simp⟩
  | add ν ν' _ _ h h' =>
    obtain ⟨P, hP, rfl⟩ := h
    obtain ⟨Q, hQ, rfl⟩ := h'
    exact ⟨P + Q, I.add_mem hP hQ, by ext; simp⟩
  | smul c ν _ h =>
    obtain ⟨P, hP, rfl⟩ := h
    exact ⟨C c * P, I.mul_mem_left _ hP, by ext; simp⟩

variable {e : Type u} [Field e]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} e))]
  {τ τ' : Type u} [Fintype τ] [Fintype τ'] {φ : τ → MvPolynomial σ ℂ} {φ' : τ' → MvPolynomial σ ℂ}

/-- Whether a covector lies in the micro-support of the direct image under an embedding of `Y`
depends only on the covector of `Y` that it defines. -/
theorem mem_microSupport_of_codifferential_eq (hφ : IsAffineEmbedding I φ)
    (hφ' : IsAffineEmbedding I φ')
    {G : DerivedCategory ((complexPoints I).Sheaf (ModuleCat.{u} e))} {y : zeroLocus ℂ I}
    {ξ : τ → ℂ} {ξ' : τ' → ℂ} (h : codifferential I φ y ξ = codifferential I φ' y ξ')
    (hξ : (⟨pointMap I φ y, realCovector ξ⟩ : Manifold.CotangentBundle 𝓘(ℝ, τ → ℂ) (τ → ℂ)) ∈
      microSupport 𝓘(ℝ, τ → ℂ) ((derivedClosedPushforward e hφ.isClosedEmbedding).obj G)) :
    (⟨pointMap I φ' y, realCovector ξ'⟩ : Manifold.CotangentBundle 𝓘(ℝ, τ' → ℂ) (τ' → ℂ)) ∈
      microSupport 𝓘(ℝ, τ' → ℂ) ((derivedClosedPushforward e hφ'.isClosedEmbedding).obj G) := by
  have := Fintype.ofFinite σ
  obtain ⟨ψ, hψ⟩ := hφ'.exists_inverse
  obtain ⟨P, hP, hPν⟩ := exists_of_mem_conormal ((Submodule.Quotient.eq _).1 h)
  -- `Q` has vanishing differential at `y`
  let Q : MvPolynomial σ ℂ := ∑ t, C (ξ t) * φ t - ∑ t, C (ξ' t) * φ' t - P
  have hQ (i : σ) : eval y.1 (pderiv i Q) = 0 := by
    have := congrFun hPν i
    simp only [Pi.sub_apply, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    simp [Q, ← this]
  let f : (τ' → ℂ) → σ → ℂ := fun v i => eval v (ψ i)
  have hf : ContDiff ℝ 1 f := contDiff_pi.2 fun i => contDiff_eval (ψ i)
  have hfy (z : zeroLocus ℂ I) : f (pointMap I φ' z) = z.1 := funext (hψ z)
  let Ψ : (τ' → ℂ) → τ → ℂ := fun v t => eval (f v) (φ t)
  have hΨ : ContDiff ℝ 1 Ψ := contDiff_pi.2 fun t => (contDiff_eval (φ t)).comp hf
  have hΨz (z : zeroLocus ℂ I) : Ψ (pointMap I φ' z) = pointMap I φ z := by
    ext t
    change eval (f (pointMap I φ' z)) (φ t) = eval z.1 (φ t)
    rw [hfy]
  let g : (τ' → ℂ) → ℝ := fun v => realCovector ξ' v + (eval (f v) Q).re - realCovector ξ (Ψ v)
  have hg : ContDiff ℝ 1 g := ((realCovector ξ').contDiff.add
    (Complex.reCLM.contDiff.comp ((contDiff_eval Q).comp hf))).sub
      ((realCovector ξ).contDiff.comp hΨ)
  have hgz (z : zeroLocus ℂ I) : g (pointMap I φ' z) = 0 := by
    have hz : eval z.1 P = 0 := z.2 P hP
    change realCovector ξ' (pointMap I φ' z) + (eval (f (pointMap I φ' z)) Q).re -
      realCovector ξ (Ψ (pointMap I φ' z)) = 0
    rw [hfy, hΨz, realCovector_apply, realCovector_apply, ← Complex.add_re, ← Complex.sub_re]
    simp [Q, hz, pointMap]
  have hd : realCovector ξ ∘L fderiv ℝ Ψ (pointMap I φ' y) + fderiv ℝ g (pointMap I φ' y) =
      realCovector ξ' := by
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_eval Q y.1
    obtain rfl : L = 0 := by ext v; simp [hL', hQ]
    have h1 := hΨ.differentiable one_ne_zero (pointMap I φ' y)
    have h2 : HasFDerivAt (fun v => (eval (f v) Q).re) (0 : (τ' → ℂ) →L[ℝ] ℝ)
        (pointMap I φ' y) := by
      have h := hL.restrictScalars ℝ
      rw [← hfy y] at h
      exact (Complex.reCLM.hasFDerivAt.comp _ (h.comp _
        (hf.differentiable one_ne_zero (pointMap I φ' y)).hasFDerivAt)).congr_fderiv
          (by ext; simp)
    have h3 : HasFDerivAt g _ (pointMap I φ' y) :=
      ((realCovector ξ').hasFDerivAt.add h2).sub
        ((realCovector ξ).hasFDerivAt.comp _ h1.hasFDerivAt)
    rw [h3.fderiv, add_zero, add_sub_cancel]
  have := mem_microSupport_pushforward_of_comp_eq hφ.isClosedEmbedding hφ'.isClosedEmbedding hΨ hΨz
    hg hgz hξ
  rwa [hd] at this

omit [Finite σ] in
/-- The given embedding of `Y` in `𝔸^σ`. -/
theorem isAffineEmbedding_X : IsAffineEmbedding I X := fun q => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨p, by simp⟩

/-- The codifferential of the given embedding is the quotient map. -/
theorem codifferential_X {σ : Type u} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ)) (y ξ : σ → ℂ) :
    codifferential I X y ξ = (conormal I y).mkQ ξ := by
  classical
  refine congrArg (conormal I y).mkQ (funext fun i => ?_)
  simp [Fintype.linearCombination_apply, pderiv_X, Pi.single_apply, apply_ite]

/-- The singular support is determined by the given embedding. -/
theorem mkQ_mem_singSupp_iff {σ : Type u} [Fintype σ] {I : Ideal (MvPolynomial σ ℂ)}
    {F : ConstructibleComplex.{w} I e} (S : EmbeddedSingularSupport F) (y : zeroLocus ℂ I)
    (ξ : σ → ℂ) :
    (conormal I y.1).mkQ ξ ∈ S.singSupp y ↔
      (⟨pointMap I X y, realCovector ξ⟩ : Manifold.CotangentBundle 𝓘(ℝ, σ → ℂ) (σ → ℂ)) ∈
        microSupport 𝓘(ℝ, σ → ℂ)
          ((derivedClosedPushforward e isAffineEmbedding_X.isClosedEmbedding).obj F.obj) := by
  rw [← codifferential_X]
  exact S.codifferential_mem_singSupp_iff isAffineEmbedding_X y ξ

/-- Isomorphic complexes have the same singular support. -/
theorem singSupp_eq_of_iso {F F' : ConstructibleComplex.{w} I e} (i : F.obj ≅ F'.obj)
    (S : EmbeddedSingularSupport F) (S' : EmbeddedSingularSupport F') :
    S.singSupp = S'.singSupp := by
  have := Fintype.ofFinite σ
  ext y η
  obtain ⟨ξ, rfl⟩ := (conormal I y.1).mkQ_surjective η
  rw [mkQ_mem_singSupp_iff, mkQ_mem_singSupp_iff,
    microSupport_congr ((derivedClosedPushforward e _).mapIso i)]

/-- The singular support of a constructible complex. -/
def singularSupport (F : ConstructibleComplex.{w} I e) : EmbeddedSingularSupport F where
  singSupp y := {η | ∃ (τ : Type u) (_ : Fintype τ) (φ : τ → MvPolynomial σ ℂ)
    (hφ : IsAffineEmbedding I φ) (ξ : τ → ℂ), codifferential I φ y ξ = η ∧
      (⟨pointMap I φ y, realCovector ξ⟩ : Manifold.CotangentBundle 𝓘(ℝ, τ → ℂ) (τ → ℂ)) ∈
        microSupport 𝓘(ℝ, τ → ℂ) ((derivedClosedPushforward e hφ.isClosedEmbedding).obj F.obj)}
  codifferential_mem_singSupp_iff hφ _ ξ :=
    ⟨fun ⟨_, _, _, hφ', _, h, h'⟩ => mem_microSupport_of_codifferential_eq hφ' hφ h h',
      fun h => ⟨_, _, _, hφ, ξ, rfl, h⟩⟩

/-- A constructible complex has only one singular support. -/
instance (F : ConstructibleComplex.{w} I e) : Subsingleton (EmbeddedSingularSupport F) where
  allEq S S' := by
    have h := singSupp_eq_of_iso (Iso.refl _) S S'
    obtain ⟨s, hs⟩ := S
    obtain ⟨s', hs'⟩ := S'
    obtain rfl : s = s' := h
    rfl

end ComplementaryLemmas.AffineScheme
