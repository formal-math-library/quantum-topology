import Canon.Bridge.Proofs.Stendhal.RestrictionProjective
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.StrandFrames
import Canon.FoamCategories.Webster.Proofs.RedRestriction

/-!
# Restriction along a straight strand beside a cap keeps projectives projective

## Main results

* `FloerLinks.Webster.projective_restrictMod_outerStrand`
* `FloerLinks.Webster.projective_restrictMod_redStrand`
-/

universe u v

open CategoryTheory

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

/-- Whether the restriction of the regular module is finitely generated and projective does not
depend on the gradings. -/
theorem isFGProjective_restrict_regular_congr {A B : Type u} [Ring A] [Ring B] {σ σ' τ τ' : Type*}
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike σ' A] [AddSubgroupClass σ' A] [SetLike τ B]
    [AddSubgroupClass τ B] [SetLike τ' B] [AddSubgroupClass τ' B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
    {𝒜' : ℤ → σ'} [GradedRing 𝒜'] {ℬ : ℤ → τ} [GradedRing ℬ] {ℬ' : ℤ → τ'} [GradedRing ℬ']
    (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) (hφ' : ∀ n, ∀ a ∈ 𝒜' n, φ a ∈ ℬ' n)
    (h : GradedModuleCatB.isFGProjective 𝒜'
      ((GradedModuleCatB.restrict φ hφ').obj (GradedModuleCatB.regular ℬ'))) :
    GradedModuleCatB.isFGProjective 𝒜
      ((GradedModuleCatB.restrict φ hφ).obj (GradedModuleCatB.regular ℬ)) :=
  h

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- Restriction along a map keeps projectives projective if it does so for the regular module. -/
theorem projective_restrictMod {n m : ℕ} {ls : Fin n → I → ℕ} {ls' : Fin m → I → ℕ}
    {μ μ' : Multiset I} (φ : TensorProductAlgebra Q ls μ →ₙₐ[k] TensorProductAlgebra Q ls' μ')
    (hφ : ∀ i, ∀ a ∈ grading C Q D ls μ i, φ a ∈ grading C Q D ls' μ' i)
    (h : GradedModuleCatB.isFGProjective (grading C Q D ls μ)
      ((GradedModuleCatB.restrict
        (φ : TensorProductAlgebra Q ls μ →ₙ+* TensorProductAlgebra Q ls' μ') hφ).obj
        (GradedModuleCatB.regular (grading C Q D ls' μ'))))
    (N : Mod C Q D ls' μ') (hN : Projective N) : Projective (restrictMod φ hφ N) :=
  (projective_iff _).2 (GradedModuleCatB.isFGProjective_restrict_obj _ hφ h
    (X := N.obj) ⟨(isFiniteDimensional_iff_finite N.obj).1 N.property, (projective_iff N).1 hN⟩).2

omit [Fintype I] [DecidableEq I] in
/-- Restriction along an outer black strand keeps projectives projective. -/
theorem projective_restrictMod_outerStrand {n : ℕ} (lam : Fin n → I → ℕ) {μ μ' : Multiset I}
    (i : I) (h : μ + {i} = μ')
    (hφ : ∀ m, ∀ a ∈ grading C Q D lam μ m,
      TensorProductAlgebra.strandMap Q lam (outerStrand lam i h) a ∈ grading C Q D lam μ' m)
    (N : Mod C Q D lam μ') (hN : Projective N) :
    Projective (restrictMod (TensorProductAlgebra.strandMap Q lam (outerStrand lam i h)) hφ N) := by
  classical
  subst h
  refine projective_restrictMod _ hφ ?_ N hN
  exact isFGProjective_restrict_regular_congr _ hφ _
    (TensorProductAlgebra.isFGProjective_restrict_regular (C := C) Q lam μ i)

omit [Fintype I] [DecidableEq I] in
/-- Restriction along an outer red strand keeps projectives projective. -/
theorem projective_restrictMod_redStrand {n : ℕ} (lam : Fin (n + 1) → I → ℕ) (μ : Multiset I)
    (hφ : ∀ m, ∀ a ∈ grading C Q D (Fin.init lam) μ m,
      TensorProductAlgebra.redStrandFunctors.hom Q lam μ a ∈ grading C Q D lam μ m)
    (N : Mod C Q D lam μ) (hN : Projective N) :
    Projective (restrictMod (TensorProductAlgebra.redStrandFunctors.hom Q lam μ) hφ N) := by
  classical
  refine projective_restrictMod _ hφ ?_ N hN
  exact isFGProjective_restrict_regular_congr _ hφ _
    (TensorProductAlgebra.isFGProjective_restrict_regular_red (C := C) Q lam μ)

omit [Fintype I] [DecidableEq I] in
/-- The module of a triple is projective. -/
theorem projective_projObj {n : ℕ} {ls : Fin n → I → ℕ} {μ : Multiset I}
    (t : StendhalTriple ls μ) : Projective (projObj C Q D t) :=
  (projective_iff _).2
    (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t).property.2

end FloerLinks.Webster
