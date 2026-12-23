import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Constructible
import Canon.Lemmas.ComplementaryLemmas.MicroSupport.AffineSpace

/-!
# Tests for the singular support of constructible sheaves
-/

namespace ComplementaryLemmas.SingularSupportSanity

universe w u

open CategoryTheory Limits Topology MvPolynomial DerivedCategory MicrolocalSheaf
open AlgebraicGeometry ComplementaryLemmas.AffineScheme TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

variable {σ : Type u} {I J : Ideal (MvPolynomial σ ℂ)} {e : Type u} [Field e]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} e))]

/-- Existence and uniqueness: every constructible complex has exactly one singular support. The
source's claim is the existence, for all closed embeddings at once.
Catalogue: rt-con-singular-support. -/
theorem nonempty_unique [Finite σ] (F : ConstructibleComplex.{w} I e) :
    Nonempty (Unique (EmbeddedSingularSupport F)) :=
  ⟨Unique.mk' (h₁ := ⟨singularSupport F⟩) _⟩

/-- The micro-support of the direct image along an embedding is the inverse image of the singular
support, as a subset of the whole cotangent bundle: it has no covectors outside of `Y`.
Catalogue: rt-con-singular-support. -/
theorem microSupport_pushforward [Finite σ] {τ : Type u} [Fintype τ] {φ : τ → MvPolynomial σ ℂ}
    (hφ : IsAffineEmbedding I φ) {F : ConstructibleComplex.{w} I e}
    (S : EmbeddedSingularSupport F) :
    microSupport 𝓘(ℝ, τ → ℂ) ((derivedClosedPushforward e hφ.isClosedEmbedding).obj F.obj) =
      {q | ∃ (y : zeroLocus ℂ I) (ξ : τ → ℂ), codifferential I φ y ξ ∈ S.singSupp y ∧
        q = ⟨pointMap I φ y, realCovector ξ⟩} := by
  refine Set.Subset.antisymm (fun q hq => ?_) ?_
  · obtain ⟨y, hy⟩ := proj_mem_range_of_mem_microSupport_pushforward hφ.isClosedEmbedding hq
    obtain ⟨ξ, hξ⟩ := realCovector_surjective q.2
    have h : q = ⟨pointMap I φ y, realCovector ξ⟩ := cotangent_ext hy.symm hξ.symm
    exact ⟨y, ξ, (S.codifferential_mem_singSupp_iff hφ y ξ).2 (h ▸ hq), h⟩
  · rintro _ ⟨y, ξ, h, rfl⟩
    exact (S.codifferential_mem_singSupp_iff hφ y ξ).1 h

/-- Value: the points with the zero covector in the singular support form the support of `F`.
Catalogue: rt-con-singular-support. -/
theorem zero_mem_singSupp_iff_mem_support [Finite σ] {F : ConstructibleComplex.{w} I e}
    (S : EmbeddedSingularSupport F) (y : zeroLocus ℂ I) :
    0 ∈ S.singSupp y ↔ y ∈ closure {z : complexPoints I |
      ∃ n, ¬ IsZero ((moduleStalk e z).obj ((homologyFunctor _ n).obj F.obj))} :=
  have := Fintype.ofFinite σ
  zero_mem_singSupp_iff S y

/-- Functoriality: for a closed subscheme `i : V(J) ↪ V(I)` the singular support of `i_* F` is the
inverse image of that of `F` under the map on covectors, and empty outside of `V(J)`.
Catalogue: rt-con-singular-support. -/
theorem singSupp_pushforward_eq [Finite σ] (h : I ≤ J) {F : ConstructibleComplex.{w} J e}
    (S : EmbeddedSingularSupport F) (S' : EmbeddedSingularSupport (pushforward h F))
    (y : zeroLocus ℂ I) :
    S'.singSupp y = {η | ∃ hy : y.1 ∈ zeroLocus ℂ J,
      Submodule.factor (conormal_mono h y.1) η ∈ S.singSupp ⟨y.1, hy⟩} := by
  by_cases hy : y.1 ∈ zeroLocus ℂ J
  · exact (singSupp_pushforward h S S' y hy).trans (by simp [hy, Set.preimage])
  · exact (singSupp_pushforward_eq_empty h S' hy).trans (by simp [hy])

/-- Example: the singular support of a constant sheaf on an affine space is the zero section.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, §E.6.4. -/
theorem singSupp_constant [Finite σ] {A : ModuleCat.{u} e} [Module.Finite e A] [Nontrivial A]
    {F : ConstructibleComplex.{w} (⊥ : Ideal (MvPolynomial σ ℂ)) e}
    (i : F.obj ≅ (singleFunctor _ 0).obj (constantSheafObj e (complexPoints ⊥) A))
    (S : EmbeddedSingularSupport F) (y : zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) :
    S.singSupp y = {0} :=
  have := Fintype.ofFinite σ
  (congrFun (singSupp_eq_of_iso i S (singularSupport (constantComplex ⊥ A))) y).trans
    (singSupp_constantComplex _ y)

/-- Example: at each point of `Y`, smooth or not, there is a sheaf whose singular support is the
cotangent space at that point.
Catalogue: rt-con-singular-support. -/
theorem exists_singSupp_eq_univ [Finite σ] (y : zeroLocus ℂ I) :
    ∃ F : ConstructibleComplex.{w} I e, ∀ S : EmbeddedSingularSupport F,
      S.singSupp y = Set.univ ∧ ∀ z ≠ y, S.singSupp z = ∅ :=
  have := Fintype.ofFinite σ
  ⟨skyscraperComplex y (.of e e), singSupp_skyscraperComplex⟩

/-- On an affine space the singular support has only zero covectors off a hypersurface.
Catalogue: rt-con-singular-support. -/
theorem exists_singSupp_subset [Finite σ]
    {F : ConstructibleComplex.{w} (⊥ : Ideal (MvPolynomial σ ℂ)) e}
    (S : EmbeddedSingularSupport F) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ y : zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ)),
      eval y.1 p ≠ 0 → S.singSupp y ⊆ {0} :=
  have := Fintype.ofFinite σ
  exists_forall_singSupp_subset S

/-- The cohomology of a constructible complex on an affine space is locally constant off a
hypersurface: the strata are algebraic.
Catalogue: rt-con-singular-support. -/
theorem exists_isLocallyConstantOn (F : ConstructibleComplex.{w} (⊥ : Ideal (MvPolynomial σ ℂ)) e) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ n : ℤ, IsLocallyConstantOn
      {y : complexPoints (⊥ : Ideal (MvPolynomial σ ℂ)) | eval y.1 p ≠ 0}
        ((homologyFunctor _ n).obj F.obj) :=
  exists_forall_isLocallyConstantOn F

section Line

attribute [local instance] HasDerivedCategory.standard

/-- The whole cotangent space of the affine line is not the singular support of a constructible
complex.
Catalogue: rt-con-singular-support. -/
theorem not_exists_singSupp_eq_univ :
    ¬ ∃ (F : ConstructibleComplex (⊥ : Ideal (MvPolynomial Unit ℂ)) ℚ)
      (S : EmbeddedSingularSupport F), ∀ y, S.singSupp y = Set.univ := by
  rintro ⟨F, S, h⟩
  obtain ⟨p, hp, hpS⟩ := exists_singSupp_subset S
  obtain ⟨v, hv⟩ : ∃ v, eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun v => (h v).trans (map_zero _).symm)
  have hv0 : v ∈ zeroLocus ℂ (⊥ : Ideal (MvPolynomial Unit ℂ)) := fun q hq => by
    rw [(Submodule.mem_bot _).1 hq, map_zero]
  have h0 : (conormal ⊥ v).mkQ 1 = 0 := hpS ⟨v, hv0⟩ hv (Set.eq_univ_iff_forall.1 (h ⟨v, hv0⟩) _)
  obtain ⟨q, hq, h1⟩ := exists_of_mem_conormal ((Submodule.Quotient.mk_eq_zero _).1 h0)
  have := congrFun h1 ()
  simp [(Submodule.mem_bot _).1 hq] at this

/-- Nor is a single covector of the affine line.
Catalogue: rt-con-singular-support. -/
theorem not_exists_singSupp_eq_point :
    ¬ ∃ (F : ConstructibleComplex (⊥ : Ideal (MvPolynomial Unit ℂ)) ℚ)
      (S : EmbeddedSingularSupport F), ∀ y, S.singSupp y = {η | y.1 = 0 ∧ η = 0} := by
  rintro ⟨F, S, h⟩
  have hv (v : Unit → ℂ) : v ∈ zeroLocus ℂ (⊥ : Ideal (MvPolynomial Unit ℂ)) := fun q hq => by
    rw [(Submodule.mem_bot _).1 hq, map_zero]
  obtain h' | h' := singSupp_eq_empty_or_eq_zero S fun y η hη => ((h y).subset hη).2
  · exact (h' ⟨0, hv 0⟩).subset ((h _).superset ⟨rfl, rfl⟩)
  · exact one_ne_zero (congrFun ((h ⟨1, hv 1⟩).subset ((h' _).superset rfl)).1 ())

end Line

end

end ComplementaryLemmas.SingularSupportSanity
