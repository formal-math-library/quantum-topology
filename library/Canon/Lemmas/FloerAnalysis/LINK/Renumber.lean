/-
Renumbering the pairs of basepoints of a numbered diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.ModelChain
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.Differential

/-!
# Renumbering the pairs

Renumbering the pairs of basepoints renames the variables of the minus complex and keeps the
gradings, each component keeping its pairs.  So a model of the complex of a numbered diagram is
one of that of the renumbered diagram.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.renumber`: the renumbered diagram.

## Main results

* `FloerAnalysis.Link.LinkPointed.isRelativeGrading_renumber_iff`: the gradings.
* `FloerAnalysis.Link.LinkPointed.differential_renumber`: the entries of the differential.
* `FloerAnalysis.Link.IsModel.renumber_diagram`: models.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

namespace LinkPointed

variable {k r : ℕ} (P : LinkPointed k) (σ : Equiv.Perm (Fin k))

/-- The diagram whose pair `σ i` is the pair `i` of `P`. -/
abbrev renumber : LinkPointed k :=
  ⟨P.D, P.w ∘ σ.symm, P.z ∘ σ.symm, P.w_injective.comp σ.symm.injective,
    (σ.symm.surjective.range_comp P.w).trans P.range_w⟩

/-- The components of the renumbered pairs give the same relative gradings. -/
theorem isRelativeGrading_renumber_iff {comp : Fin k → Fin r} {M : P.D.Generator → ℤ}
    {A : P.D.Generator → Fin r → ℚ} :
    (P.renumber σ).IsRelativeGrading (comp ∘ σ.symm) M A ↔ P.IsRelativeGrading comp M A := by
  have hM : ∀ (μ : ℤ) (nw : Fin k → ℤ),
      maslovDifference μ (nw ∘ σ) = maslovDifference μ nw := fun μ nw => by
    simp [maslovDifference, Equiv.sum_comp σ nw]
  have hA : ∀ (nw nz : Fin k → ℤ) (j : Fin r), alexanderDifference comp (nw ∘ σ) (nz ∘ σ) j =
      alexanderDifference (comp ∘ σ.symm) nw nz j := fun nw nz j => by
    simp only [alexanderDifference, Finset.sum_filter]
    refine (Equiv.sum_comp σ.symm _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x y φ μ nw hμ hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · rw [h₁ x y φ μ (nw ∘ σ.symm) hμ fun i => hn _, ← hM μ (nw ∘ σ.symm)]
      simp [Function.comp_def]
    · rw [h₂ x y φ j (nw ∘ σ.symm) (nz ∘ σ.symm) (fun i hi => hw _ hi) fun i hi => hz _ hi,
        ← hA]
      simp [Function.comp_def]
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x y φ μ nw hμ hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · rw [← hM μ nw]
      exact h₁ x y φ μ (nw ∘ σ) hμ fun i => by simpa using hn (σ i)
    · rw [← hA nw nz j]
      exact h₂ x y φ j (nw ∘ σ) (nz ∘ σ)
        (fun i hi => by simpa using hw (σ i) (by simpa using hi))
        fun i hi => by simpa using hz (σ i) (by simpa using hi)

/-- Renumbering renames the variables in the entries of the differential. -/
theorem differential_renumber (J : P.Path) (x y : P.D.Generator) :
    (P.renumber σ).differential J (Finsupp.single x 1) y =
      MvPolynomial.rename σ (P.differential J (Finsupp.single x 1) y) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  refine (MinusDifferential.single_apply (q := SymmetricProductSpace.mk)
    (w := P.w ∘ σ.symm) x y).trans (Eq.trans ?_ (congrArg (MvPolynomial.rename σ)
      (MinusDifferential.single_apply (q := SymmetricProductSpace.mk) (w := P.w) x y).symm))
  rw [← finsum_comp_equiv (Finsupp.domCongr σ : (Fin k →₀ ℕ) ≃+ (Fin k →₀ ℕ)).toEquiv]
  refine Eq.trans (finsum_congr fun m => ?_)
    (((MvPolynomial.rename σ : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Fin k) (ZMod 2)) : MvPolynomial (Fin k) (ZMod 2) →+
        MvPolynomial (Fin k) (ZMod 2)).map_finsum_of_injective
          (MvPolynomial.rename_injective _ σ.injective) _).symm
  rw [AddMonoidHom.coe_coe, MvPolynomial.rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain]
  congr 2
  funext φ
  refine propext (and_congr_right fun _ => σ.symm.forall_congr ?_)
  simp [Finsupp.equivMapDomain_apply]

end LinkPointed

variable {Γ : Type} {k r : ℕ} {M₀ : Γ → ℤ} {A₀ : Γ → Fin r → ℚ}
  {δ₀ : (Γ →₀ MvPolynomial (Fin r) (ZMod 2)) →ₗ[MvPolynomial (Fin r) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin r) (ZMod 2))}

/-- **A renumbering carries a model.** -/
theorem IsModel.renumber_diagram {P : LinkPointed k} {J : P.Path} {comp : Fin k → Fin r}
    {u : Fin r → Fin k} {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin r → ℚ}
    (hm : IsModel M₀ A₀ δ₀ comp u M A (P.differential J)) (σ : Equiv.Perm (Fin k)) :
    IsModel M₀ A₀ δ₀ (comp ∘ σ.symm) (σ ∘ u) M A ((P.renumber σ).differential J) :=
  haveI := P.D.finite_generator
  letI := Fintype.ofFinite P.D.Generator
  hm.renumber (Equiv.refl _) σ (fun i => by simp) (fun _ => rfl) (fun _ => rfl)
    (P.differential_renumber σ J)

end FloerAnalysis.Link
