/-
Lemmas only: graded parts and their groups along bijections of the generators.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Partners
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedPart
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.TorusDegrees

/-!
# Bijections of the generators that match the classes

A bijection between the generators of two marked diagrams matches the classes of disks when every
class of the first has one of the second between the images with the same differences of gradings.
Graded parts of the second diagram then give ones of the first.  If the signed hat differentials
have the same entries, up to signs of the generators, the groups are the same too.

## Main definitions

* `ComparisonTheorems.HatHomology.MatchesClasses`: the bijections.
* `ComparisonTheorems.HatHomology.GradedPart.comap`: graded parts along them.

## Main results

* `ComparisonTheorems.HatHomology.GradedPart.haveSameGroups_comap`: the groups.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FarFloer.Based FarFloer.Sutured
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **Differentials with the same entries**, up to signs of the basis vectors, have the same
homology on sets of basis vectors that correspond, in degrees that correspond. -/
theorem nonempty_partHomology_equiv_of_entries {X Y : Type*} [Finite X] (e : X ≃ Y) (s : X → ℤˣ)
    {d : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)} {d' : (Y →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)}
    (h : ∀ x y, d' (single (e x) 1) (e y) = s x * s y * d (single x 1) y) {T : Set X} {T' : Set Y}
    (hT : ∀ x, x ∈ T ↔ e x ∈ T') {M : X → ℤ} {M' : Y → ℤ} (hM : ∀ x ∈ T, M' (e x) = M x) (n : ℤ) :
    Nonempty (partHomology d T M n ≃ₗ[ℤ] partHomology d' T' M' n) := by
  have himage : ∀ k, e.subtypeEquiv hT '' {x : ↥T | M x = k} = {y : ↥T' | M' y = k} := fun k => by
    ext y
    obtain ⟨x, rfl⟩ := (e.subtypeEquiv hT).surjective y
    rw [(e.subtypeEquiv hT).injective.mem_set_image]
    exact (congrArg (· = k) (hM x x.2)).symm.to_iff
  have f := FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_image_linearEquiv
    (e.subtypeEquiv hT) (fun x => s x) (restrictMap T T d) (restrictMap T' T' d')
    (fun x y => by
      rw [restrictMap_single, restrictMap_single]
      exact h x y) {x : ↥T | M x = n} {x : ↥T | M x = n + 1}
  rwa [himage, himage] at f

variable {P Q : MarkedDiagram}

/-- The bijection `g` of the generators *matches the classes* of disks: every class of the first
diagram has one of the second between the images with the same differences of gradings. -/
def MatchesClasses (P Q : MarkedDiagram) (g : P.1.Generator ≃ Q.1.Generator) : Prop :=
  ∀ (x y : P.1.Generator)
    (φ : WhitneyClass (torus (range ∘ P.1.lower)) (torus (range ∘ P.1.upper)) x.1 y.1) (μ : ℤ)
    (f : P.1.Surface → ℤ), IsMaslovIndex (range ∘ P.1.lower) (range ∘ P.1.upper) φ μ →
    IsDomain (range ∘ P.1.lower) (range ∘ P.1.upper) φ f →
    ∃ (ψ : WhitneyClass (torus (range ∘ Q.1.lower)) (torus (range ∘ Q.1.upper)) (g x).1 (g y).1)
      (μ' : ℤ) (f' : Q.1.Surface → ℤ),
      IsMaslovIndex (range ∘ Q.1.lower) (range ∘ Q.1.upper) ψ μ' ∧
      IsDomain (range ∘ Q.1.lower) (range ∘ Q.1.upper) ψ f' ∧
      μ' - 2 * ∑ i, f' (Q.1.w i) = μ - 2 * ∑ i, f (P.1.w i) ∧
      ∑ p ∈ Q.2, f' p - ∑ i, f' (Q.1.w i) = ∑ p ∈ P.2, f p - ∑ i, f (P.1.w i)

namespace GradedPart

variable {g : P.1.Generator ≃ Q.1.Generator}

/-- A graded part along a bijection that matches the classes. -/
def comap (N' : GradedPart Q.1 Q.2) (hg : MatchesClasses P Q g) : GradedPart P.1 P.2 where
  gens := g ⁻¹' N'.gens
  maslov := N'.maslov ∘ g
  alexander := N'.alexander ∘ g
  mem_of_class {x y} φ hx := by
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, -⟩ := hg x y φ μ f hμ hf
    exact N'.mem_of_class ψ hx
  sub_eq {x y φ μ f} hx hμ hf := by
    obtain ⟨ψ, μ', f', hμ', hf', hw, hz⟩ := hg x y φ μ f hμ hf
    rw [← hw, ← hz]
    exact N'.sub_eq hx hμ' hf'

/-- **Equal counts.**  When the signed counts of the hat classes agree along a bijection that
matches the classes, up to signs of the generators, all groups of a graded part agree. -/
theorem haveSameGroups_comap (N' : GradedPart Q.1 Q.2) (hg : MatchesClasses P Q g)
    {A : AnalyticData P.1} {A' : AnalyticData Q.1} {o : Systems A} {o' : Systems A'}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin Q.1.d → ℂ) (SymmetricProductSpace Q.1.Surface Q.1.d)}
    (s : P.1.Generator → ℤˣ)
    (h : ∀ x y, o'.signedCount J' (g x) (g y) (IsHatClass Q.1 (g x) (g y)) =
      s x * s y * o.signedCount J x y (IsHatClass P.1 x y)) :
    N'.HaveSameGroups o' J' (N'.comap hg) o J := fun U _ m => by
  have := P.1.finite_generator
  let e : ↥(univ : Set P.1.Generator) ≃ ↥(univ : Set Q.1.Generator) :=
    (Equiv.Set.univ _).trans (g.trans (Equiv.Set.univ _).symm)
  obtain ⟨f⟩ := nonempty_partHomology_equiv_of_entries (d := hatSigned o J) (d' := hatSigned o' J')
    (T := (N'.comap hg).levels U) (T' := N'.levels U) (M := fun x => (N'.comap hg).maslov x.1)
    (M' := fun x => N'.maslov x.1) e (fun x => s x.1)
    (fun x y => by
      rw [hatSigned_single, hatSigned_single]
      exact h x.1 y.1) (fun _ => Iff.rfl) (fun _ _ => rfl) m
  exact ⟨f.symm⟩

end GradedPart

end ComparisonTheorems.HatHomology

end
