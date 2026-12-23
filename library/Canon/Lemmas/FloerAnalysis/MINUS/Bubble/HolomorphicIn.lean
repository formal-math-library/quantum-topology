/-
Discs that are holomorphic for the complex structure on an open set of the target.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# Discs holomorphic on an open set

The counts of the points on the divisors use only that a disc is smooth inside and satisfies the
Cauchy-Riemann equations where it takes values in the open set on which the structures are the
complex structure.  The discs of a path and the members of a family of fields that depend on the
point of the strip both have this property.

## Main definitions

* `FloerAnalysis.Bubble.IsHolomorphicIn V u`: the property.

## Main results

* `FloerAnalysis.Bubble.IsHolomorphicIn.of_mem_moduliSpace`: the discs of a path.
* `FloerAnalysis.Bubble.IsHolomorphicIn.of_strip`: solutions that depend on the point of the strip.
-/

open Set Filter Metric
open HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Bubble

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The disc is smooth inside and satisfies the Cauchy-Riemann equations where it takes values
in `V`. -/
structure IsHolomorphicIn (V : Set (SymmetricProductSpace S d))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1)
  equation : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ V →
    planeDeriv (diskExtension u) z Complex.I = Complex.I • planeDeriv (diskExtension u) z 1

/-- The discs of a path that is the complex structure on `V` are holomorphic there. -/
theorem IsHolomorphicIn.of_mem_moduliSpace
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass Tα Tβ x y} (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) :
    IsHolomorphicIn V u :=
  ⟨hu.2.2.2.1, fun z hz hzV => (hu.2.2.2.2 z hz).trans
    (hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hzV _)⟩

/-- A disc whose strip form solves the equation of structures that square to `-1` and are the
complex structure on `V` is holomorphic there. -/
theorem IsHolomorphicIn.of_strip {T₀ T₁ : Set (SymmetricProductSpace S d)}
    {F : ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hsq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : SymmetricProductSpace S d)
      (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), F z x (F z x v) = -v)
    (hV : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ V, ∀ v : Fin d → ℂ,
      F z x v = Complex.I • v)
    {g : ℝ × ℝ → SymmetricProductSpace S d} (hg : IsStripSolution T₀ T₁ F univ g)
    (hu : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = g z) :
    IsHolomorphicIn V u := by
  have hI : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ Icc 0 1 ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  obtain ⟨hsm, heq⟩ := Continuation.equation_of_flat_equation (K := fun t s => F (s, t))
    (fun t s hs => hsq (s, t) ⟨hs, mem_univ _⟩)
    ((hg.contMDiffOn.mono fun z hz => ⟨mem_univ z, hI hz⟩).congr fun z hz => hu z (hI hz))
    fun p hp => by
      have hev : stripForm u =ᶠ[𝓝 p] g := eventually_of_mem
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩) fun z hz => hu z (hI hz)
      have h := hg.equation p ⟨mem_univ _, hp, mem_univ _⟩
      rw [← hev.mfderiv_eq, ← hev.eq_of_nhds] at h
      exact h
  refine ⟨hsm, fun z hz hzV => (heq z hz).trans ?_⟩
  exact hV (_, _) ⟨MultiplicityPositive.stripCoordinate_mem_Icc hz, mem_univ _⟩ _ hzV _

end FloerAnalysis.Bubble
