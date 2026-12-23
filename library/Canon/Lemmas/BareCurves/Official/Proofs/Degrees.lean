/-
The curves in the flat part with a given winding number have finitely many degrees.
-/
import Canon.Lemmas.BareCurves.Official.Proofs.Areas
import Canon.Lemmas.BareCurves.Path.FlatEnergy

/-!
# The degrees of the curves in the flat part

The integral of the form of the cone over a curve is a multiple of the winding number.  In the flat
part it bounds the energy, so it bounds the part of the area that grows with the degree.

## Main result

* `BareCurves.IsFlatConormal.exists_finset`: finitely many degrees.
-/

open AlgebraicTopology ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {K K₁ : SpaceKnot}
  {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {R h β : ℝ} {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
  {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}

/-- **The curves in the flat part** with a given winding number have finitely many degrees. -/
theorem IsFlatConormal.exists_finset (hK : IsFlatConormal E K b g N N' R h e i)
    (hφ : IsParameter K b φ K₁ β) (hd : IsDegree e i d) (hτ : IsCutArea τ F)
    (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) {κ : ℝ} (hκ : 0 < κ) (R' : ℝ) (k : ℤ) :
    ∃ (M : Finset ℤ), ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X)
      (J : EndoField E X), IsRestriction e σ (fun x => coneForm + a • τ x) → σ.IsTamed J →
      IsFlatOn e J κ {q | ‖q.1‖ ≤ R' ∧ h ≤ ‖q.2‖} →
      ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
        (∀ p, IsWithin σ J (1 / 10) (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' →
        (∀ p, ∃ q : Phase, ‖q.1‖ ≤ R' ∧ h ≤ ‖q.2‖ ∧ e (u.toFun p) = flatPoint q) →
          ∀ A, HasClass (range i) u.toFun A → (d A).1 = k → (d A).2 ∈ M := by
  obtain ⟨t₁, t₂, ht₂, harea⟩ := hK.exists_area hφ hd hτ hi
  obtain ⟨C, -, a₀, ha₀, hflat⟩ := hτ.exists_forall_abs_area_sub_le hK.isSmoothEmbedding
    hK.range_eq hκ hK.height_pos R'
  obtain ⟨I, hI⟩ : ∃ I, I = k * (2 * Real.pi * β) := ⟨_, rfl⟩
  refine ⟨Finset.Icc ⌊(-(C * I) - t₁ * k) / t₂⌋ ⌈(C * I - t₁ * k) / t₂⌉, a₀, ha₀,
    fun a ha σ J hσ ht hJ u J' hJ' hu hq A hA hk => ?_⟩
  have h1 := (hflat a ha σ J hσ ht hJ u J' hJ' hu hq _ (hK.integral_coneForm hφ hd hu.1 hA)).2
  rw [harea a ha.1 σ hσ u A hu.1 hA, add_sub_cancel_left, hk, ← hI, abs_mul, abs_of_pos ha.1,
    mul_assoc, mul_le_mul_iff_right₀ ha.1, abs_le] at h1
  have h2 : (-(C * I) - t₁ * k) / t₂ ≤ (d A).2 := (div_le_iff₀ ht₂).2 (by linarith)
  have h3 : (d A).2 ≤ (C * I - t₁ * k) / t₂ := (le_div_iff₀ ht₂).2 (by linarith)
  exact Finset.mem_Icc.2 ⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩

end BareCurves
