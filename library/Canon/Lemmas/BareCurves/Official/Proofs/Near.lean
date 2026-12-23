/-
Curves of a given class lie in the flat part of the resolved conifold, for a small slope.
-/
import Canon.Lemmas.BareCurves.Official.Proofs.Areas
import Canon.Lemmas.BareCurves.Path.FlatEnergy

/-!
# Curves in the flat part

The area of a curve is near a multiple of its winding number.  So it is too small for a curve that
leaves the part where the almost complex structure is flat, with a small slope.

## Main results

* `BareCurves.exists_forall_component_mem_flatPart`: their components with boundary lie in the flat
  part.
* `BareCurves.exists_forall_mem_flatPart`: so do the curves without closed components.
-/

open AlgebraicTopology ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Components with boundary lie in the flat part** for the curves of a given class, if the slope
is small. -/
theorem exists_forall_component_mem_flatPart : ∃ c > (0 : ℝ), ∀ {e : X → Coord}
    {i : thickening Annulus.region → X}
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {K K₁ : SpaceKnot}
    {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {R h β κ R' : ℝ} {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ},
    IsFlatConormal E K b g N N' R h e i → IsParameter K b φ K₁ β → IsDegree e i d →
    IsCutArea τ F → (∀ x, e (i (torusPoint x)) = conifoldMap (F x)) → 0 < κ → R + 2 / κ ≤ R' →
    ∀ A, ((d A).1 + 1) * (2 * Real.pi * β) * κ ≤ c * h →
      ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X),
        IsRestriction e σ (fun x => coneForm + a • τ x) → IsAlmostComplexStructure J →
        σ.IsTamed J → IsFlatOn e J κ {q | ‖q.1‖ ≤ R' ∧ h ≤ ‖q.2‖} →
        ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
          (∀ p, IsWithin σ J (1 / 10) (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
          u.IsHolomorphic J' → (∀ p, 0 ≤ areaDensity σ u p) → HasClass (range i) u.toFun A →
            ∀ p, (connectedComponent p ∩ (𝓡∂ 2).boundary u.carrier).Nonempty →
              ∃ q : Phase, ‖q.1‖ < R + 1 / κ ∧ 2 * h < ‖q.2‖ ∧ e (u.toFun p) = flatPoint q := by
  obtain ⟨c, hc, H⟩ := exists_forall_mem_flat E X
  refine ⟨c, hc, fun {e i F K K₁ b g φ N N' R h β κ R' τ d} hK hφ hd hτ hi hκ hR A hA => ?_⟩
  have hh := hK.height_pos
  obtain ⟨t₁, t₂, -, harea⟩ := hK.exists_area hφ hd hτ hi
  obtain ⟨_, -, a₁, ha₁, hflat⟩ := hτ.exists_forall_flat hK.isSmoothEmbedding hK.range_eq hκ hh R'
  have h2β : 0 < 2 * Real.pi * β := mul_pos Real.two_pi_pos hφ.pos
  obtain ⟨s, hs⟩ : ∃ s, s = t₁ * (d A).1 + t₂ * (d A).2 := ⟨_, rfl⟩
  refine ⟨min a₁ (2 * Real.pi * β / (|s| + 1)), by positivity,
    fun a ha σ J hσ hJ ht hJf u J' hJ' hu' hd0 huA => ?_⟩
  have hL (x) (hx : x ∈ range i) :
      ∃ q : Phase, ‖q.1‖ ≤ R ∧ 4 * h ≤ ‖q.2‖ ∧ e x = flatPoint q := by
    obtain ⟨m, rfl⟩ := hx
    have h1 : (conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)).1 = K 0 (torusCoord 0 m).1 := by
      simp [conormalPoint]
    exact ⟨_, h1 ▸ (hK.norm_lt _).le, hK.le_norm _ ⟨_, h1.symm,
      (inner_conormalPoint_zero hK.toIsConormalFrame _).2.2⟩, hK.apply_eq m⟩
  refine H hh hκ hA hR e J σ (range i) hK.isSmoothEmbedding hK.range_eq hL hJf hJ ht
    (fun q hq1 hq2 x hx => (hflat a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩ σ J hσ hJf q hq1 hq2 x
      hx).1) u J' hJ' hu' hd0 ?_
  have h1 := mul_le_mul_of_nonneg_right (ha.2.trans (min_le_right _ _))
    (show 0 ≤ |s| + 1 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self s) ha.1.le
  rw [harea a ha.1 σ hσ u A hu'.1 huA, ← hs]
  linarith [ha.1]

/-- **Curves of a given class lie in the flat part** if the slope is small. -/
theorem exists_forall_mem_flatPart : ∃ c > (0 : ℝ), ∀ {e : X → Coord}
    {i : thickening Annulus.region → X}
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {K K₁ : SpaceKnot}
    {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {R h β κ R' : ℝ} {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ},
    IsFlatConormal E K b g N N' R h e i → IsParameter K b φ K₁ β → IsDegree e i d →
    IsCutArea τ F → (∀ x, e (i (torusPoint x)) = conifoldMap (F x)) → 0 < κ → R + 2 / κ ≤ R' →
    ∀ A, ((d A).1 + 1) * (2 * Real.pi * β) * κ ≤ c * h →
      ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X),
        IsRestriction e σ (fun x => coneForm + a • τ x) → IsAlmostComplexStructure J →
        σ.IsTamed J → IsFlatOn e J κ {q | ‖q.1‖ ≤ R' ∧ h ≤ ‖q.2‖} →
        ∀ u ∈ BareMap.reduced (range i), ∀ J' : u.carrier → EndoField E X,
          (∀ p, IsWithin σ J (1 / 10) (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
          u.IsHolomorphic J' → (∀ p, 0 ≤ areaDensity σ u p) → HasClass (range i) u.toFun A →
            0 ≤ (d A).1 ∧
              ∀ p, ∃ q : Phase, ‖q.1‖ < R' ∧ h < ‖q.2‖ ∧ e (u.toFun p) = flatPoint q := by
  obtain ⟨c, hc, H⟩ := exists_forall_component_mem_flatPart E X
  refine ⟨c, hc, fun {e i F K K₁ b g φ N N' R h β κ R' τ d} hK hφ hd hτ hi hκ hR A hA => ?_⟩
  have hh := hK.height_pos
  obtain ⟨a₁, ha₁, hmem⟩ := H hK hφ hd hτ hi hκ hR A hA
  obtain ⟨C, -, a₂, ha₂, hint⟩ := hτ.exists_forall_abs_area_sub_le hK.isSmoothEmbedding
    hK.range_eq hκ hh R'
  refine ⟨min a₁ a₂, by positivity, fun a ha σ J hσ hJ ht hJf u hu J' hJ' hu' hd0 huA => ?_⟩
  have key (p : u.carrier) :
      ∃ q : Phase, ‖q.1‖ < R' ∧ h < ‖q.2‖ ∧ e (u.toFun p) = flatPoint q := by
    obtain ⟨q, hq1, hq2, hq⟩ := hmem a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩ σ J hσ hJ ht hJf u J'
      hJ' hu' hd0 huA p (hu p)
    have h1 : 1 / κ < 2 / κ := by gcongr; norm_num
    exact ⟨q, by linarith, by linarith, hq⟩
  have h1 := (hint a ⟨ha.1, ha.2.trans (min_le_right _ _)⟩ σ J hσ ht hJf u J' hJ' hu' (fun p => by
    obtain ⟨q, hq1, hq2, hq⟩ := key p
    exact ⟨q, hq1.le, hq2.le, hq⟩) _ (hK.integral_coneForm hφ hd hu'.1 huA)).1
  exact ⟨Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left h1 (mul_pos Real.two_pi_pos hφ.pos)), key⟩

end BareCurves
