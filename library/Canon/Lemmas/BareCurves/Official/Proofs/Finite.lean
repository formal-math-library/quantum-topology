/-
The counts of curves with a given winding number are zero for almost all degrees.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Degree
import Canon.Lemmas.BareCurves.FlatConormal
import Canon.Lemmas.BareCurves.Leg.Forms
import Canon.Lemmas.BareCurves.Official.Proofs.Degrees
import Canon.Lemmas.BareCurves.Official.Proofs.Near
import Canon.Lemmas.BareCurves.Official.Zero
import Canon.Lemmas.BareCurves.Path.StandardStructure
import Canon.Lemmas.BareCurves.Path.TameMaps

/-!
# Finitely many degrees for each winding number

The counts of the curves with boundary on the conormal of a knot, with a given winding number, are
zero for all but finitely many degrees, and for all degrees if the winding number is negative.

## Main result

* `BareCurves.IsFlatConormal.finite_setOf_ne_zero`: the counts that are not zero.
-/

open AlgebraicTopology ConifoldTransition Filter KnotContact Manifold Metric Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {R h β : ℝ}
  {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
  {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}
  {J : EndoField E X} {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}

/-- **Finitely many degrees.**  Let `Z k m` be the count of the curves with the winding number `k`
and the degree `m`, for a brane that can be made flat with any slope.  Then `Z k m` is zero for all
but finitely many `m`, and for all `m` if `k` is negative. -/
theorem IsFlatConormal.finite_setOf_ne_zero (hK : IsFlatConormal E K b g N N' R h e i)
    (hφ : IsParameter K b φ K₁ β) (hd : IsDegree e i d) (hτ : IsCutArea τ F)
    (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB : ∀ r ∈ Ioo 0 r₀, ∀ κ > 0, ∀ R' ≥ R, ∃ (J' : EndoField E X)
      (hJ' : IsAlmostComplexStructure J') (B' : Brane J' i 𝔰),
      IsFlatBrane K b g N N' R' h r κ e B' ∧ (∃ Ω, IsRealVolumeForm J' i Ω) ∧
      ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
        IsRestriction e σ (fun x => coneForm + a • τ x) →
          IsLagrangianPath i (fun _ => e) (fun _ => σ) (fun _ => J') ∧
          ∀ hJ A x, IsBraneSeries B σ hJ A x ↔ IsBraneSeries B' σ hJ' A x)
    {Z : ℤ → ℤ → CompletedSkein Annulus.region} (hZ : ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀,
      ∀ σ : SymplecticForm 𝓘(ℝ, E) X, IsRestriction e σ (fun x => coneForm + a • τ x) →
        ∀ A, IsBraneSeries B σ hJ A (Z (d A).1 (d A).2))
    (hZ0 : ∀ k m, (k, m) ∉ range d → Z k m = 0) (k : ℤ) :
    {m | Z k m ≠ 0}.Finite ∧ (k < 0 → ∀ m, Z k m = 0) := by
  have he := hK.isSmoothEmbedding
  have hr := hK.range_eq
  have := he.isEmbedding.t2Space
  have := he.isEmbedding.secondCountableTopology
  have hh := hK.height_pos
  obtain ⟨c, hc, H⟩ := exists_forall_mem_flatPart E X
  -- a small slope
  obtain ⟨κ, hκ, hκc⟩ : ∃ κ > 0, (k + 1) * (2 * Real.pi * β) * κ ≤ c * h := by
    have h1 : 0 < |(k + 1) * (2 * Real.pi * β)| + 1 := by positivity
    refine ⟨c * h / (|(k + 1) * (2 * Real.pi * β)| + 1), by positivity, ?_⟩
    rw [mul_div_left_comm]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one h1).2 ?_)
    linarith [le_abs_self ((k + 1) * (2 * Real.pi * β))]
  obtain ⟨M, a₁, ha₁, hM⟩ := hK.exists_finset hφ hd hτ hi hκ (R + 2 / κ) k
  obtain ⟨J', hJ', B', hfl, ⟨Ω, hΩ⟩, a₂, ha₂, h2⟩ := hB (r₀ / 2) ⟨half_pos hr₀, half_lt_self hr₀⟩ κ
    hκ (R + 2 / κ) (by
      have := div_pos two_pos hκ
      linarith)
  obtain ⟨a₃, ha₃, h3⟩ := hZ
  -- forms
  obtain ⟨Js, hJs, hJs'⟩ := exists_isSmoothFamily (X := X) (e := fun _ => e)
    (he.contMDiff.comp contMDiff_snd) fun _ => ⟨he, hr⟩
  obtain ⟨U, hU, hJU, -⟩ := hJs 0
  have key (m : ℤ) (hm : k < 0 ∨ m ∉ M) : Z k m = 0 := by
    by_cases hkm : (k, m) ∈ range d
    · obtain ⟨A, hA⟩ := hkm
      obtain ⟨a₄, ha₄, h4⟩ := H hK hφ hd hτ hi hκ le_rfl A (by rw [hA]; exact hκc)
      obtain ⟨a₅, ha₅, h5⟩ := exists_forall_exists_isRestriction he hr (hJs' 0)
        (hJU 0 (mem_of_mem_nhds hU)) hτ
      obtain ⟨a, ha, h61, h62, h63, h64, h65⟩ :
          ∃ a > 0, a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ a₃ ∧ a ≤ a₄ ∧ a ≤ a₅ :=
        ⟨min a₁ (min a₂ (min a₃ (min a₄ a₅))), by positivity, by simp, by simp, by simp, by simp,
          by simp⟩
      obtain ⟨σ, hσ⟩ := h5 a ⟨ha, h65⟩
      obtain ⟨h7, h8⟩ := h2 a ⟨ha, h62⟩ σ hσ
      have h9 := (h8 hJ A _).1 (h3 a ⟨ha, h63⟩ σ hσ A)
      rw [hA] at h9
      obtain ⟨ε, hε, hε', C, hC⟩ :=
        h7.toIsTamePath.exists_forall_isTameMap (δ := 1 / 10) (by norm_num)
      refine h9.eq_zero hε fun u hu J'' h10 h11 h12 => ?_
      have h10' (p) := isWithin_mono (h7.isTamed 0) hε.le hε' (h10 p)
      obtain ⟨h13, h14⟩ := h4 a ⟨ha, h64⟩ σ J' hσ hJ' (h7.isTamed 0) hfl.isFlatOn u hu J'' h10' h11
        (hC 0 ⟨le_rfl, zero_le_one⟩ u J'' h10 h11).density_nonneg h12
      rw [hA] at h13
      rcases hm with hm | hm
      · exact h13.not_gt hm
      · have h15 := hM a ⟨ha, h61⟩ σ J' hσ (h7.isTamed 0) hfl.isFlatOn u J'' h10' h11 (fun p => by
          obtain ⟨q, h16, h17, h18⟩ := h14 p
          exact ⟨q, h16.le, h17.le, h18⟩) A h12 (by rw [hA])
        rw [hA] at h15
        exact hm h15
    · exact hZ0 k m hkm
  exact ⟨M.finite_toSet.subset fun m hm => by_contra fun h => hm (key m (.inr h)),
    fun hk m => key m (.inl hk)⟩

end BareCurves
