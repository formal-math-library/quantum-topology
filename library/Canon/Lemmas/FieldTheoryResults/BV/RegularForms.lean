/-
Forms on pairs with the conditions on the parts, smooth or smooth on the blown-up pairs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.PartsChart
import Canon.Lemmas.FieldTheoryResults.BV.LocalPoincare

/-!
# Forms with the conditions on the parts of the boundary

On an open set of pairs we consider the forms smooth on the blown-up pairs, and those smooth at
every pair, which vanish on the parts.  A form of the second kind is determined by its values at
the pairs of distinct points, so forms of either kind glue from their values there.

## Main definitions

* `FieldTheoryResults.BV.IsAdmissible`: smooth on the blown-up pairs, with the conditions.
* `FieldTheoryResults.BV.IsRegular`: smooth, with the conditions.

## Main results

* `FieldTheoryResults.BV.eq_of_eq_offDiagonal`: the values at pairs of distinct points suffice.
* `FieldTheoryResults.BV.IsAdmissible.piecewise`, `FieldTheoryResults.BV.IsRegular.piecewise`: gluing.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- Smooth on the blown-up pairs over `O`, with the conditions on the parts. -/
structure IsAdmissible {q : ℕ} (O : Set (P.M × P.M)) (η : P.PairForm q) : Prop where
  smooth : IsSmoothOnTwoPointsIn P O η
  vanishes : VanishesOnParts P O η

/-- Smooth at every pair of `O`, with the conditions on the parts. -/
structure IsRegular {q : ℕ} (O : Set (P.M × P.M)) (η : P.PairForm q) : Prop where
  smooth : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O η
  vanishes : VanishesOnParts P O η

variable {P} {q : ℕ} {O O₁ O₂ : Set (P.M × P.M)} {η η' : P.PairForm q}

theorem IsRegular.isAdmissible (h : IsRegular P O η) : IsAdmissible P O η :=
  ⟨isSmoothOnTwoPointsIn_of_isSmoothFormOn h.smooth, h.vanishes⟩

theorem IsAdmissible.mono (h : IsAdmissible P O η) (hsub : O₁ ⊆ O) : IsAdmissible P O₁ η :=
  ⟨h.smooth.mono hsub, h.vanishes.mono hsub⟩

theorem IsRegular.mono (h : IsRegular P O η) (hsub : O₁ ⊆ O) : IsRegular P O₁ η :=
  ⟨h.smooth.mono hsub, h.vanishes.mono hsub⟩

theorem IsAdmissible.add (h : IsAdmissible P O η) (h' : IsAdmissible P O η') :
    IsAdmissible P O (η + η') :=
  ⟨h.smooth.add h'.smooth, h.vanishes.add h'.vanishes⟩

theorem IsAdmissible.sub (h : IsAdmissible P O η) (h' : IsAdmissible P O η') :
    IsAdmissible P O (η - η') :=
  ⟨h.smooth.sub h'.smooth, h.vanishes.sub h'.vanishes⟩

theorem IsRegular.add (h : IsRegular P O η) (h' : IsRegular P O η') :
    IsRegular P O (η + η') :=
  ⟨h.smooth.add h'.smooth, h.vanishes.add h'.vanishes⟩

theorem IsRegular.sub (h : IsRegular P O η) (h' : IsRegular P O η') :
    IsRegular P O (η - η') :=
  ⟨h.smooth.sub h'.smooth, h.vanishes.sub h'.vanishes⟩

theorem IsAdmissible.congr (hO : IsOpen O) (h : IsAdmissible P O η)
    (he : ∀ z ∈ O, z.1 ≠ z.2 → η' z = η z) : IsAdmissible P O η' :=
  ⟨h.smooth.congr hO he, h.vanishes.congr he⟩

theorem IsRegular.congr (hO : IsOpen O) (h : IsRegular P O η)
    (he : ∀ z ∈ O, η' z = η z) : IsRegular P O η' :=
  ⟨h.smooth.congr hO he, h.vanishes.congr fun z hz _ => he z hz⟩

theorem IsAdmissible.extDeriv (hO : IsOpen O) (h : IsAdmissible P O η) :
    IsAdmissible P O (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) :=
  ⟨h.smooth.extDeriv hO, h.vanishes.extDeriv hO h.smooth⟩

theorem IsRegular.extDeriv (hO : IsOpen O) (h : IsRegular P O η) :
    IsRegular P O (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) :=
  ⟨h.smooth.extDeriv hO, (h.isAdmissible.extDeriv hO).vanishes⟩

/-- Extension of the conditions by a cut-off. -/
theorem vanishesOnParts_fun_smul (h : VanishesOnParts P O η) {f : P.M × P.M → ℝ}
    (hf : tsupport f ⊆ O) : VanishesOnParts P univ (fun z => f z • η z) := by
  refine vanishesOnParts_iff.2 ⟨fun z hz y hne _ v hv => ?_, fun z hz x hne _ v hv => ?_⟩
  · show f (P.incl z, y) • η (P.incl z, y) v = 0
    by_cases hm : (P.incl z, y) ∈ O
    · rw [(vanishesOnParts_iff.1 h).1 z hz y hne hm v hv, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hm (hf h'), zero_smul]
  · show f (x, P.incl z) • η (x, P.incl z) v = 0
    by_cases hm : (x, P.incl z) ∈ O
    · rw [(vanishesOnParts_iff.1 h).2 z hz x hne hm v hv, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hm (hf h'), zero_smul]

theorem IsAdmissible.fun_smul (hO : IsOpen O) (h : IsAdmissible P O η) {f : P.M × P.M → ℝ}
    (hf : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ f) (hfO : tsupport f ⊆ O) :
    IsAdmissible P univ (fun z => f z • η z) :=
  ⟨h.smooth.fun_smul_of_tsupport hO hf hfO, vanishesOnParts_fun_smul h.vanishes hfO⟩

theorem IsRegular.fun_smul (h : IsRegular P O η) {f : P.M × P.M → ℝ}
    (hf : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞ f) (hfO : tsupport f ⊆ O) :
    IsRegular P univ (fun z => f z • η z) :=
  ⟨(h.smooth.mono fun _ hz => hz.2).fun_smul hf hfO, vanishesOnParts_fun_smul h.vanishes hfO⟩

/-- A smooth form zero at points accumulating to a point is zero there. -/
theorem eq_zero_of_mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}
    {θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (hθ : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x θ) (range I) (extChartAt I x x))
    (hx : x ∈ closure {y | θ y = 0}) : θ x = 0 := by
  set φ := extChartAt I x
  have : (𝓝[{y | θ y = 0}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hT : Tendsto φ (𝓝[{y | θ y = 0}] x) (𝓝[range I] (φ x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt x).tendsto.mono_left nhdsWithin_le_nhds,
      Eventually.of_forall fun y => mem_range_self _⟩
  have hev : ∀ᶠ y in 𝓝[{y | θ y = 0}] x, (0 : E [⋀^Fin k]→L[ℝ] ℝ) =
      Manifold.formInChartB I x θ (φ y) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := I) x)] with y hy hys
    have h0 : θ (φ.symm (φ y)) = 0 := by rw [φ.left_inv hys]; exact hy
    ext v
    simp only [Manifold.formInChartB]
    exact (DFunLike.congr_fun h0
      fun i => tangentCoordChange I x (φ.symm (φ y)) (φ.symm (φ y)) (v i)).symm
  have h := tendsto_nhds_unique (hθ.continuousWithinAt.tendsto.comp hT)
    (tendsto_const_nhds.congr' hev)
  rw [← Manifold.LocalCohomology.chartForm_formInChartB (I := I) x θ (mem_extChartAt_source x),
    Manifold.LocalCohomology.chartForm, h]
  ext v
  rfl

/-- A point is a limit of other points. -/
theorem mem_closure_ne (x : P.M) : x ∈ closure {y | y ≠ x} := by
  set φ := extChartAt (𝓡∂ (n + 1)) x
  set c : ℝ → P.M := fun s => φ.symm (φ x + s • normalVector n)
  have hx0 : 0 ≤ φ x 0 := by
    have h := extChartAt_target_subset_range x (mem_extChartAt_target (I := 𝓡∂ (n + 1)) x)
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hT : Tendsto (fun s : ℝ => φ x + s • normalVector n) (𝓝[>] 0)
      (𝓝[range (𝓡∂ (n + 1))] (φ x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem self_mem_nhdsWithin fun s hs => ?_⟩
    · have hc : Continuous fun s : ℝ => φ x + s • normalVector n := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (φ x + s • normalVector n) 0
      have hs' : (0 : ℝ) < s := hs
      simp
      linarith
  have htgt := hT.eventually (extChartAt_target_mem_nhdsWithin x)
  have hc : Tendsto c (𝓝[>] 0) (𝓝 x) := by
    have h : ContinuousWithinAt φ.symm (range (𝓡∂ (n + 1))) (φ x) :=
      (continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin x)
    have h2 := h.tendsto.comp hT
    rwa [extChartAt_to_inv] at h2
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [htgt, self_mem_nhdsWithin] with s hs hs0 h
  have h' := congrArg φ h
  rw [φ.right_inv hs, add_eq_left] at h'
  have h0 := congrArg (fun w : Coord n => w 0) h'
  simp at h0
  exact (ne_of_gt (mem_Ioi.1 hs0)) h0

/-- **Two smooth forms agreeing at the pairs of distinct points agree.** -/
theorem eq_of_eq_offDiagonal (hO : IsOpen O)
    (hη : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O η)
    (hη' : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O η')
    (he : ∀ z ∈ O, z.1 ≠ z.2 → η z = η' z) {z : P.M × P.M} (hz : z ∈ O) : η z = η' z := by
  rcases ne_or_eq z.1 z.2 with hne | heq
  · exact he z hz hne
  refine sub_eq_zero.1 (eq_zero_of_mem_closure (θ := η - η') ((hη.sub hη') z hz) ?_)
  have hc : ContinuousAt (fun y : P.M => ((z.1, y) : P.M × P.M)) z.2 := by fun_prop
  have hcl : z.2 ∈ closure ((fun y : P.M => ((z.1, y) : P.M × P.M)) ⁻¹' O ∩ {y | y ≠ z.2}) :=
    (hO.preimage (Continuous.prodMk_right z.1)).inter_closure ⟨hz, mem_closure_ne z.2⟩
  refine closure_mono ?_ (mem_closure_image hc hcl)
  rintro _ ⟨y, ⟨hyO, hy⟩, rfl⟩
  exact sub_eq_zero.2 (he _ hyO fun h => hy (h.symm.trans heq))

open scoped Classical in
/-- **Gluing from agreement at pairs of distinct points.** -/
theorem IsAdmissible.piecewise (h₁ : IsAdmissible P O₁ η) (h₂ : IsAdmissible P O₂ η')
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (he : ∀ z ∈ O₁ ∩ O₂, z.1 ≠ z.2 → η z = η' z) :
    ∃ θ : P.PairForm q, IsAdmissible P (O₁ ∪ O₂) θ ∧
      (∀ z ∈ O₁, z.1 ≠ z.2 → θ z = η z) ∧ ∀ z ∈ O₂, θ z = η' z := by
  set θ : P.PairForm q := fun z => if z ∈ O₂ then η' z else η z
  have e₁ : ∀ z ∈ O₁, z.1 ≠ z.2 → θ z = η z := fun z hz hne => by
    by_cases h : z ∈ O₂
    · exact (if_pos h).trans (he z ⟨hz, h⟩ hne).symm
    · exact if_neg h
  have e₂ : ∀ z ∈ O₂, θ z = η' z := fun z hz => if_pos hz
  have a₁ := h₁.congr hO₁ e₁
  have a₂ := h₂.congr hO₂ fun z hz _ => e₂ z hz
  refine ⟨θ, ⟨isSmoothOnTwoPointsIn_of_local (hO₁.union hO₂) fun z hz => ?_, ?_⟩, e₁, e₂⟩
  · rcases hz with hz | hz
    · exact ⟨O₁, hO₁, hz, a₁.smooth⟩
    · exact ⟨O₂, hO₂, hz, a₂.smooth⟩
  · exact ⟨fun z hz y hne hm => hm.elim (a₁.vanishes.1 z hz y hne) (a₂.vanishes.1 z hz y hne),
      fun z hz x hne hm => hm.elim (a₁.vanishes.2 z hz x hne) (a₂.vanishes.2 z hz x hne)⟩

open scoped Classical in
/-- **Gluing of smooth forms from agreement at pairs of distinct points.** -/
theorem IsRegular.piecewise (h₁ : IsRegular P O₁ η) (h₂ : IsRegular P O₂ η')
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (he : ∀ z ∈ O₁ ∩ O₂, z.1 ≠ z.2 → η z = η' z) :
    ∃ θ : P.PairForm q, IsRegular P (O₁ ∪ O₂) θ ∧
      (∀ z ∈ O₁, θ z = η z) ∧ ∀ z ∈ O₂, θ z = η' z := by
  set θ : P.PairForm q := fun z => if z ∈ O₂ then η' z else η z
  have e₁ : ∀ z ∈ O₁, θ z = η z := fun z hz => by
    by_cases h : z ∈ O₂
    · exact (if_pos h).trans (eq_of_eq_offDiagonal (hO₁.inter hO₂)
        (h₁.smooth.mono inter_subset_left) (h₂.smooth.mono inter_subset_right) he ⟨hz, h⟩).symm
    · exact if_neg h
  have e₂ : ∀ z ∈ O₂, θ z = η' z := fun z hz => if_pos hz
  have a₁ := h₁.congr hO₁ e₁
  have a₂ := h₂.congr hO₂ e₂
  exact ⟨θ, ⟨fun z hz => hz.elim (a₁.smooth z) (a₂.smooth z),
    fun z hz y hne hm => hm.elim (a₁.vanishes.1 z hz y hne) (a₂.vanishes.1 z hz y hne),
    fun z hz x hne hm => hm.elim (a₁.vanishes.2 z hz x hne) (a₂.vanishes.2 z hz x hne)⟩, e₁, e₂⟩

end FieldTheoryResults.BV
