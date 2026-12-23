/-
Existence of the residues of logarithmic forms on a complex manifold.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Permute
import Canon.Lemmas.DeligneWeight.Forms.Glue
import Canon.Lemmas.DeligneWeight.Log.ResidueExists
import Canon.Lemmas.DeligneWeight.Log.ResidueForm
import Canon.Lemmas.DeligneWeight.Purity.Invariant

/-!
# Existence of residues on a complex manifold

A logarithmic form on a compact complex manifold has a residue near each multiple point of the
divisor.  Near a point of the manifold these residues are restrictions of one form, which changes by
the sign when the branches are permuted.

## Main results

* `FurtherNotions.DeligneWeight.IsLogFormAt.exists_isResidue`: residues near a multiple point.
* `FurtherNotions.DeligneWeight.exists_residue_of_mem_logForms`: residues near a point of the manifold.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open MultiplePoint

variable {d m k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M}
  {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin (m + k)]→L[ℝ] ℂ} {x : M}

/-- A logarithmic form has a residue near each multiple point. -/
theorem IsLogFormAt.exists_isResidue {p : MultiplePoint d D m} (h : IsLogFormAt D m η p.point) :
    ∃ α : (p : MultiplePoint d D m) → TangentSpace (𝓡 (2 * (d - m))) p [⋀^Fin k]→L[ℝ] ℂ,
      (∀ᶠ q in 𝓝 p, IsSmoothFormAt (𝓡 (2 * (d - m))) α q) ∧ IsResidue η α p := by
  have hp := p.contains_sheet
  rw [p.sheet.isCrossingChart.isLogFormAt_iff hp.mem_source,
    ← extendCoord_complexSheetChart (p₀ := p) hp] at h
  obtain ⟨a, ha, h⟩ := h.exists_isResidueAt p.sheet.column_mem
  have hc := isComplexChart_complexSheetChart p.sheet p
  refine ⟨ofChart (complexSheetChart p.sheet p) fun u => (a u).restrictScalars ℝ, ?_,
    h.congr (.of_forall fun _ _ => rfl) ?_⟩
  · filter_upwards [((complexSheetChart p.sheet p).continuousAt hp).eventually ha.eventually_nhds,
      (complexSheetChart p.sheet p).open_source.mem_nhds hp] with q hq hqS
    refine hc.isSmoothFormAt_ofChart hqS ?_
    obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 hq
    exact (ContinuousAlternatingMap.restrictScalarsCLM ℝ).contDiff.contDiffAt.comp _
      (((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hVo fun u hu =>
        (hV u hu).differentiableWithinAt).contDiffAt (hVo.mem_nhds hqV)).restrict_scalars ℝ)
  · filter_upwards [(complexSheetChart p.sheet p).open_target.mem_nhds
      ((complexSheetChart p.sheet p).map_source hp)] with u hu
    exact (hc.inChart_ofChart hu fun u => (a u).restrictScalars ℝ).symm

/-- There are finitely many multiple points over a point of the manifold. -/
theorem MultiplePoint.finite_fiber (x : M) : {p : MultiplePoint d D m | p.point = x}.Finite := by
  rcases {p : MultiplePoint d D m | p.point = x}.eq_empty_or_nonempty with h | ⟨p₀, rfl⟩
  · rw [h]
    exact finite_empty
  have h (p : {p : MultiplePoint d D m | p.point = p₀.point}) :=
    exists_contains p₀.sheet.isCrossingChart p.1 (p.2.symm ▸ p₀.contains_sheet.mem_source)
  choose J hJ hJc using h
  refine Finite.of_injective J fun p q hpq =>
    Subtype.ext (MultiplePoint.ext (p.2.trans q.2.symm) (funext fun i => ?_))
  refine ((hJc p).germ_eq i).trans (Eq.trans ?_ ((hJc q).germ_eq i).symm)
  show branch p₀.sheet.chart (J p i) p.1.point = branch p₀.sheet.chart (J q i) q.1.point
  rw [p.2, q.2, hpq]

/-- The permutations of the branches act by holomorphic maps. -/
instance : IsHolomorphicAction (d - m) (Equiv.Perm (Fin m)) (MultiplePoint d D m) :=
  ⟨contMDiff_smul, mfderiv_smul_complexStructure⟩

/-- The mean of some residues of a form is a residue. -/
theorem IsResidue.mean {ι : Type*} [Fintype ι] [Nonempty ι] {p : MultiplePoint d D m}
    {α : ι → (p : MultiplePoint d D m) → TangentSpace (𝓡 (2 * (d - m))) p [⋀^Fin k]→L[ℝ] ℂ}
    (h : ∀ i, IsResidue η (α i) p) : IsResidue η ((Fintype.card ι : ℂ)⁻¹ • ∑ i, α i) p := by
  have h1 (s : Finset ι) : IsResidue ((s.card : ℂ) • η) (∑ i ∈ s, α i) p := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (h (Classical.arbitrary ι)).smul 0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add_one,
        add_comm (s.card : ℂ), add_smul, one_smul]
      exact (h i).add ih
  have h2 := (h1 Finset.univ).smul (Fintype.card ι : ℂ)⁻¹
  rwa [Finset.card_univ, inv_smul_smul₀ (by simp)] at h2

section

variable [CompactSpace M] [T2Space M]

/-- A logarithmic form near a point has a residue near the multiple points over this point. -/
theorem IsLogFormAt.exists_openForms (hD : IsNormalCrossings d D) (h : IsLogFormAt D m η x) :
    ∃ α : openForms (𝓡 (2 * (d - m))) (⊤ : Opens (MultiplePoint d D m)),
      α ∈ openForms.ofDegree (𝓡 (2 * (d - m))) ⊤ k ∧
        ∀ᶠ y in 𝓝 x, ∀ p : MultiplePoint d D m, p.point = y → IsResidue η (α.1 k) p := by
  have := compactSpace (m := m) hD
  have h1 (p : MultiplePoint d D m) :
      ∃ α : (p : MultiplePoint d D m) → TangentSpace (𝓡 (2 * (d - m))) p [⋀^Fin k]→L[ℝ] ℂ,
        p.point = x → (∀ᶠ q in 𝓝 p, IsSmoothFormAt (𝓡 (2 * (d - m))) α q) ∧ IsResidue η α p := by
    by_cases hp : p.point = x
    · obtain ⟨α, hα⟩ := (hp ▸ h).exists_isResidue
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose a ha using h1
  obtain ⟨α, hα, h2⟩ := openForms.exists_eventuallyEq (finite_fiber x) fun p hp => (ha p hp).1
  refine ⟨α, hα, (continuous_point (D := D) (m := m)).isClosedMap.eventually_nhds_fiber x
    fun p hp => ((ha p hp).2.congr (.of_forall fun _ _ => rfl) ?_).eventually⟩
  exact (h2 p hp).mono fun _ hq => hq.symm

/-- A logarithmic form near a point has a residue that changes by the sign when the branches are
permuted. -/
theorem IsLogFormAt.exists_signForms (hD : IsNormalCrossings d D) (h : IsLogFormAt D m η x) :
    ∃ α ∈ signForms (N := MultiplePoint d D m) (d - m) (Equiv.Perm.sign (α := Fin m)),
      α ∈ openForms.ofDegree (𝓡 (2 * (d - m))) ⊤ k ∧
        ∀ᶠ y in 𝓝 x, ∀ p : MultiplePoint d D m, p.point = y → IsResidue η (α.1 k) p := by
  obtain ⟨α, hα, h1⟩ := h.exists_openForms hD
  refine ⟨signAverage (d - m) (Equiv.Perm.sign (α := Fin m)) α, signAverage_mem α, ?_, ?_⟩
  · rw [signAverage_apply]
    exact Submodule.smul_mem _ _ (sum_mem fun s _ => Submodule.smul_mem _ _ fun j hj =>
      openForms.pullback_apply_eq_zero _ _ (hα j hj))
  · filter_upwards [h1] with y hy p hp
    have h2 := IsResidue.mean fun s : Equiv.Perm (Fin m) => (hy (s • p) hp).pullback_smul s
    rw [signAverage_apply, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply]
    exact h2

variable [IsManifold (𝓡 (2 * d)) ∞ M]

/-- **Existence of residues**: a logarithmic form on a compact complex manifold has a residue near
each point.  It changes by the sign when the branches are permuted. -/
theorem exists_residue_of_mem_logForms {hD : IsNormalCrossings d D} {N : Set M} (hN : N ∈ 𝓝 x)
    {n : ℤ} {η : openForms (𝓡 (2 * d)) hD.compl} (h : η ∈ (logForms hD).P N n m) :
    ∃ N' ∈ 𝓝 x, ∃ α ∈ signForms (N := MultiplePoint d D m) (d - m) (Equiv.Perm.sign (α := Fin m)),
      α ∈ openForms.ofDegree (𝓡 (2 * (d - m))) ⊤ (n - m) ∧
        ∀ p : MultiplePoint d D m, p.point ∈ N' → ∀ k, IsResidue (η.1 (m + k)) (α.1 k) p := by
  have h0 (k : ℕ) (hk : (k : ℤ) ≠ n - m) {p : MultiplePoint d D m} :
      IsResidue (k := k) (η.1 (m + k)) 0 p := by
    rw [h.1 (m + k) (by push_cast; omega)]
    exact .of_isLogFormAt (zero_mem (logFormsOver hD univ (m - 1)) p.point trivial (m + k))
  by_cases hn : ∃ k : ℕ, (k : ℤ) = n - m
  · obtain ⟨k, hk⟩ := hn
    obtain ⟨α, hα, hαk, h1⟩ := (h.2 x (mem_of_mem_nhds hN) (m + k)).exists_signForms hD
    refine ⟨_, h1, α, hα, hk ▸ hαk, fun p hp j => ?_⟩
    rcases eq_or_ne j k with rfl | hj
    · exact hp p rfl
    · rw [hαk j (by simpa using hj)]
      exact h0 j (by omega)
  · exact ⟨univ, univ_mem, 0, zero_mem _, zero_mem _, fun p _ k => h0 k fun hk => hn ⟨k, hk⟩⟩

end

end FurtherNotions.DeligneWeight

end
