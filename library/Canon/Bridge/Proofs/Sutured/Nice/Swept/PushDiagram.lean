/-
An isotopy of the surface of a diagram carried out on either side of it on swept points only.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Diagram
import Canon.Bridge.Proofs.Sutured.Nice.Swept.PushSide
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Sutured.DiagramOfField.Push

/-!
# Following an isotopy above or below the surface

For an isotopy of compact support of the surface of a diagram and an open set containing the
support there is a gradient-like field of the same height and zeros that differs from the field
of the diagram only at points swept from the open set, above the surface, keeps the traces of the
zeros of index one and moves those of index two; and one that does the same below the surface
with the two kinds exchanged.

## Main results

* `Sutured.Nice.exists_pushedAbove_diagram`, `Sutured.Nice.exists_pushedBelow_diagram`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- There are levels below and above the heights of all zeros, in absolute value. -/
theorem exists_levels (D : BalancedDiagram γ) :
    ∃ ε s : ℝ, 0 < ε ∧ ε < s ∧ s < 1 ∧ (∀ q, D.field q = 0 → ε < |D.height q|) ∧
      ∀ q, D.field q = 0 → |D.height q| < s := by
  obtain ⟨-, -, -, hzero, hlz, huz, -⟩ := D.isGradientLike
  have hZ : {q | D.field q = 0}.Finite :=
    ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun q hq => (hzero q).1 hq
  have hne0 : ∀ q, D.field q = 0 → 0 < |D.height q| := fun q h0 => by
    rcases (hzero q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact abs_pos.2 (hlz i).2.ne
    · exact abs_pos.2 (huz j).2.ne'
  obtain ⟨ε, ⟨hε1, hεz⟩, hε⟩ := ((((eventually_lt_nhds one_pos).and
    (hZ.eventually_all.2 fun q hq => eventually_lt_nhds (hne0 q hq))).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨s, ⟨hεs, hsz⟩, hs1⟩ := ((((eventually_gt_nhds hε1).and
    (hZ.eventually_all.2 fun q hq => eventually_gt_nhds
      (D.isGradientLike.abs_lt_one_of_zero hq))).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] (1 : ℝ), _).exists
  exact ⟨ε, s, hε, hεs, hs1, hεz, hsz⟩

variable (D : BalancedDiagram γ) {L O : Set D.Surface}

/-- **An isotopy followed above the surface, on swept points only.** -/
theorem exists_pushedAbove_diagram (hL : IsCompact L) (hO : IsOpen O) (hLO : L ⊆ O)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (C : Set M),
      IsGradientLike γ u D.height D.lowerZero D.upperZero ∧ IsClosed C ∧
      (∀ q ∉ C, u q = D.field q) ∧ (∀ q, D.height q = 0 → u q = D.field q) ∧
      (∀ z ∈ C, IsSwept D.field D.height D.inclusion O z) ∧
      (∀ i, ascendingTrace u D.height (D.lowerZero i) =
        ascendingTrace D.field D.height (D.lowerZero i)) ∧
      ∀ j, ascendingTrace (fun q => -u q) (fun q => -D.height q) (D.upperZero j) =
        D.inclusion '' (Φ.map 1 '' (D.inclusion ⁻¹'
          ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j))) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hgl := D.isGradientLike
  obtain ⟨hw, -, -, hzero, hlz, huz, -⟩ := id hgl
  obtain ⟨ε, s, hε, hεs, hs1, hεz, hsz⟩ := exists_levels D
  have hlt : ∀ q, D.field q = 0 → |D.height q| < 1 := fun q hq => (hsz q hq).trans hs1
  obtain ⟨v, Θ, h, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty (hε.trans hεs).le hs1 hlt
  have hne : ∀ q, D.height q ∈ Icc (-ε) ε → v q ≠ 0 := fun q hq h0 => by
    rw [hvw q ((abs_le.2 hq).trans hεs.le)] at h0
    linarith [abs_le.2 hq, hεz q h0]
  obtain ⟨C, u, hC, hCsub, hCL, hus, huoff, hrate, htr⟩ := exists_pushedAbove h hw hε hεs.le hvw
    hne D.contMDiff D.isEmbedding D.range_inclusion
    (fun z => Manifold.exists_localRetraction D.contMDiff (D.injective_mfderiv z)) hL Φ
  have habsC : ∀ q ∈ C, |D.height q| < ε := fun q hq => by
    rw [abs_of_pos (hCsub hq).2.1]
    exact (hCsub hq).2.2
  have hC0 : ∀ q ∈ C, D.field q ≠ 0 := fun q hq h0 => (hεz q h0).not_gt (habsC q hq)
  have hgl' : IsGradientLike γ u D.height D.lowerZero D.upperZero :=
    hgl.congr_off_compact hC (fun q hq => (hCsub hq).1) hC0 hus huoff fun q hq => by
      rw [hrate q hq]
      exact hgl.mfderiv_pos (hC0 q hq) (ne_of_lt ((habsC q hq).trans (hεs.trans hs1)))
  obtain ⟨v', Ξ, h', hv', -⟩ := hgl'.exists_heightFlow D.tori_eq_empty (hε.trans hεs).le hs1
    fun q hq => hlt q ((hzero q).2 ((hgl'.2.2.2.1 q).1 hq))
  obtain ⟨hA, hB⟩ := htr v' Ξ h' hv' fun y hy c t => by
    rcases hy with rfl | hy
    · exact ⟨hgl.mfderiv_nonneg_of_curve, hgl.mfderiv_nonneg_of_curve_neg⟩
    · rw [mem_singleton_iff.1 hy]
      exact ⟨hgl'.mfderiv_nonneg_of_curve, hgl'.mfderiv_nonneg_of_curve_neg⟩
  refine ⟨u, C, hgl', hC.isClosed, huoff, fun q hq => huoff q fun hqC => (hCsub hqC).2.1.ne' hq,
    fun z hz => ?_, fun i => hA _ ?_ (hlz i).2.le, fun j => hB _ ?_ ?_⟩
  · obtain ⟨t, x, hx, hxt⟩ := hCL z hz
    refine (isLevel_diagram D).isSwept_of_path (isHeightField_diagram D) hO (hCsub hz).1
      (hCsub hz).2.1 (t := -t) (p := x) ?_ (hLO hx)
    refine ((isLevel_diagram D).mem_path_iff (isHeightField_diagram D) h hvw
      ((habsC z hz).trans hεs).le).2 ?_
    rw [hxt, h.flow_neg_flow]
  · linarith [(abs_lt.1 (hsz _ ((hzero _).2 (Or.inl ⟨i, rfl⟩)))).1]
  · have := hεz _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))
    rw [abs_of_pos (huz j).2] at this
    exact this.le
  · exact ((le_abs_self _).trans (hsz _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))).le)

/-- **An isotopy followed below the surface, on swept points of the opposite field only.** -/
theorem exists_pushedBelow_diagram (hL : IsCompact L) (hO : IsOpen O) (hLO : L ⊆ O)
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (C : Set M),
      IsGradientLike γ u D.height D.lowerZero D.upperZero ∧ IsClosed C ∧
      (∀ q ∉ C, u q = D.field q) ∧ (∀ q, D.height q = 0 → u q = D.field q) ∧
      (∀ z ∈ C, IsSwept (fun q => -D.field q) (fun q => -D.height q) D.inclusion O z) ∧
      (∀ j, ascendingTrace (fun q => -u q) (fun q => -D.height q) (D.upperZero j) =
        ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j)) ∧
      ∀ i, ascendingTrace u D.height (D.lowerZero i) =
        D.inclusion '' (Φ.map 1 '' (D.inclusion ⁻¹'
          ascendingTrace D.field D.height (D.lowerZero i))) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hgl := D.isGradientLike
  obtain ⟨hw, -, -, hzero, hlz, huz, -⟩ := id hgl
  obtain ⟨ε, s, hε, hεs, hs1, hεz, hsz⟩ := exists_levels D
  have hlt : ∀ q, D.field q = 0 → |D.height q| < 1 := fun q hq => (hsz q hq).trans hs1
  obtain ⟨v, Θ, h, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty (hε.trans hεs).le hs1 hlt
  have hne : ∀ q, -D.height q ∈ Icc (-ε) ε → -v q ≠ 0 := fun q hq h0 => by
    have hq' : |D.height q| ≤ ε := by simpa using abs_le.2 hq
    rw [neg_eq_zero, hvw q (hq'.trans hεs.le)] at h0
    linarith [hεz q h0]
  obtain ⟨C, u₁, hC, hCsub, hCL, hus, huoff, hrate, htr⟩ :=
    exists_pushedAbove (w := fun q => -D.field q) h.neg
      (by simpa using hw.const_smul_section (a := (-1 : ℝ))) hε hεs.le
      (fun q hq => congrArg Neg.neg (hvw q (by simpa using hq))) hne D.contMDiff D.isEmbedding
      (D.range_inclusion.trans (by simp))
      (fun z => Manifold.exists_localRetraction D.contMDiff (D.injective_mfderiv z)) hL Φ
  set u : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => -u₁ q with hu
  have hu₁ : u₁ = fun q => -u q := by simp [hu]
  have hoff : ∀ q ∉ C, u q = D.field q := fun q hq => by simp [hu, huoff q hq]
  have habsC : ∀ q ∈ C, |D.height q| < ε := fun q hq => by
    obtain ⟨h1, h2⟩ := (hCsub hq).2
    rw [abs_of_neg (neg_pos.1 h1)]
    exact h2
  have hC0 : ∀ q ∈ C, D.field q ≠ 0 := fun q hq h0 => (hεz q h0).not_gt (habsC q hq)
  have hgl' : IsGradientLike γ u D.height D.lowerZero D.upperZero :=
    hgl.congr_off_compact hC (fun q hq => (hCsub hq).1) hC0
      (by simpa [hu] using hus.const_smul_section (a := (-1 : ℝ))) hoff fun q hq => by
      have h1 := hrate q hq
      rw [show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => -D.height x) q =
        -mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q from mfderiv_neg] at h1
      have h2 := hgl.mfderiv_pos (hC0 q hq) (ne_of_lt ((habsC q hq).trans (hεs.trans hs1)))
      refine h2.trans_eq ?_
      show _ = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (-u₁ q)
      rw [map_neg]
      change -(mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (u₁ q)) =
        -(mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (-D.field q)) at h1
      rw [map_neg, neg_neg] at h1
      exact h1.symm
  obtain ⟨v', Ξ, h', hv', -⟩ := hgl'.exists_heightFlow D.tori_eq_empty (hε.trans hεs).le hs1
    fun q hq => hlt q ((hzero q).2 ((hgl'.2.2.2.1 q).1 hq))
  rw [hu₁] at htr
  obtain ⟨hA, hB⟩ := htr _ _ h'.neg (fun q hq => congrArg Neg.neg (hv' q (by simpa using hq)))
    fun y hy c t => by
      rcases hy with rfl | hy
      · rw [show (fun q => - -D.height q) = D.height from funext fun q => neg_neg _]
        simp only [neg_neg]
        exact ⟨hgl.mfderiv_nonneg_of_curve_neg, hgl.mfderiv_nonneg_of_curve⟩
      · rw [mem_singleton_iff.1 hy,
          show (fun q => - -D.height q) = D.height from funext fun q => neg_neg _]
        simp only [neg_neg]
        exact ⟨hgl'.mfderiv_nonneg_of_curve_neg, hgl'.mfderiv_nonneg_of_curve⟩
  simp only [neg_neg] at hB
  refine ⟨u, C, hgl', hC.isClosed, hoff,
    fun q hq => hoff q fun hqC => (hCsub hqC).2.1.ne' (by simp [hq]),
    fun z hz => ?_, fun j => hA _ ?_ ?_, fun i => hB _ ?_ ?_⟩
  · obtain ⟨t, x, hx, hxt⟩ := hCL z hz
    refine (isLevel_diagram D).neg.isSwept_of_path (isHeightField_diagram D).neg hO (hCsub hz).1
      (hCsub hz).2.1 (t := -t) (p := x) ?_ (hLO hx)
    refine ((isLevel_diagram D).neg.mem_path_iff (isHeightField_diagram D).neg h.neg
      (fun q hq => congrArg Neg.neg (hvw q (by simpa using hq)))
      (by simpa using ((habsC z hz).trans hεs).le)).2 ?_
    rw [hxt]
    simp only [neg_neg, h.flow_flow_neg]
  · linarith [(abs_lt.1 (hsz _ ((hzero _).2 (Or.inr ⟨j, rfl⟩)))).2]
  · linarith [(huz j).2]
  · have := hεz _ ((hzero _).2 (Or.inl ⟨i, rfl⟩))
    rw [abs_of_neg (hlz i).2] at this
    exact this.le
  · exact (neg_le_abs _).trans (hsz _ ((hzero _).2 (Or.inl ⟨i, rfl⟩))).le

end Sutured.Nice
