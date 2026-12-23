/-
Interpolation of families of nearly symmetric structures that are given locally.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation

/-!
# Interpolation of local families

The families that are interpolated need be defined only near the supports of their weights: let
`F k` be given on the open set `O k`, let the weight `c k` vanish off a closed subset `C k` of it,
and let some family be given on the whole of the parameters.  Then the interpolated family is
smooth and nearly symmetric.  Where every family with a non-zero weight has the value `G` and the
weights sum to one, its value is `G`.

## Main results

* `FloerAnalysis.interpolatedFamily_congr`, `FloerAnalysis.interpolatedFamily_eq_of_sum_eq_one`.
* `FloerAnalysis.interpolatedFamily_of_local`: smoothness and near symmetry.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis.Scaling

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {P : Type*} {ι : Type*} [Fintype ι] {c : ι → P → ℝ}
  {F F' : ι → P → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The interpolated family depends only on the families with non-zero weight. -/
theorem interpolatedFamily_congr {a : P} (h : ∀ k, c k a ≠ 0 → F k a = F' k a) :
    interpolatedFamily c F a = interpolatedFamily c F' a := by
  funext x
  show ofDeviation (∑ k, c k a • deviation (modelMap (F k a x))) =
    ofDeviation (∑ k, c k a • deviation (modelMap (F' k a x)))
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne (c k a) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul]
  · rw [h k h0]

variable {V : Set (SymmetricProductSpace S d)}
  (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)

include hV hg in
/-- Where the weights sum to one and every family with a non-zero weight has the value `G`, the
interpolated family has this value. -/
theorem interpolatedFamily_eq_of_sum_eq_one {a : P}
    {G : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hG : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => G)
    (h : ∀ k, c k a ≠ 0 → F k a = G) (hsum : ∑ k, c k a = 1) :
    interpolatedFamily c F a = G := by
  rw [interpolatedFamily_congr (F' := fun _ _ => G) h]
  funext x
  obtain ⟨hsq, hu⟩ := isUnit_add_mulI_of_nearlySymmetric hV hg hG x
  show ofDeviation (∑ k, c k a • deviation (modelMap (G x))) = _
  rw [← Finset.sum_smul, hsum, one_smul, ofDeviation_deviation hsq hu]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P} {O C : ι → Set P}
  {H : P → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hV hg in
/-- **An interpolation of local families is a smooth family of nearly symmetric structures.** -/
theorem interpolatedFamily_of_local (hO : ∀ k, IsOpen (O k)) (hC : ∀ k, IsClosed (C k))
    (hCO : ∀ k, D ∩ C k ⊆ O k) (hc0 : ∀ k, ∀ a ∈ D, a ∉ C k → c k a = 0)
    (hFs : ∀ k, ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, F k a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) ((D ∩ O k) ×ˢ univ))
    (hF : ∀ k, ∀ a ∈ D ∩ O k,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F k a)
    (hHs : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, H a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ))
    (hH : ∀ a ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => H a)
    (hcs : ∀ k, ContDiffOn ℝ ∞ (c k) D) (hc : ∀ k, ∀ a ∈ D, 0 ≤ c k a)
    (hsum : ∀ a ∈ D, ∑ k, c k a ≤ 1) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, interpolatedFamily c F a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ) ∧
    ∀ a ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      fun _ => interpolatedFamily c F a := by
  classical
  have key : ∀ a ∈ D, ∃ (U : Set P) (F' : ι → P → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      IsOpen U ∧ a ∈ U ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
          (⟨a.2.1, F' k a.1 a.2.1 a.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) ((D ∩ U) ×ˢ univ)) ∧
      (∀ k, ∀ b ∈ D ∩ U,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F' k b) ∧
      ∀ b ∈ D ∩ U, interpolatedFamily c F b = interpolatedFamily c F' b := by
    intro a ha
    refine ⟨⋂ k, if a ∈ O k then O k else (C k)ᶜ, fun k => if a ∈ O k then F k else H,
      isOpen_iInter_of_finite fun k => ?_, mem_iInter.2 fun k => ?_, fun k => ?_, fun k b hb => ?_,
      fun b hb => interpolatedFamily_congr fun k hk => ?_⟩
    · split_ifs
      exacts [hO k, (hC k).isOpen_compl]
    · split_ifs with h
      exacts [h, fun hC' => h (hCO k ⟨ha, hC'⟩)]
    · by_cases h : a ∈ O k
      · simp only [if_pos h]
        refine (hFs k).mono (prod_mono (fun b hb => ⟨hb.1, ?_⟩) subset_rfl)
        simpa [h] using mem_iInter.1 hb.2 k
      · simp only [if_neg h]
        exact hHs.mono (prod_mono inter_subset_left subset_rfl)
    · by_cases h : a ∈ O k
      · simp only [if_pos h]
        exact hF k b ⟨hb.1, by simpa [h] using mem_iInter.1 hb.2 k⟩
      · simp only [if_neg h]
        exact hH b hb.1
    · by_cases h : a ∈ O k
      · simp only [if_pos h]
      · exact absurd (hc0 k b hb.1 (by simpa [h] using mem_iInter.1 hb.2 k)) hk
  refine ⟨fun q hq => ?_, fun a ha => ?_⟩
  · obtain ⟨U, F', hU, haU, hs, hn, he⟩ := key q.1 hq.1
    have hsm := contMDiffOn_interpolatedFamily hV hg hs hn
      (fun k => (hcs k).mono inter_subset_left) (fun k b hb => hc k b hb.1)
      fun b hb => hsum b hb.1
    refine ((hsm q ⟨⟨hq.1, haU⟩, hq.2⟩).congr (fun r hr => ?_) ?_).mono_of_mem_nhdsWithin ?_
    · simp only [he _ hr.1]
    · simp only [he _ ⟨hq.1, haU⟩]
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((hU.preimage continuous_fst).mem_nhds
          (show q ∈ Prod.fst ⁻¹' U from haU))] with r hr hrU
      exact ⟨⟨hr.1, hrU⟩, hr.2⟩
  · obtain ⟨U, F', hU, haU, hs, hn, he⟩ := key a ha
    rw [he a ⟨ha, haU⟩]
    exact isNearlySymmetricPathFor_interpolatedFamily hV hg hs hn
      (fun k => (hcs k).mono inter_subset_left) (fun k b hb => hc k b hb.1)
      (fun b hb => hsum b hb.1) ⟨ha, haU⟩

end FloerAnalysis
