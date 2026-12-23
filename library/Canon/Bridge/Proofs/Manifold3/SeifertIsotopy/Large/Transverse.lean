/-
Two surfaces in a compact 3-manifold are moved to cross in circles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingPosition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Transverse position of two surfaces

Two smooth two-sided surfaces in a compact 3-manifold that have no common point on the boundary
cross in circles after a motion of the first that is still on the boundary: the first is slid
along a band by a small multiple of a square that vanishes near the boundary and is one at the
common points, the multiple being a regular slope.

## Main results

* `Manifold3.SeifertIsotopy.exists_transverse`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Canon (manifoldBoundary manifoldInterior)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Two smooth two-sided surfaces without common boundary points cross in circles in the interior,
and there alone, after a motion of the first that fixes the boundary. -/
theorem exists_transverse {S T : Set M} (hS : Canon.IsSmoothTwoSidedSurface S)
    (hT : Canon.IsSmoothTwoSidedSurface T) (hd : Disjoint (S ∩ T) (manifoldBoundary 3 M)) :
    ∃ φ : M ≃ₜ M, Canon.IsIsotopicToIdRel (manifoldBoundary 3 M) φ ∧
      φ '' S ∩ T ⊆ manifoldInterior 3 M ∧
      Nonempty (Canon.Crossing (φ '' S) T (manifoldInterior 3 M)) ∧
      ∀ p ∈ φ '' S ∩ T ∩ manifoldInterior 3 M, ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧
        range γ ⊆ φ '' S ∩ T ∩ manifoldInterior 3 M := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {p : EuclideanSpace ℝ (Fin 3) // 0 ≤ p 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hbd : manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  obtain ⟨hScl, U, l, hU, hl, hSl, hreg⟩ := hS
  obtain ⟨hTcl, V, b, hV, hb, hTb, hbR⟩ := hT
  have hbcl : IsClosed (manifoldBoundary 3 M) := Canon.isOpen_manifoldInterior.isClosed_compl
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡∂ 3)
    hbcl (hScl.inter hTcl) hd.symm
  -- a band whose retraction keeps the boundary
  obtain ⟨r, N, hr, hSN⟩ := Canon.exists_adaptedRetraction (Ω := ∅) (π := id) (ν := l) (i := 2)
    (j := 1) (⟨hScl, U, l, hU, hl, hSl, hreg⟩ : Canon.IsSmoothTwoSidedSurface S) hScl.isCompact
    (by decide) (by decide) fun x hx => absurd hx.2 (by simp)
  obtain ⟨ε, k, hε, hk, hkUN, hSk, hkv, hk0, -⟩ :=
    Canon.exists_productNeighbourhood_of_retraction hScl.isCompact hU hl hSl hreg
      ⟨hr.isOpen, hr.smooth, hr.mem, hr.eq_self, fun z hz => (hr.cond z hz).1⟩ hSN
  have hkro : IsOpen (range k) := hk.isOpen_range
  have hkU : range k ⊆ U := fun z hz => (hkUN hz).1
  have hrs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ r (range k) := hr.smooth.mono fun z hz => (hkUN hz).2
  let q : M → ℝ := fun z => χ (r z)
  have hq : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ q (range k) := χ.contMDiff.comp_contMDiffOn hrs
  have hw : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun z => q z * q z) (range k) := hq.mul hq
  -- the slope and the motion
  obtain ⟨c, hc, hslope⟩ := Canon.exists_regular_slope hkro (hl.mono hkU) hw hV hb
    (show -ε / 4 < 0 by linarith)
  let a : M → ℝ := fun z => l z - c * (q z * q z)
  have ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a (range k) :=
    (hl.mono hkU).sub (contMDiffOn_const.mul hw)
  let μ : S → ℝ := fun s => c * (χ s * χ s) / ε
  have hμ : ∀ s, |μ s| ≤ 1 / 4 := fun s => by
    have h1 : |c| ≤ ε / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have h2 : |χ s * χ s| ≤ 1 := by
      obtain ⟨h0, h1⟩ := hχI s
      rw [abs_of_nonneg (mul_nonneg h0 h0)]
      exact mul_le_one₀ h1 h0 h1
    rw [abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ hε]
    calc |c| * |χ s * χ s| ≤ ε / 4 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      _ = 1 / 4 * ε := by ring
  have hχc : Continuous fun s : S => χ s := χ.contMDiff.continuous.comp continuous_subtype_val
  have hμc : Continuous μ := (continuous_const.mul (hχc.mul hχc)).div_const ε
  obtain ⟨Φ, hΦc, hΦb, hΦ0, hΦout, hΦk, hΦ1⟩ := Canon.exists_bandShift hScl hk hμc hμ
  let φ : M ≃ₜ M := (show Continuous (Equiv.ofBijective _ (hΦb 1)) from
    hΦc.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  have hΦ1φ : ∀ x, Φ 1 x = φ x := fun x => rfl
  have hχb : ∀ x ∈ manifoldBoundary 3 M, χ x = 0 := fun x hx => hχ0.self_of_nhdsSet x hx
  have hfix : ∀ t, ∀ x ∈ manifoldBoundary 3 M, Φ t x = x := fun t x hx => by
    by_cases hxk : x ∈ range k
    · obtain ⟨⟨s, u⟩, rfl⟩ := hxk
      obtain ⟨u', hu', he⟩ := hΦk t s u
      have hs : (s : M) ∈ manifoldBoundary 3 M := by
        rw [hbd] at hx ⊢
        rw [← (hkv s u).1]
        exact (hr.cond _ (hkUN ⟨(s, u), rfl⟩).2).1.1 hx
      rw [hu', he (by simp [μ, hχb _ hs])]
    · exact hΦout t x hxk
  have hS' : {z ∈ range k | a z = 0} = φ '' S := by
    ext z
    constructor
    · rintro ⟨⟨⟨s, t⟩, rfl⟩, h0⟩
      obtain ⟨h, he⟩ := hΦ1 s
      refine ⟨s, s.2, ?_⟩
      rw [← hΦ1φ, ← hk0 s, he]
      refine congrArg k (Prod.ext rfl (Subtype.ext ?_))
      simp only [a, q, (hkv s t).1, (hkv s t).2] at h0
      show c * (χ s * χ s) / ε = t
      rw [div_eq_iff hε.ne']
      linarith
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h, he⟩ := hΦ1 ⟨s, hs⟩
      rw [hk0] at he
      rw [← hΦ1φ, he]
      refine ⟨mem_range_self _, ?_⟩
      simp only [a, q, (hkv _ _).1, (hkv _ _).2, μ]
      field_simp
      ring
  -- zeros of the multiple
  have hzero : ∀ x ∈ range k, a x = 0 → q x = 0 → x ∈ S ∧ χ x = 0 := fun x hx h0 hq0 => by
    have hxS : x ∈ S := hSl ▸ ⟨hkU hx, by simpa [a, hq0] using h0⟩
    refine ⟨hxS, ?_⟩
    rwa [← hr.eq_self x ⟨(hkUN hx).2, hxS⟩]
  have hnot : ∀ x ∈ {z ∈ range k | a z = 0} ∩ {z ∈ V | b z = 0}, q x ≠ 0 := fun x hx hq0 => by
    obtain ⟨hxS, hx0⟩ := hzero x hx.1.1 hx.1.2 hq0
    exact one_ne_zero ((hχ1.self_of_nhdsSet x ⟨hxS, hTb ▸ hx.2⟩).symm.trans hx0)
  have hint : ∀ x ∈ {z ∈ range k | a z = 0} ∩ {z ∈ V | b z = 0},
      x ∈ manifoldInterior 3 M := fun x hx => by
    by_contra hb'
    have hxb : x ∈ (𝓡∂ 3).boundary M := hbd ▸ hb'
    refine hnot x hx (hχb _ ?_)
    rw [hbd]
    exact (hr.cond x (hkUN hx.1.1).2).1.1 hxb
  have haR : ∀ x ∈ {z ∈ range k | a z = 0}, ∃ v : E3, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a x v ≠ (0 : ℝ) := fun x hx => by
    by_cases hq0 : q x = 0
    · obtain ⟨hxS, -⟩ := hzero x hx.1 hx.2 hq0
      obtain ⟨v, hv0, hv⟩ := hreg x hxS
      refine ⟨v, hv0, ?_⟩
      have hqd := ((hq.contMDiffAt (hkro.mem_nhds hx.1)).mdifferentiableAt (by simp)).hasMFDerivAt
      have h1 := ((hl.contMDiffAt (hU.mem_nhds (hkU hx.1))).mdifferentiableAt
        (by simp)).hasMFDerivAt.sub ((hqd.mul hqd).const_smul c)
      have he : a = l - c • (q * q) := funext fun y => by simp [a]
      rw [he, h1.mfderiv, hq0]
      set A : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x
      set B : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) q x
      show (A - c • ((0 : ℝ) • B + (0 : ℝ) • B)) v ≠ 0
      rw [zero_smul, add_zero, smul_zero, sub_zero]
      exact hv
    · exact (hslope x hx.1 (mul_ne_zero hq0 hq0) (sub_eq_zero.1 hx.2)).1
  have hind : ∀ p ∈ {z ∈ range k | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M,
      ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p v = (0 : ℝ) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p v ≠ (0 : ℝ) := fun p hp =>
    (hslope p hp.1.1.1 (mul_ne_zero (hnot p hp.1) (hnot p hp.1)) (sub_eq_zero.1 hp.1.1.2)).2
      hp.1.2.1 hp.1.2.2 (fun h => (hbd.symm.subset h) hp.2)
      ((hbR p (hTb ▸ hp.1.2)).imp fun v hv => hv.2)
  have hbR' : ∀ x ∈ {z ∈ V | b z = 0}, ∃ v : E3, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b x v ≠ (0 : ℝ) := fun x hx => hbR x (hTb ▸ hx)
  have hcl : IsClosed {z ∈ range k | a z = 0} := hS' ▸ φ.isClosedMap _ hScl
  have hclT : IsClosed {z ∈ V | b z = 0} := hTb ▸ hTcl
  have hC : IsCompact ({z ∈ range k | a z = 0} ∩ {z ∈ V | b z = 0} ∩ manifoldInterior 3 M) := by
    rw [inter_eq_left.2 hint]
    exact (hcl.inter hclT).isCompact
  have harcs := Canon.hasArcs_transverse_inter hkro ha hV hb
    (fun p hp => (hbR' p hp.1.2).imp fun v hv => hv.2) hind
  obtain ⟨X, -⟩ := Canon.exists_crossing_of_transverse (C₀ := ∅) hkro ha hcl haR hV hb hclT hbR'
    hC isOpen_univ isClosed_empty (subset_univ _) hind
  refine ⟨φ, .of_bijective Φ hΦc hΦb hΦ0 hΦ1φ hfix, ?_⟩
  rw [← hS', hTb]
  exact ⟨hint, ⟨X⟩, fun p hp => harcs.exists_circle_mem hC hp⟩

end Manifold3.SeifertIsotopy

end
