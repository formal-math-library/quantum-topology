/-
The curves over the branch set.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Slices
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The curves over the branch set

Where a map has smooth branching indices the preimage of the branch set is a set of smooth
curves, and smooth branching indices are carried by diffeomorphisms of the covering manifold.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

variable {E E' E'' H H' H'' M M' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {I' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace X] [ChartedSpace H' X]
  [TopologicalSpace M'] [ChartedSpace H'' M'] [IsManifold I ∞ M] [IsManifold J ∞ X]
  {p : M → X} {K : Set X}

/-- A smooth branching index is carried by a diffeomorphism of the covering manifold. -/
theorem HasSmoothBranchingIndex.comp_diffeomorph [IsManifold I' ∞ M'] {x : M'} {m : ℕ}
    (g : M' ≃ₘ^∞⟮I', I⟯ M)
    (h : HasSmoothBranchingIndex ℝ I J p K (g x) m) :
    HasSmoothBranchingIndex ℝ I' J (p ∘ g) K x m := by
  obtain ⟨hm, e, f, hx, het, hft, hmaps, hex, hef, hfB⟩ := h
  refine ⟨hm, g.toPartialDiffeomorph.trans e, f, ⟨trivial, hx⟩, ?_, hft, fun y hy => hmaps hy.2,
    hex, fun y hy => hef _ hy.2, hfB⟩
  show e.target ∩ e.toPartialEquiv.symm ⁻¹' univ = _
  rw [preimage_univ, inter_univ, het]

namespace BranchedCover

/-- Over the branch set of a map with smooth branching indices lie smooth curves. -/
theorem isSmoothCurves_preimage [CompactSpace M] (hp : Continuous p) (hK : IsClosed K)
    (h : ∀ x, p x ∈ K → ∃ k, HasSmoothBranchingIndex ℝ I J p K x k) :
    IsSmoothCurves I (p ⁻¹' K) where
  isCompact := (hK.preimage hp).isCompact
  exists_arc := fun y hy => by
    obtain ⟨k, hk, e, f, hye, het, -, hmaps, hey, hef, hfB⟩ := h y hy
    have hK' : ∀ z ∈ e.source, z ∈ p ⁻¹' K ↔ (e z).1 = 0 := fun z hz => by
      rw [mem_preimage, hfB _ (hmaps hz), hef z hz]
      exact pow_eq_zero_iff hk.ne'
    set φ : ℝ → ℂ × ℝ := fun t => (0, Real.arctan t / 2)
    have hφC : ∀ t, φ t ∈ branchingCylinder := fun t => mem_branchingCylinder.2 ⟨by simp [φ], by
      show |Real.arctan t / 2| < 1
      rw [abs_lt]
      constructor <;>
        linarith [Real.arctan_lt_pi_div_two t, Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four]⟩
    have hφsm : ContDiff ℝ ∞ φ := contDiff_const.prodMk (Real.contDiff_arctan.div_const 2)
    set γ : ℝ → M := fun t => e.toPartialEquiv.symm (φ t)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := fun t =>
      (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds (het ▸ hφC t))).comp t
        hφsm.contMDiff.contMDiffAt
    have heγ : ∀ t, e (γ t) = φ t := fun t => e.right_inv (het ▸ hφC t)
    have hsrc : ∀ t, γ t ∈ e.source := fun t => e.map_target (het ▸ hφC t)
    have ha : 0 < Real.arctan 1 / 2 := half_pos (Real.arctan_pos.2 one_pos)
    refine ⟨e.source ∩ e ⁻¹' {q | |q.2| < Real.arctan 1 / 2}, γ,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const),
      ⟨hye, by rw [mem_preimage, hey]; simpa using ha⟩, hγ, fun t _ h0 => ?_, ?_, ?_⟩
    · have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (e ∘ γ) t = 0 := by
        rw [mfderiv_comp t (e.mdifferentiableAt (by simp) (hsrc t))
          ((hγ t).mdifferentiableAt (by simp)), h0]
        exact ContinuousLinearMap.comp_zero _
      rw [show e ∘ γ = φ from funext heγ, mfderiv_eq_fderiv] at h1
      have h2 : HasDerivAt φ ((0 : ℂ), 1 / (1 + t ^ 2) / 2) t :=
        (hasDerivAt_const t (0 : ℂ)).prodMk ((Real.hasDerivAt_arctan t).div_const 2)
      have h3 := h2.deriv
      rw [← fderiv_apply_one_eq_deriv] at h3
      erw [h1] at h3
      have h4 : (0 : ℝ) = 1 / (1 + t ^ 2) / 2 := (Prod.mk.inj h3).2
      have : (0 : ℝ) < 1 / (1 + t ^ 2) / 2 := by positivity
      linarith
    · intro t _ t' _ ht
      have h1 : φ t = φ t' := by rw [← heγ, ← heγ, ht]
      have h2 := (Prod.mk.inj h1).2
      exact Real.arctan_injective (by linarith)
    · refine Subset.antisymm ?_ fun z ⟨hzK, hz, hz2⟩ => ?_
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨(hK' _ (hsrc t)).2 (by rw [heγ]), hsrc t, ?_⟩
        rw [mem_preimage, heγ]
        show |Real.arctan t / 2| < Real.arctan 1 / 2
        rw [abs_lt]
        have h1 := Real.arctan_strictMono ht.1
        have h2 := Real.arctan_strictMono ht.2
        rw [Real.arctan_neg] at h1
        constructor <;> linarith
      · obtain ⟨hlo, hhi⟩ := abs_lt.1 (show |(e z).2| < Real.arctan 1 / 2 from hz2)
        have hpi : Real.arctan 1 < Real.pi / 2 := Real.arctan_lt_pi_div_two 1
        have htan : Real.arctan (Real.tan (2 * (e z).2)) = 2 * (e z).2 :=
          Real.arctan_tan (by linarith) (by linarith)
        refine ⟨Real.tan (2 * (e z).2), ⟨?_, ?_⟩, ?_⟩
        · rw [← Real.arctan_strictMono.lt_iff_lt, htan, Real.arctan_neg]
          linarith
        · rw [← Real.arctan_strictMono.lt_iff_lt, htan]
          linarith
        · show e.toPartialEquiv.symm (φ _) = z
          rw [show φ (Real.tan (2 * (e z).2)) = e z from
            Prod.ext ((hK' z hz).1 hzK).symm (by show Real.arctan _ / 2 = _; rw [htan]; ring)]
          exact e.left_inv hz

end BranchedCover
