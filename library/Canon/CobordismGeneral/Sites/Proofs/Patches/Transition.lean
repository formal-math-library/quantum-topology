import Canon.CobordismGeneral.Sites.Proofs.Patches.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The change of coordinates between two patches

Near a common point, the coordinates of one patch are a smooth function of those of the other in
each member.

## Main results

* `CobordismGeneral.Sites.IsPatchOf.exists_transition`.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Sites

variable {n m N N' : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
  {σ : BordismFamily n m k a.len} {W : Set (Point n a.len)}
  {dom dom' : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin n → ℝ)}
  {φ' : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → (Fin N' → ℝ) × (Fin n → ℝ)}

/-- **The change of coordinates.** Near the coordinates of a point the coordinates in a patch of
the whole family are a smooth function of those in any patch through it, in the same member. -/
theorem IsPatchOf.exists_transition (h' : IsPatchOf σ.total univ dom' φ')
    (h : IsPatchOf σ.total W dom φ) {s : Canon.TopologicalSimplex a.len} {u u' : Fin n → ℝ}
    (hu : (u, s) ∈ dom) (hu' : (u', s) ∈ dom')
    (he : inclPoint N' (φ' (u', s), s) = inclPoint N (φ (u, s), s)) :
    ∃ ψ : (Fin n → ℝ) → Fin n → ℝ, ContDiffAt ℝ ∞ ψ u ∧ ψ u = u' ∧
      ∀ᶠ v in 𝓝 u,
        (ψ v, s) ∈ dom' ∧ inclPoint N' (φ' (ψ v, s), s) = inclPoint N (φ (v, s), s) := by
  obtain ⟨π₀, hπ₀⟩ := (fibreDeriv φ' (u', s)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (h'.injective_fibreDeriv _ hu'))
  let π : (Fin N' → ℝ) × (Fin n → ℝ) →L[ℝ] Fin n → ℝ := π₀.toContinuousLinearMap
  let f : (Fin n → ℝ) → Fin n → ℝ := fun w ↦ π (φ' (w, s))
  have hf : ContDiffAt ℝ ∞ f u' := π.contDiff.contDiffAt.comp u' (h'.smooth.1 (u', s) hu')
  have hf' : HasFDerivAt f
      ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)) u' :=
    (π.hasFDerivAt.comp u' (h'.smooth.hasFDerivAt (q := (u', s)) hu')).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun hπ₀ v)
  let ι := (projLinear n N').comp (inclLinear n N)
  have hread : ∀ {w v : Fin n → ℝ}, inclPoint N' (φ' (w, s), s) = inclPoint N (φ (v, s), s) →
      φ' (w, s) = ι (φ (v, s)) := fun {w v} e ↦ by
    have e' := congrArg (fun x : Point n a.len ↦ projLinear n N' x.1) e
    simp only [inclPoint_eq, projLinear_inclLinear] at e'
    exact e'
  set inv := hf.localInverse hf' (by simp) with hinv
  refine ⟨fun v ↦ inv (π (ι (φ (v, s)))), ?_, ?_, ?_⟩
  · refine ContDiffAt.comp u ?_ ((π.comp ι).contDiff.contDiffAt.comp u (h.smooth.1 (u, s) hu))
    rw [show π (ι (φ (u, s))) = f u' from congrArg π (hread he).symm]
    exact hf.to_localInverse hf' (by simp)
  · change inv (π (ι (φ (u, s)))) = u'
    rw [show π (ι (φ (u, s))) = f u' from congrArg π (hread he).symm]
    exact hf.localInverse_apply_image hf' (by simp)
  have hleft : ∀ᶠ w in 𝓝 u', inv (f w) = w :=
    (hf.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
  have hev := h'.eventually_exists σ.isBordismFamily_total hu'
    (O' := (fun q ↦ q.1) ⁻¹' {w | inv (f w) = w})
    (continuousAt_fst.preimage_mem_nhds hleft)
  have hc : ContinuousAt (fun v ↦ inclPoint N (φ (v, s), s)) u :=
    (continuous_inclPoint N).continuousAt.comp
      ((h.smooth.1 (u, s) hu).continuousAt.prodMk continuousAt_const)
  filter_upwards [hc.eventually (he ▸ hev),
    (Continuous.prodMk_left s).continuousAt.eventually (h.isOpen.mem_nhds hu)] with v hv hvd
  obtain ⟨⟨w, t⟩, ⟨hw, hwd⟩, hwv⟩ := hv (h.mem_inter hvd).2
  obtain rfl : t = s := by simpa [inclPoint_eq] using congrArg Prod.snd hwv
  have e : inv (π (ι (φ (v, t)))) = w := by
    rw [← hread hwv]
    exact hw
  rw [e]
  exact ⟨hwd, hwv⟩

end CobordismGeneral.Sites
