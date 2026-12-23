/-
Pressing compact sets below a surface into a thin layer, by an isotopy of the manifold.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PressDown
import Canon.Lemmas.Manifold.ChartImplant

/-!
# The press in a manifold

A *surface parametrisation* here is a smooth parametrisation `ψ` of an open set of a
three-manifold by space, with a smooth left inverse `g`; the open lower half space is the inside
of a handlebody.  A press of the open lower half space, read through `ψ`, is an isotopy of the
manifold supported inside the handlebody.

## Main results

* `FloerAnalysis.exists_isotopy_press`: the press in a manifold.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- The press read in a parametrisation: an isotopy of the manifold with jointly smooth inverse,
supported in the image of a compact subset of the open lower half space, which at time one has
the values of a press `h` that carries `S` into the layer of height `η`. -/
theorem exists_isotopy_press {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {g : M → EuclideanSpace ℝ (Fin 3)} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hr : IsOpen (range ψ)) (hg : ∀ q, g (ψ q) = q)
    (hgs : ∀ x ∈ range ψ, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g x)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    {h k : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hh : ContDiff ℝ ∞ h)
    (hk : ContDiff ℝ ∞ k) (hl : ∀ t q, k (t, h (t, q)) = q) (hr' : ∀ t q, h (t, k (t, q)) = q)
    (h0 : ∀ q, h (0, q) = q) (hid : ∀ t, ∀ q ∉ C, h (t, q) = q) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t, ∀ x ∉ ψ '' C, Φ t x = x) ∧
      ∀ t q, Φ t (ψ q) = ψ (h (t, q)) := by
  obtain ⟨Φ, hΦ, hΦv⟩ := Manifold.exists_diffeomorph_implant (I := I) hψ hr hg hgs hC hh hid
    fun t => ⟨fun q => k (t, q), hk.comp (contDiff_const.prodMk contDiff_id), hl t, hr' t⟩
  have hkid : ∀ t, ∀ q ∉ C, k (t, q) = q := fun t q hq => by
    have e := hl t q
    rwa [hid t q hq] at e
  refine ⟨Φ, hΦ, ?_, fun x => ?_, fun t x hx => ?_, fun t q => ?_⟩
  · have e : ∀ t x, (Φ t).symm x = Manifold.implant ψ g (fun q => k (t, q)) x := fun t x => by
      conv_rhs => rw [← (Φ t).apply_symm_apply x, hΦv]
      exact (Manifold.implant_implant hg (hl t) _).symm
    simp only [e]
    exact Manifold.contMDiff_implant hψ hr hg hgs hC hk hkid
  · rw [hΦv]
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [Manifold.implant_apply hg, h0]
    · exact Manifold.implant_of_notMem _ hx
  · rw [hΦv, Manifold.implant_of_notMem_image hg (hid t) hx]
  · rw [hΦv, Manifold.implant_apply hg]

end FloerAnalysis
