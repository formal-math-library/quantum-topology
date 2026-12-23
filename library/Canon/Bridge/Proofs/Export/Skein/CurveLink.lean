/-
Bands along disjoint embedded closed curves of a three-manifold.
-/
import Canon.Bridge.Proofs.Skein.GermClass
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.SlabFamily
import Canon.Skein.Framing

/-!
# Framings of smooth links

The older theorem gives a field along the curves of a smooth link that is nowhere tangent to
them; in the interior of a Hausdorff manifold its thickening is a family of thin bands.

## Main results

* `Export.exists_normalField`: the field.
* `Export.exists_bandFamily`: the bands, with the given curves as centre lines.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {c : Fin n → ℝ → M}

/-- Each curve of a smooth link carries a smooth periodic field nowhere tangent to it. -/
theorem exists_normalField (hE : finrank ℝ E = 3) (hc : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (c i))
    (hper : ∀ i, Periodic (c i) 1) (hvel : ∀ i t, mfderiv 𝓘(ℝ) I (c i) t (1 : ℝ) ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k) :
    ∃ v : Fin n → ℝ → TangentBundle I M, (∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ (v i)) ∧
      (∀ i, Periodic (v i) 1) ∧ (∀ i t, (v i t).proj = c i t) ∧
      ∀ i t, LinearIndependent ℝ (M := E) ![(mfderiv 𝓘(ℝ) I (c i) t (1 : ℝ) : E), (v i t).2] := by
  obtain ⟨L, e, he⟩ := Canon.Skein.exists_framedLink_curve hE hc hper hvel hinj
  refine ⟨fun i => L.band (e.symm i), fun i => L.isFramedLinkBand.smooth _,
    fun i => L.isFramedLinkBand.periodic _, fun i t => ?_, fun i t => ?_⟩
  · exact (he (e.symm i) t).trans (by rw [e.apply_symm_apply])
  · have h := L.isFramedLinkBand.independent (e.symm i) t
    have hcur : (fun u => (L.band (e.symm i) u).proj) = c i := funext fun u =>
      (he (e.symm i) u).trans (by rw [e.apply_symm_apply])
    rw [hcur] at h
    exact h

/-- A smooth link in the interior of a Hausdorff manifold is the family of centre lines of a
family of bands. -/
theorem exists_bandFamily [T2Space M] (hE : finrank ℝ E = 3)
    (hc : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (c i)) (hper : ∀ i, Periodic (c i) 1)
    (hvel : ∀ i t, mfderiv 𝓘(ℝ) I (c i) t (1 : ℝ) ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hint : ∀ i t, I.IsInteriorPoint (c i t)) :
    ∃ b : Fin n → ℝ × ℝ → M, Skein.IsBandFamily I b ∧ ∀ i t, b i (t, 0) = c i t := by
  obtain ⟨L, e, he⟩ := Canon.Skein.exists_framedLink_curve hE hc hper hvel hinj
  have hL : Skein.OtherBridge.IsInterior L := by
    intro x hx
    obtain ⟨i, t, rfl⟩ := L.mem_image.1 hx
    rw [show (L.band i t).proj = c (e i) t from he i t]
    exact hint _ _
  obtain ⟨b, hb⟩ := Skein.OtherBridge.exists_isGermOf hL
  obtain ⟨ε, hε, hthin⟩ := Skein.OtherBridge.exists_pos_forall_isBandFamily hb.1
  have hfam := hthin ε hε le_rfl
  refine ⟨fun i => Skein.thinBand ε b (e.symm i), ?_, fun i t => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hfam
    exact ⟨fun i => h1 _, fun i => h2 _, fun i => h3 _, fun i j s t s' t' hs ht h =>
      ⟨e.symm.injective (h4 _ _ s t s' t' hs ht h).1, (h4 _ _ s t s' t' hs ht h).2⟩,
      fun i => h5 _⟩
  · simp [Skein.thinBand_apply, hb.core, he]

end Export
