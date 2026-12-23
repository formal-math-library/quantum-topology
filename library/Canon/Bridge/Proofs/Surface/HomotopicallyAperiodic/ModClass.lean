/-
Homotopically aperiodic diffeomorphisms have pseudo-Anosov classes.
-/
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.NonPeripheral
import Canon.Lemmas.Surface.NielsenThurston
import Canon.Lemmas.Surface.PeripheralLoop

/-!
# From homotopically aperiodic to pseudo-Anosov

A diffeomorphism with a periodic class has a power homotopic to the identity, and one with a
reducible class has a power which keeps an essential curve up to free homotopy.  So the class of a
homotopically aperiodic diffeomorphism of a punctured surface is pseudo-Anosov, in the sense of
exclusion.

## Main results

* `Surface.IsPuncturedSurface.isPseudoAnosov_of_isHomotopicallyAperiodic`
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace H S]
  [IsManifold I ∞ S] [BoundarylessManifold I S] {o : Manifold.Orientation I S}
  {ι : S → Sbar} {g n : ℕ}

/-- **Aperiodic diffeomorphisms have pseudo-Anosov classes.** -/
theorem IsPuncturedSurface.isPseudoAnosov_of_isHomotopicallyAperiodic
    (hS : IsPuncturedSurface ι g n) (hn : 0 < n) (hgn : 2 < 2 * g + n)
    (ψ : diffeoGroup o (∅ : Set S)) (hψ : (ψ : S ≃ₜ S).IsHomotopicallyAperiodic) :
    Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Mod o (∅ : Set S)) := by
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have hint : I.interior S = univ := ModelWithCorners.interior_eq_univ
  refine ⟨⟨g, 0, n, hS.isOfType⟩, finite_empty, empty_subset _, ?_, ?_⟩
  · rintro ⟨f, hf, C, hC, hfC⟩
    have hhom : ((f : S ≃ₜ S) : C(S, S)).Homotopic ((ψ : S ≃ₜ S) : C(S, S)) :=
      (Mod.mk_eq_mk_iff.1 hf).isotopicThrough.homotopic
    obtain ⟨m, hm, c, hc, hnc, hnp, hmc⟩ :=
      QuantumRep.exists_iterate_image_eq_of_isEssentialCurveSystem hC (f : S ≃ₜ S) hfC
    let e : ↥(I.interior S \ (∅ : Set S)) ≃ₜ S :=
      (Homeomorph.setCongr (by rw [hint, sdiff_empty])).trans (Homeomorph.Set.univ S)
    have he : ⇑e = Subtype.val := rfl
    have hC₁ : IsSimpleClosedCurve (e '' c) := (isSimpleClosedCurve_image_homeomorph e c).2 hc
    have hnc₁ : ¬ IsContractibleCurve (e '' c) := fun h => hnc (by
      have := h.image e.symm.isEmbedding
      rwa [← image_comp, e.symm_comp_self, image_id] at this)
    have hnp₁ : ¬ IsPeripheralLoop (e '' c) := fun h => hnp (by
      have := h.image_homeomorph e.symm
      rwa [← image_comp, e.symm_comp_self, image_id] at this)
    refine hS.not_curveHomotopic_pow_image hn hgn
      ((Homeomorph.isHomotopicallyAperiodic_congr hhom).2 hψ) hC₁ hnc₁ hnp₁ hm ?_
    have hpow : ∀ (k : ℕ) x, ((f : S ≃ₜ S) ^ k) x = (⇑(f : S ≃ₜ S))^[k] x := fun k x => by
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [pow_succ, Homeomorph.mul_apply, ih, iterate_succ_apply]
    have himage : (((f : S ≃ₜ S) ^ m : S ≃ₜ S) : S → S) '' (e '' c) = e '' c := by
      rw [he, show (((f : S ≃ₜ S) ^ m : S ≃ₜ S) : S → S) = (⇑(f : S ≃ₜ S))^[m] from
        funext (hpow m)]
      exact hmc
    rw [himage]
    exact CurveHomotopic.refl hC₁
  · intro h
    obtain ⟨k, hk, hiso⟩ := (Mod.isPeriodic_mk_iff ψ).1 h
    exact hS.not_isHomotopicallyAperiodic_of_pow_homotopic_id hn hgn (Nat.pos_of_ne_zero hk)
      hiso.isotopicThrough.homotopic hψ

end Surface
