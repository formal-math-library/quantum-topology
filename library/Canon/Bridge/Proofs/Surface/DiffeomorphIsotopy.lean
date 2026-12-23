/-
Homeomorphisms of compact surfaces are isotopic to diffeomorphisms.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Isotopies to diffeomorphisms

## Main results

* `Surface.exists_diffeomorph_isotopy`: a homeomorphism of a compact surface is carried by an
  isotopy to a diffeomorphism.
-/

open Set Function
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- A homeomorphism of a compact surface is carried by an isotopy to a diffeomorphism. -/
theorem exists_diffeomorph_isotopy (f : S ≃ₜ S) :
    ∃ (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S) (G : I → S ≃ₜ S), Continuous (fun q : I × S => G q.1 q.2) ∧
      G 0 = Homeomorph.refl S ∧ ∀ z, G 1 (f z) = Φ z := by
  obtain ⟨Φ, F, hF, h0, h1⟩ := Canon.exists_diffeomorph_areIsotopic f
  have hF' : ∀ t z, F (t, z) = (t, (F (t, z)).2) := fun t z => Prod.ext (hF _) rfl
  have hbij : ∀ t, Bijective fun z => (F (t, f.symm z)).2 := fun t => by
    refine ⟨fun z w h => f.symm.injective ?_, fun z => ?_⟩
    · have := F.injective ((hF' t (f.symm z)).trans
        ((congrArg (Prod.mk t) h).trans (hF' t (f.symm w)).symm))
      exact (Prod.ext_iff.1 this).2
    · obtain ⟨⟨s, w⟩, hw⟩ := F.surjective (t, z)
      have hs : s = t := (hF (s, w)).symm.trans (congrArg Prod.fst hw)
      subst hs
      exact ⟨f w, by simp [hw]⟩
  have hc : Continuous fun q : I × S => (F (q.1, f.symm q.2)).2 := continuous_snd.comp
    (F.continuous.comp (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd)))
  let G : I → S ≃ₜ S := fun t => (show Continuous (Equiv.ofBijective _ (hbij t)) from
    hc.comp (Continuous.prodMk_right t)).homeoOfEquivCompactToT2
  refine ⟨Φ, G, hc, Homeomorph.ext fun z => ?_, fun z => ?_⟩
  · show (F (0, f.symm z)).2 = z
    rw [h0, f.apply_symm_apply]
  · show (F (1, f.symm (f z))).2 = Φ z
    rw [f.symm_apply_apply, h1]
    rfl

end Surface
