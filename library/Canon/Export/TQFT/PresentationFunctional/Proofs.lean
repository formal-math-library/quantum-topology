/-
Proof: the functional of a surgery presentation with Kirby coloured components.
-/
import Canon.Bridge.Proofs.Export.TQFT.SphereBracket
import Canon.Export.TQFT.PresentationFunctional.Statements
import Canon.Lemmas.Export.Skein.ColouredLink
import Canon.Lemmas.Skein.TubeBand

/-!
# The functional of a surgery presentation
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Export

/-- Surgery along a tube of a framed link in the sphere gives a functional on the skein module of
the manifold, equal on the exterior to the normalised bracket beside the Kirby coloured link.

Route: `Export.exists_surgeryFunctional_sphere`, which reads in the sphere, by
`Export.threadFamily_sphere_eq_smul`, the space form `Export.exists_surgeryFunctional_bridge` of
the older `exists_presentationFunctional`; bands are first moved off the closed tube by
`Canon.exists_bandFamily_mem`; the parallels give the framings through `Knot.Tube.corePair`. -/
theorem exists_presentationFunctional_proved (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (T : Knot.Tube L.toLink)
    (hT : ∀ i, ∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, P 0 t = L.toLink i t) ∧ (∀ t, P 1 t = T i (t, 1)) ∧
        P.sphereLinkingNumber 0 1 = L.framing i)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier)
    (hg : IsSurgeryIdentification T M.orientation g)
    (p : ℕ) (hp : 3 ≤ p) (a : ℂˣ) (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    ∃ Φ : Skein.SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ,
      ∀ (l : ℕ) (K : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (b : Fin l → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Λ : Skein.FramedLink (𝓡 3) M.carrier),
        IsBandParametrisation K b →
        (∀ x ∈ K, ∀ (i : Fin k) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T i (t, w) ≠ x) →
        (Λ : Set M.carrier) = g '' (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
          Φ (Skein.SkeinModule.mk M.orientation ℂ a Λ) •
              Skein.SkeinModule.mk (Manifold.sphereOrientation 3) ℂ a ∅ =
            (levelEta p a ^ (1 + k) * levelKappa p a ^ (-L.surgerySignature)) •
              colouredLink (Manifold.sphereOrientation 3) a
                (Fin.append (fun _ : Fin l => (Polynomial.X : Polynomial ℂ))
                  fun _ : Fin k => levelKirbyColour p a)
                (Fin.append b fun i q => T i (2 * Real.pi * q.1, (q.2 : ℂ))) := by
  have hfr : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i := fun i => by
    obtain ⟨P, h0, h1, hP⟩ := hT i
    refine Eq.trans (congrArg (Knot.Link.sphereLinkingNumber · 0 1) ?_) hP
    refine Knot.Link.ext fun j t => ?_
    fin_cases j
    · simpa [Knot.Tube.corePair, T.core] using (h0 t).symm
    · simpa [Knot.Tube.corePair] using (h1 t).symm
  obtain ⟨Φ, hΦ⟩ := exists_surgeryFunctional_sphere hp ha T hfr hg
  refine ⟨Φ, fun l K b Λ hK hKT hΛ => ?_⟩
  have hT' : Skein.IsBandFamily (𝓡 3) fun (i : Fin k) (q : ℝ × ℝ) =>
    T i (2 * Real.pi * q.1, (q.2 : ℂ)) := T.isBandFamily Function.injective_id
  rw [colouredLink_eq_threadFamily _ a _ (hK.1.append hT' (Set.disjoint_left.2 ?_))]
  swap
  · rintro x hx ⟨i, s, t, ht, rfl⟩
    exact hKT _ ((Set.ext_iff.1 hK.2 _).2 hx) i (2 * Real.pi * s) t (by rwa [Complex.norm_real]) rfl
  refine hΦ l b hK.1 (fun j q hq hm => ?_) Λ (hK.2 ▸ hΛ)
  obtain ⟨i, x, hx, hx'⟩ := Set.mem_iUnion.1 hm
  refine hKT (b j q) ?_ i x.1 x.2 (mem_closedBall_zero_iff.1 hx.2) hx'
  exact (Set.ext_iff.1 hK.2 _).2 ⟨j, q.1, q.2, hq, rfl⟩

end Export

end
