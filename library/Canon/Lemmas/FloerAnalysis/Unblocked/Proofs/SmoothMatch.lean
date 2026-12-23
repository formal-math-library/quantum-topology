/-
The hat differential of two diagrams matched by a diffeomorphism away from the basepoint regions.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.Unblocked.Degrees
import Canon.Lemmas.FloerAnalysis.Unblocked.Proofs.Differential
import Canon.Lemmas.FloerAnalysis.Unblocked.Recharted
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# The hat differential and diffeomorphisms of the unblocked parts

When a diffeomorphism of open pieces that preserves orientation matches the unblocked parts of two
pointed diagrams, the complex structure of the first surface can be changed so that it becomes
holomorphic near the unblocked part.  So the second diagram is admissible if the first is, and its
hat differential is that of the first diagram on the surface with the other complex structure.

## Main results

* `FloerAnalysis.exists_pushforward_hatDifferential_eq`
-/

noncomputable section

open Set HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

/-- **The hat differential sees only the unblocked parts, up to diffeomorphism.**  Let a
diffeomorphism of open pieces that preserves orientation match the unblocked parts of two pointed
diagrams, the first of them admissible.  Then the second is admissible, and for a surface
diffeomorphic to the first, suitable data and generic paths, it has the hat differential of the
image of the first diagram; with one basepoint, it has no relative degrees but those of this
image. -/
theorem exists_pushforward_hatDifferential_eq {D D' : PointedDiagram}
    {e : OpenPartialHomeomorph D.Surface D'.Surface}
    (h : MatchesUnblocked e D.lower D.upper D.w D'.lower D'.upper D'.w)
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target)
    (hor : IsOrientationPreservingOn e e.source) (hD : D.IsAdmissible) : D'.IsAdmissible ∧
      ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
        (_ : Nonempty T) (f : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
        (hf : IsOrientationPreservingOn f univ)
        (g : (D.pushforward f hf).Generator ≃ D'.Generator)
        (A : AnalyticData (D.pushforward f hf)) (A' : AnalyticData D'),
        (∀ x, points (g x).1 = (points x.1).map fun p => e (f.symm p)) ∧
        (D'.k = 1 → ∀ x y m, D'.HasDegreeDifference (g x) (g y) m →
          (D.pushforward f hf).HasDegreeDifference x y m) ∧
        ∀ Q Q', A.HoldsForGenericPath Q → A'.HoldsForGenericPath Q' →
          ∃ J J', Q J ∧ Q' J' ∧ ∀ x y, D'.hatDifferential J' (Finsupp.single (g x) 1) (g y) =
            (D.pushforward f hf).hatDifferential J (Finsupp.single x 1) y := by
  have hopen : ∀ (E : PointedDiagram) (i : Fin E.k),
      IsOpen (connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w i)) :=
    fun E i => by
      have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
      exact (isClosed_iUnion_of_finite fun j => (E.isClosed_circles j).1.union
        (E.isClosed_circles j).2).isOpen_compl.connectedComponentIn
  have hlc : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  set W := ⋃ i, connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w i)
  set W' := ⋃ i, connectedComponentIn (⋃ j, range (D'.lower j) ∪ range (D'.upper j))ᶜ (D'.w i)
  have hWs : Wᶜ ⊆ e.source := fun p hp => not_not.1 fun hs => hp (mem_iUnion.2 (h.region p hs))
  have hWt : W'ᶜ ⊆ e.target := fun y hy => not_not.1 fun ht => hy (mem_iUnion.2 (h.region' y ht))
  have hcore : IsCompact (Wᶜ ∪ e.symm '' W'ᶜ) :=
    (isOpen_iUnion (hopen D)).isClosed_compl.isCompact.union
      ((isOpen_iUnion (hopen D')).isClosed_compl.isCompact.image_of_continuousOn
        (e.continuousOn_symm.mono hWt))
  obtain ⟨K, hK, hcK, hKs⟩ := exists_compact_between hcore e.open_source
    (union_subset hWs (image_subset_iff.2 fun y hy => e.map_target (hWt hy)))
  obtain ⟨T, i₁, i₂, i₃, f, hf, hhol⟩ :=
    exists_diffeomorph_mdifferentiableAt e he hes hor hK.isClosed hKs
  have i₄ : Nonempty T := D.nonemptySurface.map f
  have hf' : IsOrientationPreservingOn f univ := fun p _ => hf p
  have h' := h.trans_homeomorph f.toHomeomorph isOpen_interior
    (fun p hp => hcK (Or.inl (by simpa [W] using hp)))
    (fun y hy => hcK (Or.inr ⟨y, by simpa [W'] using hy, rfl⟩))
  set E := f.toHomeomorph.symm.toOpenPartialHomeomorph.trans
    (e.restrOpen (interior K) isOpen_interior)
  have hE : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω E E.source :=
    StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn E.open_source fun p hp => by
      obtain ⟨q, rfl⟩ := f.surjective p
      have hq : f.symm (f q) ∈ interior K := hp.2.2
      rw [f.symm_apply_apply] at hq
      exact (hhol q (interior_subset hq)).1.mdifferentiableWithinAt
  have hEs : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω E.symm E.target :=
    StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn E.open_target fun y hy => by
      have h1 := (hhol _ (interior_subset hy.1.2)).2
      rw [e.right_inv hy.1.1] at h1
      exact h1.mdifferentiableWithinAt
  obtain ⟨ha, g, A, A', hg, hQ⟩ := exists_hatDifferential_eq (D := D.pushforward f hf') h' hE hEs
    (D.isAdmissible_pushforward f hf' hD)
  exact ⟨ha, T, i₁, i₂, i₃, i₄, f, hf', g, A, A', hg, fun hk x y _ =>
    hasDegreeDifference_of_matchesUnblocked h' hE hEs hk (hg x) (hg y), hQ⟩

end FloerAnalysis
