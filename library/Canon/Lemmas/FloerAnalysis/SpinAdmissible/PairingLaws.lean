/-
Any positive frame computes a pairing with the first Chern class, and the domain zero pairs to zero.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.Additive

/-!
# Pairings with the first Chern class from one given pairing

One pairing of a structure with some domain gives a positive frame and a smooth field of its class.
These compute every other pairing, and they show that the domain zero pairs to zero on each diagram
whose circles bound discs.

## Main results

* `FloerAnalysis.SpinAdmissible.exists_degree_of_hasChernPairing`: any frame and any field.
* `FloerAnalysis.SpinAdmissible.hasChernPairing_zero`: the domain zero.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.HasChernPairing SeibergWitten

noncomputable section

namespace FloerAnalysis.SpinAdmissible

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {φ : M → ℤ} {g : ℕ}
  {α β : Fin g → Circle → M} {k : ℤ}

/-- A value is twice a degree for every positive frame and every smooth field of the class. -/
theorem exists_degree_of_hasChernPairing {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)))
    (h : HasChernPairing o H₁ H₂ α β φ (Manifold.VectorFieldClass.mk u hu) k) :
    ∃ θ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ x, ‖θ x‖ = 1) ∧ IsDual H₁ H₂ α β φ θ ∧
      (k : ℝ) = 2 * IsTuraevClass.degree o he θ u := by
  obtain ⟨e', he', u', hu', θ, ho', hs, hus', hθ, hθ1, hd, hk⟩ := h
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  borelize M
  refine ⟨θ, hθ, hθ1, hd, hk.trans (congrArg (2 * ·) ?_)⟩
  exact (integral_wedgeOne_halfChernForm_eq_of_homologous o he' ho' hθ hθ1 hus' hu'.2.1 hus hu.2.1
    (Quotient.exact hs)).trans
    (integral_wedgeOne_halfChernForm_eq_of_frames o he' ho' he ho hθ hθ1 hus hu.2.1)

/-- **The domain zero pairs to zero** with every structure that has some pairing, on circles that
bound discs. -/
theorem hasChernPairing_zero {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : HasChernPairing o H₁ H₂ α β φ s k) {H₁' H₂' : Set M} {g' : ℕ} {α' β' : Fin g' → Circle → M}
    {F G : Fin g' → Metric.closedBall (0 : ℂ) 1 → M} (hF : IsDiscSystem H₁' H₂' α' F)
    (hG : IsDiscSystem H₂' H₁' β' G) : HasChernPairing o H₁' H₂' α' β' 0 s 0 := by
  obtain ⟨e, he, u, hu, -, ho, hs, hus, -⟩ := h
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun _ : M => (1 : ℂ) := contMDiff_const
  refine ⟨e, he, u, hu, fun _ => 1, ho, hs, hus, h1, fun _ => norm_one, ⟨F, G, 0, 0, hF, hG,
    continuousOn_const, continuousOn_const, fun y _ => by simp, fun y _ => by simp,
    fun y _ => by simp⟩, ?_⟩
  have := degree_mul he ho h1 h1 (fun _ => norm_one) (fun _ => norm_one) hus hu.2.1
  simp only [mul_one] at this
  rw [Int.cast_zero]
  linarith

end FloerAnalysis.SpinAdmissible
