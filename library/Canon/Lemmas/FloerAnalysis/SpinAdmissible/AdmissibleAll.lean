/-
Admissibility for torsion classes and for all classes at once.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.EulerStructure.FrameField
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.HalfChernPairing

/-!
# Torsion classes, and weak admissibility for all classes

The class of the field of a frame pairs to zero with every domain.  A class with this property
makes strong admissibility for it imply weak admissibility for every class.  Weak admissibility
for all classes is admissibility of the diagram.

## Main results

* `FloerAnalysis.SpinAdmissible.hasChernPairing_frame_zero`: the class of a frame pairs to zero.
* `FloerAnalysis.SpinAdmissible.isWeaklyAdmissible_of_isStronglyAdmissible_torsion`: strong
  admissibility for a torsion class gives weak admissibility for every class.
* `FloerAnalysis.SpinAdmissible.forall_isWeaklyAdmissible_iff_isAdmissibleDiagram`: weak
  admissibility for every class is admissibility of the diagram.
-/

open scoped Manifold ContDiff
open Set Manifold Module HeegaardFloer HeegaardFloer.HasChernPairing
open Manifold3 (circleSet IsPeriodicDomain IsAdmissibleDiagram IsPointedHeegaardDiagram)

noncomputable section

namespace FloerAnalysis.SpinAdmissible

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The class of the first field of a positive frame pairs to zero with every domain that has a
dual map: its first Chern class is zero. -/
theorem hasChernPairing_frame_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {φ : M → ℤ} {θ : M → ℂ} (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (h : IsDual H₁ H₂ α β φ θ) :
    HasChernPairing o H₁ H₂ α β φ
      (VectorFieldClass.mk (e 0) (SmoothEulerStructure.isRelativeVectorField_frame he 0)) 0 := by
  borelize M
  obtain ⟨θ', hθ', hθ'1, hd⟩ := exists_contMDiff_isDual hθ hθ1 h
  refine ⟨e, he, e 0, _, θ', ho, rfl, contMDiffOn_univ.1 (he.contMDiffOn 0), hθ', hθ'1, hd, ?_⟩
  unfold SeibergWitten.IsTuraevClass.degree
  rw [SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const o he _ (e 0)
    (Pi.single 0 1) fun y => congrFun (SeibergWitten.direction_frame_eq he 0) y]
  simp

/-- On a pointed diagram every value of the class of the first field of a positive frame is
zero. -/
theorem eq_zero_of_hasChernPairing_frame {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M}
    {w : Fin k → M} (hD : IsPointedHeegaardDiagram n k H₁ H₂ α β w)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {φ : M → ℤ} {a : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ
      (VectorFieldClass.mk (e 0) (SmoothEulerStructure.isRelativeVectorField_frame he 0)) a) :
    a = 0 := by
  obtain ⟨e', he', u, hu, θ, ho', hs, hus, hθ, hθ1, hd, hk⟩ := id h
  exact hasChernPairing_unique hD h (hasChernPairing_frame_zero he ho hθ.continuous hθ1 hd)

/-- If a class pairs to zero with every domain and the diagram is strongly admissible for it,
the diagram is weakly admissible for every class. -/
theorem isWeaklyAdmissible_of_isStronglyAdmissible_torsion {z : M}
    {s s' : VectorFieldClass (𝓡 3) M}
    (ht : ∀ (φ : M → ℤ) (a : ℤ), HasChernPairing o H₁ H₂ α β φ s a → a = 0)
    (h : IsStronglyAdmissible o H₁ H₂ α β z s) : IsWeaklyAdmissible o H₁ H₂ α β z s' := by
  intro φ hφ hne hk
  obtain ⟨e, he, u, hu, θ, ho, -, -, hθ, hθ1, hd, -⟩ := hk
  obtain ⟨a, ha⟩ := exists_hasChernPairing o he ho hθ.continuous hθ1 hd s
  obtain rfl := ht φ a ha
  refine ⟨by simpa using h φ hφ hne 0 (by simpa using ha), ?_⟩
  obtain ⟨y, hy, hy'⟩ := hne
  obtain ⟨q, hq, hq'⟩ := h (fun y => -φ y) (isPeriodicDomain_neg hφ) ⟨y, hy, neg_ne_zero.2 hy'⟩ 0
    (by simpa using ha.neg)
  exact ⟨q, hq, by simpa using hq'⟩

/-- For a class that pairs to zero with every domain, weak and strong admissibility are one
condition. -/
theorem isStronglyAdmissible_iff_isWeaklyAdmissible_torsion {z : M}
    {s : VectorFieldClass (𝓡 3) M}
    (ht : ∀ (φ : M → ℤ) (a : ℤ), HasChernPairing o H₁ H₂ α β φ s a → a = 0) :
    IsStronglyAdmissible o H₁ H₂ α β z s ↔ IsWeaklyAdmissible o H₁ H₂ α β z s := by
  refine ⟨isWeaklyAdmissible_of_isStronglyAdmissible_torsion ht, fun h φ hφ hne n hk => ?_⟩
  obtain rfl : n = 0 := by
    have := ht φ _ hk
    omega
  simpa using (h φ hφ hne (by simpa using hk)).1

/-- On a manifold with a positive frame, when every periodic domain has a dual map the diagram
is weakly admissible for every class exactly when it is admissible. -/
theorem forall_isWeaklyAdmissible_iff_isAdmissibleDiagram {z : M}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hdual : ∀ φ : M → ℤ, IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) {z} φ →
      ∃ θ : M → ℂ, Continuous θ ∧ (∀ x, ‖θ x‖ = 1) ∧ IsDual H₁ H₂ α β φ θ) :
    (∀ s, IsWeaklyAdmissible o H₁ H₂ α β z s) ↔ IsAdmissibleDiagram (H₁ ∩ H₂) α β {z} := by
  refine ⟨fun h φ hφ hpos y hy => ?_, isWeaklyAdmissible_of_isAdmissibleDiagram⟩
  by_contra hne
  obtain ⟨θ, hθ, hθ1, hd⟩ := hdual φ hφ
  obtain ⟨q, hq, hq'⟩ := (h _ φ hφ ⟨y, hy, hne⟩ (hasChernPairing_frame_zero he ho hθ hθ1 hd)).2
  exact absurd (hpos q hq) (not_le.2 hq')

end FloerAnalysis.SpinAdmissible
