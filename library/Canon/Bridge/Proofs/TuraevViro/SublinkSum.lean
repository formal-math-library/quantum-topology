/-
Sums of squared values on coloured cores grow with the tubes.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Deletion
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Sublinks in sums of squared coloured values

The colour `0` deletes a component, so the sum of the squared norms of a linear form on the
colourings of a sublink is part of that sum for the link.

## Main results

* `Canon.SkeinModule.sum_norm_sq_threadEach_le`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.SkeinModule

/-- The sum of the squared norms of a linear form on a link coloured by `S 0, …, S (m - 1)` is at
least that sum for a selection of its components. -/
theorem sum_norm_sq_threadEach_le {M : ClosedOrientedManifold 3} {a : ℂˣ} {m k k' : ℕ} (hm : 1 ≤ m)
    (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ) (f : Fin k' ↪ Fin k)
    (C C' : FramedLink (𝓡 3) M.carrier) (e : Fin k ≃ Fin C.numComponents)
    (e' : Fin k' ≃ Fin C'.numComponents)
    (hb : ∀ j u, C'.band (e' j) u = C.band (e (f j)) u) :
    ∑ c : Fin k' → Fin m, ‖Φ (threadEach M.orientation a C'
        fun i => Chebyshev.S ℂ ((c (e'.symm i) : ℕ) : ℤ))‖ ^ 2 ≤
      ∑ c : Fin k → Fin m, ‖Φ (threadEach M.orientation a C
        fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2 := by
  classical
  set zero : Fin m := ⟨0, hm⟩ with hzero
  let ι : Fin C'.numComponents ↪ Fin C.numComponents :=
    (e'.symm.toEmbedding.trans f).trans e.toEmbedding
  have hι : ∀ i u, C'.band i u = C.band (ι i) u := fun i u => by
    obtain ⟨j, rfl⟩ := e'.surjective i
    rw [hb]
    simp [ι]
  have hkey : ∀ c : Fin k' → Fin m,
      threadEach M.orientation a C (fun i =>
        Chebyshev.S ℂ (((extend f c (fun _ => zero) (e.symm i) : Fin m) : ℕ) : ℤ)) =
      threadEach M.orientation a C' fun i => Chebyshev.S ℂ ((c (e'.symm i) : ℕ) : ℤ) := fun c => by
    rw [threadEach_eq_of_band_selection C C' ι hι _ fun i hi => ?_]
    · refine congrArg (threadEach M.orientation a C') (_root_.funext fun i => ?_)
      simp [ι, f.injective.extend_apply]
    · have h : ¬ ∃ j, f j = e.symm i := fun ⟨j, hj⟩ => hi ⟨e' j, by simp [ι, hj]⟩
      rw [extend_apply' _ _ _ h]
      simp [hzero]
  calc ∑ c : Fin k' → Fin m, ‖Φ (threadEach M.orientation a C'
          fun i => Chebyshev.S ℂ ((c (e'.symm i) : ℕ) : ℤ))‖ ^ 2
      = ∑ c : Fin k' → Fin m, ‖Φ (threadEach M.orientation a C fun i =>
          Chebyshev.S ℂ (((extend f c (fun _ => zero) (e.symm i) : Fin m) : ℕ) : ℤ))‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ => by rw [hkey]
    _ = ∑ c ∈ Finset.univ.image fun c : Fin k' → Fin m => extend f c (fun _ => zero),
          ‖Φ (threadEach M.orientation a C fun i =>
            Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2 :=
        (Finset.sum_image (g := fun c : Fin k' → Fin m => extend f c fun _ => zero)
          (f := fun c : Fin k → Fin m => ‖Φ (threadEach M.orientation a C fun i =>
            Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))‖ ^ 2)
          (fun c _ c' _ h => _root_.funext fun j => by
            simpa [f.injective.extend_apply] using congrFun h (f j))).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

end Canon.SkeinModule

end
