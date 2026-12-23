/-
Braided links are closures of braids.
-/
import Canon.Lemmas.Braid.AngularForm
import Canon.Lemmas.Braid.AngularStrands
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Mathlib.Algebra.BigOperators.Fin

/-!
# Braided links are closures of braids

A link in `ℝ³` that is braided about the vertical axis is reparametrised by its polar angle; its
strands then form a loop of configurations, and such a loop is homotopic to the loop of a closed
braid of a word.  All the links in between are braided, so the vertical field is carried along.

## Main results

* `Braid.IsBraided.exists_confLoop`: a braided link is isotopic, with the vertical field, to a
  link that winds around the axis along a loop of configurations.
* `Braid.IsBraided.exists_isClosedBraid_upright_isotopic`: a braided link is isotopic, with the
  vertical field, to a closed braid of a word.
* `Braid.IsBraided.exists_isClosure`: a braided link is a closure of a braid.
-/

open scoped Manifold ContDiff

namespace Braid

open ClosedBraid

variable {m : ℕ}

/-- A link that is braided about the vertical axis is isotopic, as a framed link with the
vertical field, to a link that winds around the axis along a loop of configurations: for some
number `N` of strands and some monodromy `π`, the component `c` of the new link is the closed
curve of the strand through the base slot `f c`. -/
theorem IsBraided.exists_confLoop
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided K) :
    ∃ (N : ℕ) (π : Equiv.Perm (Fin N)) (r z : Fin N → ℝ → ℝ) (f : Fin m → Fin N)
      (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (h' : IsBraided K'),
      IsConfLoop π r z ∧ (∀ a : Fin N, ∃! c : Fin m, π.SameCycle (f c) a) ∧
      (∀ c t, K' c t = cyl (r (f c) (Function.minimalPeriod π (f c) * t),
        z (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t)) ∧
      (upright K h).IsotopicB (upright K' h') := by
  obtain ⟨d, ρ, ζ, ψ, hψ, hpos, hper, hd, hρ, hζ, hρp, hζp, hρpos, hform⟩ :=
    K.exists_reparam_angular_form h
  obtain ⟨r, z, f, hc, hf, hK'⟩ := exists_confLoop_of_angular_form d ρ ζ
    (K.reparam ψ hψ hpos hper) hd hρ hζ hρp hζp hρpos hform
  let ι : (Σ i : Fin m, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
  refine ⟨∑ i, d i, (ι.symm.trans (AngularStrands.blockRotate d)).trans ι,
    fun b => r (ι.symm b), fun b => z (ι.symm b), fun c => ι (f c), K.reparam ψ hψ hpos hper,
    h.reparam ψ hψ hpos hper, hc.relabel ι, fun a => ?_, fun c t => ?_,
    upright_isotopic_reparam h ψ hψ hpos hper⟩
  · obtain ⟨c, hc1, hc2⟩ := hf (ι.symm a)
    exact ⟨c, (sameCycle_conj_iff ι _ _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff ι _ _ _).1 hc')⟩
  · rw [hK', minimalPeriod_conj]
    simp only [Equiv.symm_apply_apply]

/-- **Braided links are closed braids, with the vertical field.** A link that is braided about
the vertical axis is isotopic, as a framed link with the vertical field, to a closed braid of
some word. -/
theorem IsBraided.exists_isClosedBraid_upright_isotopic
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided K) :
    ∃ (N : ℕ) (w : List (Fin (N - 1) × Bool))
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (hC : IsBraided C), IsClosedBraid w C ∧ (upright K h).IsotopicB (upright C hC) := by
  obtain ⟨N, π, r, z, f, K', h', hc, hf, hK', hiso⟩ := h.exists_confLoop
  obtain ⟨w, C, h'', hC, hw, hiso'⟩ :=
    ClosedBraid.exists_isClosedBraid_upright_isotopic hc hf hK'
  exact ⟨N, w, C, hC, hw, hiso.trans hiso'⟩

/-- **Braided links are closures of braids.** A link that is braided about the vertical axis is
a closure of a braid. -/
theorem IsBraided.exists_isClosure
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided K) : ∃ (n : ℕ) (β : BraidGroup n), IsClosure β K := by
  obtain ⟨N, w, C, hC, hw, hiso⟩ := h.exists_isClosedBraid_upright_isotopic
  exact ⟨N, BraidGroup.mk N (FreeGroup.mk w), w, C, rfl, hw, hiso.toLink.symm⟩

end Braid
