import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.Kirby.SurgeryOriented

/-!
# A braid word determines the oriented manifold that it presents

Two framed closures of a braid word are isotopic as framed links, whatever the names of their
components.  Surgery does not see such an isotopy, and the result of surgery on a framed link is
unique as an oriented manifold.  So two oriented manifolds without boundary that are presented
by the same braid word are related by a homeomorphism that is smooth and carries one orientation
to the other on a non-empty open set.

## Main results

* `Braid.IsFramedClosure.isotopicB`: two framed closures of a word are isotopic as framed links.
* `Braid.IsClosureSurgery.exists_homeomorph_contMDiffOn_preservesAt`: the oriented manifold
  presented by a word is unique.
-/

open scoped Manifold ContDiff
open Metric

namespace Braid

open ReshetikhinTuraev

/-- Two framed closures of a braid word, with any names of their components, are isotopic as
framed links: the bijection between the components that matches the names carries one link to
a link isotopic to the other, and the framings correspond. -/
theorem IsFramedClosure.isotopicB {n m m' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → Component w} {e' : Fin m' → Component w}
    (h : IsFramedClosure w L e) (h' : IsFramedClosure w L' e') : L.IsotopicB L' := by
  have hb := h.bijective
  let σ : Fin m' ≃ Fin m := (Equiv.ofBijective e' h'.bijective).trans (Equiv.ofBijective e hb).symm
  have hσ : ∀ j, e (σ j) = e' j := fun j => (Equiv.ofBijective e hb).apply_symm_apply _
  have h₁ : IsFramedClosure w
      (⟨L.toLink.sublink σ.toEmbedding, fun j => L.framing (σ j)⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m') e' := by
    obtain ⟨f, L₀, ⟨hf, hL₀⟩, hiso, he, hfr⟩ := h
    refine ⟨f ∘ σ, L₀.sublink σ.toEmbedding, ⟨fun k => ?_, fun c t => hL₀ (σ c) t⟩,
      hiso.sublink σ.toEmbedding, fun c => ?_, fun c => ?_⟩
    · obtain ⟨c, hc, huniq⟩ := hf k
      refine ⟨σ.symm c, by simpa using hc, fun c' hc' => ?_⟩
      rw [Equiv.eq_symm_apply]
      exact huniq _ hc'
    · rw [← hσ c]
      exact he (σ c)
    · show L.framing (σ c) = _
      rw [hfr (σ c), hσ c]
  obtain ⟨hiso, hfr⟩ := h₁.isotopic h'
  exact ⟨σ, fun _ => false, hiso, fun j => (congrFun hfr j).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {o : Manifold.Orientation 𝓘(ℝ, E) M} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']
  {o' : Manifold.Orientation 𝓘(ℝ, E') M'} {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **A braid word determines the oriented manifold that it presents.**  Two oriented manifolds
without boundary `(M, o)` and `(M', o')` obtained by surgery along the closure of the same braid
word are related by a homeomorphism of `M` onto `M'` which, on a non-empty open subset of `M`, is
smooth and carries the orientation `o` to the orientation `o'`. -/
theorem IsClosureSurgery.exists_homeomorph_contMDiffOn_preservesAt (h : IsClosureSurgery w M o)
    (h' : IsClosureSurgery w M' o') :
    ∃ (e : M ≃ₜ M') (U : Set M), IsOpen U ∧ U.Nonempty ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e U ∧
      ∀ x ∈ U, o.PreservesAt o' e x := by
  obtain ⟨m, L, e, hL, hs⟩ := h
  obtain ⟨m', L', e', hL', hs'⟩ := h'
  exact hs.exists_homeomorph_contMDiffOn_preservesAt (hs'.of_isotopicB (hL'.isotopicB hL))

end Braid
