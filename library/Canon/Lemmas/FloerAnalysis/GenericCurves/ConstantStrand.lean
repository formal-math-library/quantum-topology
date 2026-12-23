/-
A point that belongs to all tuples of a holomorphic family can be moved in all of them.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RemovePoint

/-!
# Moving a constant strand

A point `p` that belongs to all tuples of a holomorphic family is removed from them and replaced
by a point near `p`.  The tuples depend holomorphically on the parameter and the new point.
-/

open Filter Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

/-- A point that is in all tuples of a holomorphic family can be moved. -/
theorem exists_variation_of_forall_mem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} {O : Set ℂ} (hO : IsOpen O)
    {u : ℂ → SymmetricProductSpace S d} (hu : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω u O)
    (hpu : ∀ ζ ∈ O, p ∈ points (u ζ)) :
    ∃ F : ℂ → ℂ → SymmetricProductSpace S d,
      (∀ ζ ∈ O, ∀ z, φ p + z ∈ φ.target →
        p ::ₘ points (F ζ z) = φ.symm (φ p + z) ::ₘ points (u ζ)) ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin d → ℂ) ω (fun a : ℂ × ℂ => F a.1 a.2)
        (O ×ˢ {z | φ p + z ∈ φ.target}) := by
  obtain _ | d := d
  · have h (ζ) (hζ : ζ ∈ O) : False := by
      have := card_points (u ζ)
      rw [Multiset.card_eq_zero] at this
      simpa [this] using hpu ζ hζ
    exact ⟨fun ζ _ => u ζ, fun ζ hζ => (h ζ hζ).elim, fun a ha => (h a.1 ha.1).elim⟩
  have h (ζ : ℂ) : ∃ t : SymmetricProductSpace S d, ζ ∈ O → points (u ζ) = p ::ₘ points t := by
    by_cases hζ : ζ ∈ O
    · obtain ⟨t, ht⟩ := exists_points_eq_cons (hpu ζ hζ)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨mk fun _ => p, fun h => (hζ h).elim⟩
  choose t ht using h
  refine ⟨fun ζ z => appendPoint (t ζ, φ.symm (φ p + z)), fun ζ hζ z hz => ?_, fun a ha => ?_⟩
  · rw [points_appendPoint, ht ζ hζ, Multiset.cons_swap]
  · have h₁ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω t a.1 :=
      contMDiffAt_of_points_eq_cons (hu.contMDiffAt (hO.mem_nhds ha.1)) contMDiffAt_const
        ((hO.eventually_mem ha.1).mono ht)
    have h₂ : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (fun b : ℂ × ℂ => φ.symm (φ p + b.2)) a :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds ha.2)).comp a
        (contDiff_const.add contDiff_snd).contMDiff.contMDiffAt
    exact ((contMDiffAt_appendPoint _).comp a ((h₁.comp a contDiff_fst.contMDiff.contMDiffAt).prodMk
      h₂)).contMDiffWithinAt

end FloerAnalysis.GenericCurves
