/-
Regular equations in finite dimensions from equations with coordinates in other spaces.
-/
import Canon.Lemmas.BareCurves.Position
import Canon.Lemmas.FloerAnalysis.SS.MorseSard

/-!
# Regular equations

## Main result

* `BareCurves.exists_equations`: a map that is regular at a pair gives equations near it.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Equations near a pair** of a parameter and a point, from a map that is regular there and
vanishes at the pairs in `T` nearby. -/
theorem exists_equations {V Q A B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Q] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {G : V × A → B} {κ : Q → A}
    {x₀ : V × Q} {T : Set (V × Q)} (hκ : ContinuousAt κ x₀.2)
    (hG : ∀ᶠ v in 𝓝 (x₀.1, κ x₀.2), ContDiffAt ℝ ∞ G v)
    (hs : Surjective (fderiv ℝ G (x₀.1, κ x₀.2))) (hT : ∀ᶠ x in 𝓝[T] x₀, G (x.1, κ x.2) = 0) :
    ∃ (e : Equations V Q) (K : A ≃L[ℝ] (Fin e.a → ℝ)) (L : B ≃L[ℝ] (Fin e.b → ℝ)),
      e.pairs ∈ 𝓝[T] x₀ ∧ (∀ q, e.coord q = K (κ q)) ∧ ∀ v, e.map v = L (G (v.1, K.symm v.2)) := by
  let K : A ≃L[ℝ] (Fin (Module.finrank ℝ A) → ℝ) := .ofFinrankEq (by simp)
  let L : B ≃L[ℝ] (Fin (Module.finrank ℝ B) → ℝ) := .ofFinrankEq (by simp)
  let O : Set (V × A) := interior {v | ContDiffAt ℝ ∞ G v ∧ Surjective (fderiv ℝ G v)}
  have hO : O ∈ 𝓝 (x₀.1, κ x₀.2) := by
    refine interior_mem_nhds.2 (hG.and ?_)
    exact ((hG.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt).eventually
      (FloerAnalysis.MorseSard.isOpen_setOf_surjective.mem_nhds hs)
  let K' : (V × (Fin (Module.finrank ℝ A) → ℝ)) ≃L[ℝ] V × A :=
    (ContinuousLinearEquiv.refl ℝ V).prodCongr K.symm
  refine ⟨⟨_, _, fun q => K (κ q), L ∘ G ∘ K', K' ⁻¹' O,
    {x | (x.1, κ x.2) ∈ O ∧ G (x.1, κ x.2) = 0}, isOpen_interior.preimage K'.continuous,
    fun v hv => ?_, fun v hv _ => ?_, fun x hx => ?_⟩, K, L, ?_, fun _ => rfl, fun _ => rfl⟩
  · exact (L.contDiff.contDiffAt.comp v
      ((interior_subset hv).1.comp v K'.contDiff.contDiffAt)).contDiffWithinAt
  · have h := L.hasFDerivAt.comp v
      (((interior_subset hv).1.differentiableAt (by simp)).hasFDerivAt.comp v K'.hasFDerivAt)
    rw [h.fderiv]
    exact L.surjective.comp ((interior_subset hv).2.comp K'.surjective)
  · have h : K' (x.1, K (κ x.2)) = (x.1, κ x.2) := Prod.ext rfl (K.symm_apply_apply _)
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, h]
      exact hx.1
    · rw [comp_apply, comp_apply, h, hx.2, map_zero]
  · have h : ContinuousAt (fun x : V × Q => (x.1, κ x.2)) x₀ :=
      continuousAt_fst.prodMk (hκ.comp continuousAt_snd)
    exact (eventually_nhdsWithin_of_eventually_nhds (h.eventually hO)).and hT

end BareCurves
