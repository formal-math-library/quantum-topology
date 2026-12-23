/-
The framing of the boundary link of a lasagna filling.
-/
import Canon.Lasagna.Theory

/-!
# The surface of a filling frames its boundary link

The framing field of the link that a lasagna filling leaves in the boundary of the manifold is
the restriction of the framing field of its surface.  So a surface fills its boundary link with
one framing only.

## Main results

* `Checks.BoundaryFraming.framing_eq`: the framing of the boundary link.
* `Checks.BoundaryFraming.isEmpty_filling`: other framings are not filled by the same surface.
-/

open scoped Manifold ContDiff
open Lasagna

namespace Checks.BoundaryFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd bd' : OrientedFramedLink I W}
  {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}

/-- The framing field of the boundary link consists of the framing vectors of the surface at the
points of the link. -/
theorem framing_eq (F : Filling o bd L) :
    bd.framing = {v ∈ F.surface.normal | v.proj ∈ bd.carrier} := by
  obtain ⟨n, K, ν, -, -, hν, -, ht, hf⟩ := bd.exists_parametrization'
  have hc : ∀ x, x ∈ bd.carrier ↔ ∃ i t, K i t = x := fun x => by
    rw [OrientedFramedLink.carrier, ht]
    exact ⟨fun ⟨_, ⟨i, t, a, _, e⟩, h⟩ => ⟨i, t, by rw [← h, e]⟩,
      fun ⟨i, t, e⟩ => ⟨_, ⟨i, t, 1, one_pos, rfl⟩, e⟩⟩
  refine Set.Subset.antisymm (fun v hv => ⟨(F.framing_boundary' hv).1, ?_⟩) fun v ⟨hv, hp⟩ => ?_
  · rw [hf] at hv
    obtain ⟨i, t, rfl⟩ := hv
    exact (hc _).2 ⟨i, t, (hν i t).symm⟩
  · obtain ⟨i, t, e⟩ := (hc _).1 hp
    have hm : ν i t ∈ bd.framing := hf ▸ ⟨i, t, rfl⟩
    obtain ⟨S, _, _, _, _, _, _, j, μ, -, hj, -, -, hμ, -, -, -, -, hN⟩ :=
      F.surface.exists_parametrization'
    have hm' := (F.framing_boundary' hm).1
    rw [hN] at hv hm'
    obtain ⟨s, rfl⟩ := hv
    obtain ⟨s', hs'⟩ := hm'
    obtain rfl : s' = s := hj <| by
      rw [← hμ, ← hμ, hs', hν, e]
    exact hs' ▸ hm

/-- A surface that fills a link does not fill it with another framing field. -/
theorem isEmpty_filling (F : Filling o bd L) (h : bd'.tangents = bd.tangents)
    (hf : bd'.framing ≠ bd.framing) : IsEmpty {F' : Filling o bd' L' // F'.surface = F.surface} :=
  ⟨fun F' => hf <| by
    rw [framing_eq F, framing_eq F'.1, F'.2, OrientedFramedLink.carrier, h]
    rfl⟩

end Checks.BoundaryFraming
