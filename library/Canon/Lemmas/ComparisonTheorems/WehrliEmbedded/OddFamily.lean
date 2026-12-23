/-
One sphere with an odd number of dots beside each surface.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ClosedPart

/-!
# One sphere with an odd number of dots beside each surface

The place of a sphere with an odd number of dots does not matter.  So one such sphere may be chosen
for every surface of a local theory and every odd number of dots, and the classes of the surfaces
with these spheres span those of all surfaces that differ by a compact part in a window.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.exists_oddFamily`
-/

open Set Filter
open scoped Topology

namespace ComparisonTheorems.WehrliEmbedded.LocalTheory

open FurtherNotions.AnnularCobordism

/-- **One sphere beside each surface.**  There is a choice `τ E n` of the surface `E` with a sphere
with `2 * n + 1` dots beside it such that the class of each surface that consists of `E` and of a
compact part in a window off `E` is a combination of those of the surfaces `τ E n`. -/
theorem exists_oddFamily {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] (L : LocalTheory Ω S V)
    (hΩ : IsConnected Ω) : ∃ τ : S → ℕ → S, (∀ E n, ∃ e, L.AddsSphere E e (2 * n + 1) (τ E n)) ∧
      ∀ (E W : S) (b : ℂ × ℝ → ℂ × ℝ), IsWindow Ω b → IsCompact (b ⁻¹' L.carrier W) →
        L.LooksLike b ∅ ∅ E → L.AgreeOff b W E →
          L.cls W ∈ AddSubgroup.closure (range fun n => L.cls (τ E n)) := by
  obtain ⟨a, ha⟩ := hΩ.nonempty
  have key : ∀ E n, ∃ T e, L.AddsSphere E e (2 * n + 1) T := fun E n => by
    obtain ⟨e, he, -, hE⟩ := L.exists_window_off E ha univ_mem
    obtain ⟨T, hT⟩ := exists_addsSphere he hE (2 * n + 1)
    exact ⟨T, e, hT⟩
  choose τ hτ using key
  refine ⟨τ, hτ, fun E W b hb hc hE hoff =>
    cls_mem_of_isCompact hΩ.isPreconnected _ hb hE (fun n e T hT => ?_) hc hoff⟩
  obtain ⟨e', he'⟩ := hτ E n
  rw [add_comm] at he'
  exact hT.cls_eq_of_odd hΩ.isPreconnected he' ▸ AddSubgroup.subset_closure ⟨n, rfl⟩

end ComparisonTheorems.WehrliEmbedded.LocalTheory
