import Canon.Other.Proofs.HigherCategory.Bordism.PBord

/-!
# Projections of proper families near a point

A property of the points of the projection of finitely many proper families holds near a point
when it holds at the projections of the points near every point over it.

## Main results

* `CobordismSingularities.Collar.eventually_image_of_fibres`: the tube lemma.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {n l : ℕ} {J : Type*} [Finite J]

/-- **Near a projected point.** For finitely many families proper over the open set `B` of times
and a projection keeping times, a property holds near a point `g` of the projection if it holds at
the projections of the points of each family near every point over `g`. -/
theorem eventually_image_of_fibres {D : J → Set (Point n l)} {f : Point n l → Point n l}
    (hf : Continuous f) (htime : ∀ p, timeParam (f p) = timeParam p)
    {B : Set ((Fin n → ℝ) × TopologicalSimplex l)} (hB : IsOpen B)
    (hproper : ∀ i C, IsCompact C → C ⊆ B → IsCompact (D i ∩ timeParam ⁻¹' C))
    {g : Point n l} (hg : timeParam g ∈ B) {P : Point n l → Prop}
    (h : ∀ i, ∀ p ∈ D i, f p = g → ∀ᶠ x in 𝓝[D i] p, P (f x)) :
    ∀ᶠ y in 𝓝[⋃ i, f '' D i] g, P y := by
  obtain ⟨C, hC, hgC, hCB⟩ := exists_compact_subset hB hg
  have key : ∀ i, ∀ᶠ y in 𝓝 g, ∀ x ∈ D i ∩ timeParam ⁻¹' C,
      x ∈ D i → f x = y → P y := fun i ↦ by
    refine (hproper i C hC hCB).eventually_forall_of_forall_eventually fun p hp ↦ ?_
    by_cases hpg : f p = g
    · have h' : ∀ᶠ x in 𝓝 p, x ∈ D i → P (f x) := eventually_nhdsWithin_iff.1 (h i p hp.1 hpg)
      exact ((continuous_snd.tendsto (g, p)).eventually h').mono fun z hz hm he ↦ he ▸ hz hm
    · filter_upwards [((isClosed_eq (hf.comp continuous_snd) continuous_fst).isOpen_compl).mem_nhds
        (x := (g, p)) hpg] with z hz _ he
      exact absurd he hz
  filter_upwards [(eventually_all.2 key).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (((isOpen_interior (s := C)).preimage continuous_timeParam).mem_nhds hgC)]
    with y hy hyG hyC
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hyG
  exact hy i x ⟨hx, show timeParam x ∈ C from htime x ▸ interior_subset hyC⟩ hx rfl

end CobordismSingularities.Collar
