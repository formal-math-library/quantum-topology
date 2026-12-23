import Canon.Lemmas.Analysis.SmoothExtensions
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions on sets with values in convex sets

Near every point of a part of a finite-dimensional space let there be a smooth function with values
in given convex sets.  Then there is one smooth function on all of this part with such values.

## Main results

* `exists_extendsSmoothlyOn_of_convex`
-/

open Set Filter Topology
open scoped ContDiff Manifold

/-- **Smooth functions with values in convex sets.**  If they exist near every point of a part of a
finite-dimensional space, then they exist on all of it. -/
theorem exists_extendsSmoothlyOn_of_convex {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set A} {t : A → Set F}
    (ht : ∀ x ∈ S, Convex ℝ (t x))
    (h : ∀ x ∈ S, ∃ g : A → F, (∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ g v) ∧ ∀ᶠ y in 𝓝[S] x, g y ∈ t y) :
    ∃ f : A → F, ExtendsSmoothlyOn f S ∧ ∀ x ∈ S, f x ∈ t x := by
  classical
  choose! g hg hgt using h
  have hO : ∀ x ∈ S, ∃ O, (∀ y ∈ O, ContDiffAt ℝ ∞ (g x) y ∧ (y ∈ S → g x y ∈ t y)) ∧
      IsOpen O ∧ x ∈ O := fun x hx =>
    eventually_nhds_iff.1 ((hg x hx).and (eventually_nhdsWithin_iff.1 (hgt x hx)))
  choose! O hO hOo hxO using hO
  let Ω : TopologicalSpace.Opens A := ⟨⋃ x ∈ S, O x, isOpen_biUnion hOo⟩
  have hSΩ : S ⊆ Ω := fun x hx => mem_biUnion hx (hxO x hx)
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have hc : ∀ y : Ω, Convex ℝ {z | y.1 ∈ S → z ∈ t y} := fun y z hz z' hz' a b h1 h2 h3 hy =>
    ht y hy (hz hy) (hz' hy) h1 h2 h3
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ, A)) (n := ⊤) hc fun y => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 y.2
    refine ⟨Subtype.val ⁻¹' O x, (hOo x hx).preimage continuous_subtype_val |>.mem_nhds hy,
      fun z => g x z, fun z hz => ?_, fun z hz => (hO x hx z hz).2⟩
    exact (contMDiffAt_subtype_iff.2 (hO x hx z hz).1.contMDiffAt).contMDiffWithinAt
  let f' : A → F := fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ else 0
  have hf' : ∀ x : Ω, f' x = f x := fun x => dif_pos x.2
  refine ⟨f', fun x hx => ⟨f', ?_, .rfl⟩, fun x hx => ?_⟩
  · filter_upwards [Ω.isOpen.mem_nhds (hSΩ hx)] with v hv
    refine (contMDiffAt_subtype_iff (U := Ω) (x := ⟨v, hv⟩)).1 ?_ |>.contDiffAt
    exact (f.contMDiff ⟨v, hv⟩).congr_of_eventuallyEq (.of_forall hf')
  · exact (hf' ⟨x, hSΩ hx⟩).symm ▸ hf ⟨x, hSΩ hx⟩ hx
