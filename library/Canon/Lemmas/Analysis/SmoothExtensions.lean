import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Functions on sets that extend to smooth functions near every point

A function on a part of a normed space, which need be neither open nor a part in which derivatives
are unique, may extend near every point to a smooth function.  This is the notion of smoothness on
submanifolds and on manifolds with corners in a normed space.

## Main definitions

* `ExtendsSmoothlyOn f S`
-/

open Set Filter Topology
open scoped ContDiff

/-- A function on a part of a normed space extends near every point to a smooth function. -/
def ExtendsSmoothlyOn {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : A → F) (S : Set A) : Prop :=
  ∀ x ∈ S, ∃ g : A → F, (∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ g v) ∧ f =ᶠ[𝓝[S] x] g

namespace ExtendsSmoothlyOn

variable {A F G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f f' : A → F} {S S' : Set A}

/-- Smooth functions extend. -/
theorem of_contDiff (hf : ContDiff ℝ ∞ f) (S : Set A) : ExtendsSmoothlyOn f S :=
  fun _ _ => ⟨f, .of_forall fun _ => hf.contDiffAt, .rfl⟩

/-- The property is local. -/
theorem of_local (h : ∀ x ∈ S, ∃ V ∈ 𝓝 x, ∃ f', ExtendsSmoothlyOn f' (S ∩ V) ∧ EqOn f f' (S ∩ V)) :
    ExtendsSmoothlyOn f S := fun x hx => by
  obtain ⟨V, hV, f', hf', he⟩ := h x hx
  obtain ⟨g, hg, hfg⟩ := hf' x ⟨hx, mem_of_mem_nhds hV⟩
  rw [inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hV)] at hfg
  refine ⟨g, hg, ?_⟩
  filter_upwards [hfg, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hV] with y h1 h2 h3
  exact (he ⟨h2, h3⟩).trans h1

/-- Restriction to a smaller set. -/
theorem mono (hf : ExtendsSmoothlyOn f S) (h : S' ⊆ S) : ExtendsSmoothlyOn f S' := fun x hx =>
  have ⟨g, hg, he⟩ := hf x (h hx)
  ⟨g, hg, he.filter_mono (nhdsWithin_mono x h)⟩

/-- Only the values on the set matter. -/
theorem congr (hf : ExtendsSmoothlyOn f S) (h : EqOn f' f S) : ExtendsSmoothlyOn f' S := fun x hx =>
  have ⟨g, hg, he⟩ := hf x hx
  ⟨g, hg, (h.eventuallyEq_of_mem self_mem_nhdsWithin).trans he⟩

/-- Functions that extend are continuous. -/
theorem continuousOn (hf : ExtendsSmoothlyOn f S) : ContinuousOn f S := fun x hx =>
  have ⟨_, hg, he⟩ := hf x hx
  hg.self_of_nhds.continuousAt.continuousWithinAt.congr_of_eventuallyEq he
    (he.self_of_nhdsWithin hx)

/-- Composites. -/
theorem comp {g : F → G} {T : Set F} (hg : ExtendsSmoothlyOn g T) (hf : ExtendsSmoothlyOn f S)
    (h : MapsTo f S T) : ExtendsSmoothlyOn (fun x => g (f x)) S := fun x hx => by
  obtain ⟨f', hf', hff'⟩ := hf x hx
  obtain ⟨g', hg', hgg'⟩ := hg (f x) (h hx)
  have hx' : f x = f' x := hff'.self_of_nhdsWithin hx
  refine ⟨fun x => g' (f' x), ?_, ?_⟩
  · rw [hx'] at hg'
    filter_upwards [hf', hf'.self_of_nhds.continuousAt.eventually hg'] with v h1 h2
    exact ContDiffAt.comp v h2 h1
  have ht : Tendsto f (𝓝[S] x) (𝓝[T] (f x)) :=
    tendsto_nhdsWithin_iff.2 ⟨hf.continuousOn x hx, eventually_mem_nhdsWithin.mono fun y hy => h hy⟩
  filter_upwards [ht.eventually hgg', hff'] with y h1 h2
  rw [h1, h2]

/-- Pairs. -/
theorem prodMk {g : A → G} (hf : ExtendsSmoothlyOn f S) (hg : ExtendsSmoothlyOn g S) :
    ExtendsSmoothlyOn (fun x => (f x, g x)) S := fun x hx =>
  have ⟨f', hf', hff'⟩ := hf x hx
  have ⟨g', hg', hgg'⟩ := hg x hx
  ⟨fun x => (f' x, g' x), by
    filter_upwards [hf', hg'] with v h1 h2 using h1.prodMk h2, by
    filter_upwards [hff', hgg'] with y h1 h2 using Prod.ext h1 h2⟩

end ExtendsSmoothlyOn
