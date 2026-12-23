/-
Sets on which a local cocycle has a potential.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Sets which kill a local cocycle

A set kills a local cocycle when the cocycle has a potential on it.  For the circles of a surface
and the crossing cocycle of a cut system this says that the circle lies in the kernel of the
system, independently of its parametrisation.

## Main definitions

* `FloerAnalysis.Killed φ S`.

## Main results

* `FloerAnalysis.Killed.of_homotopy`: homotopies keep it.
* `FloerAnalysis.Killed.union`: closed pieces with agreeing potentials glue.
-/

open Set Filter Topology IsLocalCocycle
open scoped unitInterval

noncomputable section

namespace FloerAnalysis

variable {X Y Z G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Group G] [Group H] {φ : X → X → G} {S T : Set X}

/-- The cocycle `φ` has a potential on the set `S`. -/
def Killed (φ : X → X → G) (S : Set X) : Prop :=
  ∃ u : X → G, ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, u x = φ x y * u y

/-- Smaller sets kill as well. -/
theorem Killed.mono (h : Killed φ S) (hTS : T ⊆ S) : Killed φ T :=
  let ⟨u, hu⟩ := h
  ⟨u, fun x hx => (hu x (hTS hx)).filter_mono (nhdsWithin_mono x hTS)⟩

/-- A potential on a set is carried along every map into it. -/
theorem Killed.exists_follows (h : Killed φ S) {f : Z → X} (hf : Continuous f)
    (hfS : ∀ z, f z ∈ S) : ∃ u : X → G, Follows φ f (u ∘ f) :=
  let ⟨u, hu⟩ := h
  ⟨u, fun z =>
    (tendsto_nhdsWithin_iff.2 ⟨hf.tendsto z, Eventually.of_forall hfS⟩).eventually (hu _ (hfS z))⟩

/-- Values carried along an embedding are a potential on its range. -/
theorem killed_range {f : Z → X} (hf : Topology.IsEmbedding f) {ν : Z → G}
    (h : Follows φ f ν) : Killed φ (range f) := by
  classical
  refine ⟨fun x => if hx : x ∈ range f then ν hx.choose else 1, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [← hf.toIsInducing.map_nhds_eq, eventually_map]
  have hval : ∀ z, (if hx : f z ∈ range f then ν hx.choose else 1) = ν z := fun z => by
    have hx : f z ∈ range f := mem_range_self z
    rw [dif_pos hx, hf.injective hx.choose_spec]
  refine (h z).mono fun z' hz' => ?_
  simp only [smul_eq_mul] at hz'
  show (dite (f z ∈ range f) _ _ : G) = _ * dite (f z' ∈ range f) _ _
  rw [hval z, hval z', hz']

/-- A potential on an image is one of the pulled-back cocycle. -/
theorem Killed.comap {g : Y → X} (hg : Continuous g) {A : Set Y} (h : Killed φ (g '' A)) :
    Killed (fun a b => φ (g a) (g b)) A :=
  let ⟨u, hu⟩ := h
  ⟨u ∘ g, fun a ha => (tendsto_nhdsWithin_iff.2 ⟨(hg.tendsto a).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hb => mem_image_of_mem g hb⟩).eventually
      (hu _ (mem_image_of_mem g ha))⟩

/-- A potential of a cocycle pulled back along a homeomorphism is one on the image. -/
theorem Killed.map_homeomorph (e : Y ≃ₜ X) {A : Set Y}
    (h : Killed (fun a b => φ (e a) (e b)) A) : Killed φ (e '' A) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u ∘ e.symm, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [← e.isEmbedding.map_nhdsWithin_eq, eventually_map]
  exact (hu a ha).mono fun b hb => by simpa using hb

/-- Homomorphisms keep potentials. -/
theorem Killed.map_hom (h : Killed φ S) (f : G →* H) : Killed (fun a b => f (φ a b)) S :=
  let ⟨u, hu⟩ := h
  ⟨f ∘ u, fun x hx => (hu x hx).mono fun y hy => by simp [hy]⟩

/-- A cocycle pulled back along a continuous map is a cocycle. -/
theorem isLocalCocycle_comap (hφ : IsLocalCocycle φ) {g : Y → X} (hg : Continuous g) :
    IsLocalCocycle fun a b => φ (g a) (g b) :=
  ⟨fun _ => hφ.self _, fun a => ((hg.tendsto a).eventually (hφ.trans (g a))).mono fun b hb =>
    (hg.tendsto b).eventually hb⟩

/-- The image of a cocycle under a homomorphism is a cocycle. -/
theorem isLocalCocycle_map (hφ : IsLocalCocycle φ) (f : G →* H) :
    IsLocalCocycle fun a b => f (φ a b) :=
  ⟨fun _ => by simp [hφ.self], fun a => (hφ.trans a).mono fun b hb =>
    hb.mono fun c hc => by simp [hc]⟩

/-- Two closed pieces with potentials that agree on their common part glue. -/
theorem Killed.union {u v : X → G} (hS : IsClosed S) (hT : IsClosed T)
    (hu : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, u x = φ x y * u y)
    (hv : ∀ x ∈ T, ∀ᶠ y in 𝓝[T] x, v x = φ x y * v y) (he : EqOn u v (S ∩ T)) :
    Killed φ (S ∪ T) := by
  classical
  refine ⟨S.piecewise u v, fun x hx => ?_⟩
  rw [nhdsWithin_union, eventually_sup]
  refine ⟨?_, ?_⟩
  · by_cases hxS : x ∈ S
    · filter_upwards [hu x hxS, self_mem_nhdsWithin] with y hy hyS
      simpa [hxS, hyS] using hy
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hS.closure_eq])]
      exact eventually_bot
  · by_cases hxT : x ∈ T
    · filter_upwards [hv x hxT, self_mem_nhdsWithin] with y hy hyT
      have hval : ∀ z ∈ T, S.piecewise u v z = v z := fun z hz => by
        by_cases hzS : z ∈ S
        · rw [piecewise_eq_of_mem _ _ _ hzS, he ⟨hzS, hz⟩]
        · rw [piecewise_eq_of_notMem _ _ _ hzS]
      rwa [hval x hxT, hval y hyT]
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hT.closure_eq])]
      exact eventually_bot

/-- The unit interval is locally connected. -/
theorem locallyConnectedSpace_unitInterval : LocallyConnectedSpace I :=
  locallyConnectedSpace_iff_connected_subsets.2 fun t U hU => by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Metric.ball t ε, Metric.ball_mem_nhds t hε, ?_, hεU⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      show Metric.ball t ε = Subtype.val ⁻¹' Metric.ball (t : ℝ) ε from rfl,
      Subtype.image_preimage_coe]
    exact ((convex_Icc 0 1).inter (convex_ball _ _)).isPreconnected

/-- A homotopy carries values along at its end when it does so at its start. -/
theorem exists_follows_of_homotopy (hφ : IsLocalCocycle φ) {K : I × Z → X} (hK : Continuous K)
    {ν : Z → G} (h : Follows φ (fun z => K (0, z)) ν) :
    ∃ μ : Z → G, Follows φ (fun z => K (1, z)) μ := by
  have := locallyConnectedSpace_unitInterval
  choose μ hμ hμ0 using fun z : Z =>
    hφ.exists_follows (γ := fun t => K (t, z)) (by fun_prop) (ν z)
  have hrow : Follows φ (fun z : Z => K (0, z)) fun z => μ z 0 := by simpa [hμ0] using h
  have hall := hφ.follows_prod_of_row (F := fun q : Z × I => K (q.2, q.1))
    (ν := fun q => μ q.1 q.2) (by fun_prop) hμ (s₀ := 0) hrow
  exact ⟨fun z => μ z 1, hall.comp (f := fun z : Z => (z, (1 : I))) (by fun_prop)⟩

/-- A family of embeddings of a space carries killing from its start to its end. -/
theorem Killed.of_homotopy (hφ : IsLocalCocycle φ) {K : I × Z → X} (hK : Continuous K)
    (h1 : Topology.IsEmbedding fun z => K (1, z)) (h : Killed φ (range fun z => K (0, z))) :
    Killed φ (range fun z => K (1, z)) :=
  let ⟨_, hu⟩ := h.exists_follows (f := fun z => K (0, z)) (by fun_prop) fun z => mem_range_self z
  let ⟨_, hμ⟩ := exists_follows_of_homotopy hφ hK hu
  killed_range h1 hμ

end FloerAnalysis

end
