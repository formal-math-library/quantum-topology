import Canon.Lemmas.ConfigurationSpace.Covering

/-!
# Loops of configurations and their graphs

A path of unordered configurations of finitely many points lifts to a family of strands that are
pairwise disjoint at each time, and its graph is the union of their graphs. Two loops at a
configuration are homotopic exactly when their strands can be deformed into each other keeping
the ends on the points of the configuration.

## Main definitions

* `UnorderedConfigurationSpace.points`: the set of points of a configuration.
* `UnorderedConfigurationSpace.graph`: the graph of a path of configurations.
* `UnorderedConfigurationSpace.strandPath`: the loop of a family of strands.

## Main results

* `UnorderedConfigurationSpace.exists_strands`: every path comes from strands.
* `UnorderedConfigurationSpace.graph_injective`: a path is determined by its graph.
* `UnorderedConfigurationSpace.homotopic_iff_exists_deformation`: homotopy of loops is
  deformation of strands.
-/

universe u v

open Function Set Topology
open scoped unitInterval

namespace UnorderedConfigurationSpace

variable {ι : Type u} {M : Type v} [TopologicalSpace M]

/-- The set of points of a configuration. -/
def points : UnorderedConfigurationSpace ι M → Set M :=
  descend (fun w => range w.1) fun e w => EquivLike.range_comp w.1 e

/-- The points of the configuration of a tuple are its entries. -/
@[simp]
theorem points_mk (w : TopCat.configurationSpace ι M) : points (mk w) = range w.1 :=
  rfl

/-- A configuration is determined by its points. -/
theorem points_injective : Injective (points : UnorderedConfigurationSpace ι M → Set M) := by
  intro u u' h
  obtain ⟨w, rfl⟩ := mk_surjective u
  obtain ⟨w', rfl⟩ := mk_surjective u'
  rw [points_mk, points_mk] at h
  have hmem : ∀ i, ∃ j, w.1 j = w'.1 i := fun i => by
    have : w'.1 i ∈ range w.1 := h ▸ mem_range_self i
    exact this
  choose e he using hmem
  have hinj : Injective e := fun i j hij => w'.2 (by rw [← he i, ← he j, hij])
  have hsurj : Surjective e := fun j => by
    obtain ⟨i, hi⟩ : w.1 j ∈ range w'.1 := h ▸ mem_range_self j
    exact ⟨i, w.2 (by rw [he i, hi])⟩
  exact mk_eq_mk_iff.2 ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, funext fun i => (he i).symm⟩

/-- Finitely many distinct points among those of a configuration with as many points are all of
them. -/
theorem mk_eq_of_forall_mem [Finite ι] {w w₀ : TopCat.configurationSpace ι M}
    (h : ∀ i, w.1 i ∈ range w₀.1) : mk w = mk w₀ := by
  choose e he using h
  have hinj : Injective e := fun i j hij => w.2 (by rw [← he i, ← he j, hij])
  exact (mk_eq_mk_iff.2 ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj),
    funext fun i => (he i).symm⟩).symm

/-- The graph of a path of configurations. -/
def graph {u u' : UnorderedConfigurationSpace ι M} (γ : Path u u') : Set (M × I) :=
  {p | p.1 ∈ points (γ p.2)}

/-- A path of configurations is determined by its graph. -/
theorem graph_injective {u u' : UnorderedConfigurationSpace ι M} :
    Injective (graph : Path u u' → Set (M × I)) := fun _ _ h =>
  Path.ext (funext fun t => points_injective (Set.ext fun z => Set.ext_iff.1 h (z, t)))

/-- Strands that are distinct at each time, as a map to the tuples. -/
def strandTuples {X : Type*} [TopologicalSpace X] (f : ι → C(X, M))
    (hf : ∀ x, Injective fun i => f i x) : C(X, TopCat.configurationSpace ι M) :=
  ⟨fun x => ⟨fun i => f i x, hf x⟩, continuous_tuple fun i => (f i).continuous⟩

/-- The loop of strands that are distinct at each time and have their ends among the points of
a configuration. -/
def strandPath [Finite ι] {w₀ : TopCat.configurationSpace ι M} (f : ι → C(I, M))
    (hf : ∀ t, Injective fun i => f i t) (h0 : ∀ i, f i 0 ∈ range w₀.1)
    (h1 : ∀ i, f i 1 ∈ range w₀.1) : Path (mk w₀) (mk w₀) where
  toFun t := mk (strandTuples f hf t)
  continuous_toFun := continuous_mk.comp (strandTuples f hf).continuous
  source' := mk_eq_of_forall_mem (w := strandTuples f hf 0) h0
  target' := mk_eq_of_forall_mem (w := strandTuples f hf 1) h1

/-- The graph of the loop of strands is the union of the graphs of the strands. -/
theorem graph_strandPath [Finite ι] {w₀ : TopCat.configurationSpace ι M} (f : ι → C(I, M))
    (hf : ∀ t, Injective fun i => f i t) (h0 : ∀ i, f i 0 ∈ range w₀.1)
    (h1 : ∀ i, f i 1 ∈ range w₀.1) :
    graph (strandPath f hf h0 h1) = {p : M × I | ∃ i, f i p.2 = p.1} :=
  rfl

/-- Every path of configurations of finitely many points of a Hausdorff space has strands,
starting at any chosen ordering of its first configuration. -/
theorem exists_strands [T2Space M] [Finite ι] {u u' : UnorderedConfigurationSpace ι M}
    (γ : Path u u') {w₀ : TopCat.configurationSpace ι M} (hw : mk w₀ = u) :
    ∃ f : ι → C(I, M), (∀ t, Injective fun i => f i t) ∧ (∀ i, f i 0 = w₀.1 i) ∧
      graph γ = {p : M × I | ∃ i, f i p.2 = p.1} ∧ ∀ t, points (γ t) = range fun i => f i t := by
  have cov := isCoveringMap_mk (ι := ι) (M := M)
  have h0 : γ.toContinuousMap 0 = mk w₀ := γ.source.trans hw.symm
  let Γ := cov.liftPath γ.toContinuousMap w₀ h0
  have hlift : ∀ t, mk (Γ t) = γ t := congrFun (cov.liftPath_lifts γ.toContinuousMap w₀ h0)
  have hzero : Γ 0 = w₀ := cov.liftPath_zero γ.toContinuousMap w₀ h0
  refine ⟨fun i => ⟨fun t => (Γ t).1 i, (continuous_entry i).comp Γ.continuous⟩,
    fun t => (Γ t).2, fun i => ?_, Set.ext fun p => ?_, fun t => ?_⟩
  · show (Γ 0).1 i = w₀.1 i
    rw [hzero]
  · show p.1 ∈ points (γ p.2) ↔ _
    rw [← hlift, points_mk]
    exact Iff.rfl
  · rw [← hlift, points_mk]
    rfl

/-- The ends of the strands of a loop are points of its configuration. -/
theorem mem_range_of_strands {w₀ : TopCat.configurationSpace ι M}
    (γ : Path (mk w₀) (mk w₀)) {f : ι → C(I, M)}
    (hγ : ∀ t, points (γ t) = range fun i => f i t) (i : ι) :
    f i 0 ∈ range w₀.1 ∧ f i 1 ∈ range w₀.1 := by
  constructor
  · have h := hγ 0
    rw [γ.source, points_mk] at h
    exact h ▸ mem_range_self i
  · have h := hγ 1
    rw [γ.target, points_mk] at h
    exact h ▸ mem_range_self i

/-- Two loops are homotopic exactly when there is a deformation of strands with the ends among
the points of the configuration whose first and last stages have their graphs. -/
theorem homotopic_iff_exists_deformation [T2Space M] [Finite ι]
    {w₀ : TopCat.configurationSpace ι M} (γ δ : Path (mk w₀) (mk w₀)) :
    γ.Homotopic δ ↔ ∃ g : ι → C(I × I, M), (∀ p, Injective fun i => g i p) ∧
      (∀ s i, g i (s, 0) ∈ range w₀.1 ∧ g i (s, 1) ∈ range w₀.1) ∧
      graph γ = {p : M × I | ∃ i, g i (0, p.2) = p.1} ∧
      graph δ = {p : M × I | ∃ i, g i (1, p.2) = p.1} := by
  constructor
  · rintro ⟨H⟩
    have cov := isCoveringMap_mk (ι := ι) (M := M)
    obtain ⟨f, hf, -, hg, hp⟩ := exists_strands γ rfl
    have H_0 : ∀ t, H (0, t) = mk (strandTuples f hf t) := fun t => by
      refine (H.apply_zero t).trans (points_injective ?_)
      rw [points_mk]
      exact hp t
    let L := cov.liftHomotopy H.toContinuousMap (strandTuples f hf) H_0
    have hL : ∀ p, mk (L p) = H p :=
      congrFun (cov.liftHomotopy_lifts H.toContinuousMap (strandTuples f hf) H_0)
    refine ⟨fun i => ⟨fun p => (L p).1 i, (continuous_entry i).comp L.continuous⟩,
      fun p => (L p).2, fun s i => ?_, ?_, ?_⟩
    · constructor
      · show (L (s, 0)).1 i ∈ range w₀.1
        have h := congrArg points ((hL (s, 0)).trans (H.source s))
        rw [points_mk, points_mk] at h
        exact h ▸ mem_range_self i
      · show (L (s, 1)).1 i ∈ range w₀.1
        have h := congrArg points ((hL (s, 1)).trans (H.target s))
        rw [points_mk, points_mk] at h
        exact h ▸ mem_range_self i
    · refine Set.ext fun p => ?_
      show p.1 ∈ points (γ p.2) ↔ _
      rw [show γ p.2 = H (0, p.2) from (H.apply_zero p.2).symm, ← hL, points_mk]
      exact Iff.rfl
    · refine Set.ext fun p => ?_
      show p.1 ∈ points (δ p.2) ↔ _
      rw [show δ p.2 = H (1, p.2) from (H.apply_one p.2).symm, ← hL, points_mk]
      exact Iff.rfl
  · rintro ⟨g, hg, hends, hγ, hδ⟩
    have hstage : ∀ (c : Path (mk w₀) (mk w₀)) (s : I),
        graph c = {p : M × I | ∃ i, g i (s, p.2) = p.1} →
          ∀ t, c t = mk (strandTuples g hg (s, t)) := fun c s hc t =>
      points_injective (Set.ext fun z => Set.ext_iff.1 hc (z, t))
    exact ⟨{
      toFun := fun p => mk (strandTuples g hg p)
      continuous_toFun := continuous_mk.comp (strandTuples g hg).continuous
      map_zero_left := fun t => (hstage γ 0 hγ t).symm
      map_one_left := fun t => (hstage δ 1 hδ t).symm
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · exact (mk_eq_of_forall_mem (w := strandTuples g hg (s, 0))
            fun i => (hends s i).1).trans γ.source.symm
        · exact (mk_eq_of_forall_mem (w := strandTuples g hg (s, 1))
            fun i => (hends s i).2).trans γ.target.symm }⟩

end UnorderedConfigurationSpace
