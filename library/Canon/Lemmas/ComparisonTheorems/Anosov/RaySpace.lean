/-
The space of ends of geodesic rays in a hyperbolic graph.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.GeodesicLines
import Canon.Lemmas.DecompositionSpace.Quotient
import Canon.Lemmas.Topology.CompactQuotient

/-!
# The space of ends of geodesic rays in a hyperbolic graph

Let `e` embed a space `X` in the sequences of vertices of a hyperbolic graph with finite balls, for
pointwise convergence, onto the set of geodesic rays, and let `π` be a quotient map that
identifies the rays at bounded distance. The rays from one vertex form a compact space, which `π`
maps by a closed map onto its target. So the target is compact, Hausdorff and metrisable.
-/

open Filter SimpleGraph Topology

namespace ComparisonTheorems.Anosov

variable {V : Type*} {Γ : SimpleGraph V} {δ : ℕ} [TopologicalSpace V] [DiscreteTopology V]

/-- The geodesic rays from one vertex form a compact set for pointwise convergence. -/
theorem isCompact_setOf_ray (hfin : ∀ (v : V) (n : ℕ), {x | Γ.dist v x ≤ n}.Finite) (o : V) :
    IsCompact {r : ℕ → V | r 0 = o ∧ ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i} := by
  have h1 : IsCompact (Set.univ.pi fun i : ℕ => {x : V | Γ.dist o x ≤ i}) :=
    isCompact_univ_pi fun i => (hfin o i).isCompact
  have hc : ∀ i, Continuous fun r : ℕ → V => r i := fun i => continuous_apply i
  refine h1.of_isClosed_subset ?_ fun r hr i _ => ?_
  · have h2 : {r : ℕ → V | r 0 = o ∧ ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i} =
        {r | r 0 ∈ ({o} : Set V)} ∩ ⋂ i, ⋂ j, ⋂ _ : i ≤ j,
          {r | (r i, r j) ∈ {p : V × V | Γ.dist p.1 p.2 = j - i}} := by
      ext r
      simp
    rw [h2]
    exact ((isClosed_discrete _).preimage (hc 0)).inter (isClosed_iInter fun i =>
      isClosed_iInter fun j => isClosed_iInter fun _ =>
        (isClosed_discrete _).preimage ((hc i).prodMk (hc j)))
  · have h := hr.2 0 i (by omega)
    rw [hr.1] at h
    exact h.le

/-- Let `π` be a quotient map out of a space of geodesic rays that identifies the rays at bounded
distance. Restricted to the rays from one vertex it is a closed map onto its target. -/
theorem isClosedMap_end {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hΓ : Γ.Connected) (hfin : ∀ (v : V) (n : ℕ), {x | Γ.dist v x ≤ n}.Finite)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {e : X → ℕ → V} (he : IsEmbedding e)
    (hrange : Set.range e = {r | ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i}) {π : X → Y}
    (hπ : IsQuotientMap π)
    (hker : ∀ x x', π x = π x' ↔ ∃ D, ∀ i, Γ.dist (e x i) (e x' i) ≤ D) (o : V) :
    CompactSpace {x // e x 0 = o} ∧ IsClosedMap fun x : {x // e x 0 = o} => π x := by
  have hray : ∀ x, ∀ i j, i ≤ j → Γ.dist (e x i) (e x j) = j - i := fun x =>
    hrange.le ⟨x, rfl⟩
  have hK : CompactSpace {x // e x 0 = o} := by
    have h := he.isInducing.isCompact_preimage_iff
      (K := {r : ℕ → V | r 0 = o ∧ ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i})
      (hrange ▸ fun r hr => hr.2)
    have h1 : e ⁻¹' {r : ℕ → V | r 0 = o ∧ ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i} =
        {x | e x 0 = o} := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, hray x⟩⟩
    rw [h1] at h
    exact isCompact_iff_compactSpace.1 (h.2 (isCompact_setOf_ray hfin o))
  refine ⟨hK, fun C hC => ?_⟩
  have hc : ∀ i, Continuous fun x : X => e x i := fun i =>
    (continuous_apply i).comp he.continuous
  rw [← hπ.isClosed_preimage]
  have h1 : π ⁻¹' ((fun x : {x // e x 0 = o} => π x) '' C) = Prod.fst ''
      ((⋂ i, {p : X × {x // e x 0 = o} | (e p.1 0, e p.1 i, e p.2 i) ∈ {q : V × V × V |
        Γ.dist q.2.1 q.2.2 ≤ 3 * Γ.dist q.1 o + 2 * δ}}) ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨D, hD⟩ := (hker _ _).1 hyx.symm
      refine ⟨(x, y), ⟨Set.mem_iInter.2 fun i => ?_, hy⟩, rfl⟩
      have h := dist_ray_le hΓ hδ (hray x) (hray y) (D := D)
        (fun N => ⟨N, le_rfl, N, hD N⟩) i
      rw [y.2] at h
      exact h
    · rintro ⟨⟨x', y⟩, ⟨h, hy⟩, rfl⟩
      exact ⟨y, hy, ((hker _ _).2 ⟨3 * Γ.dist (e x' 0) o + 2 * δ, fun i =>
        Set.mem_iInter.1 h i⟩).symm⟩
  rw [h1]
  refine isClosedMap_fst_of_compactSpace _ (IsClosed.inter (isClosed_iInter fun i => ?_)
    (hC.preimage continuous_snd))
  exact (isClosed_discrete _).preimage (((hc 0).comp continuous_fst).prodMk
    (((hc i).comp continuous_fst).prodMk
      ((hc i).comp (continuous_subtype_val.comp continuous_snd))))

/-- The space of ends of the geodesic rays in a hyperbolic graph with finite balls is compact,
Hausdorff and metrisable. -/
theorem metrizableSpace_end [Nonempty V] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hΓ : Γ.Connected) (hfin : ∀ (v : V) (n : ℕ), {x | Γ.dist v x ≤ n}.Finite)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {e : X → ℕ → V} (he : IsEmbedding e)
    (hrange : Set.range e = {r | ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i}) {π : X → Y}
    (hπ : IsQuotientMap π)
    (hker : ∀ x x', π x = π x' ↔ ∃ D, ∀ i, Γ.dist (e x i) (e x' i) ≤ D) :
    CompactSpace Y ∧ T2Space Y ∧ TopologicalSpace.MetrizableSpace Y := by
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨hK, hcl⟩ := isClosedMap_end hΓ hfin hδ he hrange hπ hker o
  have hcont : Continuous fun x : {x // e x 0 = o} => π x :=
    hπ.continuous.comp continuous_subtype_val
  have hs : Function.Surjective fun x : {x // e x 0 = o} => π x := by
    intro y
    obtain ⟨x, rfl⟩ := hπ.surjective y
    obtain ⟨r, h0, hr, h⟩ := exists_ray_near hΓ hfin hδ (hrange.le ⟨x, rfl⟩) o
    obtain ⟨x', rfl⟩ := hrange.ge hr
    exact ⟨⟨x', h0⟩, ((hker _ _).2 ⟨_, h⟩).symm⟩
  have : Countable V := by
    have h : (Set.univ : Set V) = ⋃ n : ℕ, {x | Γ.dist o x ≤ n} := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      exact ⟨_, (le_rfl : Γ.dist o x ≤ _)⟩
    exact Set.countable_univ_iff.1 (h ▸ Set.countable_iUnion fun n => (hfin o n).countable)
  have : T2Space X := he.t2Space
  have : TopologicalSpace.MetrizableSpace {x // e x 0 = o} :=
    (he.comp IsEmbedding.subtypeVal).metrizableSpace
  have hT : T2Space Y := (hcl.isQuotientMap hcont hs).t2Space_of_isClosed_ker <| by
    have h1 : {p : {x // e x 0 = o} × {x // e x 0 = o} | π p.1 = π p.2} =
        ⋂ i, {p | (e p.1 i, e p.2 i) ∈ {q : V × V | Γ.dist q.1 q.2 ≤ 2 * δ}} := by
      ext p
      rw [Set.mem_iInter]
      refine ⟨fun h i => ?_, fun h => (hker _ _).2 ⟨_, h⟩⟩
      obtain ⟨D, hD⟩ := (hker _ _).1 h
      have h2 := dist_ray_le hΓ hδ (hrange.le ⟨_, rfl⟩) (hrange.le ⟨_, rfl⟩) (D := D)
        (fun N => ⟨N, le_rfl, N, hD N⟩) i
      rw [p.1.2, p.2.2, SimpleGraph.dist_self, mul_zero, zero_add] at h2
      exact h2
    rw [h1]
    have hc : ∀ i, Continuous fun x : {x // e x 0 = o} => e x i := fun i =>
      (continuous_apply i).comp (he.continuous.comp continuous_subtype_val)
    exact isClosed_iInter fun i => (isClosed_discrete _).preimage
      (((hc i).comp continuous_fst).prodMk ((hc i).comp continuous_snd))
  let := TopologicalSpace.metrizableSpaceMetric {x // e x 0 = o}
  exact ⟨⟨hs.range_eq ▸ isCompact_range hcont⟩, hT,
    DecompositionSpace.metrizableSpace_of_surjective hcont hs⟩

end ComparisonTheorems.Anosov
