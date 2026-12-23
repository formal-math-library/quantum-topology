import Canon.CyclicExpansion.Proofs.Existence.Regions

/-!
# The graph of the regions of a curve system

Every curve of a curve system on an oriented surface has a region on its left and one on its
right, which hold a neighbourhood of the curve. So the regions and the curves form a graph,
connected when the surface is, whose colourings are the colourings of the system.

## Main results

* `Canon.CurveSystem.exists_regionGraph`: the graph.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.CurveSystem

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [T2Space X] [IsManifold (𝓡 2) ∞ X]

/-- The regions and the curves of a system on a connected oriented surface form a connected graph,
every curve running between its two sides, whose colourings are the colourings of the system. -/
theorem exists_regionGraph [PreconnectedSpace X] (o : ManifoldOrientation (𝓡 2) X)
    (C : CurveSystem X) : ∃ l rt : Fin C.numCurves → C.regions,
      (∀ i, ((C.curve i).range ∩ closure (l i : Set X)).Nonempty ∧
        ((C.curve i).range ∩ closure (rt i : Set X)).Nonempty) ∧
      (∀ σ, C.IsColouring σ → ∀ i, ∀ x ∈ (l i : Set X), ∀ y ∈ (rt i : Set X),
        C.IsSideColours o σ i (σ x) (σ y) ∧ |σ x - σ y| = 1) ∧
      (∀ σ : X → ℤ, (∀ x ∉ C.support, ∀ y ∈ connectedComponentIn C.supportᶜ x, σ y = σ x) →
        (∀ i, ∀ x ∈ (l i : Set X), ∀ y ∈ (rt i : Set X), |σ x - σ y| = 1) → C.IsColouring σ) ∧
      ∀ v w, Relation.EqvGen (fun p q => ∃ i, l i = p ∧ rt i = q) v w := by
  choose l rt hside hnhds hl hr using C.exists_sides o
  have hsupp : ∀ {i y}, y ∈ (C.curve i).range → y ∈ C.support := fun hy => mem_iUnion.2 ⟨_, hy⟩
  refine ⟨l, rt, fun i => ⟨⟨_, ⟨0, rfl⟩, hl i ⟨0, rfl⟩⟩, ⟨_, ⟨0, rfl⟩, hr i ⟨0, rfl⟩⟩⟩,
    fun σ hσ i x hx y hy => ⟨hside i σ hσ x hx y hy, ?_⟩, fun σ hconst hstep => ?_, fun V W => ?_⟩
  · exact hσ.abs_sub_eq_one (hsupp ⟨0, rfl⟩) (mem_of_superset (hnhds i _ ⟨0, rfl⟩)
      (union_subset_union_right _ fun z hz => hsupp hz)) (hl i ⟨0, rfl⟩) (hr i ⟨0, rfl⟩) hx hy
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
      filter_upwards [C.isOpen_compl_support.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hx)] with y hy using hconst x hx y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp⟩ := (isConnected_region (l i).2).1.nonempty
    obtain ⟨q, hq⟩ := (isConnected_region (rt i).2).1.nonempty
    have hreg : ∀ (P : C.regions), ∀ z ∈ (P : Set X), ∀ w ∈ (P : Set X), σ w = σ z :=
      fun P z hz w hw => hconst z ((isConnected_region P.2).2 hz) w
        (eq_connectedComponentIn P.2 hz ▸ hw)
    have hev : ∀ᶠ y in 𝓝[C.supportᶜ] x, σ y = σ p ∨ σ y = σ q := by
      filter_upwards [nhdsWithin_le_nhds (hnhds i x hi), self_mem_nhdsWithin] with y hy hyC
      rcases hy with (hy | hy) | hy
      · exact .inl (hreg _ p hp y hy)
      · exact .inr (hreg _ q hq y hy)
      · exact absurd (hsupp hy) hyC
    have hfreq : ∀ (P : C.regions), x ∈ closure (P : Set X) → ∀ z ∈ (P : Set X),
        ∃ᶠ y in 𝓝[C.supportᶜ] x, σ y = σ z := fun P hP z hz => by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.1 hP).mono fun y hy =>
        ⟨hreg P z hz y hy, (isConnected_region P.2).2 hy⟩
    have hfl := hfreq _ (hl i hi) p hp
    have hfr := hfreq _ (hr i hi) q hq
    rcases (abs_eq zero_le_one).1 (hstep i p hp q hq) with h | h
    · refine ⟨σ q, hev.mono fun y hy => by omega, hfr, ?_⟩
      rwa [show σ q + 1 = σ p by omega]
    · refine ⟨σ p, hev.mono fun y hy => by omega, hfl, ?_⟩
      rwa [show σ p + 1 = σ q by omega]
  · set R := Relation.EqvGen (fun p q => ∃ i, l i = p ∧ rt i = q)
    let U : (C.regions → Prop) → Set X := fun K =>
      (⋃ (P : C.regions) (_ : K P), (P : Set X)) ∪ ⋃ (i) (_ : K (l i)), (C.curve i).range
    have hopen : ∀ (K : C.regions → Prop), (∀ i, K (l i) ↔ K (rt i)) → IsOpen (U K) := by
      refine fun K hlr => isOpen_iff_mem_nhds.2 fun x hx => ?_
      rcases hx with hx | hx
      · obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.1 hx
        exact mem_of_superset ((isOpen_region P.2).mem_nhds hxP)
          fun y hy => .inl (mem_iUnion₂.2 ⟨P, hP, hy⟩)
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        refine mem_of_superset (hnhds i x hxi) ?_
        rintro y ((hy | hy) | hy)
        · exact .inl (mem_iUnion₂.2 ⟨_, hi, hy⟩)
        · exact .inl (mem_iUnion₂.2 ⟨_, (hlr i).1 hi, hy⟩)
        · exact .inr (mem_iUnion₂.2 ⟨i, hi, hy⟩)
    have hcl : ∀ i, R V (l i) ↔ R V (rt i) := fun i =>
      ⟨fun h => h.trans _ _ _ (.rel _ _ ⟨i, rfl, rfl⟩),
        fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ ⟨i, rfl, rfl⟩))⟩
    by_contra hW
    have hcover : U (R V) ∪ U (fun P => ¬ R V P) = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ C.support
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        by_cases h : R V (l i)
        · exact .inl (.inr (mem_iUnion₂.2 ⟨i, h, hi⟩))
        · exact .inr (.inr (mem_iUnion₂.2 ⟨i, h, hi⟩))
      · have hxP := mem_connectedComponentIn (show x ∈ C.supportᶜ from hx)
        by_cases h : R V ⟨_, connectedComponentIn_mem_regions hx⟩
        · exact .inl (.inl (mem_iUnion₂.2 ⟨_, h, hxP⟩))
        · exact .inr (.inl (mem_iUnion₂.2 ⟨_, h, hxP⟩))
    obtain ⟨x, hx⟩ := (isConnected_region V.2).1.nonempty
    obtain ⟨y, hy⟩ := (isConnected_region W.2).1.nonempty
    obtain ⟨z, -, h₁, h₂⟩ := isPreconnected_univ (U (R V)) (U fun P => ¬ R V P)
      (hopen _ hcl) (hopen _ fun i => not_congr (hcl i)) hcover.ge
      ⟨x, trivial, .inl (mem_iUnion₂.2 ⟨V, Relation.EqvGen.refl V, hx⟩)⟩
      ⟨y, trivial, .inl (mem_iUnion₂.2 ⟨W, hW, hy⟩)⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h₁ <;> obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 h₂
    · obtain rfl : a = b := Subtype.ext
        ((eq_connectedComponentIn a.2 hza).trans (eq_connectedComponentIn b.2 hzb).symm)
      exact hb ha
    · exact (isConnected_region a.2).2 hza (hsupp hzb)
    · exact (isConnected_region b.2).2 hzb (hsupp hza)
    · obtain rfl : a = b := by_contra fun h => disjoint_left.1 (C.disjoint h) hza hzb
      exact hb ha

end Canon.CurveSystem

end
