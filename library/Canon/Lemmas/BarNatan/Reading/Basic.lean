/-
Smoothings read off curves in the disc, and cobordisms read off surfaces in the cylinder.
-/
import Canon.Lemmas.BarNatan.CompAssoc
import Canon.Lemmas.BarNatan.Underlying.Cells
import Canon.Lemmas.BarNatan.Underlying.Surface

/-!
# Reading a smoothing off a curve and a cobordism off a surface

A curve in the disc whose ends are the points `b i` of the circle joins these points in pairs, and
its other components are closed loops.  So it is described by a smoothing `O` in the sense of
`BarNatan.Smoothing k` and by a labelling `l` of the loops of `O` with the loops of the curve.  In
the same way a surface in the cylinder over the disc is described by an abstract cobordism, which
keeps its components and their genera.

## Main definitions and results

* `BarNatan.Reading.IsReading b S O l`: the smoothing `O` describes the curve `S`, the loops of `O`
  being labelled by `l`.
* `BarNatan.Reading.edge b l l' x`: the part of the boundary of a surface at a port.
* `BarNatan.Reading.IsUnderlying b l l' C X`: the cobordism `X` describes the surface `C`.
* `BarNatan.Reading.IsUnderlying.unique`: there is at most one such cobordism.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Reading

open CylinderCobordism
open Underlying (component component_eq component_mem_pieces subset_component eq_component
  eq_of_mem_pieces closedPieces)

variable {k : ℕ} {b : Fin k → ℂ} {S S' K : Set ℂ} {C : Set (ℂ × ℝ)} {O O' : BarNatan.Smoothing k}
  {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ}

/-- The set `S` is a curve in the disc with the ends `b i` on the circle: a compact set with
finitely many components, which are arcs with two ends on the circle and loops off the circle. -/
structure IsCurve (b : Fin k → ℂ) (S : Set ℂ) : Prop where
  injective : Injective b
  isCompact : IsCompact S
  locallyConnectedSpace : LocallyConnectedSpace S
  subset : S ⊆ closedBall 0 1
  inter_sphere : S ∩ sphere 0 1 = range b
  isPathConnected : ∀ K ∈ pieces S, IsPathConnected K
  exists_ends : ∀ K ∈ pieces S, ¬ Disjoint K (sphere 0 1) → ∃ p q, p ≠ q ∧ K ∩ sphere 0 1 = {p, q}
  isHomologyFinite : ∀ K ∈ pieces S, ∃ N, IsHomologyFinite K N
  eulerCharacteristic_arc : ∀ K ∈ pieces S, ¬ Disjoint K (sphere 0 1) → eulerCharacteristic K = 1
  eulerCharacteristic_loop : ∀ K ∈ pieces S, Disjoint K (sphere 0 1) → eulerCharacteristic K = 0

/-- The smoothing `O` describes the curve `S` with the ends `b i`: it joins the ends of each arc of
the curve, and its loops are labelled by the loops of the curve. -/
structure IsReading (b : Fin k → ℂ) (S : Set ℂ) (O : BarNatan.Smoothing k) (l : O.Loop → Set ℂ) :
    Prop extends IsCurve b S where
  pair_mem : ∀ i, b (O.pair i) ∈ connectedComponentIn S (b i)
  injective_loop : Injective l
  range_loop : range l = {K ∈ pieces S | Disjoint K (sphere 0 1)}

/-! ### The parts of a curve -/

/-- The component of a curve at a boundary point, or one of its loops. -/
def part (b : Fin k → ℂ) (S : Set ℂ) (l : O.Loop → Set ℂ) : Fin k ⊕ O.Loop → Set ℂ
  | Sum.inl i => connectedComponentIn S (b i)
  | Sum.inr a => l a

theorem IsCurve.mem (hS : IsCurve b S) (i : Fin k) : b i ∈ S ∧ ‖b i‖ = 1 := by
  have h : b i ∈ S ∩ sphere 0 1 := hS.inter_sphere ▸ mem_range_self i
  exact ⟨h.1, mem_sphere_zero_iff_norm.1 h.2⟩

theorem IsReading.loop_mem (hS : IsReading b S O l) (a : O.Loop) :
    l a ∈ pieces S ∧ Disjoint (l a) (sphere 0 1) :=
  hS.range_loop.subset (mem_range_self a)

/-- The parts of a curve are its components. -/
theorem IsReading.part_mem_pieces (hS : IsReading b S O l) (m : Fin k ⊕ O.Loop) :
    part b S l m ∈ pieces S := by
  rcases m with i | a
  exacts [⟨b i, (hS.mem i).1, rfl⟩, (hS.loop_mem a).1]

theorem IsReading.mem_part_inl (hS : IsReading b S O l) (i : Fin k) :
    b i ∈ part b S l (Sum.inl i) :=
  mem_connectedComponentIn (hS.mem i).1

/-- **Two boundary points on one component** are equal or joined by the smoothing. -/
theorem IsReading.mem_component_iff (hS : IsReading b S O l) {i j : Fin k} :
    b j ∈ connectedComponentIn S (b i) ↔ j = i ∨ j = O.pair i := by
  refine ⟨fun hj => ?_, ?_⟩
  · have hmem : ∀ {j}, b j ∈ connectedComponentIn S (b i) →
        b j ∈ connectedComponentIn S (b i) ∩ sphere 0 1 := fun h =>
      ⟨h, mem_sphere_zero_iff_norm.2 (hS.mem _).2⟩
    have hi := hmem (mem_connectedComponentIn (hS.mem i).1)
    obtain ⟨p, q, -, h⟩ := hS.exists_ends _ ⟨b i, (hS.mem i).1, rfl⟩
      (not_disjoint_iff.2 ⟨b i, hi.1, hi.2⟩)
    have hp := h.subset (hmem (hS.pair_mem i))
    have hi := h.subset hi
    have hj := h.subset (hmem hj)
    have hne := hS.injective.ne (O.pair_ne i)
    simp only [mem_insert_iff, mem_singleton_iff] at hp hi hj
    rcases hi with hi | hi <;> rcases hp with hp | hp <;> rcases hj with hj | hj
    all_goals first
      | exact Or.inl (hS.injective (hj.trans hi.symm))
      | exact Or.inr (hS.injective (hj.trans hp.symm))
      | exact absurd (hp.trans hi.symm) hne
  · rintro (rfl | rfl)
    exacts [mem_connectedComponentIn (hS.mem j).1, hS.pair_mem i]

/-- **Two parts of a curve** are equal exactly if they are one loop or one arc. -/
theorem IsReading.part_eq_part_iff (hS : IsReading b S O l) {m m' : Fin k ⊕ O.Loop} :
    part b S l m = part b S l m' ↔ m = m' ∨ ∃ i, m = Sum.inl i ∧ m' = Sum.inl (O.pair i) := by
  have hne : ∀ (i : Fin k) (a : O.Loop), part b S l (Sum.inl i) ≠ part b S l (Sum.inr a) :=
    fun i a h => disjoint_left.1 (hS.loop_mem a).2 (h.subset (hS.mem_part_inl i))
      (mem_sphere_zero_iff_norm.2 (hS.mem i).2)
  rcases m with i | a <;> rcases m' with j | a'
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ ((hS.mem_component_iff (i := i) (j := j)).trans ?_)
    · exact h.symm.subset (hS.mem_part_inl j)
    · exact connectedComponentIn_eq h
    · simp [eq_comm]
  · simpa using hne i a'
  · simpa using (hne j a).symm
  · have h : a = a' ↔ part b S l (Sum.inr a) = part b S l (Sum.inr a') :=
      (hS.injective_loop.eq_iff (a := a)).symm
    simpa using h.symm

/-- Every component of a curve is one of its parts. -/
theorem IsReading.exists_eq_part (hS : IsReading b S O l) (hK : K ∈ pieces S) :
    ∃ m, K = part b S l m := by
  by_cases h : Disjoint K (sphere 0 1)
  · obtain ⟨a, rfl⟩ := hS.range_loop.symm.subset ⟨hK, h⟩
    exact ⟨Sum.inr a, rfl⟩
  obtain ⟨z, hz, hz1⟩ := not_disjoint_iff.1 h
  obtain ⟨i, rfl⟩ : z ∈ range b := hS.inter_sphere ▸ ⟨subset_of_mem_pieces hK hz, hz1⟩
  exact ⟨Sum.inl i, eq_of_mem_pieces hK (hS.part_mem_pieces (Sum.inl i)) hz (hS.mem_part_inl i)⟩

theorem IsReading.exists_mem_part (hS : IsReading b S O l) {z : ℂ} (hz : z ∈ S) :
    ∃ m, z ∈ part b S l m := by
  obtain ⟨m, hm⟩ := hS.exists_eq_part ⟨z, hz, rfl⟩
  exact ⟨m, hm ▸ mem_connectedComponentIn hz⟩

theorem IsReading.isConnected_part (hS : IsReading b S O l) (m : Fin k ⊕ O.Loop) :
    IsConnected (part b S l m) := by
  obtain ⟨x, hx, h⟩ := hS.part_mem_pieces m
  exact h ▸ isConnected_connectedComponentIn_iff.2 hx

theorem IsReading.isCompact_part (hS : IsReading b S O l) (m : Fin k ⊕ O.Loop) :
    IsCompact (part b S l m) :=
  hS.isCompact.of_isClosed_subset (isClosed_of_mem_pieces hS.isCompact.isClosed
    (hS.part_mem_pieces m)) (subset_of_mem_pieces (hS.part_mem_pieces m))

/-! ### The edges of a surface -/

/-- The part of the boundary of a surface at a port: the vertical line over a boundary point, a loop
of the upper curve in the top disc, or a loop of the lower curve in the bottom disc. -/
def edge (b : Fin k → ℂ) (l : O.Loop → Set ℂ) (l' : O'.Loop → Set ℂ) : Port O O' → Set (ℂ × ℝ)
  | Sum.inl i => {b i} ×ˢ Icc 0 1
  | Sum.inr (Sum.inl a) => l a ×ˢ {1}
  | Sum.inr (Sum.inr a) => l' a ×ˢ {0}

/-- **The abstract cobordism `X` describes the surface `C`** in the cylinder, whose upper curve and
lower curve have the loops `l` and `l'`: two ports are on one component of `X` exactly if they are
on one component of `C`, the genus of a component `P` is given by its Euler characteristic
`χ(P) = 2 - 2 * genus - number of boundary circles`, and so are the genera of the components without
boundary. -/
structure IsUnderlying (b : Fin k → ℂ) (l : O.Loop → Set ℂ) (l' : O'.Loop → Set ℂ)
    (C : Set (ℂ × ℝ)) (X : Cobordism O O') : Prop where
  rel_iff : ∀ x y, X.rel.r x y ↔ component C (edge b l l' x) = component C (edge b l l' y)
  euler_eq : ∀ x, eulerCharacteristic ↥(component C (edge b l l' x)) =
    2 - 2 * X.genus x - circleCount O O' (X.cls x)
  count_closed : ∀ g : ℕ, X.closed.count g =
    {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (g : ℤ)}.ncard

variable {X Y : Cobordism O O'}

/-- **A surface is described by one cobordism only.** -/
theorem IsUnderlying.unique (h : IsUnderlying b l l' C X) (h' : IsUnderlying b l l' C Y) :
    X = Y := by
  have hr : ∀ x y, X.rel.r x y ↔ Y.rel.r x y := fun x y =>
    (h.rel_iff x y).trans (h'.rel_iff x y).symm
  refine Cobordism.ext' hr (fun x => ?_)
    (Multiset.ext.2 fun g => (h.count_closed g).trans (h'.count_closed g).symm)
  have hc : X.cls x = Y.cls x := Finset.ext fun y => by
    rw [Cobordism.mem_cls, Cobordism.mem_cls, hr]
  have h1 := h.euler_eq x
  rw [h'.euler_eq x, hc] at h1
  omega

/-- The part of a set in the cylinder that lies on the boundary of the cylinder. -/
def border (P : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  P \ (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1)

/-- The set `C` is a surface in the cylinder with the upper curve `S`, the lower curve `S'` and the
vertical lines over the points `b i`: a compact set with finitely many components, which have the
Euler characteristics of orientable surfaces. -/
structure IsSurface (b : Fin k → ℂ) (S S' : Set ℂ) (C : Set (ℂ × ℝ)) : Prop where
  isCompact : IsCompact C
  locallyConnectedSpace : LocallyConnectedSpace C
  subset : C ⊆ solidCylinder
  top : ∀ z, (z, 1) ∈ C ↔ z ∈ S
  bottom : ∀ z, (z, 0) ∈ C ↔ z ∈ S'
  wall : ∀ z t, ‖z‖ = 1 → ((z, t) ∈ C ↔ z ∈ range b ∧ t ∈ Icc 0 1)
  isHomologyFinite : ∀ P ∈ pieces C, ∃ N, IsHomologyFinite P N
  exists_genus : ∀ P ∈ pieces C,
    ∃ g : ℕ, eulerCharacteristic P = 2 - 2 * g - (pieces (border P)).ncard

variable (hS : IsReading b S O l) (hS' : IsReading b S' O' l')
include hS hS'

/-- The edges are connected. -/
theorem isConnected_edge (x : Port O O') : IsConnected (edge b l l' x) := by
  rcases x with i | a | a
  · exact isConnected_singleton.prod (isConnected_Icc zero_le_one)
  · exact (hS.isConnected_part (Sum.inr a)).prod isConnected_singleton
  · exact (hS'.isConnected_part (Sum.inr a)).prod isConnected_singleton

variable (hC : IsSurface b S S' C)
include hC

/-- The edges lie on the surface. -/
theorem edge_subset (x : Port O O') : edge b l l' x ⊆ C := by
  rcases x with i | a | a
  · rintro ⟨z, t⟩ ⟨rfl, ht⟩
    exact (hC.wall _ _ (hS.mem i).2).2 ⟨mem_range_self i, ht⟩
  · rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (hC.top z).2 (subset_of_mem_pieces (hS.loop_mem a).1 hz)
  · rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (hC.bottom z).2 (subset_of_mem_pieces (hS'.loop_mem a).1 hz)

/-- The component at a port is a component of the surface. -/
theorem component_edge_mem_pieces (x : Port O O') : component C (edge b l l' x) ∈ pieces C :=
  component_mem_pieces (isConnected_edge hS hS' x) (edge_subset hS hS' hC x)

/-- A part of the upper curve lies on the component of its port. -/
theorem part_prod_subset_upper (m : Fin k ⊕ O.Loop) :
    part b S l m ×ˢ {1} ⊆ component C (edge b l l' (m.map id Sum.inl)) := by
  have he := edge_subset hS hS' hC (m.map id Sum.inl)
  rcases m with i | a
  · have h1 : ((b i, 1) : ℂ × ℝ) ∈ edge b l l' (Sum.inl i) := ⟨rfl, by simp⟩
    rw [component_eq (isConnected_edge hS hS' _).isPreconnected he (p := (b i, 1)) h1]
    refine ((hS.isConnected_part (Sum.inl i)).prod
      isConnected_singleton).isPreconnected.subset_connectedComponentIn
      ⟨hS.mem_part_inl i, rfl⟩ ?_
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (hC.top z).2 (connectedComponentIn_subset _ _ hz)
  · exact subset_component he

/-- A part of the lower curve lies on the component of its port. -/
theorem part_prod_subset_lower (m : Fin k ⊕ O'.Loop) :
    part b S' l' m ×ˢ {0} ⊆ component C (edge b l l' (m.map id Sum.inr)) := by
  have he := edge_subset hS hS' hC (m.map id Sum.inr)
  rcases m with i | a
  · have h1 : ((b i, 0) : ℂ × ℝ) ∈ edge b l l' (Sum.inl i) := ⟨rfl, by simp⟩
    rw [component_eq (isConnected_edge hS hS' _).isPreconnected he (p := (b i, 0)) h1]
    refine ((hS'.isConnected_part (Sum.inl i)).prod
      isConnected_singleton).isPreconnected.subset_connectedComponentIn
      ⟨hS'.mem_part_inl i, rfl⟩ ?_
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (hC.bottom z).2 (connectedComponentIn_subset _ _ hz)
  · exact subset_component he

/-- **A component of a surface** has a port, or it lies off the boundary of the cylinder. -/
theorem exists_eq_component_edge_or {P : Set (ℂ × ℝ)} (hP : P ∈ pieces C) :
    (∃ x, P = component C (edge b l l' x)) ∨ P ⊆ ball 0 1 ×ˢ Ioo 0 1 := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨p, hp, hp'⟩ := not_subset.1 h
  have hpC := subset_of_mem_pieces hP hp
  have key : ∀ x, p ∈ component C (edge b l l' x) → ∃ x, P = component C (edge b l l' x) :=
    fun x hx => ⟨x, eq_of_mem_pieces hP (component_edge_mem_pieces hS hS' hC x) hp hx⟩
  obtain ⟨z, t⟩ := p
  obtain ⟨hz, ht⟩ := hC.subset hpC
  rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h1 | h1
  · obtain ⟨⟨i, rfl⟩, -⟩ := (hC.wall z t h1).1 hpC
    exact key (Sum.inl i) (subset_component (edge_subset hS hS' hC _) ⟨rfl, ht⟩)
  rcases ht.1.eq_or_lt with rfl | h2
  · obtain ⟨m, hm⟩ := hS'.exists_mem_part ((hC.bottom z).1 hpC)
    exact key _ (part_prod_subset_lower hS hS' hC m ⟨hm, rfl⟩)
  rcases ht.2.eq_or_lt with rfl | h3
  · obtain ⟨m, hm⟩ := hS.exists_mem_part ((hC.top z).1 hpC)
    exact key _ (part_prod_subset_upper hS hS' hC m ⟨hm, rfl⟩)
  · exact absurd ⟨mem_ball_zero_iff.2 h1, h2, h3⟩ hp'

/-- The components with a port meet the boundary of the cylinder. -/
theorem not_component_edge_subset (x : Port O O') :
    ¬ component C (edge b l l' x) ⊆ ball 0 1 ×ˢ Ioo 0 1 := fun h => by
  obtain ⟨p, hp⟩ := (isConnected_edge hS hS' x).nonempty
  have h1 := h (subset_component (edge_subset hS hS' hC x) hp)
  rcases x with i | a | a
  · have h2 := mem_ball_zero_iff.1 h1.1
    rw [show p.1 = b i from hp.1, (hS.mem i).2] at h2
    exact lt_irrefl _ h2
  · exact h1.2.2.ne hp.2
  · exact h1.2.1.ne' hp.2

/-- A surface consists of the components with a port and of the closed components. -/
theorem eq_iUnion_component_union :
    C = (⋃ x, component C (edge b l l' x)) ∪ ⋃₀ closedPieces C := by
  refine Subset.antisymm (fun p hp => ?_) (union_subset (iUnion_subset fun x =>
    subset_of_mem_pieces (component_edge_mem_pieces hS hS' hC x))
    (sUnion_subset fun P hP => subset_of_mem_pieces hP.1))
  have h1 := mem_connectedComponentIn hp
  rcases exists_eq_component_edge_or hS hS' hC ⟨p, hp, rfl⟩ with ⟨x, hx⟩ | h
  · exact Or.inl (mem_iUnion.2 ⟨x, hx ▸ h1⟩)
  · exact Or.inr ⟨_, ⟨⟨p, hp, rfl⟩, h⟩, h1⟩

end BarNatan.Reading

end
