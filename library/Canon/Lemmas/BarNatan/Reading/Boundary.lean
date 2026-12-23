/-
The boundary circles of a surface and the abstract cobordism that describes it.
-/
import Canon.Lemmas.BarNatan.Reading.Basic
import Canon.Lemmas.BarNatan.Underlying.Ports

/-!
# The boundary circles of a surface

The boundary of a surface in the cylinder over the disc is a closed curve, made of its upper curve,
its lower curve and the vertical lines over the boundary points.  The circles of this curve on a
component of the surface are those that an abstract cobordism counts.  So every surface is described
by an abstract cobordism.

## Main results

* `BarNatan.Reading.ncard_pieces_border`: the number of boundary circles of a component.
* `BarNatan.Reading.exists_isUnderlying`: every surface is described by a cobordism.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Reading

open CylinderCobordism
open Underlying (component component_eq component_mem_pieces subset_component eq_component
  eq_of_mem_pieces closedPieces IsCellUnion Neighbours circleAt eqvGen_neighbours_iff
  circleCount_eq)

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)} {O O' : BarNatan.Smoothing k}
  {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ}

/-- The pieces of the part of a set `B` in a piece `P` of a larger set are the pieces of `B` that
lie in `P`. -/
private theorem pieces_inter_of_mem_pieces {A B P : Set (ℂ × ℝ)} (hB : B ⊆ A)
    (hP : P ∈ pieces A) : pieces (P ∩ B) = {K ∈ pieces B | K ⊆ P} := by
  have hsub : ∀ p ∈ P, connectedComponentIn B p ⊆ P := by
    obtain ⟨a, -, rfl⟩ := hP
    intro p hp q hq
    exact (connectedComponentIn_eq hp).symm.subset (connectedComponentIn_mono p hB hq)
  have hcc : ∀ p ∈ P ∩ B, connectedComponentIn (P ∩ B) p = connectedComponentIn B p :=
    fun p hp => Set.Subset.antisymm (connectedComponentIn_mono p inter_subset_right)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hp.2)
        (subset_inter (hsub p hp.1) (connectedComponentIn_subset B p)))
  ext K
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.2, (hcc p hp).symm⟩, fun q hq => hsub p hp.1 ((hcc p hp).subset hq)⟩
  · rintro ⟨⟨p, hp, rfl⟩, hK⟩
    have hp' : p ∈ P ∩ B := ⟨hK (mem_connectedComponentIn hp), hp⟩
    exact ⟨p, hp', hcc p hp'⟩

/-- The part of the boundary curve at a port: a loop, or a vertical line with the two arcs at its
ends. -/
def rim (b : Fin k → ℂ) (S S' : Set ℂ) (l : O.Loop → Set ℂ) (l' : O'.Loop → Set ℂ) :
    Port O O' → Set (ℂ × ℝ)
  | Sum.inl i => {b i} ×ˢ Icc 0 1 ∪ part b S l (Sum.inl i) ×ˢ {1} ∪ part b S' l' (Sum.inl i) ×ˢ {0}
  | Sum.inr (Sum.inl a) => l a ×ˢ {1}
  | Sum.inr (Sum.inr a) => l' a ×ˢ {0}

/-- The edge at a port is a part of the boundary curve there. -/
theorem edge_subset_rim (x : Port O O') : edge b l l' x ⊆ rim b S S' l l' x := by
  rcases x with i | a | a
  exacts [fun _ h => Or.inl (Or.inl h), Subset.rfl, Subset.rfl]

variable (hS : IsReading b S O l) (hS' : IsReading b S' O' l')

include hS in
/-- The upper points of the boundary curve at a port. -/
theorem mem_rim_one {x : Port O O'} {z : ℂ} :
    (z, 1) ∈ rim b S S' l l' x ↔ ∃ m, x = Sum.map id Sum.inl m ∧ z ∈ part b S l m := by
  rcases x with i | a | a
  · have h' : z = b i → z ∈ part b S l (Sum.inl i) := fun e => e ▸ hS.mem_part_inl i
    simpa [rim] using h'
  · simp [rim, part]
  · simp [rim]

include hS' in
/-- The lower points of the boundary curve at a port. -/
theorem mem_rim_zero {x : Port O O'} {z : ℂ} :
    (z, 0) ∈ rim b S S' l l' x ↔ ∃ m, x = Sum.map id Sum.inr m ∧ z ∈ part b S' l' m := by
  rcases x with i | a | a
  · have h' : z = b i → z ∈ part b S' l' (Sum.inl i) := fun e => e ▸ hS'.mem_part_inl i
    simpa [rim] using h'
  · simp [rim]
  · simp [rim, part]

/-- The other points of the boundary curve are on the vertical lines. -/
theorem mem_rim_of_ne {x : Port O O'} {z : ℂ} {t : ℝ} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (z, t) ∈ rim b S S' l l' x ↔ ∃ i, x = Sum.inl i ∧ z = b i ∧ t ∈ Icc (0 : ℝ) 1 := by
  rcases x with i | a | a <;> simp [rim, h0, h1]

variable (hC : IsSurface b S S' C)
include hS hS' hC

/-- **The boundary curve of a surface** consists of its parts at the ports. -/
theorem isCellUnion_border :
    IsCellUnion (Neighbours O O') (rim b S S' l l') (border C) ∅ := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, fun x y h => ?_, isClosed_empty, fun _ => disjoint_empty _,
    ?_⟩
  · rcases x with i | a | a
    · refine ((isConnected_singleton.prod (isConnected_Icc zero_le_one)).union ⟨(b i, 1), ?_, ?_⟩
        ((hS.isConnected_part _).prod isConnected_singleton)).union ⟨(b i, 0), Or.inl ?_, ?_⟩
        ((hS'.isConnected_part _).prod isConnected_singleton)
      exacts [⟨rfl, by simp⟩, ⟨hS.mem_part_inl i, rfl⟩, ⟨rfl, by simp⟩, ⟨hS'.mem_part_inl i, rfl⟩]
    · exact (hS.isConnected_part (Sum.inr a)).prod isConnected_singleton
    · exact (hS'.isConnected_part (Sum.inr a)).prod isConnected_singleton
  · rcases x with i | a | a
    · exact ((isClosed_singleton.prod isClosed_Icc).union
        ((hS.isCompact_part _).isClosed.prod isClosed_singleton)).union
        ((hS'.isCompact_part _).isClosed.prod isClosed_singleton)
    · exact (hS.isCompact_part (Sum.inr a)).isClosed.prod isClosed_singleton
    · exact (hS'.isCompact_part (Sum.inr a)).isClosed.prod isClosed_singleton
  · rintro _ _ ⟨i, rfl, rfl | rfl⟩
    · exact ⟨(b i, 1), (mem_rim_one hS).2 ⟨Sum.inl i, rfl, hS.mem_part_inl i⟩,
        (mem_rim_one hS).2 ⟨Sum.inl _, rfl,
          (hS.part_eq_part_iff.2 (Or.inr ⟨i, rfl, rfl⟩)).subset (hS.mem_part_inl i)⟩⟩
    · exact ⟨(b i, 0), (mem_rim_zero hS').2 ⟨Sum.inl i, rfl, hS'.mem_part_inl i⟩,
        (mem_rim_zero hS').2 ⟨Sum.inl _, rfl,
          (hS'.part_eq_part_iff.2 (Or.inr ⟨i, rfl, rfl⟩)).subset (hS'.mem_part_inl i)⟩⟩
  · obtain ⟨⟨z, t⟩, hx, hy⟩ := h
    rcases eq_or_ne t 1 with rfl | h1
    · obtain ⟨m, rfl, hm⟩ := (mem_rim_one hS).1 hx
      obtain ⟨m', rfl, hm'⟩ := (mem_rim_one hS).1 hy
      rcases hS.part_eq_part_iff.1 (eq_of_mem_pieces (hS.part_mem_pieces m)
        (hS.part_mem_pieces m') hm hm') with rfl | ⟨i, rfl, rfl⟩
      exacts [.refl _, .rel _ _ ⟨i, rfl, Or.inl rfl⟩]
    rcases eq_or_ne t 0 with rfl | h0
    · obtain ⟨m, rfl, hm⟩ := (mem_rim_zero hS').1 hx
      obtain ⟨m', rfl, hm'⟩ := (mem_rim_zero hS').1 hy
      rcases hS'.part_eq_part_iff.1 (eq_of_mem_pieces (hS'.part_mem_pieces m)
        (hS'.part_mem_pieces m') hm hm') with rfl | ⟨i, rfl, rfl⟩
      exacts [.refl _, .rel _ _ ⟨i, rfl, Or.inr rfl⟩]
    · obtain ⟨i, rfl, hi, -⟩ := (mem_rim_of_ne h0 h1).1 hx
      obtain ⟨j, rfl, hj, -⟩ := (mem_rim_of_ne h0 h1).1 hy
      rw [hS.injective (hi.symm.trans hj)]
      exact .refl _
  · rw [union_empty]
    ext ⟨z, t⟩
    rw [mem_iUnion]
    rcases eq_or_ne t 1 with rfl | h1
    · have h : ((z, 1) : ℂ × ℝ) ∈ border C ↔ z ∈ S := by
        rw [← hC.top]
        exact and_iff_left fun h => lt_irrefl _ h.2.2
      rw [h]
      refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
      · obtain ⟨m, hm⟩ := hS.exists_mem_part h
        exact ⟨_, (mem_rim_one hS).2 ⟨m, rfl, hm⟩⟩
      · obtain ⟨m, -, hm⟩ := (mem_rim_one hS).1 hx
        exact subset_of_mem_pieces (hS.part_mem_pieces m) hm
    rcases eq_or_ne t 0 with rfl | h0
    · have h : ((z, 0) : ℂ × ℝ) ∈ border C ↔ z ∈ S' := by
        rw [← hC.bottom]
        exact and_iff_left fun h => lt_irrefl _ h.2.1
      rw [h]
      refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
      · obtain ⟨m, hm⟩ := hS'.exists_mem_part h
        exact ⟨_, (mem_rim_zero hS').2 ⟨m, rfl, hm⟩⟩
      · obtain ⟨m, -, hm⟩ := (mem_rim_zero hS').1 hx
        exact subset_of_mem_pieces (hS'.part_mem_pieces m) hm
    · simp only [mem_rim_of_ne h0 h1]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨hz, ht⟩ := hC.subset h
        have hz1 : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun hlt =>
          h' ⟨mem_ball_zero_iff.2 hlt, ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩
        obtain ⟨⟨i, rfl⟩, -⟩ := (hC.wall z t hz1).1 h
        exact ⟨_, i, rfl, rfl, ht⟩
      · rintro ⟨_, i, rfl, rfl, ht⟩
        have hi := (hS.mem i).2
        exact ⟨(hC.wall _ t hi).2 ⟨mem_range_self i, ht⟩, fun h => (mem_ball_zero_iff.1 h.1).ne hi⟩

/-- **The number of boundary circles** of a component of a surface. -/
theorem ncard_pieces_border (x : Port O O') {T : Finset (Port O O')}
    (hT : ∀ y, y ∈ T ↔ component C (edge b l l' x) = component C (edge b l l' y)) :
    (pieces (border (component C (edge b l l' x)))).ncard = circleCount O O' T := by
  have hcells := isCellUnion_border hS hS' hC
  set φ : Port O O' → Set (ℂ × ℝ) := fun y => component (border C) (rim b S S' l l' y) with hφ
  have hP := component_edge_mem_pieces hS hS' hC x
  have hborder : border (component C (edge b l l' x)) = component C (edge b l l' x) ∩ border C := by
    rw [border, border, ← inter_sdiff_assoc, inter_eq_left.2 (subset_of_mem_pieces hP)]
  have hφT : ∀ y, φ y ⊆ component C (edge b l l' x) ↔ y ∈ T := fun y => by
    obtain ⟨p, hp⟩ := (isConnected_edge hS hS' y).nonempty
    have hy := edge_subset hS hS' hC y
    have hpr := edge_subset_rim (S := S) (S' := S') y hp
    rw [hT]
    constructor
    · intro h
      exact eq_of_mem_pieces hP (component_edge_mem_pieces hS hS' hC y)
        (h (subset_component (hcells.cell_subset y) hpr)) (subset_component hy hp)
    · intro h
      rw [h, component_eq (isConnected_edge hS hS' y).isPreconnected hy hp, hφ]
      simp only
      rw [component_eq (hcells.isConnected y).isPreconnected (hcells.cell_subset y) hpr]
      exact connectedComponentIn_mono p sdiff_subset
  have hset : pieces (border (component C (edge b l l' x))) = ↑(T.image φ) := by
    rw [hborder, pieces_inter_of_mem_pieces (B := border C) sdiff_subset hP, hcells.pieces_eq]
    ext K
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, rfl⟩ | ⟨p, hp, -⟩, hK⟩
      exacts [⟨y, (hφT y).1 hK, rfl⟩, absurd hp (notMem_empty p)]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Or.inl ⟨y, rfl⟩, (hφT y).2 hy⟩
  have hker : ∀ y y', φ y = φ y' ↔ circleAt _ _ y = circleAt _ _ y' := fun y y' =>
    hcells.component_eq_iff.trans eqvGen_neighbours_iff
  have hψ : circleAt _ _ = Function.extend φ (circleAt _ _) (fun _ => Sum.inl ∅) ∘ φ :=
    funext fun y => (Function.FactorsThrough.extend_apply (fun y y' h => (hker y y').1 h) _ y).symm
  rw [hset, ncard_coe_finset, circleCount_eq, hψ, ← Finset.image_image]
  refine (Finset.card_image_of_injOn fun K hK K' hK' h => ?_).symm
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
  obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK')
  exact (hker y y').2 ((congrFun hψ y).trans (h.trans (congrFun hψ y').symm))

/-- **Every surface is described by a cobordism.** -/
theorem exists_isUnderlying : ∃ X, IsUnderlying b l l' C X := by
  have := hC.locallyConnectedSpace
  choose! g hg using hC.exists_genus
  have hfin : (closedPieces C).Finite := (finite_pieces hC.isCompact).subset fun _ h => h.1
  have hmem := component_edge_mem_pieces hS hS' hC
  let X : Cobordism O O' :=
    { rel := Setoid.ker fun x => component C (edge b l l' x)
      decRel := Classical.decRel _
      rel_pair := fun i => eq_of_mem_pieces (x := (b i, 1)) (hmem _) (hmem _)
        (part_prod_subset_upper hS hS' hC (Sum.inl i) ⟨hS.mem_part_inl i, rfl⟩)
        (part_prod_subset_upper hS hS' hC (Sum.inl _) ⟨(hS.part_eq_part_iff.2
          (Or.inr ⟨i, rfl, rfl⟩)).subset (hS.mem_part_inl i), rfl⟩)
      rel_pair' := fun i => eq_of_mem_pieces (x := (b i, 0)) (hmem _) (hmem _)
        (part_prod_subset_lower hS hS' hC (Sum.inl i) ⟨hS'.mem_part_inl i, rfl⟩)
        (part_prod_subset_lower hS hS' hC (Sum.inl _) ⟨(hS'.part_eq_part_iff.2
          (Or.inr ⟨i, rfl, rfl⟩)).subset (hS'.mem_part_inl i), rfl⟩)
      genus := fun x => g (component C (edge b l l' x))
      genus_congr := fun _ _ h => congrArg g h
      closed := hfin.toFinset.val.map g }
  refine ⟨X, fun x y => Iff.rfl, fun x => ?_, fun n => ?_⟩
  · rw [hg _ (hmem x), ncard_pieces_border hS hS' hC x (T := X.cls x) fun y => X.mem_cls]
  · have h : {P ∈ closedPieces C | eulerCharacteristic P = 2 - 2 * (n : ℤ)} =
        ↑(hfin.toFinset.filter fun P => n = g P) := by
      ext P
      rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
      refine and_congr_right fun hP => ?_
      have h0 : pieces (border P) = ∅ := by rw [border, sdiff_eq_empty.2 hP.2, pieces, image_empty]
      rw [hg P hP.1, h0, ncard_empty]
      omega
    rw [h, ncard_coe_finset, Multiset.count_map]
    rfl

/-- The abstract cobordism that describes a surface. -/
def underlying : Cobordism O O' := (exists_isUnderlying hS hS' hC).choose

theorem isUnderlying_underlying : IsUnderlying b l l' C (underlying hS hS' hC) :=
  (exists_isUnderlying hS hS' hC).choose_spec

end BarNatan.Reading

end
