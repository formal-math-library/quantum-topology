/-
The boundary circles of a surface in the cylinder.
-/
import Canon.Lemmas.BarNatan.Underlying.Ports
import Canon.Lemmas.BarNatan.Underlying.Surface

/-!
# The boundary circles of a surface in the cylinder

The boundary of a surface in the cylinder over the disc is a closed curve, made of its upper curve,
its lower curve and the vertical lines over the boundary points.  The circles of this curve on a
component of the surface are those that an abstract cobordism counts.

## Main definitions and results

* `BarNatan.Underlying.border C`: the part of the surface `C` on the boundary of the cylinder.
* `BarNatan.Underlying.ncard_pieces_border`: the number of boundary circles of a component.
-/

open Set Metric Topology Function FurtherNotions

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

/-! ### The boundary curve -/

/-- The part of a surface on the boundary of the cylinder. -/
def border (C : Set (ℂ × ℝ)) : Set (ℂ × ℝ) := C \ ball 0 1 ×ˢ Ioo 0 1

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)}
  (hb : StrictMono fun i => (b i).arg) (hS : IsSmoothing (range b) S)
  (hS' : IsSmoothing (range b) S')

/-- The part of the boundary curve at a port: a loop, or a vertical line with the two arcs at its
ends. -/
def rim : Port (smoothing hb hS) (smoothing hb hS') → Set (ℂ × ℝ)
  | Sum.inl i => {b i} ×ˢ Icc 0 1 ∪ part hb hS (Sum.inl i) ×ˢ {1} ∪ part hb hS' (Sum.inl i) ×ˢ {0}
  | Sum.inr (Sum.inl K) => K.1 ×ˢ {1}
  | Sum.inr (Sum.inr K) => K.1 ×ˢ {0}

/-- The edge at a port is a part of the boundary curve there. -/
theorem edge_subset_rim (x : Port (smoothing hb hS) (smoothing hb hS')) :
    edge hb hS hS' x ⊆ rim hb hS hS' x := by
  rcases x with i | K | K
  exacts [fun _ h => Or.inl (Or.inl h), Subset.rfl, Subset.rfl]

variable {hb hS hS'}

/-- The upper points of the boundary curve at a port. -/
theorem mem_rim_one {x : Port (smoothing hb hS) (smoothing hb hS')} {z : ℂ} :
    (z, 1) ∈ rim hb hS hS' x ↔ ∃ m, x = Sum.map id Sum.inl m ∧ z ∈ part hb hS m := by
  rcases x with i | K | K
  · have h : b i ∈ part hb hS (Sum.inl i) := mem_connectedComponentIn (mem_of_isSmoothing hS i).1
    have h' : z = b i → z ∈ part hb hS (Sum.inl i) := fun e => e ▸ h
    simpa [rim] using h'
  · simp [rim, part]
  · simp [rim]

/-- The lower points of the boundary curve at a port. -/
theorem mem_rim_zero {x : Port (smoothing hb hS) (smoothing hb hS')} {z : ℂ} :
    (z, 0) ∈ rim hb hS hS' x ↔ ∃ m, x = Sum.map id Sum.inr m ∧ z ∈ part hb hS' m := by
  rcases x with i | K | K
  · have h : b i ∈ part hb hS' (Sum.inl i) := mem_connectedComponentIn (mem_of_isSmoothing hS' i).1
    have h' : z = b i → z ∈ part hb hS' (Sum.inl i) := fun e => e ▸ h
    simpa [rim] using h'
  · simp [rim]
  · simp [rim, part]

/-- The other points of the boundary curve are on the vertical lines. -/
theorem mem_rim_of_ne {x : Port (smoothing hb hS) (smoothing hb hS')} {z : ℂ} {t : ℝ} (h0 : t ≠ 0)
    (h1 : t ≠ 1) : (z, t) ∈ rim hb hS hS' x ↔ ∃ i, x = Sum.inl i ∧ z = b i ∧ t ∈ Icc (0 : ℝ) 1 := by
  rcases x with i | K | K <;> simp [rim, h0, h1]

variable (hC : IsCobordism (range b) S' S C)
include hC

/-- **The boundary curve of a surface** consists of its parts at the ports. -/
theorem isCellUnion_border :
    IsCellUnion (Neighbours (smoothing hb hS) (smoothing hb hS')) (rim hb hS hS') (border C) ∅ := by
  have hpart : ∀ {S} (hS : IsSmoothing (range b) S) m,
      IsConnected (part hb hS m) ∧ IsClosed (part hb hS m) := fun hS m =>
    have h := isNeatCurve_of_mem_pieces hS (part_mem_pieces hb hS m)
    ⟨h.2.2.1, h.2.1.isClosed⟩
  have hinl : ∀ {S} (hS : IsSmoothing (range b) S) (i : Fin k), b i ∈ part hb hS (Sum.inl i) :=
    fun hS i => mem_connectedComponentIn (mem_of_isSmoothing hS i).1
  refine ⟨fun x => ?_, fun x => ?_, ?_, fun x y h => ?_, isClosed_empty, fun _ => disjoint_empty _,
    ?_⟩
  · rcases x with i | K | K
    · refine ((isConnected_singleton.prod (isConnected_Icc zero_le_one)).union ⟨(b i, 1), ?_, ?_⟩
        ((hpart hS _).1.prod isConnected_singleton)).union ⟨(b i, 0), Or.inl ?_, ?_⟩
        ((hpart hS' _).1.prod isConnected_singleton)
      exacts [⟨rfl, by simp⟩, ⟨hinl hS i, rfl⟩, ⟨rfl, by simp⟩, ⟨hinl hS' i, rfl⟩]
    · exact (hpart hS (Sum.inr K)).1.prod isConnected_singleton
    · exact (hpart hS' (Sum.inr K)).1.prod isConnected_singleton
  · rcases x with i | K | K
    · exact ((isClosed_singleton.prod isClosed_Icc).union
        ((hpart hS _).2.prod isClosed_singleton)).union ((hpart hS' _).2.prod isClosed_singleton)
    · exact (hpart hS (Sum.inr K)).2.prod isClosed_singleton
    · exact (hpart hS' (Sum.inr K)).2.prod isClosed_singleton
  · rintro _ _ ⟨i, rfl, rfl | rfl⟩
    · exact ⟨(b i, 1), mem_rim_one.2 ⟨Sum.inl i, rfl, hinl hS i⟩, mem_rim_one.2 ⟨Sum.inl _, rfl,
        ((part_eq_part_iff hb hS).2 (Or.inr ⟨i, rfl, rfl⟩)).subset (hinl hS i)⟩⟩
    · exact ⟨(b i, 0), mem_rim_zero.2 ⟨Sum.inl i, rfl, hinl hS' i⟩, mem_rim_zero.2 ⟨Sum.inl _, rfl,
        ((part_eq_part_iff hb hS').2 (Or.inr ⟨i, rfl, rfl⟩)).subset (hinl hS' i)⟩⟩
  · obtain ⟨⟨z, t⟩, hx, hy⟩ := h
    rcases eq_or_ne t 1 with rfl | h1
    · obtain ⟨m, rfl, hm⟩ := mem_rim_one.1 hx
      obtain ⟨m', rfl, hm'⟩ := mem_rim_one.1 hy
      rcases (part_eq_part_iff hb hS).1 (eq_of_mem_pieces (part_mem_pieces hb hS m)
        (part_mem_pieces hb hS m') hm hm') with rfl | ⟨i, rfl, rfl⟩
      exacts [.refl _, .rel _ _ ⟨i, rfl, Or.inl rfl⟩]
    rcases eq_or_ne t 0 with rfl | h0
    · obtain ⟨m, rfl, hm⟩ := mem_rim_zero.1 hx
      obtain ⟨m', rfl, hm'⟩ := mem_rim_zero.1 hy
      rcases (part_eq_part_iff hb hS').1 (eq_of_mem_pieces (part_mem_pieces hb hS' m)
        (part_mem_pieces hb hS' m') hm hm') with rfl | ⟨i, rfl, rfl⟩
      exacts [.refl _, .rel _ _ ⟨i, rfl, Or.inr rfl⟩]
    · obtain ⟨i, rfl, hi, -⟩ := (mem_rim_of_ne h0 h1).1 hx
      obtain ⟨j, rfl, hj, -⟩ := (mem_rim_of_ne h0 h1).1 hy
      rw [injective_of_strictMono_arg hb (hi.symm.trans hj)]
      exact .refl _
  · obtain ⟨-, -, -, hCs, -, hC0, hC1, hCw⟩ := hC
    have hex : ∀ {S} (hS : IsSmoothing (range b) S) {z}, z ∈ S → ∃ m, z ∈ part hb hS m :=
      fun hS z hz => by
        obtain ⟨m, hm⟩ := exists_eq_part hb hS ⟨z, hz, rfl⟩
        exact ⟨m, hm ▸ mem_connectedComponentIn hz⟩
    rw [union_empty]
    ext ⟨z, t⟩
    rw [mem_iUnion]
    rcases eq_or_ne t 1 with rfl | h1
    · have h : ((z, 1) : ℂ × ℝ) ∈ border C ↔ z ∈ S := by
        rw [← hC1]
        exact and_iff_left fun h => lt_irrefl _ h.2.2
      rw [h]
      refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
      · obtain ⟨m, hm⟩ := hex hS h
        exact ⟨_, mem_rim_one.2 ⟨m, rfl, hm⟩⟩
      · obtain ⟨m, -, hm⟩ := mem_rim_one.1 hx
        exact subset_of_mem_pieces (part_mem_pieces hb hS m) hm
    rcases eq_or_ne t 0 with rfl | h0
    · have h : ((z, 0) : ℂ × ℝ) ∈ border C ↔ z ∈ S' := by
        rw [← hC0]
        exact and_iff_left fun h => lt_irrefl _ h.2.1
      rw [h]
      refine ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
      · obtain ⟨m, hm⟩ := hex hS' h
        exact ⟨_, mem_rim_zero.2 ⟨m, rfl, hm⟩⟩
      · obtain ⟨m, -, hm⟩ := mem_rim_zero.1 hx
        exact subset_of_mem_pieces (part_mem_pieces hb hS' m) hm
    · simp only [mem_rim_of_ne h0 h1]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨hz, ht⟩ := hCs h
        have hz1 : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun hlt =>
          h' ⟨mem_ball_zero_iff.2 hlt, ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩
        obtain ⟨⟨i, rfl⟩, -⟩ := (hCw z t hz1).1 h
        exact ⟨_, i, rfl, rfl, ht⟩
      · rintro ⟨_, i, rfl, rfl, ht⟩
        have hi := (mem_of_isSmoothing hS i).2
        exact ⟨(hCw _ t hi).2 ⟨mem_range_self i, ht⟩, fun h => (mem_ball_zero_iff.1 h.1).ne hi⟩

omit hC in
/-- The components of a part of a set: for a union of components, they are components. -/
theorem pieces_inter_of_mem_pieces {E : Type*} [TopologicalSpace E] {F B P : Set E} (hB : B ⊆ F)
    (hP : P ∈ pieces F) : pieces (P ∩ B) = {K ∈ pieces B | K ⊆ P} := by
  have key : ∀ p ∈ P ∩ B, connectedComponentIn (P ∩ B) p = connectedComponentIn B p := by
    rintro p ⟨hp, hpB⟩
    refine Subset.antisymm (connectedComponentIn_mono p inter_subset_right)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hpB) (subset_inter ?_ (connectedComponentIn_subset B p)))
    rw [eq_of_mem_pieces hP ⟨p, hB hpB, rfl⟩ hp (mem_connectedComponentIn (hB hpB))]
    exact connectedComponentIn_mono p hB
  ext K
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.2, (key p hp).symm⟩, (connectedComponentIn_subset _ p).trans inter_subset_left⟩
  · rintro ⟨⟨p, hp, rfl⟩, hK⟩
    exact ⟨p, ⟨hK (mem_connectedComponentIn hp), hp⟩, key p ⟨hK (mem_connectedComponentIn hp), hp⟩⟩

/-- **The number of boundary circles** of a component of a surface. -/
theorem ncard_pieces_border (x : Port (smoothing hb hS) (smoothing hb hS'))
    {T : Finset (Port (smoothing hb hS) (smoothing hb hS'))}
    (hT : ∀ y, y ∈ T ↔ component C (edge hb hS hS' x) = component C (edge hb hS hS' y)) :
    (pieces (border (component C (edge hb hS hS' x)))).ncard =
      circleCount (smoothing hb hS) (smoothing hb hS') T := by
  have hcells := isCellUnion_border (hb := hb) (hS := hS) (hS' := hS') hC
  set φ : Port (smoothing hb hS) (smoothing hb hS') → Set (ℂ × ℝ) :=
    fun y => component (border C) (rim hb hS hS' y) with hφ
  have hP := component_mem_pieces (isConnected_edge hb hS hS' x) (edge_subset hb hS hC x)
  have hborder : border (component C (edge hb hS hS' x)) =
      component C (edge hb hS hS' x) ∩ border C := by
    rw [border, border, ← inter_sdiff_assoc, inter_eq_left.2 (subset_of_mem_pieces hP)]
  have hφT : ∀ y, φ y ⊆ component C (edge hb hS hS' x) ↔ y ∈ T := fun y => by
    obtain ⟨p, hp⟩ := (isConnected_edge hb hS hS' y).nonempty
    have hy := edge_subset hb hS hC y
    have hpr := edge_subset_rim hb hS hS' y hp
    rw [hT]
    constructor
    · intro h
      exact eq_of_mem_pieces hP (component_mem_pieces (isConnected_edge hb hS hS' y) hy)
        (h (subset_component (hcells.cell_subset y) hpr)) (subset_component hy hp)
    · intro h
      rw [h, component_eq (isConnected_edge hb hS hS' y).isPreconnected hy hp, hφ]
      simp only
      rw [component_eq (hcells.isConnected y).isPreconnected (hcells.cell_subset y) hpr]
      exact connectedComponentIn_mono p sdiff_subset
  have hset : pieces (border (component C (edge hb hS hS' x))) = ↑(T.image φ) := by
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

end BarNatan.Underlying

end
