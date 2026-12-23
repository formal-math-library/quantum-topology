/-
The records of surfaces with tubes, handles and disks.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.CapsLine
import Canon.Lemmas.BarNatan.EmbeddedLocal.HandleTheory
import Canon.Lemmas.BarNatan.EmbeddedLocal.NeckRecord
import Canon.Lemmas.BarNatan.EmbeddedLocal.SeveralDots
import Canon.Lemmas.BarNatan.Underlying.Functor

/-!
# Records of surfaces

The record of a surface in the cylinder is the abstract cobordism that underlies it.  If a surface
is two caps in a window, then it may be changed to a neck there, and a tube is attached to the
record.  So the set of the records of all surfaces between two curves is rich.

## Main results

* `RefinedNotions.EmbeddedLocal.disks_of_contractibleSpace`: surfaces with contractible components.
* `RefinedNotions.EmbeddedLocal.eqvGen_attach_mem_records`: chains of tubes.
* `RefinedNotions.EmbeddedLocal.exists_handle`: handles.
-/

open Set Metric Function FurtherNotions AlgebraicTopology FurtherNotions.AnnularCobordism

noncomputable section

namespace RefinedNotions.EmbeddedLocal

open BarNatan BarNatan.CylinderCobordism BarNatan.Underlying ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)}
  {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
  {hS' : IsSmoothing (range b) S'} {X : Cobordism (smoothing hb hS) (smoothing hb hS')}

/-- The component at a port is the component of each of its points. -/
theorem component_edge_eq (hC : IsCobordism (range b) S' S C)
    {x : Port (smoothing hb hS) (smoothing hb hS')} {p : ℂ × ℝ}
    (hp : p ∈ component C (edge hb hS hS' x)) :
    component C (edge hb hS hS' x) = connectedComponentIn C p := by
  obtain ⟨q, -, h⟩ := component_edge_mem_pieces hb hS hC x
  rw [← h] at hp ⊢
  exact connectedComponentIn_eq hp

/-- A surface has no closed components if its record has none. -/
theorem closedPieces_eq_empty (hC : IsCobordism (range b) S' S C) (hX : IsUnderlying hb hS hS' C X)
    (h : X.closed = 0) : closedPieces C = ∅ := by
  have := locallyConnectedSpace_of_isCobordism hC
  refine eq_empty_of_forall_notMem fun P hP => ?_
  have hPC := subset_of_mem_pieces hP.1
  obtain ⟨x, hx, h'⟩ := id hP.1
  obtain ⟨g, hg⟩ := exists_genus (isNeatSurface_of_isClosed_sdiff hC.2.2.2.2.1 hPC
      (isClosed_sdiff_of_mem_pieces hC.2.2.1.isClosed hP.1))
    (hC.2.2.1.of_isClosed_subset (isClosed_of_mem_pieces hC.2.2.1.isClosed hP.1) hPC)
    (h' ▸ isConnected_connectedComponentIn_iff.2 hx) (hPC.trans hC.2.2.2.1)
  have h0 : pieces (border P) = ∅ := by rw [border, sdiff_eq_empty.2 hP.2, pieces, image_empty]
  have h1 := hX.count_closed g
  rw [h, Multiset.count_zero, eq_comm, ncard_eq_zero
    ((finite_pieces hC.2.2.1).subset fun _ h => h.1.1)] at h1
  refine notMem_empty P (h1.subset ⟨hP, ?_⟩)
  rw [hg, h0, ncard_empty, Nat.cast_zero, sub_zero]

/-- The record of a surface whose components are contractible consists of disks. -/
theorem disks_of_contractibleSpace (hX : IsUnderlying hb hS hS' C X)
    (hC : IsCobordism (range b) S' S C) (h : ∀ K ∈ pieces C, ContractibleSpace K) :
    X.closed = 0 ∧ (∀ x, X.genus x = 0) ∧
      ∀ x y, X.rel.r x y → (smoothing hb hS).OnCircle (smoothing hb hS') x y := by
  have h1 : ∀ K ∈ pieces C, eulerCharacteristic K = 1 := fun K hK =>
    have := h K hK
    Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace K
  have h2 : ∀ x, X.genus x = 0 ∧
      circleCount (smoothing hb hS) (smoothing hb hS') (X.cls x) = 1 := fun x => by
    have := hX.euler_eq x
    rw [h1 _ (component_edge_mem_pieces hb hS hC x)] at this
    omega
  refine ⟨Multiset.eq_zero_of_forall_notMem fun g hg => ?_, fun x => (h2 x).1, fun x y hxy => ?_⟩
  · rw [← Multiset.count_pos, hX.count_closed] at hg
    obtain ⟨P, hP, hP'⟩ := nonempty_of_ncard_ne_zero hg.ne'
    rw [h1 P hP.1] at hP'
    omega
  · have := (h2 x).2
    rw [circleCount_eq, Finset.card_eq_one] at this
    obtain ⟨a, ha⟩ := this
    have h3 : ∀ z ∈ X.cls x, circleAt _ _ z = a := fun z hz =>
      Finset.mem_singleton.1 (ha ▸ Finset.mem_image_of_mem _ hz)
    refine Setoid.eqvGen_le (r := Neighbours _ _) (s := ⟨(smoothing hb hS).OnCircle
      (smoothing hb hS'), Smoothing.onCircle_refl _ _, Smoothing.onCircle_symm _ _,
        Smoothing.onCircle_trans _ _⟩) ?_ (eqvGen_neighbours_iff.2
      ((h3 x (X.mem_cls.2 (X.rel.refl x))).trans (h3 y (X.mem_cls.2 hxy)).symm))
    rintro _ _ ⟨i, rfl, rfl | rfl⟩
    exacts [Smoothing.sameCircle_pair _ _ i, Smoothing.sameCircle_pair' _ _ i]

/-- Every part of a curve has points inside the disc. -/
theorem exists_mem_part (hb : StrictMono fun i => (b i).arg) (hS : IsSmoothing (range b) S)
    (m : Fin k ⊕ (smoothing hb hS).Loop) : ∃ z ∈ part hb hS m, ‖z‖ < 1 := by
  have h := isNeatCurve_of_mem_pieces hS (part_mem_pieces hb hS m)
  suffices h1 : ∃ z ∈ part hb hS m, z ∉ part hb hS m ∩ sphere 0 1 by
    obtain ⟨z, hz, hz'⟩ := h1
    exact ⟨z, hz, lt_of_le_of_ne (mem_closedBall_zero_iff.1 (h.2.2.2.1 hz)) fun h =>
      hz' ⟨hz, mem_sphere_zero_iff_norm.2 h⟩⟩
  rcases m with i | K
  · have hi := injective_of_strictMono_arg hb
    exact (h.2.2.1.isPreconnected.infinite_of_nontrivial ⟨b i,
      (mem_component_iff hi hS).2 (Or.inl rfl), _, (mem_component_iff hi hS).2 (Or.inr rfl),
        fun h => otherEnd_ne hi hS i (hi h).symm⟩).exists_notMem_finite h.2.2.2.2
  · obtain ⟨z, hz⟩ := h.2.2.1.nonempty
    exact ⟨z, hz, fun h => disjoint_left.1 K.2.2 hz h.2⟩

/-- The component at a port has points inside. -/
theorem exists_mem_component_edge (W : DecoratedCobordism (range b) S' S)
    (x : Port (smoothing hb hS) (smoothing hb hS')) :
    ∃ r ∈ component W.surface (edge hb hS hS' x), r ∈ interior solidCylinder := by
  have hC := W.isCobordism
  suffices h : ∃ a ∈ component W.surface (edge hb hS hS' x), ‖a.1‖ < 1 by
    obtain ⟨a, ha, hn⟩ := h
    rw [component_edge_eq hC ha]
    exact exists_mem_interior W
      (subset_of_mem_pieces (component_edge_mem_pieces hb hS hC x) ha) hn
  have h1 := fun m => part_prod_subset_upper hb hS (hS' := hS') hC m
  rcases x with i | K | K
  · obtain ⟨z, hz, hn⟩ := exists_mem_part hb hS (Sum.inl i)
    exact ⟨(z, 1), h1 (Sum.inl i) ⟨hz, rfl⟩, hn⟩
  · obtain ⟨z, hz, hn⟩ := exists_mem_part hb hS (Sum.inr K)
    exact ⟨(z, 1), h1 (Sum.inr K) ⟨hz, rfl⟩, hn⟩
  · obtain ⟨z, hz, hn⟩ := exists_mem_part hb hS' (Sum.inr K)
    exact ⟨(z, 0), part_prod_subset_lower hb hS hC (Sum.inr K) ⟨hz, rfl⟩, hn⟩

/-- **A tube**: a surface without dots that is two caps in a window may be changed to a neck. -/
theorem exists_tube {P O₁ O₂ : Set ℂ} {W : DecoratedCobordism P O₁ O₂} (hd : W.dots = ∅)
    {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (interior solidCylinder) e) (h : e ⁻¹' W.surface = caps) :
    ∃ N : DecoratedCobordism P O₁ O₂, N.dots = ∅ ∧ e ⁻¹' N.surface = neck ∧
      N.surface \ range e = W.surface \ range e := by
  obtain ⟨N, hN, aN⟩ := (localTheory (EmbeddedCobEll.of O₁ W.isCobordism.1)
    (EmbeddedCobEll.of O₂ W.isCobordism.2.1)).exists_implant W he h isClosed_neck
    (fun _ => isSurfaceAt_neck) ((isCompact_closedBall _ _).prod isCompact_Icc)
    (fun q hq => (mem_caps_iff hq).symm) finite_empty (empty_subset _)
  refine ⟨N, ?_, hN.1, aN.1.symm⟩
  have h1 := aN.2
  have h2 := hN.2
  change W.dots \ range e = N.dots \ range e at h1
  change e ⁻¹' N.dots = ∅ at h2
  rw [hd, empty_sdiff, eq_comm, sdiff_eq_empty] at h1
  rw [preimage_eq_empty_iff] at h2
  exact eq_empty_of_forall_notMem fun p hp => disjoint_left.1 h2 hp (h1 hp)

/-- The records of the surfaces without dots and without closed components. -/
def records (hb : StrictMono fun i => (b i).arg) (hS : IsSmoothing (range b) S)
    (hS' : IsSmoothing (range b) S') : Set (Cobordism (smoothing hb hS) (smoothing hb hS')) :=
  {X | X.closed = 0 ∧ ∃ W : DecoratedCobordism (range b) S' S, W.dots = ∅ ∧
    IsUnderlying hb hS hS' W.surface X}

/-- A tube between two components of a surface. -/
theorem attach_mem_records {W : DecoratedCobordism (range b) S' S} (hd : W.dots = ∅)
    (hX : IsUnderlying hb hS hS' W.surface X) (hc : X.closed = 0) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (interior solidCylinder) e) (h : e ⁻¹' W.surface = caps)
    {x y : Port (smoothing hb hS) (smoothing hb hS')} {p q : ℂ × ℝ} (hp : p ∈ caps) (hp0 : 0 < p.2)
    (hpx : e p ∈ component W.surface (edge hb hS hS' x)) (hq : q ∈ caps) (hq0 : q.2 < 0)
    (hqy : e q ∈ component W.surface (edge hb hS hS' y)) : X.attach x y ∈ records hb hS hS' := by
  obtain ⟨N, hN, hN1, hN2⟩ := exists_tube hd he h
  exact ⟨(X.attach_closed x y).trans hc, N, hN,
    isUnderlying_attach N.isCobordism W.isCobordism he.isOpenEmbedding
      (interior_solidCylinder ▸ he.range_subset) hN1 h hN2 hX hp hp0 hpx hq hq0 hqy⟩

/-- Both caps of a cut neck have points. -/
theorem mem_caps_one {s : ℝ} (hs : 1 ≤ |s|) : ((1 : ℂ), s) ∈ caps := by
  simp [caps, capProfile_of_le_abs ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hs)]

/-- Every component with a port has a window with two caps on it. -/
theorem exists_capsWindow_edge (W : DecoratedCobordism (range b) S' S)
    (x : Port (smoothing hb hS) (smoothing hb hS')) :
    ∃ e, IsWindow (interior solidCylinder) e ∧ e ⁻¹' W.surface = caps ∧
      ∀ q ∈ caps, e q ∈ component W.surface (edge hb hS hS' x) := by
  have hx := component_edge_mem_pieces hb hS W.isCobordism x
  obtain ⟨r, hr, hri⟩ := exists_mem_component_edge W x
  have hrW := subset_of_mem_pieces hx hr
  obtain ⟨e, he, h, hcaps⟩ := exists_capsWindow_self isOpen_interior
    (isSurfaceAt_of_isNeatSurface W.isCobordism.2.2.2.2.1 hrW hri) hrW hri
  exact ⟨e, he, h, fun q hq => component_edge_eq W.isCobordism hr ▸ hcaps q hq⟩

/-- A handle on a component. -/
theorem attach_mem_records_of_rel (hX : X ∈ records hb hS hS')
    {x y : Port (smoothing hb hS) (smoothing hb hS')} (h : X.rel.r x y) :
    X.attach x y ∈ records hb hS hS' := by
  obtain ⟨hc, W, hd, hX⟩ := hX
  obtain ⟨e, he, heW, hcaps⟩ := exists_capsWindow_edge W x
  have h1 := mem_caps_one (s := 1) (by simp)
  have h2 := mem_caps_one (s := -1) (by simp)
  exact attach_mem_records hd hX hc he heW h1 one_pos (hcaps _ h1) h2 (by norm_num)
    ((hX.rel_iff x y).1 h ▸ hcaps _ h2)

/-- **Chains of tubes.**  Let a line lead from each point of a surface to the component of the point
`a`.  Then each port is joined to a port of this component by a chain of ports between which a tube
may be attached. -/
theorem eqvGen_attach_mem_records {a : ℂ × ℝ}
    (hL : ∀ W : DecoratedCobordism (range b) S' S, W.dots = ∅ →
      ∀ r ∈ W.surface ∩ interior solidCylinder, ∃ m f,
        IsBaseLine (interior solidCylinder) a W.surface m f ∧ f (lastPoint m) = r)
    {s : Port (smoothing hb hS) (smoothing hb hS')}
    (hs : ∀ W : DecoratedCobordism (range b) S' S, a ∈ component W.surface (edge hb hS hS' s))
    (hX : X ∈ records hb hS hS') (x : Port (smoothing hb hS) (smoothing hb hS')) :
    Relation.EqvGen (fun x y => X.attach x y ∈ records hb hS hS') x s := by
  have hrel := fun {x y} => attach_mem_records_of_rel (x := x) (y := y) hX
  obtain ⟨hc, W, hd, hX⟩ := hX
  have hC := W.isCobordism
  have hmem := component_edge_mem_pieces hb hS (hS' := hS') hC
  obtain ⟨r, hr, hri⟩ := exists_mem_component_edge W x
  obtain ⟨m, f, ⟨hf, hfW, hfa⟩, hfr⟩ := hL W hd r ⟨subset_of_mem_pieces (hmem x) hr, hri⟩
  have key : ∀ i ≤ m, ∀ y, f (((i + 1 : ℝ) : ℂ), (0 : ℝ)) ∈ component W.surface (edge hb hS hS' y) →
      Relation.EqvGen (fun x y => X.attach x y ∈ records hb hS hS') y s := by
    intro i
    induction i with
    | zero =>
      refine fun _ y hy => .rel _ _ (hrel ((hX.rel_iff y s).2
        (eq_of_mem_pieces (hmem y) (hmem s) hy ?_)))
      rw [component_edge_eq hC (hs W)]
      simpa using hfa
    | succ i ih =>
      intro hi y hy
      have h1 : f (((i + 1 : ℝ) : ℂ), (0 : ℝ)) ∈ W.surface :=
        hfW.superset (⟨⟨i, by omega⟩, by simp⟩ : (((i + 1 : ℝ) : ℂ), (0 : ℝ)) ∈ planes (m + 1))
      obtain ⟨y', hy'⟩ := (exists_eq_component_edge_or hb hS hC ⟨_, h1, rfl⟩).resolve_right
        (closedPieces_eq_empty hC hX hc ▸ notMem_empty _)
      have h2 := hy' ▸ mem_connectedComponentIn h1
      obtain ⟨e, he, heW, ⟨p, hp, hp0, hpf⟩, q, hq, hq0, hqf⟩ :=
        exists_capsWindow_of_planes hf hfW hi
      refine .trans _ _ _ (.rel _ _ (attach_mem_records hd hX hc he heW hp hp0 ?_ hq hq0
        (hqf ▸ ?_))) (ih (by omega) y' h2)
      · rw [hpf]
        convert hy using 4
        push_cast
        ring
      · exact_mod_cast h2
  exact key m le_rfl x (by
    rw [← hfr] at hr
    exact hr)

/-- **A handle on the component of the base point** of a handle theory. -/
theorem exists_handle {V : Type*} [AddCommGroup V] (T : HandleTheory (range b) S' S V)
    {s : Port (smoothing hb hS) (smoothing hb hS')} {W : DecoratedCobordism (range b) S' S}
    (hs : T.base ∈ component W.surface (edge hb hS hS' s)) (hd : W.dots = ∅)
    (hX : IsUnderlying hb hS hS' W.surface X) :
    ∃ N : DecoratedCobordism (range b) S' S, N.dots = ∅ ∧ T.cls N = T.handle (T.cls W) ∧
      IsUnderlying hb hS hS' N.surface (X.attach s s) := by
  obtain ⟨e, he, heW, hcaps⟩ := exists_capsWindow_edge W s
  obtain ⟨N, hN, hN1, hN2⟩ := exists_tube hd he heW
  have h1 := mem_caps_one (s := 1) (by simp)
  have h2 := mem_caps_one (s := -1) (by simp)
  refine ⟨N, hN, ?_, isUnderlying_attach N.isCobordism W.isCobordism he.isOpenEmbedding
    (interior_solidCylinder ▸ he.range_subset) hN1 heW hN2 hX h1 one_pos (hcaps _ h1) h2
    (by norm_num) (hcaps _ h2)⟩
  -- the same surface with a dot
  have hdot : ∀ q ∈ caps, ∃ W' : DecoratedCobordism (range b) S' S, W'.LooksLike e caps {q} ∧
      N.AgreeOff W' e ∧ T.cls W' = T.handle (T.cls W) := fun q hq => by
    have hx := component_edge_mem_pieces hb hS W.isCobordism s
    have h3 := subset_of_mem_pieces hx (hcaps q hq)
    let W' : DecoratedCobordism (range b) S' S := { W with
      dots := {e q}
      finite_dots := finite_singleton _
      dots_subset := singleton_subset_iff.2 ⟨h3, he.range_subset (mem_range_self q)⟩ }
    refine ⟨W', ⟨heW, Set.ext fun _ => he.injective.eq_iff⟩, ⟨hN2, ?_⟩, T.cls_eq_handle_of_base
      (W := W') (W' := W) (p := e q) rfl (by rw [hd, insert_empty_eq]) (by simp [hd]) ?_⟩
    · rw [hN, empty_sdiff, eq_comm, sdiff_eq_empty]
      exact singleton_subset_iff.2 (mem_range_self q)
    · exact component_edge_eq W.isCobordism hs ▸ hcaps q hq
  obtain ⟨W₁, h₁, a₁, c₁⟩ := hdot _ h1
  obtain ⟨W₂, h₂, a₂, c₂⟩ := hdot _ h2
  have h := T.cls_add_handle_of_neck (W := N) (W₀ := W) he one_pos (by norm_num)
    ⟨hN1, by rw [hN, preimage_empty]⟩ ⟨heW, by rw [hd, preimage_empty]⟩ h₁ h₂
    ⟨hN2, by rw [hN, hd]⟩ a₁ a₂
  rw [c₁, c₂] at h
  exact add_right_cancel h

end RefinedNotions.EmbeddedLocal
