/-
The components of an embedded surface as the pieces of an abstract one.
-/
import Canon.Khovanov.Mutation.EmbeddedType
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Pieces
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceCircles
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceType
import Canon.Lemmas.Surface.TypeGenus

/-!
# The components of an embedded surface

A cobordism in the solid cylinder has finitely many components.  Every part of the boundary that a
port stands for lies on one of them, and a component that contains no such part lies inside the
cylinder.  So the components, with their genera and numbers of dots, are the pieces of an abstract
surface whose record is the one and only record of the embedded surface.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.Pieces.AreComponents`: the pieces are the components of a surface.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_areComponents`: the components of a surface are pieces.
* `ComparisonTheorems.WehrliEmbedded.Pieces.AreComponents.isOfType`: the type of a piece.
* `ComparisonTheorems.WehrliEmbedded.Pieces.AreComponents.records_iff`: their record is the record of the
  surface.
-/

open Set Metric Topology BarNatan BarNatan.CylinderCobordism FurtherNotions

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-! ### The parts of the boundary -/

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {T T' : Set ℂ} {S D K : Set (ℂ × ℝ)}

/-- A circle of a recorded curve is a component of it. -/
theorem RecordsCurve.mem_pieces (h : RecordsCurve p T X γ) (l : X.Loop) : γ l ∈ pieces T :=
  (h.2.2.mapsTo (mem_univ l)).1

/-- A component of a recorded curve is one of the named circles or contains a boundary point. -/
theorem RecordsCurve.exists_of_mem (h : RecordsCurve p T X γ) (hT : IsSmoothing (range p) T) {z : ℂ}
    (hz : z ∈ T) : (∃ l, z ∈ γ l) ∨ ∃ i, p i ∈ connectedComponentIn T z := by
  by_cases hK : connectedComponentIn T z ⊆ ball 0 1
  · obtain ⟨l, -, hl⟩ := h.2.2.surjOn ⟨mem_image_of_mem _ hz, hK⟩
    exact Or.inl ⟨l, hl.symm ▸ mem_connectedComponentIn hz⟩
  · obtain ⟨w, hw, hw1⟩ := not_subset.1 hK
    have hwT := connectedComponentIn_subset _ _ hw
    have hws : w ∈ sphere (0 : ℂ) 1 := by
      have h1 := mem_closedBall_zero_iff.1 (hT.2.2.1 hwT)
      rw [mem_ball_zero_iff, not_lt] at hw1
      exact mem_sphere_zero_iff_norm.2 (h1.antisymm hw1)
    obtain ⟨i, rfl⟩ := hT.2.2.2.2.le ⟨hwT, hws⟩
    exact Or.inr ⟨i, hw⟩

/-- The boundary points lie on the unit circle and on the curve. -/
theorem norm_eq_one_of_isSmoothing (hT : IsSmoothing (range p) T) (i : Fin k) :
    p i ∈ T ∧ ‖p i‖ = 1 := by
  have := hT.2.2.2.2.ge (mem_range_self i)
  exact ⟨this.1, mem_sphere_zero_iff_norm.1 this.2⟩

/-- The part of the boundary that a port stands for is connected. -/
theorem isConnected_portSet (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (x : Port X Y) : IsConnected (portSet p γ γ' x) := by
  have key : ∀ {T K : Set ℂ}, K ∈ pieces T → IsConnected K := by
    rintro T _ ⟨z, hz, rfl⟩
    exact isConnected_connectedComponentIn_iff.2 hz
  rcases x with i | l | l
  · exact isConnected_singleton.prod (isConnected_Icc zero_le_one)
  · exact (key (hX.mem_pieces l)).prod isConnected_singleton
  · exact (key (hY.mem_pieces l)).prod isConnected_singleton

/-- The part of the boundary that a port stands for lies on the surface. -/
theorem portSet_subset (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hS : IsCobordism (range p) T T' S) (x : Port X Y) : portSet p γ γ' x ⊆ S := by
  obtain ⟨hT, hT', -, -, -, h0, h1, hw⟩ := hS
  rcases x with i | l | l
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain rfl : z = p i := hz
    exact (hw _ t (norm_eq_one_of_isSmoothing hT i).2).2 ⟨mem_range_self i, ht⟩
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain rfl : t = 0 := ht
    exact (h0 z).2 (subset_of_mem_pieces (hX.mem_pieces l) hz)
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain rfl : t = 1 := ht
    exact (h1 z).2 (subset_of_mem_pieces (hY.mem_pieces l) hz)

/-- The part of the boundary that a port stands for lies on the boundary of the cylinder. -/
theorem notMem_of_mem_portSet (hT : IsSmoothing (range p) T) {x : Port X Y} {q : ℂ × ℝ}
    (hq : q ∈ portSet p γ γ' x) : q ∉ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rintro ⟨h1, h2, h3⟩
  rcases x with i | l | l
  · have h4 : q.1 = p i := hq.1
    rw [h4, mem_ball_zero_iff, (norm_eq_one_of_isSmoothing hT i).2] at h1
    exact lt_irrefl _ h1
  · exact h2.ne' hq.2
  · exact h3.ne hq.2

/-- At the bottom and at the top a component of a surface contains whole components of the
curve. -/
theorem mem_of_mem_connectedComponentIn {A : Set ℂ} {t : ℝ} (hA : ∀ z ∈ A, (z, t) ∈ S)
    (hK : K ∈ pieces S) {z w : ℂ} (hz : (z, t) ∈ K) (hzA : z ∈ A)
    (hw : w ∈ connectedComponentIn A z) : (w, t) ∈ K := by
  obtain ⟨a, -, rfl⟩ := hK
  rw [connectedComponentIn_eq hz]
  have h : connectedComponentIn A z ×ˢ {t} ⊆ connectedComponentIn S (z, t) := by
    refine (isPreconnected_connectedComponentIn.prod
      isPreconnected_singleton).subset_connectedComponentIn ⟨mem_connectedComponentIn hzA, rfl⟩ ?_
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    obtain rfl : s = t := hs
    exact hA w (connectedComponentIn_subset _ _ hw)
  exact h ⟨hw, rfl⟩

/-- A component of a surface that meets the part of the boundary that a port stands for contains
it. -/
theorem portSet_subset_of_mem (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hS : IsCobordism (range p) T T' S) (hK : K ∈ pieces S) {x : Port X Y} {q : ℂ × ℝ}
    (hq : q ∈ portSet p γ γ' x) (hqK : q ∈ K) : portSet p γ γ' x ⊆ K := by
  obtain ⟨a, -, rfl⟩ := hK
  rw [connectedComponentIn_eq hqK]
  exact (isConnected_portSet hX hY x).isPreconnected.subset_connectedComponentIn hq
    (portSet_subset hX hY hS x)

/-- A component of a surface that is not inside the cylinder contains a part of the boundary that a
port stands for. -/
theorem exists_portSet_subset (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hS : IsCobordism (range p) T T' S) (hK : K ∈ pieces S)
    (h : ¬ K ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) : ∃ x : Port X Y, portSet p γ γ' x ⊆ K := by
  obtain ⟨⟨z, t⟩, hq, hqi⟩ := not_subset.1 h
  have hqS := subset_of_mem_pieces hK hq
  obtain ⟨hT, hT', -, hsub, -, h0, h1, hw⟩ := id hS
  obtain ⟨h3, h4, h5⟩ := EmbeddedCob3.mem_solidCylinder.1 (hsub hqS)
  have hline : ∀ i : Fin k, (p i, t) ∈ K → ∃ x : Port X Y, portSet p γ γ' x ⊆ K := fun i hi =>
    ⟨Sum.inl i, portSet_subset_of_mem (q := (p i, t)) hX hY hS hK ⟨rfl, h4, h5⟩ hi⟩
  by_cases hz : ‖z‖ = 1
  · obtain ⟨⟨i, rfl⟩, -⟩ := (hw z t hz).1 hqS
    exact hline i hq
  rcases h4.eq_or_lt with rfl | h4
  · have hzT : z ∈ T := (h0 z).1 hqS
    rcases hX.exists_of_mem hT hzT with ⟨l, hl⟩ | ⟨i, hi⟩
    · exact ⟨Sum.inr (Sum.inl l), portSet_subset_of_mem (q := (z, 0)) hX hY hS hK ⟨hl, rfl⟩ hq⟩
    · exact hline i (mem_of_mem_connectedComponentIn (fun z hz => (h0 z).2 hz) hK hq hzT hi)
  rcases h5.eq_or_lt with rfl | h5
  · have hzT : z ∈ T' := (h1 z).1 hqS
    rcases hY.exists_of_mem hT' hzT with ⟨l, hl⟩ | ⟨i, hi⟩
    · exact ⟨Sum.inr (Sum.inr l), portSet_subset_of_mem (q := (z, 1)) hX hY hS hK ⟨hl, rfl⟩ hq⟩
    · exact hline i (mem_of_mem_connectedComponentIn (fun z hz => (h1 z).2 hz) hK hq hzT hi)
  · exact absurd ⟨mem_ball_zero_iff.2 (h3.lt_of_ne hz), h4, h5⟩ hqi

/-! ### The components as pieces -/

/-- The pieces `P`, named by the components of the surface `S` with the dots `D`, are these
components: a port lies on the component that contains its part of the boundary, and genera and
numbers of dots are those of the components. -/
structure Pieces.AreComponents (P : Pieces X Y (pieces S)) (p : Fin k → ℂ) (γ : X.Loop → Set ℂ)
    (γ' : Y.Loop → Set ℂ) (D : Set (ℂ × ℝ)) : Prop where
  portSet_subset : ∀ x, portSet p γ γ' x ⊆ P.piece x
  hasGenusAndDots : ∀ K : pieces S, HasGenusAndDots D K (P.genus K) (P.dots K)

/-- A component of a surface is the one through a port exactly when it contains its part of the
boundary. -/
theorem Pieces.AreComponents.piece_eq_iff {P : Pieces X Y (pieces S)}
    (h : P.AreComponents p γ γ' D) (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    {x : Port X Y} {K : pieces S} : P.piece x = K ↔ portSet p γ γ' x ⊆ K := by
  refine ⟨fun e => e ▸ h.portSet_subset x, fun hK => Subtype.ext ?_⟩
  obtain ⟨q, hq⟩ := (isConnected_portSet hX hY x).nonempty
  obtain ⟨a, -, ha⟩ := K.2
  obtain ⟨b, -, hb⟩ := (P.piece x).2
  rw [← ha, ← hb]
  exact (connectedComponentIn_eq (hb.symm ▸ h.portSet_subset x hq)).trans
    (connectedComponentIn_eq (ha.symm ▸ hK hq)).symm

/-- **The components of a surface are pieces of an abstract one.** -/
theorem exists_areComponents (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hS : IsCobordism (range p) T T' S) (hD : D.Finite) :
    ∃ P : Pieces X Y (pieces S), P.AreComponents p γ γ' D := by
  have hg : ∀ K ∈ pieces S, ∃ g n, Surface.IsOfType K g n 0 := fun K hK => by
    obtain ⟨hc, hn, hK⟩ := (finite_pieces_of_isNeatSurface hS.2.2.2.2.1 hS.2.2.1 hS.2.2.2.1).2 K hK
    exact exists_isOfType_of_isNeatSurface hc hK hn
  have hpiece : ∀ x : Port X Y, ∃ K : pieces S, portSet p γ γ' x ⊆ K := fun x => by
    obtain ⟨q, hq⟩ := (isConnected_portSet hX hY x).nonempty
    have hqS := portSet_subset hX hY hS x hq
    exact ⟨⟨_, mem_image_of_mem _ hqS⟩, portSet_subset_of_mem hX hY hS (mem_image_of_mem _ hqS) hq
      (mem_connectedComponentIn hqS)⟩
  choose c hc using hpiece
  choose g n hgn using fun K : pieces S => hg K K.2
  obtain ⟨hT, hT', -, -, -, h0, h1, -⟩ := id hS
  have heq : ∀ {x y : Port X Y} {q : ℂ × ℝ}, q ∈ portSet p γ γ' x → q ∈ (c y : Set (ℂ × ℝ)) →
      c y = c x := fun {x y q} hx hy => Subtype.ext (by
    obtain ⟨a, -, ha⟩ := (c y).2
    obtain ⟨b, -, hb⟩ := (c x).2
    rw [← ha, ← hb]
    exact (connectedComponentIn_eq (ha.symm ▸ hy)).trans
      (connectedComponentIn_eq (hb.symm ▸ hc x hx)).symm)
  refine ⟨{
    piece := c
    piece_pair := fun i => heq (q := (p (X.pair i), 0)) ⟨rfl, le_rfl, zero_le_one⟩
      (mem_of_mem_connectedComponentIn (fun z hz => (h0 z).2 hz) (c _).2 (hc (Sum.inl i)
        ⟨rfl, le_rfl, zero_le_one⟩) (norm_eq_one_of_isSmoothing hT i).1 (hX.2.1 i))
    piece_pair' := fun i => heq (q := (p (Y.pair i), 1)) ⟨rfl, zero_le_one, le_rfl⟩
      (mem_of_mem_connectedComponentIn (fun z hz => (h1 z).2 hz) (c _).2 (hc (Sum.inl i)
        ⟨rfl, zero_le_one, le_rfl⟩) (norm_eq_one_of_isSmoothing hT' i).1 (hY.2.1 i))
    genus := g
    dots := fun K => (D ∩ K).ncard }, hc, fun K => ⟨⟨n K, hgn K⟩, ?_⟩⟩
  exact ((hD.inter_of_left _).cast_ncard_eq).symm

/-- **The type of a piece**: its boundary circles are those of the two smoothings through the ports
on it. -/
theorem Pieces.AreComponents.isOfType {P : Pieces X Y (pieces S)} (h : P.AreComponents p γ γ' D)
    (hp : Function.Injective p) (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hS : IsCobordism (range p) T T' S) (K : pieces S) :
    Surface.IsOfType K (P.genus K) (circleCount X Y (P.ports K)) 0 := by
  obtain ⟨hc, hn, hK⟩ := (finite_pieces_of_isNeatSurface hS.2.2.2.2.1 hS.2.2.1 hS.2.2.2.1).2 K K.2
  obtain ⟨⟨n, hn⟩, -⟩ := h.hasGenusAndDots K
  have hports : ∀ x, x ∈ P.ports K ↔ portSet p γ γ' x ⊆ K := fun x =>
    P.mem_ports.trans (h.piece_eq_iff hX hY)
  rwa [← eq_circleCount_of_isOfType hp hS hX.2.1 hY.2.1 hX.2.2 hY.2.2 K.2
    (isTopologicalManifold_of_isNeatSurface hc hK).2 (fun i => hports _) (fun l => hports _)
    (fun l => hports _) hn]

/-- The genus and the number of dots of a component are determined. -/
theorem HasGenusAndDots.unique {g g' d d' : ℕ} (h : HasGenusAndDots D K g d)
    (h' : HasGenusAndDots D K g' d') : g = g' ∧ d = d' := by
  obtain ⟨⟨n, hn⟩, hd⟩ := h
  obtain ⟨⟨n', hn'⟩, hd'⟩ := h'
  exact ⟨hn.genus_unique hn', ENat.natCast_inj.1 (hd.symm.trans hd')⟩

/-- A component lies inside the cylinder exactly when no port lies on it. -/
theorem Pieces.AreComponents.notMem_range_iff {P : Pieces X Y (pieces S)}
    (h : P.AreComponents p γ γ' D) (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hS : IsCobordism (range p) T T' S) {K : pieces S} :
    K ∉ range P.piece ↔ (K : Set (ℂ × ℝ)) ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  constructor
  · intro hK
    by_contra h1
    obtain ⟨x, hx⟩ := exists_portSet_subset hX hY hS K.2 h1
    exact hK ⟨x, (h.piece_eq_iff hX hY).2 hx⟩
  · rintro hK ⟨x, rfl⟩
    obtain ⟨q, hq⟩ := (isConnected_portSet hX hY x).nonempty
    exact notMem_of_mem_portSet hS.1 hq (hK (h.portSet_subset x hq))

/-- **The record of the components of a surface is its record.** -/
theorem Pieces.AreComponents.records [Fintype (pieces S)] {P : Pieces X Y (pieces S)}
    (h : P.AreComponents p γ γ' D) (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hS : IsCobordism (range p) T T' S) : Records p γ γ' S D P.record := by
  classical
  refine ⟨fun x => ⟨P.piece x, (P.piece x).2, h.hasGenusAndDots _, fun y => ?_⟩, fun g d => ?_⟩
  · rw [← h.piece_eq_iff hX hY]
    exact eq_comm
  · have hset : {K ∈ connectedComponentIn S '' S | K ⊆ ball 0 1 ×ˢ Ioo 0 1 ∧
        HasGenusAndDots D K g d} = Subtype.val '' (((Finset.univ.filter fun K =>
          K ∉ range P.piece).filter fun K => (g, d) = (P.genus K, P.dots K) :
          Finset (pieces S)) : Set (pieces S)) := by
      ext K
      simp only [mem_ofPred_eq, mem_image, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ,
        true_and, h.notMem_range_iff hX hY hS, Prod.mk.injEq, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · rintro ⟨hK, hi, hgd⟩
        exact ⟨hK, hi, hgd.unique (h.hasGenusAndDots ⟨K, hK⟩)⟩
      · rintro ⟨hK, hi, rfl, rfl⟩
        exact ⟨hK, hi, h.hasGenusAndDots ⟨K, hK⟩⟩
    rw [hset, Subtype.val_injective.encard_image, encard_coe_eq_coe_finsetCard, P.closed_record,
      Multiset.count_sum', Finset.card_filter]
    simp only [Multiset.count_singleton]

/-- The record of a surface with dots is unique. -/
theorem Records.unique {C C' : DottedCobordism X Y} (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (h : Records p γ γ' S D C) (h' : Records p γ γ' S D C') :
    C = C' := by
  have key : ∀ x, (∀ y, C.rel.r x y ↔ C'.rel.r x y) ∧ C.genus x = C'.genus x ∧
      C.dots x = C'.dots x := fun x => by
    obtain ⟨K, ⟨a, ha, rfl⟩, ht, hr⟩ := h.1 x
    obtain ⟨K', ⟨a', ha', rfl⟩, ht', hr'⟩ := h'.1 x
    obtain ⟨q, hq⟩ := (isConnected_portSet hX hY x).nonempty
    have e : connectedComponentIn S a = connectedComponentIn S a' :=
      (connectedComponentIn_eq ((hr x).1 (C.rel.refl x) hq)).trans
        (connectedComponentIn_eq ((hr' x).1 (C'.rel.refl x) hq)).symm
    rw [← e] at ht' hr'
    exact ⟨fun y => (hr y).trans (hr' y).symm, ht.unique ht'⟩
  exact DottedCobordism.ext' (fun x y => (key x).1 y) (fun x => (key x).2.1)
    (fun x => (key x).2.2) (Multiset.ext.2 fun ⟨g, d⟩ =>
      ENat.natCast_inj.1 ((h.2 g d).trans (h'.2 g d).symm))

/-- **A dotted cobordism records a surface exactly when it is the record of its components.** -/
theorem Pieces.AreComponents.records_iff [Fintype (pieces S)] {P : Pieces X Y (pieces S)}
    (h : P.AreComponents p γ γ' D) (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hS : IsCobordism (range p) T T' S) {C : DottedCobordism X Y} :
    Records p γ γ' S D C ↔ C = P.record :=
  ⟨fun hC => hC.unique hX hY (h.records hX hY hS), fun e => e ▸ h.records hX hY hS⟩

end ComparisonTheorems.WehrliEmbedded
