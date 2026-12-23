/-
Tests of the definition of basic claspers: the pair of pants, general properties, a flat basic
clasper, and graph claspers that are not basic.
-/
import Canon.Clasper.BasicClasper
import Canon.Lemmas.Clasper.Caterpillar
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.PairOfPants

/-!
# Tests for basic claspers

* `Clasper.GraphClasper.IsBasic.exists_pants`: the surface of a basic clasper is an embedded
  copy of the standard pair of pants `Clasper.stdPants`, the two leaves being the images of the
  two annuli and the edge the image of the band.  Hence the surface is compact and connected,
  the leaves are disjoint and each of them meets the edge; in a Hausdorff manifold the surface
  is homeomorphic to the standard pair of pants.
* A basic clasper lives in a manifold of dimension three, in its interior.
* `Clasper.GraphClasper.isBasic_iff_isConnected`: the basic claspers are the connected graph
  claspers for the empty set that have neither disk-leaves nor nodes; two leaves and one edge,
  or two leaves and no other constituents, already make a basic clasper.
* `Clasper.isBasic_flatPants`: the standard pair of pants itself is a basic clasper in `ℝ × ℂ`,
  and the two vertical lines through the centres of its leaves run through their holes.
* The empty clasper, two disjoint pairs of pants, an annulus joined to a disc, two discs joined
  by a band and the hexagonal ring are not basic.
-/

namespace Clasper

open Set
open scoped Manifold ContDiff

section Pants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

namespace GraphClasper

/-- **The surface of a basic clasper is a pair of pants.**  It is the image of the standard pair
of pants under a map which is continuous and injective on it; the two leaves are the images of
the two annuli, and every edge (there is one) is the image of the band. -/
theorem IsBasic.exists_pants {C : GraphClasper o (∅ : Set M)} (hC : C.IsBasic) :
    ∃ (Φ : ℝ × ℂ → M) (l₀ l₁ : Fin C.numLeaves), l₀ ≠ l₁ ∧ ContinuousOn Φ stdPants ∧
      InjOn Φ stdPants ∧ C.leaf l₀ = Φ '' stdAnnulus ∧
      C.leaf l₁ = Φ '' (stdFlip false '' stdAnnulus) ∧ (∀ e, C.edge e = Φ '' stdBand) ∧
      C.carrier = Φ '' stdPants :=
  C.exists_pants hC.1 hC.2.1 hC.2.2.1 hC.2.2.2

/-- The surface of a basic clasper is compact. -/
theorem IsBasic.isCompact_carrier {C : GraphClasper o (∅ : Set M)} (hC : C.IsBasic) :
    IsCompact C.carrier := by
  obtain ⟨Φ, -, -, -, hc, -, -, -, -, hcar⟩ := hC.exists_pants
  rw [hcar]
  exact isCompact_stdPants.image_of_continuousOn hc

/-- The surface of a basic clasper is connected. -/
theorem IsBasic.isConnected_carrier {C : GraphClasper o (∅ : Set M)} (hC : C.IsBasic) :
    IsConnected C.carrier := by
  obtain ⟨Φ, -, -, -, hc, -, -, -, -, hcar⟩ := hC.exists_pants
  rw [hcar]
  exact isConnected_stdPants.image _ hc

/-- The two leaves of a basic clasper are disjoint. -/
theorem IsBasic.disjoint_leaf {C : GraphClasper o (∅ : Set M)} (hC : C.IsBasic)
    {l l' : Fin C.numLeaves} (hl : l ≠ l') : Disjoint (C.leaf l) (C.leaf l') := by
  obtain ⟨Φ, l₀, l₁, hne, -, hi, h0, h1, -, -⟩ := hC.exists_pants
  have hd : Disjoint (C.leaf l₀) (C.leaf l₁) := by
    rw [h0, h1, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hpq : q = p := hi (Or.inr hq) (Or.inl (Or.inl hp)) hqp
    rw [hpq] at hq
    exact Set.disjoint_left.1 disjoint_stdAnnulus_stdFlip_image hp hq
  have h2 : Fintype.card (Fin C.numLeaves) = 2 := by rw [Fintype.card_fin]; exact hC.1
  have hl' : ∀ a : Fin C.numLeaves, a = l₀ ∨ a = l₁ := by
    intro a
    by_contra hcon
    rw [not_or] at hcon
    have h3 : ({a, l₀, l₁} : Finset (Fin C.numLeaves)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2]),
        Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    have h4 := Finset.card_le_univ ({a, l₀, l₁} : Finset (Fin C.numLeaves))
    omega
  rcases hl' l with rfl | rfl <;> rcases hl' l' with rfl | rfl
  · exact absurd rfl hl
  · exact hd
  · exact hd.symm
  · exact absurd rfl hl

/-- The edge of a basic clasper joins its two leaves: it meets each of them. -/
theorem IsBasic.leaf_inter_edge_nonempty {C : GraphClasper o (∅ : Set M)} (hC : C.IsBasic)
    (l : Fin C.numLeaves) (e : Fin C.numEdges) : (C.leaf l ∩ C.edge e).Nonempty := by
  obtain ⟨Φ, l₀, l₁, hne, -, -, h0, h1, he, -⟩ := hC.exists_pants
  have h2 : Fintype.card (Fin C.numLeaves) = 2 := by rw [Fintype.card_fin]; exact hC.1
  have hl' : l = l₀ ∨ l = l₁ := by
    by_contra hcon
    rw [not_or] at hcon
    have h3 : ({l, l₀, l₁} : Finset (Fin C.numLeaves)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2]),
        Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    have h4 := Finset.card_le_univ ({l, l₀, l₁} : Finset (Fin C.numLeaves))
    omega
  rcases hl' with rfl | rfl
  · refine ⟨Φ (0, 2), ?_, ?_⟩
    · rw [h0]
      exact mem_image_of_mem _ two_mem_stdAnnulus_inter_stdBand.1
    · rw [he]
      exact mem_image_of_mem _ two_mem_stdAnnulus_inter_stdBand.2
  · refine ⟨Φ (0, 16 / 5), ?_, ?_⟩
    · rw [h1]
      exact mem_image_of_mem _ mem_stdBand_inter_stdFlip_image.2
    · rw [he]
      exact mem_image_of_mem _ mem_stdBand_inter_stdFlip_image.1

/-- In a Hausdorff manifold the surface of a basic clasper is homeomorphic to the standard pair
of pants, a compact surface in the plane whose boundary consists of three circles. -/
theorem IsBasic.nonempty_homeomorph [T2Space M] {C : GraphClasper o (∅ : Set M)}
    (hC : C.IsBasic) : Nonempty (↥stdPants ≃ₜ ↥C.carrier) := by
  obtain ⟨Φ, -, -, -, hc, hi, -, -, -, hcar⟩ := hC.exists_pants
  have : CompactSpace ↥stdPants := isCompact_iff_compactSpace.1 isCompact_stdPants
  let f : ↥stdPants ≃ ↥(Φ '' stdPants) := Set.BijOn.equiv Φ hi.bijOn_image
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuousOn_iff_continuous_domRestrict.1 hc
  exact ⟨(hf.homeoOfEquivCompactToT2).trans (Homeomorph.setCongr hcar.symm)⟩

/-- A basic clasper lives in a manifold of dimension three. -/
theorem IsBasic.finrank_eq {C : GraphClasper o (∅ : Set M)} (hC : C.IsBasic) :
    Module.finrank ℝ E = 3 :=
  C.finrank_eq_three_of_constituent (Sum.inl ⟨0, by rw [hC.1]; norm_num⟩)

/-- The surface of a basic clasper lies in the interior of the manifold. -/
theorem IsBasic.carrier_subset_interior {C : GraphClasper o (∅ : Set M)} (hC : C.IsBasic) :
    C.carrier ⊆ I.interior M := by
  obtain ⟨ends, twist, χ, -, hint, hl, -, -, he, -⟩ := C.exists_atlas'
  have hd : IsEmpty (Fin C.numDiskLeaves) := by rw [hC.2.2.1]; infer_instance
  have hn : IsEmpty (Fin C.numNodes) := by rw [hC.2.2.2]; infer_instance
  rintro x (((hx | hx) | hx) | hx)
  · obtain ⟨l, hx⟩ := mem_iUnion.1 hx
    rw [hl] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hint (Sum.inl l) p (stdPiece_subset_chartDomain (Sum.inl l) hp)).1
  · obtain ⟨d, -⟩ := mem_iUnion.1 hx
    exact isEmptyElim d
  · obtain ⟨v, -⟩ := mem_iUnion.1 hx
    exact isEmptyElim v
  · obtain ⟨e, hx⟩ := mem_iUnion.1 hx
    have h := he (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at h
    rw [h] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hint _ p (slotRot_image_stdBand_subset_chartDomain _ hp)).1

/-- A graph clasper for the empty set with two leaves and one edge has no other constituents, so
it is a basic clasper. -/
theorem isBasic_iff_two_leaves_one_edge (C : GraphClasper o (∅ : Set M)) :
    C.IsBasic ↔ C.numLeaves = 2 ∧ C.numEdges = 1 := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨h1, h2⟩
    have := C.two_mul_numEdges_eq
    exact ⟨h1, h2, by omega, by omega⟩

/-- A graph clasper for the empty set whose constituents are exactly two leaves has exactly one
edge, so it is a basic clasper. -/
theorem isBasic_iff_two_leaves_only (C : GraphClasper o (∅ : Set M)) :
    C.IsBasic ↔ C.numLeaves = 2 ∧ C.numDiskLeaves = 0 ∧ C.numNodes = 0 := by
  constructor
  · exact fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    have := C.two_mul_numEdges_eq
    exact ⟨h1, by omega, h2, h3⟩

/-- In a Hausdorff manifold the basic claspers are the graph claspers for the empty set with
connected surface that have neither disk-leaves nor nodes. -/
theorem isBasic_iff_isConnected [T2Space M] (C : GraphClasper o (∅ : Set M)) :
    C.IsBasic ↔ IsConnected C.carrier ∧ C.numDiskLeaves = 0 ∧ C.numNodes = 0 := by
  constructor
  · exact fun h => ⟨h.isConnected_carrier, h.2.2.1, h.2.2.2⟩
  · rintro ⟨hc, hd, hn⟩
    obtain ⟨h1, h2⟩ := C.numEdges_eq_one_of_numNodes_eq_zero hc hn
    exact ⟨by omega, h2, hd, hn⟩

/-- The empty graph clasper is not a basic clasper. -/
theorem not_isBasic_empty : ¬ (GraphClasper.empty o (∅ : Set M)).IsBasic := fun h => by
  have := h.1
  simp at this

end GraphClasper

end Pants

/-! ### A flat basic clasper, and flat graph claspers that are not basic -/

/-- Example.  The flat pair of pants is a basic clasper. -/
theorem isBasic_flatPants : flatPants.IsBasic := ⟨rfl, rfl, rfl, rfl⟩

/-- Example.  The leaves of the flat basic clasper are the standard annulus and its copy centred
at `26/5`, its edge is the standard band, and its surface is the standard pair of pants.  The
two vertical lines through the centres of the leaves do not meet the surface: each of them runs
through the hole of one leaf, as the strings of a link do which the leaves of a basic clasper
encircle. -/
theorem flatPants_pieces :
    flatPants.IsBasic ∧ flatPants.leaf (0 : Fin 2) = stdAnnulus ∧
      flatPants.leaf (1 : Fin 2) = stdFlip false '' stdAnnulus ∧
      flatPants.edge (0 : Fin 1) = stdBand ∧ flatPants.carrier = stdPants ∧
      Disjoint flatPants.carrier stdLines :=
  ⟨isBasic_flatPants, flatPants_leaf_zero, flatPants_leaf_one, flatPants_edge, flatPants_carrier,
    flatPants_carrier_disjoint_stdLines⟩

/-- The empty graph clasper in `ℝ × ℂ` is not a basic clasper. -/
theorem not_isBasic_empty_flat : ¬ (GraphClasper.empty stdOr (∅ : Set (ℝ × ℂ))).IsBasic :=
  GraphClasper.not_isBasic_empty

/-- Two disjoint pairs of pants do not form a basic clasper, although they have neither
disk-leaves nor nodes. -/
theorem not_isBasic_twoPants : ¬ twoPants.IsBasic := fun h => by
  have h1 : twoPants.numLeaves = 4 := rfl
  have := h.1
  omega

/-- An annulus joined to a disc by a band, the caterpillar without nodes whose root is a leaf,
is not a basic clasper: one of its two ends is a disk-leaf. -/
theorem not_isBasic_caterpillar_leaf :
    ¬ (caterpillar 0 (nl := 1) (nr := 0) rfl).IsBasic := fun h => by
  have h1 : (caterpillar 0 (nl := 1) (nr := 0) rfl).numLeaves = 1 := rfl
  have := h.1
  omega

/-- Two discs joined by a band, the caterpillar without nodes whose root is a disk-leaf, is not
a basic clasper: it has no leaves. -/
theorem not_isBasic_caterpillar_diskLeaf :
    ¬ (caterpillar 0 (nl := 0) (nr := 1) rfl).IsBasic := fun h => by
  have h1 : (caterpillar 0 (nl := 0) (nr := 1) rfl).numLeaves = 0 := rfl
  have := h.1
  omega

/-- The hexagonal ring is not a basic clasper. -/
theorem not_isBasic_hexRing : ¬ hexRing.IsBasic := fun h => by
  have h1 : hexRing.numNodes = 6 := rfl
  have := h.2.2.2
  omega

end Clasper
