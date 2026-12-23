import Canon.Lemmas.CGP.SurgeryChart
import Canon.Lemmas.DGGPR.Bichrome.RedLinks
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence

/-!
# The edges of one colour in a surgery presentation

The edges of one colour and the coupons that they meet form a compact set, in space and in a
manifold. When the link of a surgery presentation has this colour, its components are cycles of the
presentation, and the other cycles are those of the graph in the manifold.

## Main definitions

* `DGGPR.colourPart`, `RibbonGraphB.InManifold.colourPart`: the part of a graph with one colour.

## Main results

* `DGGPR.isCompact_colourPart`
* `DGGPR.image_colourPart`: the part of the graph in the manifold.
* `DGGPR.ncard_cycles`: **the number of cycles.**
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

section Components

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The components of a union of two closed sets without common points. -/
theorem connectedComponentIn_union_of_disjoint {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  have hm := mem_connectedComponentIn (subset_union_left (t := B) hx)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hm <|
    (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn A B hA hB
      (connectedComponentIn_subset _ _) ?_).resolve_right fun h => disjoint_left.1 hd hx (h hm)
  rw [hd.inter_eq, inter_empty]

/-- The components of the image of a compact set under an injective map are the images of its
components. -/
theorem connectedComponentIn_image [T2Space Y] {S : Set X} (hS : IsCompact S) {f : X → Y}
    (hf : ContinuousOn f S) (hi : InjOn f S) {x : X} (hx : x ∈ S) :
    connectedComponentIn (f '' S) (f x) = f '' connectedComponentIn S x := by
  refine Subset.antisymm (fun y hy => ?_) (hf.image_connectedComponentIn_subset hx)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hc := hf.domRestrict
  have h := (isPreconnected_connectedComponentIn (F := f '' S) (x := f x)).preimage_of_isClosedMap
    hi.injective hc.isClosedMap ((connectedComponentIn_subset _ _).trans (range_domRestrict f S).ge)
  obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hy
  exact ⟨z, (h.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨⟨x, hx⟩, mem_connectedComponentIn (mem_image_of_mem f hx), rfl⟩
    (by rintro _ ⟨a, -, rfl⟩; exact a.2) ⟨⟨z, hz⟩, hy, rfl⟩, rfl⟩

/-- An injective map keeps the number of components of a compact set. -/
theorem ncard_image_connectedComponentIn [T2Space Y] {S : Set X} (hS : IsCompact S) {f : X → Y}
    (hf : ContinuousOn f S) (hi : InjOn f S) :
    (connectedComponentIn (f '' S) '' (f '' S)).ncard = (connectedComponentIn S '' S).ncard := by
  rw [image_image, image_congr fun x hx => connectedComponentIn_image hS hf hi hx,
    ← image_image (image f)]
  refine InjOn.ncard_image ?_
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
  exact (hi.image_eq_image_iff (connectedComponentIn_subset _ _)
    (connectedComponentIn_subset _ _)).1 h

end Components

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]

/-- The points of the edges of the colour `c` and of the coupons that they meet. -/
def DGGPR.colourPart {A B : Boundary K} (D : Diagram A B) (c : K) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ z ∈ D.figure.1, z.2.2.2 = c ∧
    (z.1 = p ∨ ∃ w ∈ D.figure.2, z.1 ∈ range w.1 ∧ p ∈ range w.1)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The points of the edges of the colour `c` and of the coupons that they meet. -/
def RibbonGraphB.InManifold.colourPart (T : InManifold K o) (c : K) : Set M :=
  {p | ∃ z ∈ T.figure.1, z.2.2.2 = c ∧
    (z.1 = p ∨ ∃ w ∈ T.figure.2, z.1 ∈ range w.1 ∧ p ∈ range w.1)}

namespace DGGPR

section Pieces

variable {A B : Boundary K} (D : Diagram A B)

/-- The points of an edge and of the coupons that it meets. -/
def edgePiece (r : Fin D.graph.ribbons) : Set (ℝ × ℝ × ℝ) :=
  D.strand r '' Icc 0 1 ∪ ⋃ a : {a // (D.strand r '' Icc 0 1 ∩ D.plaque a '' unitSquare).Nonempty},
    D.plaque a '' unitSquare

theorem isCompact_edgePiece (r : Fin D.graph.ribbons) : IsCompact (edgePiece D r) :=
  (isCompact_Icc.image (D.strand_contDiff r).continuous).union
    (isCompact_iUnion fun a => (isCompact_Icc.prod isCompact_Icc).image
      (D.plaque_contDiff a).continuous)

/-- The edges of a colour one by one. -/
theorem colourPart_eq_iUnion (c : K) :
    colourPart D c = ⋃ r : {r // D.colouring.ribbon r = c}, edgePiece D r := by
  ext p
  simp only [edgePiece, mem_iUnion, mem_union]
  constructor
  · rintro ⟨_, ⟨r, s, hs, a₁, -, a₂, -, a₃, rfl⟩, hr, rfl | ⟨_, ⟨a, rfl⟩, ⟨q, hq⟩, q', rfl⟩⟩
    · exact ⟨⟨r, hr⟩, .inl ⟨s, hs, rfl⟩⟩
    · exact ⟨⟨r, hr⟩, .inr ⟨⟨a, _, ⟨s, hs, rfl⟩, q, q.2, hq⟩, q', q'.2, rfl⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs, rfl⟩ | ⟨⟨a, _, ⟨s, hs, rfl⟩, q, hq, e⟩, q', hq', rfl⟩⟩
    · exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hr, .inl rfl⟩
    · exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hr,
        .inr ⟨_, ⟨a, rfl⟩, ⟨⟨q, hq⟩, e⟩, ⟨q', hq'⟩, rfl⟩⟩

/-- The part of a diagram with one colour is compact. -/
theorem isCompact_colourPart (c : K) : IsCompact (colourPart D c) := by
  rw [colourPart_eq_iUnion]
  exact isCompact_iUnion fun r => isCompact_edgePiece D r

end Pieces

variable {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : Diagram (Boundary.empty : Boundary K) Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}
  {T : InManifold K o} (h : CGP.IsSurgeryPresentation Tb φ G κ T)

/-- The points outside some closed edges. -/
abbrev outside (G : Diagram (Boundary.empty : Boundary K) Boundary.empty)
    (κ : Fin n → Fin G.graph.ribbons) : Set (ℝ × ℝ × ℝ) :=
  {p | ∀ j s, p ≠ G.strand (κ j) s}

include h

/-- A point outside the link lies in the complement of the link. -/
theorem sphereChart_mem_complement {p : ℝ × ℝ × ℝ} (hp : p ∈ outside G κ) :
    CGP.sphereChart p ∈ L.complement :=
  CGP.sphereChart_mem_complement_of_forall_ne (fun j => (h.2.2.1 j).2.2) hp

/-- The surgery is injective outside the link. -/
theorem injOn_outside : InjOn (φ ∘ CGP.sphereChart) (outside G κ) :=
  h.1.injOn.comp CGP.sphereChart_injective.injOn fun _ => sphereChart_mem_complement h

/-- The surgery is continuous outside the link. -/
theorem continuousOn_outside : ContinuousOn (φ ∘ CGP.sphereChart) (outside G κ) := fun _ hp =>
  (CGP.contMDiffAt_comp_sphereChart h.1
    (sphereChart_mem_complement h hp)).1.continuousAt.continuousWithinAt

/-- The coupons are outside the link. -/
theorem range_subset_outside {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow K} (hw : w ∈ G.figure.2) :
    range w.1 ⊆ outside G κ := by
  obtain ⟨a, rfl⟩ := hw
  rintro _ ⟨q, rfl⟩ j s e
  obtain ⟨s', hs', e'⟩ := exists_mem_Icc_of_annular G (h.2.2.1 j).1 s
  obtain ⟨e', top', hb, -⟩ := G.strand_plaque (κ j) a s' q hs' q.2 (e'.trans e.symm)
  exact Bool.false_ne_true ((G.annular_eq_false_of_mem_legs hb).symm.trans (h.2.2.1 j).1)

/-- The other edges, with their coupons, are outside the link. -/
theorem edgePiece_subset_outside {r : Fin G.graph.ribbons} (hr : ∀ j, κ j ≠ r) :
    edgePiece G r ⊆ outside G κ := by
  rintro _ (⟨s, hs, rfl⟩ | hp)
  · intro j s' e
    obtain ⟨s'', hs'', e'⟩ := exists_mem_Icc_of_annular G (h.2.2.1 j).1 s'
    exact hr j (G.strand_injective _ _ _ _ hs'' hs (e'.trans e.symm)).1
  · obtain ⟨⟨a, -⟩, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact range_subset_outside h ⟨a, rfl⟩ ⟨⟨q, hq⟩, rfl⟩

/-- **The part of a colour in a surgery presentation**, outside the link, is that of the graph in
the manifold. -/
theorem image_colourPart (c : K) :
    (φ ∘ CGP.sphereChart) '' (colourPart G c ∩ outside G κ) = T.colourPart c := by
  rw [InManifold.colourPart, h.2.2.2]
  ext p
  constructor
  · rintro ⟨_, ⟨⟨_, ⟨r, s, hs, a₁, h₁, a₂, h₂, a₃, rfl⟩, hc, hp⟩, ho⟩, rfl⟩
    have hr : ∀ j, κ j ≠ r := fun j hj => by
      subst hj
      rcases hp with rfl | ⟨w, hw, hz, -⟩
      · exact ho j s rfl
      · exact range_subset_outside h hw hz j s rfl
    have hz := edgePiece_subset_outside h hr (.inl ⟨s, hs, rfl⟩)
    rcases hp with rfl | ⟨w, hw, ⟨q₀, hq₀⟩, q, rfl⟩
    · exact ⟨_, ⟨_, ⟨⟨r, s, hs, a₁, h₁, a₂, h₂, a₃, rfl⟩, hz⟩, rfl⟩, hc, .inl rfl⟩
    · exact ⟨_, ⟨_, ⟨⟨r, s, hs, a₁, h₁, a₂, h₂, a₃, rfl⟩, hz⟩, rfl⟩, hc,
        .inr ⟨((φ ∘ CGP.sphereChart) ∘ w.1, w.2), ⟨w, hw, rfl, IsSameCoupon.refl _⟩,
          ⟨q₀, congrArg (φ ∘ CGP.sphereChart) hq₀⟩, ⟨q, rfl⟩⟩⟩
  · rintro ⟨_, ⟨z, ⟨hz, ho⟩, rfl⟩, hc, rfl | ⟨w, ⟨w₀, hw₀, -, hs⟩, hzw, hp⟩⟩
    · exact ⟨z.1, ⟨⟨z, hz, hc, .inl rfl⟩, ho⟩, rfl⟩
    · rw [hs.range_eq] at hzw hp
      obtain ⟨q, hq⟩ := hzw
      obtain ⟨q', rfl⟩ := hp
      exact ⟨_, ⟨⟨z, hz, hc, .inr ⟨w₀, hw₀, ⟨q, injOn_outside h
        (range_subset_outside h hw₀ ⟨q, rfl⟩) ho hq⟩, q', rfl⟩⟩,
          range_subset_outside h hw₀ ⟨q', rfl⟩⟩, rfl⟩

/-- **The number of cycles.** When the link has the colour `c`, its components are cycles of this
colour of the presentation, and the other ones are those of the graph in the manifold. -/
theorem ncard_cycles {c : K} (hκ : ∀ j, G.colouring.ribbon (κ j) = c)
    (hfin : (connectedComponentIn (colourPart G c) '' colourPart G c).Finite) :
    (connectedComponentIn (colourPart G c) '' colourPart G c).ncard =
      n + (connectedComponentIn (T.colourPart c) '' T.colourPart c).ncard := by
  have := h.1.1
  let A : Fin n → Set (ℝ × ℝ × ℝ) := fun j => G.strand (κ j) '' Icc 0 1
  let R : Set (ℝ × ℝ × ℝ) := colourPart G c ∩ outside G κ
  have hA : ∀ j, _root_.IsConnected (A j) := fun j =>
    (isConnected_Icc zero_le_one).image _ (G.strand_contDiff _).continuous.continuousOn
  have hAc : ∀ j, IsClosed (A j) := fun j =>
    (isCompact_Icc.image (G.strand_contDiff _).continuous).isClosed
  have hAd : ∀ j l p, p ∈ A j → p ∈ A l → j = l := by
    rintro j l _ ⟨s, hs, rfl⟩ ⟨s', hs', e⟩
    exact h.2.1 (G.strand_injective _ _ s' s hs' hs e).1.symm
  have hAR : colourPart G c = (⋃ j, A j) ∪ R := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset (iUnion_subset fun j => ?_)
      inter_subset_left)
    · by_cases ho : p ∈ outside G κ
      · exact .inr ⟨hp, ho⟩
      · obtain ⟨j, s, rfl⟩ : ∃ j s, p = G.strand (κ j) s := by simpa using ho
        exact .inl (mem_iUnion.2 ⟨j, exists_mem_Icc_of_annular G (h.2.2.1 j).1 s⟩)
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, ⟨κ j, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hκ j, .inl rfl⟩
  have hd : Disjoint (⋃ j, A j) R := disjoint_left.2 fun p hp hR => by
    obtain ⟨j, s, -, rfl⟩ := mem_iUnion.1 hp
    exact hR.2 j s rfl
  have hR : IsCompact R := by
    have e : R = ⋃ r : {r // G.colouring.ribbon r = c ∧ ∀ j, κ j ≠ r}, edgePiece G r := by
      ext p
      rw [show R = colourPart G c ∩ outside G κ from rfl, colourPart_eq_iUnion, mem_inter_iff,
        mem_iUnion, mem_iUnion]
      constructor
      · rintro ⟨⟨⟨r, hr⟩, hp⟩, ho⟩
        refine ⟨⟨r, hr, fun j hj => ?_⟩, hp⟩
        subst hj
        rcases hp with ⟨s, -, rfl⟩ | hp
        · exact ho j s rfl
        · obtain ⟨⟨a, _, ⟨s, -, rfl⟩, q, hq, e⟩, -⟩ := mem_iUnion.1 hp
          exact range_subset_outside h ⟨a, rfl⟩ ⟨⟨q, hq⟩, e⟩ j s rfl
      · exact fun ⟨⟨r, hr, hj⟩, hp⟩ => ⟨⟨⟨r, hr⟩, hp⟩, edgePiece_subset_outside h hj hp⟩
    rw [e]
    exact isCompact_iUnion fun r => isCompact_edgePiece G r
  have hcomp : connectedComponentIn (colourPart G c) '' colourPart G c =
      range A ∪ connectedComponentIn R '' R := by
    rw [hAR, image_union]
    congr 1
    · rw [image_congr fun p hp => connectedComponentIn_union_of_disjoint
        (isClosed_iUnion_of_finite hAc) hR.isClosed hd hp]
      ext Z
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        exact ⟨j, (connectedComponentIn_iUnion hA hAc hAd hj).symm⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨p, hp⟩ := (hA j).nonempty
        exact ⟨p, mem_iUnion.2 ⟨j, hp⟩,
          connectedComponentIn_iUnion hA hAc hAd hp⟩
    · rw [union_comm]
      exact image_congr fun p hp => connectedComponentIn_union_of_disjoint hR.isClosed
        (isClosed_iUnion_of_finite hAc) hd.symm hp
  rw [hcomp] at hfin ⊢
  rw [ncard_union_eq ?_ (hfin.subset subset_union_left) (hfin.subset subset_union_right),
    ← image_colourPart h c, ncard_image_connectedComponentIn hR
      ((continuousOn_outside h).mono inter_subset_right)
      ((injOn_outside h).mono inter_subset_right)]
  · congr 1
    rw [← image_univ, InjOn.ncard_image, ncard_univ, Nat.card_fin]
    intro j _ l _ e
    obtain ⟨p, hp⟩ := (hA j).nonempty
    exact hAd j l p hp ((congrArg (p ∈ ·) e).mp hp)
  · rw [disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨p, hp, e⟩
    exact disjoint_left.1 hd (mem_iUnion.2 ⟨j, e ▸ mem_connectedComponentIn hp⟩) hp

end DGGPR

end
