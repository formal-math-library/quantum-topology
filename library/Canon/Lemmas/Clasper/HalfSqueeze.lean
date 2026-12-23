/-
The two squeezing maps of a thickened surface, and the claspers for a string link squeezed into
the lower and into the upper half of a composite.
-/
import Canon.Clasper.Boxed
import Canon.Clasper.StringLink
import Canon.Lemmas.Clasper.CylinderEdge
import Canon.Lemmas.Clasper.SweptLink
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Clasper.BoxExample
import Canon.Lemmas.Surface.DiscBoundaryArcs

/-!
# Squeezed claspers

The maps `(y, t) ↦ (y, t / 2)` and `(y, t) ↦ (y, 1/2 + t / 2)` of a thickened surface
`S × [0, 1]` are smooth embeddings which preserve a product orientation and which carry the
interior into the interior.  A clasper for a string link `γ` is therefore carried by the first
map onto a clasper for every composite `γ γ'`, and by the second onto a clasper for every
composite `γ' γ`.

## Main definitions

* `Clasper.halfMap a`: the map `(y, t) ↦ (y, a + t / 2)` for `a` in `[0, 1/2]`; the two squeezing
  maps are `halfMap 0` and `halfMap (1/2)`.
* `Clasper.BoxedClasper.squeeze`: the image of a clasper under a squeezing map.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The squeezing maps -/

section Maps

/-- The real function `r ↦ a + r / 2`. -/
def halfReal (a r : ℝ) : ℝ := a + r / 2

theorem contDiff_halfReal (a : ℝ) : ContDiff ℝ ∞ (halfReal a) :=
  contDiff_const.add (contDiff_id.div_const 2)

theorem hasDerivAt_halfReal (a r : ℝ) : HasDerivAt (halfReal a) (1 / 2) r := by
  have h : HasDerivAt (fun x : ℝ => a + x / 2) (1 / 2) r :=
    ((hasDerivAt_id' r).div_const 2).const_add a
  exact h

theorem halfReal_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    halfReal a r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ha
  obtain ⟨h2, h3⟩ := hr
  constructor <;> unfold halfReal <;> linarith

/-- The map `t ↦ a + t / 2` of the interval `[0, 1]` into itself, for `a` in `[0, 1/2]`. -/
def halfLevel (a : ℝ) (t : unitInterval) : unitInterval :=
  projIcc (0 : ℝ) 1 zero_le_one (halfReal a t)

theorem coe_halfLevel {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (t : unitInterval) :
    (halfLevel a t : ℝ) = a + (t : ℝ) / 2 :=
  coe_projIcc_of_mem (halfReal_mem ha t.2)

/-- The map `t ↦ a + t / 2` of the interval is smooth. -/
theorem contMDiff_halfLevel {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLevel a) :=
  (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
    ((contDiff_halfReal a).contMDiff.comp contMDiff_subtypeVal_Icc)
    (fun t => halfReal_mem ha t.2)

theorem injective_halfLevel {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    Function.Injective (halfLevel a) := fun s t h => by
  have h1 := congrArg (Subtype.val : unitInterval → ℝ) h
  rw [coe_halfLevel ha, coe_halfLevel ha] at h1
  exact Subtype.ext (by linarith)

/-- The map `t ↦ a + t / 2` of the interval is a topological embedding. -/
theorem isEmbedding_halfLevel {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    Topology.IsEmbedding (halfLevel a) :=
  ((contMDiff_halfLevel ha).continuous.isClosedEmbedding (injective_halfLevel ha)).isEmbedding

/-- The map `t ↦ a + t / 2` carries the open interval into the open interval. -/
theorem halfLevel_mem_interior {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) {t : unitInterval}
    (ht : t ∈ (𝓡∂ 1).interior unitInterval) :
    halfLevel a t ∈ (𝓡∂ 1).interior unitInterval := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_unitInterval_iff] at ht ⊢
  rw [coe_halfLevel ha]
  obtain ⟨h0, h1⟩ := ha
  have h2 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht (Or.inl h.symm)
  have h3 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Or.inr h)
  rintro (h | h) <;> linarith

/-- The map `t ↦ a + t / 2` preserves the orientation of the interval at the points of the open
interval. -/
theorem preservesAt_halfLevel {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) {t : unitInterval}
    (ht : t ∈ (𝓡∂ 1).interior unitInterval) :
    (Manifold.Orientation.icc 0 1).PreservesAt (Manifold.Orientation.icc 0 1) (halfLevel a) t := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_unitInterval_iff] at ht
  have h2 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht (Or.inl h.symm)
  have h3 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Or.inr h)
  have hpos : 0 < halfReal a t := by unfold halfReal; linarith [ha.1]
  have hlt : halfReal a t < 1 := by unfold halfReal; linarith [ha.2]
  have p1 := Manifold.Orientation.preservesAt_subtypeVal_icc h3
  have p2 : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation (halfReal a) (t : ℝ) :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hasDerivAt_halfReal a t)
      (by norm_num) _
  have p3 := Manifold.Orientation.preservesAt_projIcc hpos hlt
  have d1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (halfReal a) (t : ℝ) :=
    (contDiff_halfReal a).contMDiff.mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (halfReal a t) :=
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞) _ ⟨hpos.le, hlt.le⟩).contMDiffAt
      (Icc_mem_nhds hpos hlt)).mdifferentiableAt (by simp)
  have p12 := Manifold.Orientation.PreservesAt.comp p2 p1 d2 d1
  exact Manifold.Orientation.PreservesAt.comp (f := halfReal a ∘ Subtype.val) p3 p12 d3
    (d2.comp t d1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The map `(y, t) ↦ (y, a + t / 2)` of the thickened space `S × [0, 1]`, for `a` in
`[0, 1/2]`. -/
def halfMap {S : Type*} (a : ℝ) (p : S × unitInterval) : S × unitInterval :=
  (p.1, halfLevel a p.2)

theorem zero_mem_Icc_half : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩

theorem half_mem_Icc_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩

/-- The squeezing map onto the lower half is `(y, t) ↦ (y, 0 + t / 2)`. -/
theorem lowerHalf_eq_halfMap {S : Type*} : (lowerHalf : S × unitInterval → _) = halfMap 0 := by
  funext p
  refine Prod.ext rfl (Subtype.ext ?_)
  show (p.2 : ℝ) / 2 = (halfLevel 0 p.2 : ℝ)
  rw [coe_halfLevel zero_mem_Icc_half, zero_add]

/-- The squeezing map onto the upper half is `(y, t) ↦ (y, 1/2 + t / 2)`. -/
theorem upperHalf_eq_halfMap {S : Type*} :
    (upperHalf : S × unitInterval → _) = halfMap (1 / 2) := by
  funext p
  refine Prod.ext rfl (Subtype.ext ?_)
  show 1 / 2 + (p.2 : ℝ) / 2 = (halfLevel (1 / 2) p.2 : ℝ)
  rw [coe_halfLevel half_mem_Icc_half]

/-- The map `(y, t) ↦ (y, a + t / 2)` is smooth. -/
theorem contMDiff_halfMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    ContMDiff (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (halfMap (S := S) a) :=
  contMDiff_fst.prodMk ((contMDiff_halfLevel ha).comp contMDiff_snd)

/-- The map `(y, t) ↦ (y, a + t / 2)` is injective. -/
theorem injective_halfMap {S : Type*} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    Function.Injective (halfMap (S := S) a) := fun p q h => by
  have h1 : (halfMap a p).1 = (halfMap a q).1 := congrArg Prod.fst h
  have h2 : (halfMap a p).2 = (halfMap a q).2 := congrArg Prod.snd h
  exact Prod.ext h1 (injective_halfLevel ha h2)

/-- The map `(y, t) ↦ (y, a + t / 2)` is a topological embedding. -/
theorem isEmbedding_halfMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    Topology.IsEmbedding (halfMap (S := S) a) :=
  Topology.IsEmbedding.id.prodMap (isEmbedding_halfLevel ha)

/-- The map `(y, t) ↦ (y, a + t / 2)` carries the interior of the thickened space into the
interior. -/
theorem halfMap_mem_interior {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) {p : S × unitInterval}
    (hp : p ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval)) :
    halfMap a p ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval) := by
  rw [ModelWithCorners.interior_prod] at hp ⊢
  exact ⟨hp.1, halfLevel_mem_interior ha hp.2⟩

/-- The height of the image of a point `(y, t)` is `a + t / 2`. -/
theorem coe_snd_halfMap {S : Type*} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (p : S × unitInterval) : ((halfMap a p).2 : ℝ) = a + (p.2 : ℝ) / 2 :=
  coe_halfLevel ha p.2

variable [FiniteDimensional ℝ E] [IsManifold I 1 S]

/-- The map `(y, t) ↦ (y, a + t / 2)` preserves a product orientation of the thickened space at
the points of the interior. -/
theorem preservesAt_halfMap (o : Manifold.Orientation I S) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (1 / 2)) {p : S × unitInterval}
    (hp : p ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval)) :
    (o.prod (Manifold.Orientation.icc 0 1)).PreservesAt (o.prod (Manifold.Orientation.icc 0 1))
      (halfMap a) p := by
  rw [ModelWithCorners.interior_prod] at hp
  exact Manifold.Orientation.PreservesAt.prodMap (f := id) (g := halfLevel a)
    (Manifold.Orientation.preservesAt_id o p.1) (preservesAt_halfLevel ha hp.2)
    mdifferentiableAt_id ((contMDiff_halfLevel ha).mdifferentiableAt (by simp))

end Maps

/-! ### The composite of two string links in the two halves -/

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n → S}

/-- A point of the interior of the thickened space has a height strictly between `0` and
`1`. -/
theorem snd_mem_Ioo_of_mem_interior {p : S × unitInterval}
    (hp : p ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval)) : (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [ModelWithCorners.interior_prod] at hp
  have ht := hp.2
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_unitInterval_iff] at ht
  exact ⟨lt_of_le_of_ne p.2.2.1 fun h => ht (Or.inl h.symm),
    lt_of_le_of_ne p.2.2.2 fun h => ht (Or.inr h)⟩

/-- The first squeezing map pulls a composite of two string links back to the first factor, at
the points below the top level. -/
theorem lowerHalf_mem_carrier_iff {γ γ' δ : StringLink I x} (hc : IsComposition γ γ' δ)
    {p : S × unitInterval} (hp : (p.2 : ℝ) < 1) :
    lowerHalf p ∈ δ.carrier ↔ p ∈ γ.carrier := by
  rw [Link.mem_carrier, Link.mem_carrier]
  constructor
  · rintro (⟨i, t, ht⟩ | ⟨j, -⟩)
    · have hmem : lowerHalf p ∈ range (δ.arc i) := ⟨t, ht⟩
      rw [hc i] at hmem
      rcases hmem with ⟨q, ⟨s, rfl⟩, hq⟩ | ⟨q, -, hq⟩
      · rw [lowerHalf_eq_halfMap] at hq
        exact Or.inl ⟨i, s, injective_halfMap zero_mem_Icc_half hq⟩
      · exfalso
        have h2 : ((upperHalf q).2 : ℝ) = ((lowerHalf p).2 : ℝ) := by rw [hq]
        have h3 : ((upperHalf q).2 : ℝ) = 1 / 2 + (q.2 : ℝ) / 2 := rfl
        have h4 : ((lowerHalf p).2 : ℝ) = (p.2 : ℝ) / 2 := rfl
        linarith [q.2.2.1]
    · exact j.elim0
  · rintro (⟨i, t, ht⟩ | ⟨j, -⟩)
    · have hmem : lowerHalf p ∈ range (δ.arc i) := by
        rw [hc i]
        exact Or.inl ⟨p, ⟨t, ht⟩, rfl⟩
      obtain ⟨t', ht'⟩ := hmem
      exact Or.inl ⟨i, t', ht'⟩
    · exact j.elim0

/-- The second squeezing map pulls a composite of two string links back to the second factor,
at the points above the bottom level. -/
theorem upperHalf_mem_carrier_iff {γ γ' δ : StringLink I x} (hc : IsComposition γ γ' δ)
    {p : S × unitInterval} (hp : 0 < (p.2 : ℝ)) :
    upperHalf p ∈ δ.carrier ↔ p ∈ γ'.carrier := by
  rw [Link.mem_carrier, Link.mem_carrier]
  constructor
  · rintro (⟨i, t, ht⟩ | ⟨j, -⟩)
    · have hmem : upperHalf p ∈ range (δ.arc i) := ⟨t, ht⟩
      rw [hc i] at hmem
      rcases hmem with ⟨q, -, hq⟩ | ⟨q, ⟨s, rfl⟩, hq⟩
      · exfalso
        have h2 : ((lowerHalf q).2 : ℝ) = ((upperHalf p).2 : ℝ) := by rw [hq]
        have h3 : ((upperHalf p).2 : ℝ) = 1 / 2 + (p.2 : ℝ) / 2 := rfl
        have h4 : ((lowerHalf q).2 : ℝ) = (q.2 : ℝ) / 2 := rfl
        linarith [q.2.2.2]
      · rw [upperHalf_eq_halfMap] at hq
        exact Or.inl ⟨i, s, injective_halfMap half_mem_Icc_half hq⟩
    · exact j.elim0
  · rintro (⟨i, t, ht⟩ | ⟨j, -⟩)
    · have hmem : upperHalf p ∈ range (δ.arc i) := by
        rw [hc i]
        exact Or.inr ⟨p, ⟨t, ht⟩, rfl⟩
      obtain ⟨t', ht'⟩ := hmem
      exact Or.inl ⟨i, t', ht'⟩
    · exact j.elim0

end Carrier

/-! ### Squeezed claspers -/

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] {oS : Manifold.Orientation I S}
  {γ γ₁ : Set (S × unitInterval)}

/-- The image of a clasper for `γ` in a thickened surface with a product orientation under the
map `(y, t) ↦ (y, a + t / 2)`: a clasper for every set `γ₁` which the map pulls back to `γ` on
the interior.  Its pieces, boxes and output ends are the images of those of the clasper, with
the same numbering. -/
def BoxedClasper.squeeze (G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (hγ : ∀ p ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval), (halfMap a p ∈ γ₁ ↔ p ∈ γ)) :
    BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ₁ where
  numLeaves := G.numLeaves
  numDiskLeaves := G.numDiskLeaves
  numNodes := G.numNodes
  numEdges := G.numEdges
  leaf l := halfMap a '' G.leaf l
  diskLeaf d := halfMap a '' G.diskLeaf d
  node v := halfMap a '' G.node v
  edge e := halfMap a '' G.edge e
  exists_atlas' := by
    obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
    exact ⟨ends, twist, fun c => halfMap a ∘ χ c, hχ.mapOn
      (V := (I.prod (𝓡∂ 1)).interior (S × unitInterval)) (fun c p hp => (hχ.2.1 c p hp).1)
      (fun p _ => (contMDiff_halfMap ha).contMDiffAt) (injective_halfMap ha).injOn
      (fun p hp => preservesAt_halfMap oS ha hp) (fun p hp => halfMap_mem_interior ha hp) hγ⟩
  boxes := G.boxes
  outputEnd v := halfMap a '' G.outputEnd v
  outputEnd_mem v := by
    obtain ⟨e, y, hy, hA⟩ := G.outputEnd_mem v
    refine ⟨e, halfMap a y, ⟨mem_image_of_mem _ hy.1, mem_image_of_mem _ hy.2⟩, ?_⟩
    show halfMap a '' G.outputEnd v =
      connectedComponentIn (halfMap a '' G.edge e ∩ halfMap a '' G.node v) (halfMap a y)
    rw [hA, ← image_inter (injective_halfMap ha)]
    exact Surface.DiscBoundary.image_connectedComponentIn_of_isEmbedding
      (isEmbedding_halfMap ha) hy

variable (G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ) {a : ℝ}
  (ha : a ∈ Icc (0 : ℝ) (1 / 2))
  (hγ : ∀ p ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval), (halfMap a p ∈ γ₁ ↔ p ∈ γ))

/-- The surface of a squeezed clasper is the image of the surface of the clasper. -/
theorem BoxedClasper.carrier_squeeze :
    (G.squeeze ha hγ).carrier = halfMap a '' G.carrier := by
  simp only [GraphClasper.carrier, image_union, image_iUnion]
  rfl

/-- The pieces of a squeezed clasper are the images of the pieces of the clasper: the leaves,
the disk-leaves, the nodes, the edges, and the boxes with their output ends. -/
theorem BoxedClasper.squeeze_pieces :
    Set.image (halfMap a) '' Set.range G.leaf = Set.range (G.squeeze ha hγ).leaf ∧
    Set.image (halfMap a) '' Set.range G.diskLeaf = Set.range (G.squeeze ha hγ).diskLeaf ∧
    Set.image (halfMap a) '' (G.node '' G.boxesᶜ) =
      (G.squeeze ha hγ).node '' (G.squeeze ha hγ).boxesᶜ ∧
    Set.image (halfMap a) '' Set.range G.edge = Set.range (G.squeeze ha hγ).edge ∧
    Prod.map (Set.image (halfMap a)) (Set.image (halfMap a)) ''
        Set.range (fun v : G.boxes => (G.node v, G.outputEnd v)) =
      Set.range fun v : (G.squeeze ha hγ).boxes =>
        ((G.squeeze ha hγ).node v, (G.squeeze ha hγ).outputEnd v) :=
  ⟨(range_comp _ _).symm, (range_comp _ _).symm, image_image _ _ _, (range_comp _ _).symm,
    (range_comp _ _).symm⟩

/-- A squeezed simple clasper is simple for the set which the squeezing map pulls back. -/
theorem BoxedClasper.isSimple_squeeze (h : G.toGraphClasper.IsSimple) :
    (G.squeeze ha hγ).toGraphClasper.IsSimple := by
  show ∀ d : Fin G.numDiskLeaves, ∃ y, halfMap a '' G.diskLeaf d ∩ γ₁ = {y}
  intro d
  obtain ⟨y, hy⟩ := h d
  obtain ⟨ends, twist, χ, -, hint, -, hd, -⟩ := G.exists_atlas'
  have hD : ∀ p ∈ G.diskLeaf d, p ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval) := by
    intro p hp
    rw [hd] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (hint (Sum.inr (Sum.inl d)) q (stdDisc_subset_diskLeafDomain hq)).1
  refine ⟨halfMap a y, ?_⟩
  have hcap : halfMap a '' G.diskLeaf d ∩ γ₁ = halfMap a '' (G.diskLeaf d ∩ γ) := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, (hγ p (hD p hp)).1 hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpγ⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (hγ p (hD p hp)).2 hpγ⟩
  rw [hcap, hy, image_singleton]

end Squeeze

/-! ### The two halves -/

section Halves

/-- The images of a nonempty set below the top level under the two squeezing maps are
different. -/
theorem lowerHalf_image_ne_upperHalf_image {X : Type*} {C : Set (X × unitInterval)}
    (hC : C.Nonempty) (h1 : ∀ p ∈ C, (p.2 : ℝ) < 1) : lowerHalf '' C ≠ upperHalf '' C := by
  obtain ⟨p, hp⟩ := hC
  intro h
  have hmem : lowerHalf p ∈ upperHalf '' C := h ▸ mem_image_of_mem _ hp
  obtain ⟨q, -, hq⟩ := hmem
  have h2 : ((upperHalf q).2 : ℝ) = ((lowerHalf p).2 : ℝ) := by rw [hq]
  have h3 : ((upperHalf q).2 : ℝ) = 1 / 2 + (q.2 : ℝ) / 2 := rfl
  have h4 : ((lowerHalf p).2 : ℝ) = (p.2 : ℝ) / 2 := rfl
  linarith [q.2.2.1, h1 p hp]

/-- The image of a set below the top level under the squeezing map onto the lower half does not
meet the upper half. -/
theorem disjoint_lowerHalf_image_upperHalf_image {X : Type*} {A B : Set (X × unitInterval)}
    (hA : ∀ p ∈ A, (p.2 : ℝ) < 1) : Disjoint (lowerHalf '' A) (upperHalf '' B) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, -, hq⟩
  have h2 : ((upperHalf q).2 : ℝ) = ((lowerHalf p).2 : ℝ) := by rw [hq]
  have h3 : ((upperHalf q).2 : ℝ) = 1 / 2 + (q.2 : ℝ) / 2 := rfl
  have h4 : ((lowerHalf p).2 : ℝ) = (p.2 : ℝ) / 2 := rfl
  linarith [q.2.2.1, hA p hp]

end Halves

/-! ### Claspers for a composite of string links -/

section Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] {oS : Manifold.Orientation I S} {n : ℕ} {x : Fin n → S}
  {γ γ' δ : StringLink I x}

/-- The image of a clasper for the first factor of a composite of string links under the
squeezing map onto the lower half, a clasper for the composite. -/
def BoxedClasper.squeezeLower (hc : IsComposition γ γ' δ)
    (G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ.carrier) :
    BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) δ.carrier :=
  G.squeeze zero_mem_Icc_half fun p hp => by
    rw [← lowerHalf_eq_halfMap]
    exact lowerHalf_mem_carrier_iff hc (snd_mem_Ioo_of_mem_interior hp).2

/-- The image of a clasper for the second factor of a composite of string links under the
squeezing map onto the upper half, a clasper for the composite. -/
def BoxedClasper.squeezeUpper (hc : IsComposition γ γ' δ)
    (G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ'.carrier) :
    BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) δ.carrier :=
  G.squeeze half_mem_Icc_half fun p hp => by
    rw [← upperHalf_eq_halfMap]
    exact upperHalf_mem_carrier_iff hc (snd_mem_Ioo_of_mem_interior hp).1

variable (hc : IsComposition γ γ' δ)

/-- The surface of the clasper squeezed into the lower half. -/
theorem BoxedClasper.carrier_squeezeLower
    (G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ.carrier) :
    (G.squeezeLower hc).carrier = lowerHalf '' G.carrier := by
  rw [lowerHalf_eq_halfMap]
  exact BoxedClasper.carrier_squeeze G _ _

/-- The surface of the clasper squeezed into the upper half. -/
theorem BoxedClasper.carrier_squeezeUpper
    (G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ'.carrier) :
    (G.squeezeUpper hc).carrier = upperHalf '' G.carrier := by
  rw [upperHalf_eq_halfMap]
  exact BoxedClasper.carrier_squeeze G _ _

/-- The pieces of the clasper squeezed into the lower half are the images of the pieces. -/
theorem BoxedClasper.squeezeLower_pieces
    (G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ.carrier) :
    Set.image lowerHalf '' Set.range G.leaf = Set.range (G.squeezeLower hc).leaf ∧
    Set.image lowerHalf '' Set.range G.diskLeaf = Set.range (G.squeezeLower hc).diskLeaf ∧
    Set.image lowerHalf '' (G.node '' G.boxesᶜ) =
      (G.squeezeLower hc).node '' (G.squeezeLower hc).boxesᶜ ∧
    Set.image lowerHalf '' Set.range G.edge = Set.range (G.squeezeLower hc).edge ∧
    Prod.map (Set.image lowerHalf) (Set.image lowerHalf) ''
        Set.range (fun v : G.boxes => (G.node v, G.outputEnd v)) =
      Set.range fun v : (G.squeezeLower hc).boxes =>
        ((G.squeezeLower hc).node v, (G.squeezeLower hc).outputEnd v) := by
  rw [lowerHalf_eq_halfMap]
  exact BoxedClasper.squeeze_pieces G _ _

/-- The pieces of the clasper squeezed into the upper half are the images of the pieces. -/
theorem BoxedClasper.squeezeUpper_pieces
    (G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ'.carrier) :
    Set.image upperHalf '' Set.range G.leaf = Set.range (G.squeezeUpper hc).leaf ∧
    Set.image upperHalf '' Set.range G.diskLeaf = Set.range (G.squeezeUpper hc).diskLeaf ∧
    Set.image upperHalf '' (G.node '' G.boxesᶜ) =
      (G.squeezeUpper hc).node '' (G.squeezeUpper hc).boxesᶜ ∧
    Set.image upperHalf '' Set.range G.edge = Set.range (G.squeezeUpper hc).edge ∧
    Prod.map (Set.image upperHalf) (Set.image upperHalf) ''
        Set.range (fun v : G.boxes => (G.node v, G.outputEnd v)) =
      Set.range fun v : (G.squeezeUpper hc).boxes =>
        ((G.squeezeUpper hc).node v, (G.squeezeUpper hc).outputEnd v) := by
  rw [upperHalf_eq_halfMap]
  exact BoxedClasper.squeeze_pieces G _ _

/-- A simple clasper squeezed into the lower half is simple for the composite. -/
theorem BoxedClasper.isSimple_squeezeLower
    {G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ.carrier}
    (h : G.toGraphClasper.IsSimple) : (G.squeezeLower hc).toGraphClasper.IsSimple :=
  BoxedClasper.isSimple_squeeze G _ _ h

/-- A simple clasper squeezed into the upper half is simple for the composite. -/
theorem BoxedClasper.isSimple_squeezeUpper
    {G : BoxedClasper (oS.prod (Manifold.Orientation.icc 0 1)) γ'.carrier}
    (h : G.toGraphClasper.IsSimple) : (G.squeezeUpper hc).toGraphClasper.IsSimple :=
  BoxedClasper.isSimple_squeeze G _ _ h

end Composite

/-! ### An example in the thickened plane -/

section Example

/-- The composition of the trivial string link with itself is the trivial string link. -/
theorem isComposition_trivialStringLink_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [BoundarylessManifold I S] {n : ℕ} (x : Fin n → S)
    (hx : Function.Injective x) :
    IsComposition (I := I) (x := x) (trivialStringLink x hx) (trivialStringLink x hx)
      (trivialStringLink x hx) := by
  intro i
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · refine Or.inl ⟨(x i, ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩), ⟨_, rfl⟩, ?_⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      show 2 * (t : ℝ) / 2 = t
      ring
    · refine Or.inr ⟨(x i, ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩), ⟨_, rfl⟩, ?_⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      show 1 / 2 + (2 * (t : ℝ) - 1) / 2 = t
      ring
  · rintro (⟨_, ⟨s, rfl⟩, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
    · exact ⟨(lowerHalf (x i, s)).2, rfl⟩
    · exact ⟨(upperHalf (x i, s)).2, rfl⟩

/-- The identity of the plane preserves its orientation. -/
theorem planeOrientation_preserves_id :
    PlanarDomain.planeOrientation.Preserves PlanarDomain.planeOrientation (id : ℂ → ℂ) :=
  fun p => Manifold.Orientation.preservesAt_id _ p

/-- The trivial string link on two strings in the thickened plane `ℂ × [0, 1]`, over the points
`0` and `26/5`. -/
def planeStrings : StringLink 𝓘(ℝ, ℂ) (cylinderPoints (id : ℂ → ℂ)) :=
  trivialStringLink (cylinderPoints id) (injective_cylinderPoints Function.injective_id)

/-- The trivial string link on two strings is its own composition with itself. -/
theorem isComposition_planeStrings : IsComposition planeStrings planeStrings planeStrings :=
  isComposition_trivialStringLink_self _ _

/-- The clasper with one edge and two disk-leaves for the trivial string link on two strings in
the thickened plane, each string crossing one disk-leaf; it has no box. -/
def planeEdge : BoxedClasper (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1))
    planeStrings.carrier :=
  (cylinderEdge (o := PlanarDomain.planeOrientation) (e := id) contMDiff_id
    Topology.IsEmbedding.id planeOrientation_preserves_id).toBoxedClasper

/-- The clasper with one edge is simple, and it has two disk-leaves, one edge, no leaf, no node
and no box. -/
theorem planeEdge_spec :
    planeEdge.toGraphClasper.IsSimple ∧ planeEdge.toGraphClasper.IsStrict ∧
      planeEdge.numDiskLeaves = 2 ∧ planeEdge.numEdges = 1 ∧ planeEdge.numNodes = 0 ∧
      planeEdge.numLeaves = 0 ∧ planeEdge.boxes = ∅ := by
  obtain ⟨-, hstrict, hsimple, h2, h1, h0⟩ := cylinderEdge_spec
    (o := PlanarDomain.planeOrientation) (e := id) contMDiff_id Topology.IsEmbedding.id
    planeOrientation_preserves_id
  exact ⟨hsimple, hstrict, h2, h1, h0, hstrict.2, rfl⟩

/-- The points of the clasper with one edge lie strictly between the bottom and the top of the
thickened plane. -/
theorem snd_mem_Ioo_of_mem_planeEdge {p : ℂ × unitInterval} (hp : p ∈ planeEdge.carrier) :
    (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hc : planeEdge.carrier = cylinderMap id '' stdTree.carrier :=
    carrier_cylinderClasper contMDiff_id Topology.IsEmbedding.id planeOrientation_preserves_id
  rw [hc] at hp
  obtain ⟨q, -, rfl⟩ := hp
  show (cylHeight q.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  rw [coe_cylHeight]
  exact ⟨cylHeightReal_pos _, cylHeightReal_lt_one _⟩

/-- The surface of the clasper with one edge is not empty. -/
theorem planeEdge_carrier_nonempty : planeEdge.carrier.Nonempty := by
  obtain ⟨hsimple, -, h2, -⟩ := planeEdge_spec
  obtain ⟨y, hy⟩ := hsimple ⟨0, by rw [h2]; norm_num⟩
  have hy' : y ∈ planeEdge.diskLeaf ⟨0, by rw [h2]; norm_num⟩ ∩ planeStrings.carrier := by
    rw [hy]
    exact mem_singleton y
  exact ⟨y, Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨_, hy'.1⟩)))⟩

/-- The clasper with one edge, squeezed into the lower half of the thickened plane. -/
def planeEdgeLower :
    BoxedClasper (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1))
      planeStrings.carrier :=
  planeEdge.squeezeLower isComposition_planeStrings

/-- The clasper with one edge, squeezed into the upper half of the thickened plane. -/
def planeEdgeUpper :
    BoxedClasper (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1))
      planeStrings.carrier :=
  planeEdge.squeezeUpper isComposition_planeStrings

end Example

end Clasper
