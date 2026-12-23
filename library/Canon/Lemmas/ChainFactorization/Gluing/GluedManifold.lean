/-
Two manifolds glued along a codimension zero part of their boundaries.
-/
import Canon.Lemmas.ChainFactorization.Gluing.Rests
import Canon.Lemmas.TopManifold.GlueCobordism
import Canon.Lemmas.TopManifold.TwoPieceChart

/-!
# Gluing along a part of the boundary

Let `Y` be a part of codimension zero of the boundaries of `M` and `M'`.  The space glued from
`M` and `M'` along `Y` is a manifold whose boundary is made of the two rests.  Away from `Y` the
charts are those of `M` and `M'`; at an interior point of `Y` two collars make a two-sided
collar; at a point of `∂Y` the two half-planes cut out by collars are folded to quadrants, which
share an edge and make a half-plane.

## Main results

* `BlobComplex.BoundaryPart.exists_gluedAlong`: a manifold `M ∪_Y M'`, with its boundary the
  image of the two rests.
-/

open Set Topology
open scoped NNReal

noncomputable section

namespace BlobComplex

/-- A point off the rim has a chart into Euclidean space. -/
theorem Manifold.exists_chart_compl_rim : ∀ {k : ℕ} (Y : Manifold k) (y : ↥(Y.rimᶜ)),
    ∃ φ : OpenPartialHomeomorph ↥(Y.rimᶜ) (EuclideanSpace ℝ (Fin k)), y ∈ φ.source
  | k, Y, y => by
    have : Nonempty ↥(Y.rimᶜ) := ⟨y⟩
    have hval : IsOpenEmbedding (Subtype.val : ↥(Y.rimᶜ) → Y) :=
      Y.isClosed_rim.isOpen_compl.isOpenEmbedding_subtypeVal
    rcases Y.isTopologicalManifold.2.2 y.1 with ⟨Φ, hΦ⟩ | ⟨hk, Φ, hΦ, h0⟩
    · exact ⟨(hval.toOpenPartialHomeomorph _).trans Φ, by simpa using hΦ⟩
    · exfalso
      cases k with
      | zero => exact hk.out rfl
      | succ k => exact y.2 ⟨Φ, hΦ, h0⟩

namespace BoundaryPart

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)
  (p' : BoundaryPart M' Y)

/-- The part, as a map to the manifold. -/
abbrev inclVal : Y → M := fun y => (p.incl y).1

/-- The space glued from `M` and `M'` along `Y`. -/
abbrev GlueSpace : Type := GluedSpace p.inclVal p'.inclVal

/-- The part is closed in the manifold. -/
theorem isClosedEmbedding_inclVal : IsClosedEmbedding p.inclVal :=
  (continuous_subtype_val.comp p.incl.continuous).isClosedEmbedding
    (Subtype.val_injective.comp p.incl_injective)

/-- The part lies in the boundary. -/
theorem inclVal_mem_boundary (y : Y) : p.inclVal y ∈ M.boundarySet :=
  (p.incl y).2

/-- A boundary point off the part is in the rest. -/
theorem mem_boundary_iff_exists_restIncl {x : M} (hx : x ∉ range p.inclVal) :
    x ∈ M.boundarySet ↔ ∃ a, (p.restIncl a).1 = x := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ha ▸ (p.restIncl a).2⟩
  rcases p.mem_range_or ⟨x, h⟩ with ⟨y, hy⟩ | ⟨a, ha⟩
  · exact absurd ⟨y, congrArg Subtype.val hy⟩ hx
  · exact ⟨a, congrArg Subtype.val ha⟩

/-- The two pieces cover the glued space. -/
theorem range_inl_union_range_inr :
    range (GluedSpace.inl p.inclVal p'.inclVal) ∪ range (GluedSpace.inr p.inclVal p'.inclVal) =
      univ :=
  eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp (fun ⟨a, h⟩ => ⟨a, h.symm⟩)
    fun ⟨a, h⟩ => ⟨a, h.symm⟩

instance : CompactSpace (p.GlueSpace p') := inferInstance

instance : T2Space (p.GlueSpace p') :=
  GluedSpace.t2Space p.isClosedEmbedding_inclVal p'.isClosedEmbedding_inclVal

/-- The images of the two rests. -/
def restsImage : Set (p.GlueSpace p') :=
  range (fun a => GluedSpace.inl p.inclVal p'.inclVal (p.restIncl a).1) ∪
    range fun a => GluedSpace.inr p.inclVal p'.inclVal (p'.restIncl a).1

/-- The point has a chart in the glued space and is a boundary point exactly if it lies in one of
the rests. -/
def IsGoodPoint (x : p.GlueSpace p') : Prop :=
  (∃ Φ : OpenPartialHomeomorph (p.GlueSpace p') (EuclideanHalfSpace (k + 1)), x ∈ Φ.source) ∧
    (x ∈ TopManifold.boundary (k + 1) (p.GlueSpace p') ↔ x ∈ p.restsImage p')

/-- A point of `M` off `Y` is good. -/
theorem isGoodPoint_inl {m : M} (hm : m ∉ range p.inclVal) :
    p.IsGoodPoint p' (GluedSpace.inl _ _ m) := by
  have ha := p.isClosedEmbedding_inclVal
  have hb := p'.isClosedEmbedding_inclVal
  have he := GluedSpace.isOpenEmbedding_inl_compl ha hb
  refine ⟨(M.isTopologicalManifold.of_isOpen ha.isClosed_range.isOpen_compl)
    |>.exists_halfSpace_chart_apply he ⟨m, hm⟩, ?_⟩
  refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding he ⟨m, hm⟩).trans ?_
  rw [TopManifold.boundary_subtype_of_isOpen ha.isClosed_range.isOpen_compl, mem_preimage]
  refine (p.mem_boundary_iff_exists_restIncl hm).trans
    ⟨fun ⟨a, h⟩ => Or.inl ⟨a, congrArg _ h⟩, ?_⟩
  rintro (⟨a, h⟩ | ⟨a, h⟩)
  · exact ⟨a, GluedSpace.inl_injective ha.injective hb.injective h⟩
  · obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h.symm
    exact absurd ⟨y, hy.symm⟩ hm

/-- A point of `M'` off `Y` is good. -/
theorem isGoodPoint_inr {m : M'} (hm : m ∉ range p'.inclVal) :
    p.IsGoodPoint p' (GluedSpace.inr _ _ m) := by
  have ha := p.isClosedEmbedding_inclVal
  have hb := p'.isClosedEmbedding_inclVal
  have he := GluedSpace.isOpenEmbedding_inr_compl ha hb
  refine ⟨(M'.isTopologicalManifold.of_isOpen hb.isClosed_range.isOpen_compl)
    |>.exists_halfSpace_chart_apply he ⟨m, hm⟩, ?_⟩
  refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding he ⟨m, hm⟩).trans ?_
  rw [TopManifold.boundary_subtype_of_isOpen hb.isClosed_range.isOpen_compl, mem_preimage]
  refine (p'.mem_boundary_iff_exists_restIncl hm).trans
    ⟨fun ⟨a, h⟩ => Or.inr ⟨a, congrArg _ h⟩, ?_⟩
  rintro (⟨a, h⟩ | ⟨a, h⟩)
  · obtain ⟨y, -, hy⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
    exact absurd ⟨y, hy.symm⟩ hm
  · exact ⟨a, GluedSpace.inr_injective ha.injective hb.injective h⟩

/-- A point of `Y` off `∂Y` is good: two collars make a chart into Euclidean space. -/
theorem isGoodPoint_seam {y : Y} (hy : y ∉ Y.rim) :
    p.IsGoodPoint p' (GluedSpace.inl _ _ (p.inclVal y)) := by
  have ha := p.isClosedEmbedding_inclVal
  have hb := p'.isClosedEmbedding_inclVal
  obtain ⟨c, hc, hc0, hcb⟩ := TopManifold.exists_collar_of_isEmbedding M.isTopologicalManifold
    Y.exists_chart_compl_rim (j₀ := fun z : ↥(Y.rimᶜ) => p.inclVal z.1)
    (ha.isEmbedding.comp IsEmbedding.subtypeVal)
    (range_subset_iff.2 fun z => p.inclVal_mem_boundary z.1)
  obtain ⟨c', hc', hc'0, hc'b⟩ := TopManifold.exists_collar_of_isEmbedding M'.isTopologicalManifold
    Y.exists_chart_compl_rim (j₀ := fun z : ↥(Y.rimᶜ) => p'.inclVal z.1)
    (hb.isEmbedding.comp IsEmbedding.subtypeVal)
    (range_subset_iff.2 fun z => p'.inclVal_mem_boundary z.1)
  obtain ⟨φ, hφ, h₁, -⟩ := TopManifold.exists_bicollar_of_two_pieces
    (GluedSpace.isClosedEmbedding_inl ha hb) (GluedSpace.isClosedEmbedding_inr ha hb)
    (p.range_inl_union_range_inr p') hc hc'
    (fun z => by rw [hc0, hc'0]; exact GluedSpace.inl_seam z.1)
    (fun q ⟨m', h⟩ => by
      obtain ⟨z, hz, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h.symm
      exact hcb q (hz ▸ p.inclVal_mem_boundary z))
    (fun q ⟨m, h⟩ => by
      obtain ⟨z, -, hz⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
      exact hc'b q (hz ▸ p'.inclVal_mem_boundary z))
  have hx : φ (⟨y, hy⟩, 0) = GluedSpace.inl p.inclVal p'.inclVal (p.inclVal y) := by
    simpa [hc0] using h₁ 0 ⟨y, hy⟩
  have hch : ∀ q : ↥(Y.rimᶜ) × ℝ, ∃ ψ : OpenPartialHomeomorph (↥(Y.rimᶜ) × ℝ)
      (EuclideanSpace ℝ (Fin (k + 1))), q ∈ ψ.source := fun q =>
    TopManifold.exists_chart_prod (Y.exists_chart_compl_rim q.1)
      ⟨(((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm).toOpenPartialHomeomorph, mem_univ _⟩
  have hP : TopManifold.IsTopologicalManifold (k + 1) (↥(Y.rimᶜ) × ℝ) :=
    TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart hch
  refine ⟨hx ▸ hP.exists_halfSpace_chart_apply hφ _, iff_of_false (fun h => ?_) ?_⟩
  · rw [← hx, TopManifold.mem_boundary_iff_of_isOpenEmbedding hφ,
      TopManifold.boundary_eq_empty_of_forall_exists_chart hch] at h
    exact h
  · rintro (⟨a, h⟩ | ⟨a, h⟩)
    · exact hy ((p.incl_mem_range_restIncl_iff y).1
        ⟨a, Subtype.ext (GluedSpace.inl_injective ha.injective hb.injective h)⟩)
    · obtain ⟨z, hz, hz'⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h.symm
      obtain rfl := ha.injective hz
      exact hy ((p'.incl_mem_range_restIncl_iff y).1 ⟨a, Subtype.ext hz'⟩)

section Corner

variable {m : ℕ} {N : Manifold (m + 2)} {Z : Manifold (m + 1)} (q : BoundaryPart N Z)

/-- A collar of `∂Y` in `Y` and one in the rest make, with a collar of the boundary of `M`, a
half-plane next to every point of `∂Y`; its fold is the quadrant whose one edge runs into `Y`,
at distance the square of the coordinate, and whose other edge runs into the rest. -/
theorem exists_quadrantCollar (c : C(ℝ≥0 × Z.boundary, Z)) (hc : IsOpenEmbedding c)
    (hc0 : ∀ u, c (0, u) = u.1) (hcb : ∀ v, c v ∈ Z.boundarySet → v.1 = 0) :
    ∃ F : ℝ≥0 × (Z.boundary × ℝ≥0) → N, IsOpenEmbedding F ∧
      (∀ u b, F (0, (u, b)) = q.inclVal (c (b ^ 2, u))) ∧
      ∀ v, F v ∈ range q.inclVal → v.1 = 0 := by
  have hU : ∀ u : Z.boundary, ∃ φ : OpenPartialHomeomorph Z.boundary
      (EuclideanSpace ℝ (Fin m)), u ∈ φ.source := TopManifold.exists_chart_boundary
  have hσ : IsEmbedding fun u : Z.boundary => (q.seamHomeo u).1 :=
    IsEmbedding.subtypeVal.comp q.seamHomeo.isEmbedding
  obtain ⟨d, hd, hd0, hdb⟩ := TopManifold.exists_collar_of_isEmbedding q.rest.isTopologicalManifold
    hU hσ (range_subset_iff.2 fun u => (q.seamHomeo u).2)
  obtain ⟨γ, hγ, hγ₁, hγ₂⟩ := TopManifold.exists_bicollar_of_two_pieces
    (q.incl.continuous.isClosedEmbedding q.incl_injective)
    (q.restIncl.continuous.isClosedEmbedding q.restIncl_injective)
    (eq_univ_of_forall q.mem_range_or) hc hd
    (fun u => by rw [hc0, hd0]; exact (restIncl_seamHomeo_apply q u).symm)
    (fun v h => hcb v ((q.incl_mem_range_restIncl_iff _).1 h))
    (fun v h => hdb v ((q.restIncl_mem_range_incl_iff _).1 h))
  obtain ⟨e, he, he0, heb⟩ := TopManifold.exists_collar_of_isEmbedding N.isTopologicalManifold
    (M₀ := N.boundary) TopManifold.exists_chart_boundary (j₀ := Subtype.val)
    IsEmbedding.subtypeVal Subtype.range_coe.subset
  let Θ : ℝ≥0 × (Z.boundary × ℝ≥0) ≃ₜ ℝ≥0 × (Z.boundary × ℝ) :=
    ((Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.prodComm _ _)).trans
      (Homeomorph.prodAssoc _ _ _).symm).trans
    ((Homeomorph.prodCongr TopManifold.quadrantFold (Homeomorph.refl _)).trans
      ((Homeomorph.prodAssoc _ _ _).trans
        ((Homeomorph.prodComm _ _).trans (Homeomorph.prodAssoc _ _ _))))
  have hΘ : ∀ a u b, Θ (a, (u, b)) =
      (((TopManifold.quadrantFold (a, b)).2, u, (TopManifold.quadrantFold (a, b)).1)) :=
    fun _ _ _ => rfl
  refine ⟨_, (he.comp (IsOpenEmbedding.id.prodMap hγ)).comp Θ.isOpenEmbedding, fun u b => ?_,
    fun ⟨a, u, b⟩ h => ?_⟩
  · show e (Prod.map id γ (Θ (0, (u, b)))) = _
    rw [hΘ, TopManifold.quadrantFold_apply]
    simp only [Prod.map_apply, id_eq, NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, mul_zero, zero_mul]
    rw [he0, show -((b : ℝ) ^ 2) = -(((b ^ 2 : ℝ≥0)) : ℝ) by push_cast; ring, hγ₁]
  · obtain ⟨z, hz⟩ := h
    have hz' : q.inclVal z = e (Prod.map id γ (Θ (a, (u, b)))) := hz
    rw [hΘ, Prod.map_apply, id_eq] at hz'
    generalize hp : TopManifold.quadrantFold (a, b) = w at hz'
    have hw : w.2 = 0 := heb _ (hz' ▸ q.inclVal_mem_boundary z)
    rw [hw, he0] at hz'
    refine TopManifold.fst_eq_zero_of_quadrantFold (hp.symm ▸ hw) (hp.symm ▸ ?_)
    by_contra hx
    have hx' : 0 < w.1 := not_le.1 hx
    have h' : γ (u, w.1) = q.restIncl (d (⟨w.1, hx'.le⟩, u)) := hγ₂ ⟨w.1, hx'.le⟩ u
    have := hdb _ ((q.restIncl_mem_range_incl_iff _).1
      ⟨z, (Subtype.ext hz').trans h'⟩)
    exact hx'.ne' (congrArg NNReal.toReal this :)

/-- A point of `∂Y` is good: the two quadrants make a half-plane. -/
theorem isGoodPoint_rim {N' : Manifold (m + 2)} (q' : BoundaryPart N' Z) {y : Z} (hy : y ∈ Z.rim) :
    q.IsGoodPoint q' (GluedSpace.inl _ _ (q.inclVal y)) := by
  have hU : ∀ u : Z.boundary, ∃ φ : OpenPartialHomeomorph Z.boundary
      (EuclideanSpace ℝ (Fin m)), u ∈ φ.source := TopManifold.exists_chart_boundary
  obtain ⟨c, hc, hc0, hcb⟩ := TopManifold.exists_collar_of_isEmbedding Z.isTopologicalManifold
    (M₀ := Z.boundary) hU (j₀ := Subtype.val) IsEmbedding.subtypeVal Subtype.range_coe.subset
  obtain ⟨F, hF, hF0, hFb⟩ := q.exists_quadrantCollar c hc hc0 hcb
  obtain ⟨F', hF', hF'0, hF'b⟩ := q'.exists_quadrantCollar c hc hc0 hcb
  have ha := q.isClosedEmbedding_inclVal
  have hb := q'.isClosedEmbedding_inclVal
  obtain ⟨φ, hφ, h₁, -⟩ := TopManifold.exists_bicollar_of_two_pieces
    (GluedSpace.isClosedEmbedding_inl ha hb) (GluedSpace.isClosedEmbedding_inr ha hb)
    (q.range_inl_union_range_inr q') hF hF'
    (fun v => by rw [hF0 v.1 v.2, hF'0 v.1 v.2]; exact GluedSpace.inl_seam _)
    (fun v ⟨w, h⟩ => by
      obtain ⟨z, hz, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h.symm
      exact hFb v ⟨z, hz.symm⟩)
    (fun v ⟨w, h⟩ => by
      obtain ⟨z, -, hz⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
      exact hF'b v ⟨z, hz.symm⟩)
  have hZ : ∀ v : Z.boundary × ℝ, ∃ ψ : OpenPartialHomeomorph (Z.boundary × ℝ)
      (EuclideanSpace ℝ (Fin (m + 1))), v ∈ ψ.source := fun v =>
    TopManifold.exists_chart_prod (hU v.1)
      ⟨(((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm).toOpenPartialHomeomorph, mem_univ _⟩
  have hM1 : TopManifold.IsTopologicalManifold (m + 1) (Z.boundary × ℝ) :=
    TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart hZ
  have hP := hM1.prod_one TopManifold.isTopologicalManifold_nnreal
  let r : (Z.boundary × ℝ) × ℝ≥0 ≃ₜ (Z.boundary × ℝ≥0) × ℝ :=
    (Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.prodCongr (Homeomorph.refl _)
      (Homeomorph.prodComm _ _)).trans (Homeomorph.prodAssoc _ _ _).symm)
  have hφr := hφ.comp r.isOpenEmbedding
  let u : Z.boundary := ⟨y, hy⟩
  have hx : φ (r ((u, 0), 0)) = GluedSpace.inl q.inclVal q'.inclVal (q.inclVal y) := by
    have h := h₁ 0 (u, 0)
    rw [NNReal.coe_zero, neg_zero, hF0] at h
    refine h.trans (congrArg _ (congrArg q.inclVal ?_))
    simpa using hc0 u
  refine ⟨hx ▸ hP.exists_halfSpace_chart_apply hφr _, iff_of_true ?_ ?_⟩
  · rw [← hx]
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding hφr ((u, 0), 0)).2 ?_
    exact (TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := m + 1)
      (hM1.exists_halfSpace_chart _)
      (TopManifold.isTopologicalManifold_nnreal.exists_halfSpace_chart 0)).2
        (Or.inr (TopManifold.boundary_nnreal.symm ▸ rfl))
  · obtain ⟨a, ha'⟩ := (q.incl_mem_range_restIncl_iff y).2 hy
    exact Or.inl ⟨a, congrArg _ (congrArg Subtype.val ha')⟩

end Corner

/-- Every point of the glued space is good. -/
theorem isGoodPoint : ∀ {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart M Y) (p' : BoundaryPart M' Y) (x : p.GlueSpace p'), p.IsGoodPoint p' x := by
  intro k M M' Y p p' x
  have seam : ∀ y, p.IsGoodPoint p' (GluedSpace.inl _ _ (p.inclVal y)) := fun y => by
    by_cases hy : y ∈ Y.rim
    · cases k with
      | zero => exact hy.elim
      | succ k => exact isGoodPoint_rim p p' hy
    · exact p.isGoodPoint_seam p' hy
  rcases GluedSpace.exists_inl_or_inr x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · by_cases hm : m ∈ range p.inclVal
    · obtain ⟨y, rfl⟩ := hm
      exact seam y
    · exact p.isGoodPoint_inl p' hm
  · by_cases hm : m ∈ range p'.inclVal
    · obtain ⟨y, rfl⟩ := hm
      rw [← GluedSpace.inl_seam]
      exact seam y
    · exact p.isGoodPoint_inr p' hm

/-- There is a manifold `M ∪_Y M'`, and its boundary consists of the images of the two rests. -/
theorem exists_gluedAlong :
    ∃ W : p.GluedAlong p', W.total.boundarySet = range (restsMap W) := by
  have ha := p.isClosedEmbedding_inclVal
  have hb := p'.isClosedEmbedding_inclVal
  let T : Manifold (k + 1) :=
    { carrier := p.GlueSpace p'
      isTopologicalManifold :=
        TopManifold.isTopologicalManifold_of_compactSpace fun x => (p.isGoodPoint p' x).1 }
  let g : Gluing (M.sum M') T :=
    { seam := Y
      fst := ⟨fun y => ⟨Sum.inl (p.inclVal y),
          (Manifold.inl_mem_boundarySet _).2 (p.inclVal_mem_boundary y)⟩,
        (continuous_inl.comp ha.continuous).subtype_mk _⟩
      snd := ⟨fun y => ⟨Sum.inr (p'.inclVal y),
          (Manifold.inr_mem_boundarySet _).2 (p'.inclVal_mem_boundary y)⟩,
        (continuous_inr.comp hb.continuous).subtype_mk _⟩
      fst_injective := fun _ _ h => ha.injective (Sum.inl.inj (congrArg Subtype.val h))
      snd_injective := fun _ _ h => hb.injective (Sum.inr.inj (congrArg Subtype.val h))
      disjoint_range := disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
        Sum.inl_ne_inr (congrArg Subtype.val (hp.trans hq.symm))
      proj := ⟨GluedSpace.mk p.inclVal p'.inclVal, GluedSpace.continuous_mk⟩
      proj_surjective := GluedSpace.mk_surjective
      proj_eq_iff := fun x z => by
        refine (GluedSpace.mk_eq_mk_iff ha.injective hb.injective x z).trans (or_congr Iff.rfl ?_)
        constructor
        · rintro (⟨y, hx, hz⟩ | ⟨y, hz, hx⟩)
          exacts [⟨y, Or.inl ⟨hx, hz⟩⟩, ⟨y, Or.inr ⟨hx, hz⟩⟩]
        · rintro ⟨y, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩
          exacts [Or.inl ⟨y, hx, hz⟩, Or.inr ⟨y, hz, hx⟩] }
  refine ⟨⟨T, g, Homeomorph.refl Y, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  ext x
  refine (p.isGoodPoint p' x).2.trans ?_
  constructor
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr a, rfl⟩]
  · rintro ⟨a | a, rfl⟩
    exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩]

end BoundaryPart

end BlobComplex

end
