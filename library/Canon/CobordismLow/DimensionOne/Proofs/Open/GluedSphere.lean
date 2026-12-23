import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcMap
import Canon.CobordismLow.DimensionOne.Proofs.Open.Path
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction

/-!
# The framed members over the boundary of a simplex

A map from the boundary of a simplex to the open bordisms gives, over each point of the boundary
of the topological simplex, one framed member: the faces agree where they meet.  Together, in
finitely many coordinates, the members form a family of curves over the boundary with a tangent
field.

## Main definitions

* `CobordismLow.DimensionOne.sphereFace`: the framed family over a face.
* `CobordismLow.DimensionOne.facePoint`: the inclusion of a face.
* `CobordismLow.DimensionOne.sphereTotal`, `CobordismLow.DimensionOne.spherePart`: the members.
* `CobordismLow.DimensionOne.sphereVec`: their framing vectors.

## Main results

* `CobordismLow.DimensionOne.exists_isTangentField_sphere`: the members in coordinates.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism

namespace CobordismLow.DimensionOne

variable {d : Index} {l : ℕ}

section Face

/-- The inclusion of a face into the boundary points. -/
noncomputable def facePoint (i : Fin (l + 2)) :
    C(Canon.TopologicalSimplex l, BoundaryPoints (l + 1)) :=
  ⟨fun t ↦ ⟨Canon.TopologicalSimplex.map (SimplexCategory.δ i) t, i,
      Canon.TopologicalSimplex.map_δ_self i t⟩,
    (Canon.TopologicalSimplex.map _).continuous.subtype_mk _⟩

/-- Each boundary point is on a face. -/
theorem exists_facePoint_eq (s : BoundaryPoints (l + 1)) : ∃ i t, facePoint i t = s := by
  obtain ⟨i, hi⟩ := s.2
  obtain ⟨t, ht⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i s.1 hi
  exact ⟨i, t, Subtype.ext ht⟩

/-- A face is embedded. -/
theorem isEmbedding_facePoint (i : Fin (l + 2)) :
    Topology.IsEmbedding (facePoint (l := l) i) := by
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  exact ((facePoint i).continuous.isClosedEmbedding fun a b h ↦
    Canon.TopologicalSimplex.map_δ_injective i (congrArg Subtype.val h)).isEmbedding

/-- The faces are closed. -/
theorem isClosed_range_facePoint (i : Fin (l + 2)) : IsClosed (range (facePoint (l := l) i)) := by
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  exact (isCompact_range (facePoint i).continuous).isClosed

end Face

variable (σ : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d)

/-- The framed family over a face. -/
noncomputable def sphereFace (i : Fin (l + 2)) :
    StructuredFamily (framingStructure 1) d.1 (fun i ↦ (d.2.unop i).len) ⦋l⦌ :=
  (SSet.yonedaEquiv (SSet.boundary.ι i ≫ σ)).1

/-- The families over the faces have no compact piece. -/
theorem hasNoCompactPiece_sphereFace (i : Fin (l + 2)) :
    HasNoCompactPiece (sphereFace σ i).family :=
  (SSet.yonedaEquiv (SSet.boundary.ι i ≫ σ)).2

/-- Faces meet in common simplices. -/
theorem exists_common_point {i j : Fin (l + 2)} {a b : Canon.TopologicalSimplex l}
    (h : facePoint i a = facePoint j b) :
    ∃ (q : ℕ) (c : Canon.TopologicalSimplex q) (g g' : (⦋q⦌ : SimplexCategory) ⟶ ⦋l⦌),
      g ≫ SimplexCategory.δ i = g' ≫ SimplexCategory.δ j ∧
        Canon.TopologicalSimplex.map g c = a ∧ Canon.TopologicalSimplex.map g' c = b := by
  replace h : Canon.TopologicalSimplex.map (SimplexCategory.δ i) a =
      Canon.TopologicalSimplex.map (SimplexCategory.δ j) b := congrArg Subtype.val h
  wlog hij : i ≤ j generalizing i j a b
  · obtain ⟨q, c, g, g', hg, ha, hb⟩ := this h.symm (le_of_not_ge hij)
    exact ⟨q, c, g', g, hg.symm, hb, ha⟩
  rcases hij.eq_or_lt with rfl | hlt
  · obtain rfl := Canon.TopologicalSimplex.map_δ_injective i h
    exact ⟨l, a, 𝟙 _, 𝟙 _, rfl, by rw [Canon.TopologicalSimplex.map_id]; rfl,
      by rw [Canon.TopologicalSimplex.map_id]; rfl⟩
  cases l with
  | zero =>
    -- two distinct faces of an edge are distinct points
    have h' := congrArg (fun w : Canon.TopologicalSimplex 1 ↦ w.1 i) h
    rw [Canon.TopologicalSimplex.map_δ_self] at h'
    have hb : b.1 0 = 1 := by simpa using b.2.2
    rw [Canon.TopologicalSimplex.map_δ_apply] at h'
    obtain rfl : i = 0 := Fin.ext (by have := Fin.lt_def.1 hlt; simp only [Fin.val_zero]; omega)
    obtain rfl : j = 1 := Fin.ext (by have := Fin.lt_def.1 hlt; simp only [Fin.val_one]; omega)
    rw [show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl, Fin.insertNth_apply_succAbove] at h'
    exact absurd (hb.symm.trans h'.symm) one_ne_zero
  | succ q =>
    obtain ⟨c, rfl, rfl⟩ := Canon.TopologicalSimplex.exists_common_face hlt h
    refine ⟨q, c, _, _, ?_, rfl, rfl⟩
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
    obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hlt)
    simp only [Fin.pred_succ, Fin.castPred_castSucc]
    exact (SimplexCategory.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hlt)).symm

/-- The families over the faces have the same restrictions to common simplices. -/
theorem reindex_sphereFace_eq {i j : Fin (l + 2)} {q : ℕ} {g g' : (⦋q⦌ : SimplexCategory) ⟶ ⦋l⦌}
    (hg : g ≫ SimplexCategory.δ i = g' ≫ SimplexCategory.δ j) :
    (sphereFace σ i).reindex some (fun _ ↦ OrderHom.id) g =
      (sphereFace σ j).reindex some (fun _ ↦ OrderHom.id) g' := by
  have he : (openBord.obj d).map g.op (SSet.yonedaEquiv (SSet.boundary.ι i ≫ σ)) =
      (openBord.obj d).map g'.op (SSet.yonedaEquiv (SSet.boundary.ι j ≫ σ)) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply,
      ← NatTrans.naturality_apply]
    exact congrArg _ (Subtype.ext (SSet.stdSimplex.objEquiv.injective hg))
  exact congrArg Subtype.val he

/-- The families over the faces agree where the faces meet. -/
theorem sameMember_sphereFace {i j : Fin (l + 2)} {a b : Canon.TopologicalSimplex l}
    (h : facePoint i a = facePoint j b) :
    (sphereFace σ i).SameMember a (sphereFace σ j) b := by
  obtain ⟨q, c, g, g', hg, rfl, rfl⟩ := exists_common_point h
  exact (StructuredFamily.sameMember_reindex (sphereFace σ i) g c).symm.trans
    (reindex_sphereFace_eq σ hg ▸ StructuredFamily.sameMember_reindex (sphereFace σ j) g' c)

/-- The points of a label over the boundary. -/
def spherePart (β : Fin d.1) : Set (Canon.Bordism.Ambient 1 × BoundaryPoints (l + 1)) :=
  ⋃ i, Prod.map id (facePoint i) '' (sphereFace σ i).family.part β

/-- The points over the boundary. -/
def sphereTotal : Set (Canon.Bordism.Ambient 1 × BoundaryPoints (l + 1)) :=
  ⋃ β, spherePart σ β

variable {σ}

/-- Over a face the points of a label are those of its family. -/
theorem mem_spherePart_facePoint_iff {β : Fin d.1} {i : Fin (l + 2)}
    {t : Canon.TopologicalSimplex l} {e : Canon.Bordism.Ambient 1} :
    (e, facePoint i t) ∈ spherePart σ β ↔ (e, t) ∈ (sphereFace σ i).family.part β := by
  simp only [spherePart, mem_iUnion, mem_image]
  constructor
  · rintro ⟨j, ⟨e', t'⟩, hm, he⟩
    obtain ⟨rfl, ht⟩ := Prod.ext_iff.1 he
    exact ((sameMember_sphereFace σ ht.symm).1.2 e' β).2 hm
  · exact fun hm ↦ ⟨i, (e, t), hm, rfl⟩

/-- Over a face the points are those of its family. -/
theorem mem_sphereTotal_facePoint_iff {i : Fin (l + 2)} {t : Canon.TopologicalSimplex l}
    {e : Canon.Bordism.Ambient 1} :
    (e, facePoint i t) ∈ sphereTotal σ ↔ (e, t) ∈ (sphereFace σ i).family.total := by
  simp only [sphereTotal, BordismFamily.total, mem_iUnion, mem_spherePart_facePoint_iff]

variable (σ)

open scoped Classical in
/-- The framing vectors over the boundary, zero off the members. -/
noncomputable def sphereVec (q : Canon.Bordism.Ambient 1 × BoundaryPoints (l + 1)) :
    Canon.Bordism.Ambient 1 :=
  framingVec (sphereFace σ (exists_facePoint_eq q.2).choose).str
    (q.1, (exists_facePoint_eq q.2).choose_spec.choose)

/-- Over a face the vectors are those of its family. -/
theorem sphereVec_facePoint {i : Fin (l + 2)} {t : Canon.TopologicalSimplex l}
    {e : Canon.Bordism.Ambient 1} :
    sphereVec σ (e, facePoint i t) = framingVec (sphereFace σ i).str (e, t) := by
  have h := sameMember_sphereFace σ (exists_facePoint_eq (facePoint i t)).choose_spec.choose_spec
  unfold sphereVec
  by_cases he : (e, t) ∈ (sphereFace σ i).family.total
  · have he' := (h.1.mem_total_iff e).2 he
    exact (framingVec_of_mem _ he').trans
      ((congrFun (h.2 e he' he) 0).trans (framingVec_of_mem _ he).symm)
  · have he' := fun h' ↦ he ((h.1.mem_total_iff e).1 h')
    exact (show framingVec _ _ = 0 from dif_neg he').trans
      (show framingVec (sphereFace σ i).str (e, t) = 0 from dif_neg he).symm

/-- The vectors in the first `N` coordinates. -/
noncomputable def sphereField (N : ℕ)
    (q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1)) :
    (Fin N → ℝ) × (Fin 1 → ℝ) :=
  projLinear 1 N (sphereVec σ (inclLinear 1 N q.1, q.2))

/-- The points in the first `N` coordinates. -/
def sphereCoords (N : ℕ) : Set (((Fin N → ℝ) × (Fin 1 → ℝ)) × BoundaryPoints (l + 1)) :=
  Prod.map (inclLinear 1 N) id ⁻¹' sphereTotal σ

/-- Over a face the points in coordinates are those of its family. -/
theorem mem_sphereCoords_facePoint_iff {N : ℕ} {i : Fin (l + 2)} {t : Canon.TopologicalSimplex l}
    {y : (Fin N → ℝ) × (Fin 1 → ℝ)} :
    (y, facePoint i t) ∈ sphereCoords σ N ↔
      (y, t) ∈ inclPoint N ⁻¹' (sphereFace σ i).family.total := by
  rw [mem_preimage, inclPoint_eq]
  exact mem_sphereTotal_facePoint_iff

/-- In enough coordinates the members over the boundary are a family of curves with a tangent
field. -/
theorem exists_isTangentField_sphere :
    ∃ N : ℕ, (∀ q ∈ sphereTotal σ, ∀ j, N ≤ j → q.1.1 j = 0) ∧
      IsTangentField (sphereCoords σ N) (sphereField σ N) := by
  choose N hN using fun i ↦ (sphereFace σ i).family.isBordismFamily_total.exists_chart_le
  obtain ⟨N₀, hN₀⟩ : BddAbove (range N) := (finite_range N).bddAbove
  have hle : ∀ i, N i ≤ N₀ := fun i ↦ hN₀ ⟨i, rfl⟩
  have hT : ∀ i, IsTangentField (inclPoint N₀ ⁻¹' (sphereFace σ i).family.total)
      (coordField (sphereFace σ i).str N₀) := fun i ↦
    isTangentField_coordField (φ := (sphereFace σ i).str) (hN i N₀ (hle i)).1 (hN i N₀ (hle i)).2
  have hfield : ∀ i t (y : (Fin N₀ → ℝ) × (Fin 1 → ℝ)),
      sphereField σ N₀ (y, facePoint i t) = coordField (sphereFace σ i).str N₀ (y, t) := by
    intro i t y
    change projLinear 1 N₀ (sphereVec σ (inclLinear 1 N₀ y, facePoint i t)) =
      projLinear 1 N₀ (framingVec (sphereFace σ i).str (inclPoint N₀ (y, t)))
    rw [sphereVec_facePoint, inclPoint_eq]
  refine ⟨N₀, fun q hq j hj ↦ ?_, ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨e, s⟩ := q
    obtain ⟨i, t, rfl⟩ := exists_facePoint_eq s
    exact (hN i N₀ (hle i)).1 _ (mem_sphereTotal_facePoint_iff.1 hq) j hj
  · refine IsFibrewiseSubmanifold.of_closedCover (C := fun i ↦ range (facePoint (l := l) i))
      isClosed_range_facePoint (fun s ↦ ?_) fun i ↦ ?_
    · obtain ⟨i, t, ht⟩ := exists_facePoint_eq s
      exact ⟨i, t, ht⟩
    · have hemb := isEmbedding_facePoint (l := l) i
      convert (hT i).submanifold.preimage hemb.toHomeomorph.symm.continuous using 1
      ext ⟨y, s, t, rfl⟩
      refine Iff.trans (mem_sphereCoords_facePoint_iff (σ := σ)) ?_
      change _ ↔ (y, hemb.toHomeomorph.symm (hemb.toHomeomorph t)) ∈
        inclPoint N₀ ⁻¹' (sphereFace σ i).family.total
      rw [Homeomorph.symm_apply_apply]
  · rw [continuousOn_iff_continuous_domRestrict]
    let C : Fin (l + 2) → Set (sphereCoords σ N₀) := fun i ↦ {q | q.1.2 ∈ range (facePoint i)}
    refine (locallyFinite_of_finite C).continuous (iUnion_eq_univ_iff.2 fun q ↦ ?_)
      (fun i ↦ (isClosed_range_facePoint i).preimage (by fun_prop)) fun i ↦ ?_
    · obtain ⟨i, t, ht⟩ := exists_facePoint_eq q.1.2
      exact ⟨i, t, ht⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hemb := isEmbedding_facePoint (l := l) i
      let back : C i → ((Fin N₀ → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex l := fun x ↦
        (x.1.1.1, hemb.toHomeomorph.symm ⟨x.1.1.2, x.2⟩)
      have hback : ∀ x, facePoint i (back x).2 = x.1.1.2 := fun x ↦
        congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨x.1.1.2, x.2⟩)
      have hmem : ∀ x, back x ∈ inclPoint N₀ ⁻¹' (sphereFace σ i).family.total := fun x ↦ by
        refine (mem_sphereCoords_facePoint_iff (σ := σ)).1 ?_
        rw [hback]
        exact x.1.2
      refine ((hT i).continuousOn.comp_continuous (by fun_prop) hmem).congr fun x ↦ ?_
      change _ = sphereField σ N₀ x.1.1
      rw [Function.comp_apply, ← hfield, hback]
  · obtain ⟨y, s⟩ := q
    obtain ⟨i, t, rfl⟩ := exists_facePoint_eq s
    simp only [hfield, mem_sphereCoords_facePoint_iff σ]
    exact (hT i).mem_tangent (y, t) ((mem_sphereCoords_facePoint_iff σ).1 hq)
  · obtain ⟨y, s⟩ := q
    obtain ⟨i, t, rfl⟩ := exists_facePoint_eq s
    rw [hfield]
    exact (hT i).ne_zero _ ((mem_sphereCoords_facePoint_iff σ).1 hq)

end CobordismLow.DimensionOne
