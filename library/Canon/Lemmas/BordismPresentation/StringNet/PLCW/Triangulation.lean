/-
Triangulations of a surface are PLCW decompositions.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Chain.SquareMap
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Orient
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceComplex
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Triangulation.SurfaceTriangle

/-!
# Triangulations of a surface are PLCW decompositions

The vertices, the open edges and the open triangles of a piecewise linear triangulation of a closed
surface are a PLCW decomposition.

## Main definitions

* `TriangulationB.inside`: the points inside a simplex.

## Main results

* `TriangulationB.isPLCWDecomposition`
-/

namespace TriangulationB

open Set BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

section Inside

variable {X : Type*} [TopologicalSpace X] (Q : TriangulationB X)

/-- The points inside the simplex with the vertices `s`. -/
def inside (s : Finset (Fin Q.numVertices)) : Set X :=
  {x | ∀ i, Q.coord x i ≠ 0 ↔ i ∈ s}

/-- Every point is inside one simplex. -/
theorem exists_mem_inside (x : X) : ∃ s ∈ Q.faces, x ∈ Q.inside s := by
  classical
  obtain ⟨s, hs, h⟩ := Q.exists_face_support x
  refine ⟨s.filter fun i => Q.coord x i ≠ 0, Q.down_closed s hs _ (Finset.filter_subset _ _) ?_,
    fun i => ?_⟩
  · by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
    have : ∑ i, Q.coord x i = 0 := Finset.sum_eq_zero fun i _ => by_contra fun hi => h0 (h i hi) hi
    exact zero_ne_one (this.symm.trans (Q.sum_coord x))
  · rw [Finset.mem_filter]
    exact ⟨fun hi => ⟨h i hi, hi⟩, And.right⟩

variable {Q} in
theorem eq_of_mem_inside {s t : Finset (Fin Q.numVertices)} {x : X} (hs : x ∈ Q.inside s)
    (ht : x ∈ Q.inside t) : s = t :=
  Finset.ext fun i => (hs i).symm.trans (ht i)

variable {Q} in
/-- There is one point inside a vertex. -/
theorem subsingleton_inside_singleton (i : Fin Q.numVertices) : (Q.inside {i}).Subsingleton := by
  have h0 {x} (hx : x ∈ Q.inside {i}) {j} (hj : j ≠ i) : Q.coord x j = 0 :=
    by_contra fun h => hj (Finset.mem_singleton.1 ((hx j).1 h))
  have h1 {x} (hx : x ∈ Q.inside {i}) : Q.coord x i = 1 := by
    rw [← Q.sum_coord x, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => h0 hx hj]
  refine fun x hx y hy => Q.ext_coord fun j => ?_
  obtain rfl | hj := eq_or_ne j i
  · rw [h1 hx, h1 hy]
  · rw [h0 hx hj, h0 hy hj]

end Inside

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The complex of a triangulated surface is a closed surface. -/
theorem isClosedManifold_stdRealization (Q : TriangulationB S) :
    TopManifold.IsClosedManifold 2 Q.complex.stdRealization := by
  have hc : CompactSpace Q.complex.stdRealization := inferInstance
  refine TopManifold.isClosedManifold_of_compactSpace fun y =>
    ⟨Q.toHomeomorph.toOpenPartialHomeomorph.trans ((chartAt ℂ (Q.toHomeomorph y)).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph),
      ⟨mem_univ _, mem_chart_source ℂ (Q.toHomeomorph y), mem_univ _⟩⟩

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {Q : TriangulationB S}

/-- A triangle is piecewise linear in affine parameters. -/
theorem isPLMap_triangleMap (hQ : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph) {a b c : Fin Q.numVertices}
    (ht : Q.IsTriangle a b c) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (φ : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hφ : MapsTo φ P cornerTriangle) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict fun z => Q.triangleMap a b c (φ z)) := by
  classical
  let g (y : Fin Q.numVertices → ℝ) : S := Q.toHomeomorph
    (if h : y ∈ Q.complex.stdRealization then ⟨y, h⟩ else Q.vertexPoint a)
  have hg : PL.IsPLMap 𝓘(ℝ, ℂ) (Q.complex.stdRealization.domRestrict g) := by
    convert hQ using 1
    exact funext fun y => congrArg Q.toHomeomorph (dif_pos y.2)
  let A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] Fin Q.numVertices → ℝ :=
    AffineMap.const ℝ _ (Pi.single a 1 : Fin Q.numVertices → ℝ) +
      (Q.triangleDir a b c).toLinearMap.toAffineMap
  exact isPLMap_comp_affine hg (A.comp φ) fun z hz =>
    mem_iUnion₂.2 ⟨_, ht.mem, trianglePoint_mem ht (hφ hz)⟩

section Corners

variable {X : Type*} [TopologicalSpace X] {Q : TriangulationB X} {a b c : Fin Q.numVertices}

/-- The simplex of a point of a triangle. -/
theorem triangleMap_mem_inside_iff (ht : Q.IsTriangle a b c) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ cornerTriangle) {s : Finset (Fin Q.numVertices)} (hs : s ⊆ {a, b, c}) :
    Q.triangleMap a b c q ∈ Q.inside s ↔
      (1 - q 0 - q 1 ≠ 0 ↔ a ∈ s) ∧ (q 0 ≠ 0 ↔ b ∈ s) ∧ (q 1 ≠ 0 ↔ c ∈ s) := by
  obtain ⟨ha, hb, hc, ho⟩ := trianglePoint_apply ht q
  have key (i) := coord_triangleMap ht hq i
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun ⟨h₁, h₂, h₃⟩ i => ?_⟩
  · rw [← ha, ← key]
    exact h a
  · rw [← hb, ← key]
    exact h b
  · rw [← hc, ← key]
    exact h c
  · rw [key]
    by_cases hi : i ∈ ({a, b, c} : Finset _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      exacts [ha ▸ h₁, hb ▸ h₂, hc ▸ h₃]
    · exact iff_of_false (fun h => h (ho i hi)) fun h => hi (hs h)

/-- A point inside a side of a triangle. -/
theorem exists_eq_triangleMap_of_mem_inside (ht : Q.IsTriangle a b c)
    {s : Finset (Fin Q.numVertices)} (hs : s ⊆ {a, b, c}) {x : X} (hx : x ∈ Q.inside s) :
    ∃ q ∈ cornerTriangle, Q.triangleMap a b c q = x :=
  have h := exists_triangleMap_eq ht (x := x) fun i hi => by_contra fun h => hi (hs ((hx i).1 h))
  ⟨_, h.1, h.2⟩

/-- The side of a triangle begins at its first corner. -/
theorem triangleMap_zero_mem (ht : Q.IsTriangle a b c) :
    Q.triangleMap a b c !₂[0, 0] ∈ Q.inside {a} :=
  (triangleMap_mem_inside_iff ht ⟨le_rfl, le_rfl, by simp⟩ (by simp)).2
    ⟨by simp, by simp [ht.ne_ab.symm], by simp [ht.ne_ac.symm]⟩

/-- The side of a triangle ends at its second corner. -/
theorem triangleMap_one_mem (ht : Q.IsTriangle a b c) :
    Q.triangleMap a b c !₂[1, 0] ∈ Q.inside {b} :=
  (triangleMap_mem_inside_iff ht ⟨zero_le_one, le_rfl, by simp⟩ (by simp)).2
    ⟨by simp [ht.ne_ab], by simp, by simp [ht.ne_bc.symm]⟩

/-- The corners of a triangle may be turned. -/
theorem IsTriangle.rotate (ht : Q.IsTriangle a b c) : Q.IsTriangle b c a where
  ne_ab := ht.ne_bc
  ne_ac := ht.ne_ab.symm
  ne_bc := ht.ne_ac.symm
  mem := by
    have : ({b, c, a} : Finset (Fin Q.numVertices)) = {a, b, c} := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact this ▸ ht.mem

theorem triangleMap_rotate (ht : Q.IsTriangle a b c) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ cornerTriangle) :
    Q.triangleMap b c a !₂[q 1, 1 - q 0 - q 1] = Q.triangleMap a b c q := by
  have hq' : (!₂[q 1, 1 - q 0 - q 1] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle :=
    ⟨hq.2.1, by simpa using by linarith [hq.2.2], by simpa using by linarith [hq.1]⟩
  obtain ⟨ha, hb, hc, ho⟩ := trianglePoint_apply ht q
  obtain ⟨hb', hc', ha', ho'⟩ := trianglePoint_apply ht.rotate !₂[q 1, 1 - q 0 - q 1]
  refine Q.ext_coord fun i => ?_
  rw [coord_triangleMap ht hq, coord_triangleMap ht.rotate hq']
  by_cases hi : i ∈ ({a, b, c} : Finset _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [ha, ha']
      simp
    · rw [hb, hb']
      simp
    · rw [hc, hc']
      simp
  · rw [ho i hi, ho' i]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto

end Corners

/-- A side of a triangle is a path along an edge. -/
theorem isEdgePath_triangleMap (hQ : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph)
    {a b c : Fin Q.numVertices} (ht : Q.IsTriangle a b c) :
    IsEdgePath (⋃ i, Q.inside {i}) (Q.inside {a, b}) fun t => Q.triangleMap a b c !₂[t, 0] := by
  have hmem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
      (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle := ⟨h.1, le_rfl, by simpa using h.2⟩
  have hsub : ({a, b} : Finset (Fin Q.numVertices)) ⊆ {a, b, c} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    tauto
  have hc : c ∉ ({a, b} : Finset (Fin Q.numVertices)) := by
    simp [ht.ne_ac.symm, ht.ne_bc.symm]
  have hline (t : ℝ) : (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) = t • !₂[1, 0] := by
    ext i
    fin_cases i <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine isPLMap_congr (isPLMap_triangleMap hQ ht (P := Icc 0 1)
      (LinearMap.toSpanSingleton ℝ _ !₂[1, 0]).toAffineMap fun t h => ?_) fun t _ => ?_
    · change t • !₂[1, 0] ∈ cornerTriangle
      exact hline t ▸ hmem h
    · exact congrArg (Q.triangleMap a b c) (hline t)
  · intro t ht' u hu e
    have := injOn_triangleMap ht (hmem (Ioo_subset_Icc_self ht')) (hmem (Ioo_subset_Icc_self hu)) e
    exact congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) this
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨t, ht', rfl⟩
      refine (triangleMap_mem_inside_iff ht (hmem (Ioo_subset_Icc_self ht')) hsub).2 ⟨?_, ?_, ?_⟩
      · exact iff_of_true (by simpa using (sub_pos.2 ht'.2).ne') (by simp)
      · exact iff_of_true ht'.1.ne' (by simp)
      · exact iff_of_false (fun h => h rfl) hc
    · obtain ⟨q, hq, rfl⟩ := exists_eq_triangleMap_of_mem_inside ht hsub hx
      obtain ⟨h₁, h₂, h₃⟩ := (triangleMap_mem_inside_iff ht hq hsub).1 hx
      have h₃' : q 1 = 0 := by_contra fun h => hc (h₃.1 h)
      have h₁' : 1 - q 0 - q 1 ≠ 0 := h₁.2 (by simp)
      have h₂' : q 0 ≠ 0 := h₂.2 (by simp)
      refine ⟨q 0, ⟨hq.1.lt_of_ne' h₂', lt_of_le_of_ne (by linarith [hq.2.2]) fun h => h₁' ?_⟩, ?_⟩
      · rw [h, h₃', sub_self, sub_zero]
      · refine congrArg (Q.triangleMap a b c) ?_
        ext i
        fin_cases i
        exacts [rfl, h₃'.symm]
  · exact mem_iUnion.2 ⟨a, triangleMap_zero_mem ht⟩
  · exact mem_iUnion.2 ⟨b, triangleMap_one_mem ht⟩

/-- A triangle is a polygon with three sides. -/
theorem exists_isCellMap (hQ : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph) {a b c : Fin Q.numVertices}
    (ht : Q.IsTriangle a b c) : ∃ g : ℂ → S, IsCellMap (⋃ i, Q.inside {i})
      (Q.inside '' {s | s ∈ Q.faces ∧ s.card = 2}) (Q.inside {a, b, c}) 3 g := by
  obtain ⟨K, hK, hKb, ⟨A, hA⟩, hKmem, hKopen, hKside⟩ :=
    isNumbering_corners.exists_squareMap isPolygon_corners
  let φ : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toLinearEquiv.toLinearMap
  have hφ (z : ℂ) : φ z = !₂[z.re, z.im] := by
    ext i
    fin_cases i <;> simp [φ, Complex.orthonormalBasisOneI_repr_apply]
  have hpoly (z : ℂ) : z ∈ polygon (univ : Set (Fin 3)) (· + 1) ![0, 1, Complex.I] ↔
      φ z ∈ cornerTriangle := by
    have h : φ z ∈ cornerTriangle ↔ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1 := by rw [hφ]; rfl
    rw [h]
    simp only [polygon, sideHeight, cross, Fin.forall_fin_succ, mem_ofPred_eq]
    simp
    constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2]
  have hopen (z : ℂ) : z ∈ openPolygon (univ : Set (Fin 3)) (· + 1) ![0, 1, Complex.I] ↔
      0 < z.re ∧ 0 < z.im ∧ 0 < 1 - z.re - z.im := by
    simp only [openPolygon, sideHeight, cross, Fin.forall_fin_succ, mem_ofPred_eq]
    simp
    constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2]
  have hmem {z : ℂ} (hz : z ∈ unitSquare) : φ (K z) ∈ cornerTriangle :=
    (hpoly _).1 ((hKmem z).2 hz)
  refine ⟨fun z => Q.triangleMap a b c (φ (K z)), by norm_num, ?_, ?_, ?_, ?_⟩
  · exact isPLMap_comp_selection (isPLMap_triangleMap hQ ht φ.toAffineMap fun z => (hpoly z).1)
      hK.continuousOn (fun z hz => (hKmem z).2 hz) A fun z _ => hA z
  · intro z hz z' hz' e
    exact hKb.1 (Complex.orthonormalBasisOneI.repr.injective
      (injOn_triangleMap ht (hmem (openUnitSquare_subset hz)) (hmem (openUnitSquare_subset hz')) e))
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩
      have h := (hopen _).1 ((hKopen z).2 hz)
      refine (triangleMap_mem_inside_iff ht (hmem (openUnitSquare_subset hz)) subset_rfl).2 ?_
      rw [hφ]
      exact ⟨iff_of_true h.2.2.ne' (by simp), iff_of_true h.1.ne' (by simp),
        iff_of_true h.2.1.ne' (by simp)⟩
    · obtain ⟨q, hq, rfl⟩ := exists_eq_triangleMap_of_mem_inside ht subset_rfl hx
      obtain ⟨h₁, h₂, h₃⟩ := (triangleMap_mem_inside_iff ht hq subset_rfl).1 hx
      obtain ⟨w, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective q
      obtain ⟨z, rfl⟩ := hKb.2 w
      refine ⟨z, (hKopen z).1 ((hopen _).2 ⟨?_, ?_, ?_⟩), rfl⟩
      · exact hq.1.lt_of_ne' (h₂.2 (by simp))
      · exact hq.2.1.lt_of_ne' (h₃.2 (by simp))
      · have h := hq.2.2
        exact lt_of_le_of_ne (by simpa [sub_sub] using h) (h₁.2 (by simp)).symm
  · intro j
    have hedge {u v w : Fin Q.numVertices} (h : Q.IsTriangle u v w) :
        Q.inside {u, v} ∈ Q.inside '' {s | s ∈ Q.faces ∧ s.card = 2} :=
      ⟨_, ⟨Q.down_closed _ h.mem _ (by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        tauto) (Finset.insert_nonempty _ _), Finset.card_pair h.ne_ab⟩, rfl⟩
    have h1 {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
        (!₂[1 - t, t] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle :=
      ⟨sub_nonneg.2 h.2, h.1, by simp⟩
    have h2 {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
        (!₂[0, 1 - t] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle :=
      ⟨le_rfl, sub_nonneg.2 h.2, by simpa using h.1⟩
    have key : ∀ j : Fin 3, ∃ e ∈ Q.inside '' {s | s ∈ Q.faces ∧ s.card = 2},
        IsEdgePath (⋃ i, Q.inside {i}) e fun t =>
          Q.triangleMap a b c (φ (sidePoint (· + 1) ![0, 1, Complex.I] j t))
      | 0 => ⟨_, hedge ht, (isEdgePath_triangleMap hQ ht).congr fun t h => by
          simp [hφ, sidePoint_eq]⟩
      | 1 => ⟨_, hedge ht.rotate, (isEdgePath_triangleMap hQ ht.rotate).congr fun t h => by
          have e := triangleMap_rotate ht (h1 h)
          have e' : φ (sidePoint (· + 1) ![0, 1, Complex.I] 1 t) = !₂[1 - t, t] := by
            simp [hφ, sidePoint_eq, ← sub_eq_add_neg]
          simp only [e', ← e]
          simp⟩
      | 2 => ⟨_, hedge ht.rotate.rotate,
          (isEdgePath_triangleMap hQ ht.rotate.rotate).congr fun t h => by
          have e := triangleMap_rotate ht (h2 h)
          have e₁ := triangleMap_rotate ht.rotate (h1 h)
          have e' : φ (sidePoint (· + 1) ![0, 1, Complex.I] 2 t) = !₂[0, 1 - t] := by
            simp [hφ, sidePoint_eq, ← sub_eq_add_neg]
          simp only [e', ← e]
          simp at e₁ ⊢
          exact e₁.symm⟩
    obtain ⟨e, he, h⟩ := key j
    exact ⟨e, he, h.congr fun t ht' => congrArg (Q.triangleMap a b c)
      (congrArg φ (hKside j trivial t ht'))⟩

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A simplex of a triangulated surface has at most three vertices. -/
theorem card_le_three {s : Finset (Fin Q.numVertices)} (hs : s ∈ Q.faces) : s.card ≤ 3 :=
  have h := Q.isClosedManifold_stdRealization
  FinePattern.card_le_three_of_surface Q.complex
    (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 h).1 hs

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- An edge of a triangulated surface lies in a triangle. -/
theorem exists_isTriangle {a b : Fin Q.numVertices} (hab : a ≠ b) (h : {a, b} ∈ Q.faces) :
    ∃ c, Q.IsTriangle a b c := by
  obtain ⟨s, hs, hsub, hcard⟩ := FinePattern.exists_triangle_superset Q.complex
    (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 Q.isClosedManifold_stdRealization).1 h
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (s \ {a, b}).card = 1 by
    rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab])
  have hcs : c ∉ ({a, b} : Finset (Fin Q.numVertices)) :=
    (Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)).2
  have he : ({a, b, c} : Finset (Fin Q.numVertices)) = s := by
    rw [← Finset.union_sdiff_of_subset hsub, hc, Finset.insert_union, Finset.singleton_union]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcs
  exact ⟨c, hab, Ne.symm hcs.1, Ne.symm hcs.2, he ▸ hs⟩

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A vertex of a triangulated surface lies on an edge. -/
theorem exists_pair_mem_faces (a : Fin Q.numVertices) : ∃ b, a ≠ b ∧ {a, b} ∈ Q.faces := by
  have h := Q.isClosedManifold_stdRealization
  obtain ⟨s, hs, hsub, hcard⟩ := FinePattern.exists_triangle_superset Q.complex
    (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 h).1 (Q.singleton_mem a)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin Q.numVertices)).card < s.card by
      rw [hcard, Finset.card_singleton]; norm_num)
  exact ⟨b, fun e => hba (Finset.mem_singleton.2 e.symm), Q.down_closed s hs _
    (Finset.insert_subset (hsub (Finset.mem_singleton_self a)) (Finset.singleton_subset_iff.2 hb))
    (Finset.insert_nonempty _ _)⟩

/-- **A triangulation of a surface is a PLCW decomposition.** -/
theorem isPLCWDecomposition (hQ : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph) :
    IsPLCWDecomposition (⋃ i, Q.inside {i}) (Q.inside '' {s | s ∈ Q.faces ∧ s.card = 2})
      (Q.inside '' {s | s ∈ Q.faces ∧ s.card = 3}) where
  finite_vertices := finite_iUnion fun i => (subsingleton_inside_singleton i).finite
  finite_edges := (toFinite _).image _
  finite_cells := (toFinite _).image _
  exists_path := by
    rintro _ ⟨s, ⟨hs, hcard⟩, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
    obtain ⟨c, hc⟩ := exists_isTriangle hab hs
    exact ⟨_, isEdgePath_triangleMap hQ hc⟩
  exists_map := by
    rintro _ ⟨s, ⟨hs, hcard⟩, rfl⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
    obtain ⟨g, hg⟩ := exists_isCellMap hQ ⟨hab, hac, hbc, hs⟩
    exact ⟨3, g, hg⟩
  existsUnique x := by
    obtain ⟨s, hs, hx⟩ := Q.exists_mem_inside x
    have hcard := card_le_three hs
    have hpos := (Q.nonempty_of_mem s hs).card_pos
    have hP {y : S} (hy : y ∈ ⋃ i, Q.inside {i}) (hxy : x = y) : s.card = 1 := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      rw [eq_of_mem_inside hx (hxy ▸ hi), Finset.card_singleton]
    have hc {n : ℕ} {e : Set S} (he : e ∈ Q.inside '' {s | s ∈ Q.faces ∧ s.card = n})
        (hxe : x ∈ e) : s.card = n ∧ e = Q.inside s := by
      obtain ⟨t, ht, rfl⟩ := he
      obtain rfl := eq_of_mem_inside hx hxe
      exact ⟨ht.2, rfl⟩
    obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
      refine ⟨.inl ⟨x, mem_iUnion.2 ⟨i, hx⟩⟩, rfl, ?_⟩
      rintro (⟨y, hy⟩ | ⟨e, he⟩ | ⟨e, he⟩) hxe
      · exact congrArg Sum.inl (Subtype.ext (mem_singleton_iff.1 hxe).symm)
      · have := (hc he hxe).1
        omega
      · have := (hc he hxe).1
        omega
    · refine ⟨.inr (.inl ⟨_, s, ⟨hs, h⟩, rfl⟩), hx, ?_⟩
      rintro (⟨y, hy⟩ | ⟨e, he⟩ | ⟨e, he⟩) hxe
      · have := hP hy (mem_singleton_iff.1 hxe)
        omega
      · exact congrArg (fun e => Sum.inr (Sum.inl e)) (Subtype.ext (hc he hxe).2)
      · have := (hc he hxe).1
        omega
    · refine ⟨.inr (.inr ⟨_, s, ⟨hs, h⟩, rfl⟩), hx, ?_⟩
      rintro (⟨y, hy⟩ | ⟨e, he⟩ | ⟨e, he⟩) hxe
      · have := hP hy (mem_singleton_iff.1 hxe)
        omega
      · have := (hc he hxe).1
        omega
      · exact congrArg (fun e => Sum.inr (Sum.inr e)) (Subtype.ext (hc he hxe).2)

end TriangulationB
