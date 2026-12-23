/-
The centre of a face seen from the tetrahedra at it.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Velocity

/-!
# The centre of a face

The two tetrahedra at an inner triangle fill a neighbourhood of its centre, and they give the
step from the lowest to the highest vertex of the triangle one differential there, that of the
line through the centre.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.facePoint`: the centre of a face.

## Main results

* `FieldTheoryResults.Orbifold.Dual.hasMFDerivAt_triangleLine`: the step along a face.
* `FieldTheoryResults.Orbifold.Dual.cellFrame_eq_of_face`: tetrahedra at one triangle agree along it.
* `FieldTheoryResults.Orbifold.Dual.eventually_exists_mem_simplex`: the tetrahedra at a face fill a
  neighbourhood of its centre.
-/

open Set Filter Function AbstractSimplicialComplex DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}

variable (T) in
/-- The centre of the face of a tetrahedron without the vertex `i`. -/
def facePoint (s : T.Simplex 3) (i : Fin 4) : M :=
  cellPoint T s (faceCentre i)

/-- The coordinates along a line. -/
theorem bary_add_smul (z b : ℝ × ℝ × ℝ) (τ : ℝ) : bary (z + τ • b) = bary z + τ • rate b := by
  simp [bary, add_assoc]

/-- The centre of a face in coordinates is in the closed tetrahedron. -/
theorem faceCentre_mem (i : Fin 4) : faceCentre i ∈ closedCell := fun j => by
  rw [bary_faceCentre]
  refine Fin.succAboveCases i (by simp) (fun k => ?_) j
  fin_cases k <;> simp

/-- The coordinates of the centre of a face. -/
theorem cellCoord_facePoint (s : T.Simplex 3) (i : Fin 4) :
    cellCoord T s (facePoint T s i) = faceCentre i :=
  cellCoord_cellPoint s (faceCentre_mem i)

/-- The centre of a face has the coordinates a third at its vertices. -/
theorem coordinates_facePoint (s : T.Simplex 3) (i : Fin 4) (v : Fin T.numVertices) :
    coordinates T (facePoint T s i) v = if v ∈ (s.face i).1 then 1 / 3 else 0 := by
  by_cases hv : v ∈ s.1
  · obtain ⟨j, rfl⟩ : v ∈ Set.range s.vertex := by
      show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
      rw [Finset.range_orderEmbOfFin]
      exact hv
    rw [facePoint, coordinates_cellPoint s (faceCentre_mem i), bary_faceCentre]
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · rw [Fin.insertNth_apply_same, if_neg]
      exact fun h => (Finset.mem_erase.1 h).1 rfl
    · rw [Fin.insertNth_apply_succAbove, if_pos]
      · fin_cases k <;> rfl
      · exact Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne i k (s.vertex.injective e),
          Finset.orderEmbOfFin_mem _ _ _⟩
  · rw [if_neg (show v ∉ (s.face i).1 from fun h => hv (Finset.mem_of_mem_erase h))]
    exact (EulerVect.carrier_subset_iff.1
      (EulerVect.mem_simplex_iff_carrier_subset.1 (cellPoint_mem s _))).2 v hv

/-- Faces with one triangle have one centre. -/
theorem facePoint_eq {s s' : T.Simplex 3} {i i' : Fin 4} (h : s'.face i' = s.face i) :
    facePoint T s' i' = facePoint T s i :=
  EulerVect.coords_injective (T := T) <| funext fun v => by
    show coordinates T _ v = coordinates T _ v
    rw [coordinates_facePoint, coordinates_facePoint, h]

/-- A point of a face with given coordinates is one point of all tetrahedra at it. -/
theorem cellPoint_eq_of_face {s s' : T.Simplex 3} {i i' : Fin 4} (h : s'.face i' = s.face i)
    {z z' : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) (hz' : z' ∈ closedCell) (hi : bary z i = 0)
    (hi' : bary z' i' = 0) (hk : ∀ k, bary z' (i'.succAbove k) = bary z (i.succAbove k)) :
    cellPoint T s' z' = cellPoint T s z := by
  have h0 : ∀ (q : T.Simplex 3) (j : Fin 4) {y : ℝ × ℝ × ℝ}, y ∈ closedCell → bary y j = 0 →
      ∀ v ∉ (q.face j).1, coordinates T (cellPoint T q y) v = 0 := fun q j y hy hj v hv => by
    by_cases hvq : v = q.vertex j
    · rw [hvq, coordinates_cellPoint q hy, hj]
    · exact (EulerVect.carrier_subset_iff.1 (EulerVect.mem_simplex_iff_carrier_subset.1
        (cellPoint_mem q y))).2 v fun hm => hv (Finset.mem_erase.2 ⟨hvq, hm⟩)
  refine EulerVect.coords_injective (T := T) (funext fun v => ?_)
  show coordinates T _ v = coordinates T _ v
  by_cases hv : v ∈ (s.face i).1
  · obtain ⟨k, rfl⟩ : v ∈ Set.range (s.face i).vertex := by
      show v ∈ Set.range ((s.face i).1.orderEmbOfFin (s.face i).2.2)
      rw [Finset.range_orderEmbOfFin]
      exact hv
    rw [s.vertex_face, coordinates_cellPoint s hz, ← hk k, ← coordinates_cellPoint s' hz',
      ← s'.vertex_face, h, s.vertex_face]
  · rw [h0 s i hz hi v hv, h0 s' i' hz' hi' v (h ▸ hv)]

/-- The line through the centre of a face, in the coordinates of a tetrahedron at it. -/
theorem eventually_cellCoord_triangleLine (s : T.Simplex 3) (i : Fin 4) :
    ∀ᶠ τ : ℝ in 𝓝 0, triangleLine (s.face i) τ ∈ T.simplex s.1 ∧
      cellCoord T s (triangleLine (s.face i) τ) = faceCentre i + τ • faceStep i := by
  filter_upwards [Ioo_mem_nhds (show (-1 / 3 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 3 by
    norm_num)] with τ hτ
  have hcl : max (-1 / 3 : ℝ) (min (1 / 3) τ) = τ := by
    rw [min_eq_right hτ.2.le, max_eq_right hτ.1.le]
  obtain ⟨x, hx, hpt⟩ : ∃ x : stdSimplex ℝ (Fin 3),
      x.1 = ![1 / 3 - max (-1 / 3) (min (1 / 3) τ), 1 / 3,
        1 / 3 + max (-1 / 3) (min (1 / 3) τ)] ∧
        triangleLine (s.face i) τ = (s.face i).toSingular x :=
    ⟨⟨_, _⟩, rfl, rfl⟩
  have hc : ∀ v, coordinates T (triangleLine (s.face i) τ) v =
      (stdSimplex.map (s.face i).vertex x : Fin T.numVertices → ℝ) v := fun v => by
    rw [hpt]
    exact congrFun (EulerVect.coords_toHomeomorph _) v
  have hsub : ∀ v ∉ s.1, coordinates T (triangleLine (s.face i) τ) v = 0 := fun v hv => by
    rw [hc, map_vertex_apply_of_notMem _ _ fun h => hv (Finset.mem_of_mem_erase h)]
  refine ⟨EulerVect.mem_simplex_iff_carrier_subset.2 fun v hv => by_contra fun h =>
    EulerVect.mem_carrier.1 hv (hsub v h), ?_⟩
  refine (congrArg lastThree (funext fun j => ?_)).trans (lastThree_bary _)
  rw [bary_add_smul, bary_faceCentre, rate_faceStep]
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · rw [hc, map_vertex_apply_of_notMem _ _ fun h => (Finset.mem_erase.1 h).1 rfl]
    simp
  · rw [hc, ← s.vertex_face i k, map_vertex_apply, hx, hcl]
    fin_cases k <;> simp [sub_eq_add_neg]

variable [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]

/-- **The step along a face** is carried by any tetrahedron at it to the velocity of the line
through the centre. -/
theorem hasMFDerivAt_triangleLine (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3)
    (i : Fin 4) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (triangleLine (s.face i)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (cellFrame T s (faceCentre i) (faceStep i))) := by
  set l : ℝ → ℝ × ℝ × ℝ := fun τ => faceCentre i + τ • faceStep i with hl
  set S := l ⁻¹' closedCell
  have hl0 : l 0 = faceCentre i := by simp [hl]
  have hd : HasDerivAt l (faceStep i) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (faceStep i)).const_add _).congr_deriv (one_smul ℝ _)
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), l τ ∈ closedCell ∧
      triangleLine (s.face i) τ = cellPoint T s (l τ) := by
    filter_upwards [eventually_cellCoord_triangleLine s i] with τ ⟨hτ, hτ'⟩
    have e : l τ = cellCoord T s (triangleLine (s.face i) τ) := hτ'.symm
    exact ⟨e ▸ cellCoord_mem hτ, by rw [e, cellPoint_cellCoord hτ]⟩
  have hP : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (cellPoint T s) closedCell (l 0)
      (cellFrame T s (faceCentre i)) := by
    rw [hl0]
    exact hasMFDerivWithinAt_cellPoint hT s (faceCentre_mem i)
  have hc := ((hP.comp (0 : ℝ) hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    (fun _ h => h : MapsTo l S closedCell)).hasMFDerivAt (hev.mono fun _ h => h.1)
    ).congr_of_eventuallyEq (hev.mono fun _ h => h.2)
  refine hc.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  show cellFrame T s (faceCentre i) ((1 : ℝ) • faceStep i) =
    (1 : ℝ) • cellFrame T s (faceCentre i) (faceStep i)
  rw [map_smul]

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- A short line from the centre of a face along the face stays in the closed tetrahedron. -/
theorem eventually_faceLine_mem {i : Fin 4} {a : ℝ × ℝ × ℝ} (ha : rate a i = 0) :
    ∀ᶠ τ : ℝ in 𝓝 0, faceCentre i + τ • a ∈ closedCell := by
  refine eventually_all.2 fun m => ?_
  simp only [bary_add_smul, bary_faceCentre, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Fin.succAboveCases i ?_ (fun k => ?_) m
  · filter_upwards with τ
    simp [ha]
  · have hc : Continuous fun τ : ℝ => (1 / 3 : ℝ) + τ * rate a (i.succAbove k) := by fun_prop
    filter_upwards [(hc.tendsto 0).eventually_const_lt
      (show (0 : ℝ) < 1 / 3 + 0 * rate a (i.succAbove k) by norm_num)] with τ hτ
    rw [Fin.insertNth_apply_succAbove]
    refine le_of_lt (lt_of_lt_of_eq hτ ?_)
    fin_cases k <;> rfl

/-- The velocity of a line from the centre of a face along the face. -/
theorem hasMFDerivAt_faceLine (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3) {i : Fin 4}
    {a : ℝ × ℝ × ℝ} (ha : rate a i = 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (cellPoint T s ∘ fun τ : ℝ => faceCentre i + τ • a) (0 : ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ (cellFrame T s (faceCentre i) a)) := by
  have hl : HasDerivAt (fun τ : ℝ => faceCentre i + τ • a) a 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add _).congr_deriv (one_smul ℝ _)
  have hP : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (cellPoint T s) closedCell
      (faceCentre i + (0 : ℝ) • a) (cellFrame T s (faceCentre i)) := by
    rw [zero_smul, add_zero]
    exact hasMFDerivWithinAt_cellPoint hT s (faceCentre_mem i)
  refine ((hP.comp (0 : ℝ) hl.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    fun _ h => h).hasMFDerivAt (eventually_faceLine_mem ha)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
  show cellFrame T s (faceCentre i) ((1 : ℝ) • a) = (1 : ℝ) • cellFrame T s (faceCentre i) a
  rw [map_smul]

/-- Two tetrahedra at one triangle carry its step to one vector. -/
theorem cellFrame_faceStep_eq (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s s' : T.Simplex 3}
    {i i' : Fin 4} (h : s'.face i' = s.face i) :
    cellFrame T s' (faceCentre i') (faceStep i') = cellFrame T s (faceCentre i) (faceStep i) := by
  have e := (hasMFDerivAt_triangleLine hT s i).mfderiv
  rw [← h, (hasMFDerivAt_triangleLine hT s' i').mfderiv] at e
  exact (one_smul ℝ _).symm.trans ((DFunLike.congr_fun e (1 : ℝ)).trans (one_smul ℝ _))

/-- **Two tetrahedra at one triangle agree along it**: velocities with no rate at the opposite
vertices and one rate at each vertex of the triangle are carried to one vector. -/
theorem cellFrame_eq_of_face (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s s' : T.Simplex 3}
    {i i' : Fin 4} (h : s'.face i' = s.face i) {a a' : ℝ × ℝ × ℝ} (ha : rate a i = 0)
    (ha' : rate a' i' = 0) (hk : ∀ k, rate a' (i'.succAbove k) = rate a (i.succAbove k)) :
    cellFrame T s' (faceCentre i') a' = cellFrame T s (faceCentre i) a := by
  have hsame : ∀ k, bary (faceCentre i') (i'.succAbove k) = bary (faceCentre i) (i.succAbove k) :=
    fun k => by simp [bary_faceCentre]
  set S := {τ : ℝ | faceCentre i + τ • a ∈ closedCell ∧ faceCentre i' + τ • a' ∈ closedCell}
  have hS : S ∈ 𝓝 (0 : ℝ) := (eventually_faceLine_mem ha).and (eventually_faceLine_mem ha')
  have heq : (cellPoint T s' ∘ fun τ : ℝ => faceCentre i' + τ • a') =ᶠ[𝓝 0]
      (cellPoint T s ∘ fun τ : ℝ => faceCentre i + τ • a) := by
    filter_upwards [hS] with τ hτ
    show cellPoint T s' _ = cellPoint T s _
    refine cellPoint_eq_of_face h hτ.1 hτ.2 ?_ ?_ fun k => ?_
    all_goals simp only [bary_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp [bary_faceCentre, ha]
    · simp [bary_faceCentre, ha']
    · rw [hsame, hk]
  have e : ContinuousLinearMap.toSpanSingleton ℝ (cellFrame T s (faceCentre i) a) =
      ContinuousLinearMap.toSpanSingleton ℝ (cellFrame T s' (faceCentre i') a') :=
    hasMFDerivAt_unique ((hasMFDerivAt_faceLine hT s ha).congr_of_eventuallyEq heq)
      (hasMFDerivAt_faceLine hT s' ha')
  have e1 := DFunLike.congr_fun e (1 : ℝ)
  change (1 : ℝ) • cellFrame T s (faceCentre i) a = (1 : ℝ) • cellFrame T s' (faceCentre i') a'
    at e1
  rw [one_smul, one_smul] at e1
  exact e1.symm

variable [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- **The tetrahedra at a face fill a neighbourhood of its centre.** -/
theorem eventually_exists_mem_simplex (s : T.Simplex 3) (i : Fin 4) :
    ∀ᶠ y in 𝓝 (facePoint T s i), ∃ a : TetFace T,
      a.1.face a.2 = s.face i ∧ y ∈ T.simplex a.1.1 := by
  have hpos : ∀ᶠ y in 𝓝 (facePoint T s i), ∀ v ∈ (s.face i).1, 0 < coordinates T y v := by
    refine (Finset.eventually_all _).2 fun v hv => ?_
    refine (((continuous_apply v).comp (EulerVect.continuous_coords (T := T))).tendsto _
      ).eventually_const_lt ?_
    show 0 < coordinates T (facePoint T s i) v
    rw [coordinates_facePoint, if_pos hv]
    norm_num
  filter_upwards [hpos] with y hy
  have hsub : (s.face i).1 ⊆ EulerVect.carrier T y := fun v hv =>
    EulerVect.mem_carrier.2 (hy v hv).ne'
  obtain ⟨q, hqf, hq, hq4⟩ := T.exists_tetrahedron_superset
    (EulerVect.carrier_mem_faces (T := T) y)
  obtain ⟨a, ha, ha'⟩ := exists_tetFace_of_mem_tetsAt T (t := s.face i) (q := q)
    (Finset.mem_filter.2 ⟨T.toPolyhedral.mem_tets.2 ⟨hqf, hq4⟩, hsub.trans hq⟩)
  exact ⟨a, ha', EulerVect.mem_simplex_iff_carrier_subset.2 (ha ▸ hq)⟩

end FieldTheoryResults.Orbifold.Dual

end
