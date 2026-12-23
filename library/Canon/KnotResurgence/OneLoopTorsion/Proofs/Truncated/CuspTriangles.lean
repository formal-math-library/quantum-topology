/-
The cusp tori inside the subdivided truncated triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.ChainMap
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Surface

/-!
# The cusp tori as subcomplexes

A simplex of the subdivided truncated triangulation lies in a cusp torus exactly when all its sets
of dimensions contain `0` and the first vertex of its flag is at that cusp.  On these simplices the
null vectors of the ideal vertices give a parallel section, and the orders of the vertices and of
the dimensions give signs to the triangles.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.cuspSection`: the parallel section.
* `SpineCalculus.OneLoop.Truncated.cuspSigning`: the signs of the triangles at a cusp.

## Main results

* `SpineCalculus.OneLoop.Truncated.exists_carrier_subset_cuspTorus`: the tori are subcomplexes.
* `SpineCalculus.OneLoop.Truncated.edgeLoop_mulVec_cuspSection`: the section is parallel.
* `SpineCalculus.OneLoop.Truncated.isTriangleSigning_cuspSigning`: the signs lie on the torus.
-/

noncomputable section

open Finset Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus.OneLoop.Truncated

/-- The set of dimensions with `0` added. -/
def withZero (D : Dims) : Dims :=
  ⟨insert 0 D.1, insert_nonempty _ _, fun e =>
    D.2.2 ((subset_singleton_iff.1 ((subset_insert (0 : Fin 4) D.1).trans e.subset)).resolve_left
      D.2.1.ne_empty)⟩

/-- The triangle on a truncation triangle of an order of the positive dimensions. -/
def cuspTri (σ : Perm (Fin 3)) : Shape 2 :=
  ⟨![withZero allDims, withZero (firstTwo σ), withZero (firstDim σ)], by
    intro i j hij
    revert σ i j
    decide +kernel⟩

/-- The sets of these triangles contain `0`. -/
theorem zero_mem_cuspTri : ∀ (σ : Perm (Fin 3)) (i : Fin 3), (0 : Fin 4) ∈ ((cuspTri σ).1 i).1 := by
  decide +kernel

/-- The order is determined by the triangle. -/
theorem cuspTri_injective : Function.Injective cuspTri := by
  decide +kernel

set_option synthInstance.maxSize 400 in
/-- A triangle of sets with `0` is that of an order. -/
theorem exists_cuspTri_eq {c : Shape 2} (h : ∀ i, (0 : Fin 4) ∈ (c.1 i).1) :
    ∃ σ, cuspTri σ = c := by
  have key : ∀ A B C : Dims, (0 : Fin 4) ∈ A.1 → (0 : Fin 4) ∈ B.1 → (0 : Fin 4) ∈ C.1 →
      B.1 ⊆ A.1 → B.1 ≠ A.1 → C.1 ⊆ B.1 → C.1 ≠ B.1 → ∃ σ : Perm (Fin 3),
        withZero allDims = A ∧ withZero (firstTwo σ) = B ∧ withZero (firstDim σ) = C := by
    decide +kernel
  have hlt : ∀ {i j : Fin 3}, i < j → (c.1 j).1 ⊆ (c.1 i).1 ∧ (c.1 j).1 ≠ (c.1 i).1 :=
    fun hij => ⟨(c.2 hij).le, (c.2 hij).ne⟩
  obtain ⟨h10, h10'⟩ := hlt (i := 0) (j := 1) (by decide)
  obtain ⟨h21, h21'⟩ := hlt (i := 1) (j := 2) (by decide)
  obtain ⟨σ, h0, h1, h2⟩ := key _ _ _ (h 0) (h 1) (h 2) h10 h10' h21 h21'
  refine ⟨σ, Subtype.ext (funext fun i => ?_)⟩
  fin_cases i
  exacts [h0, h1, h2]

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Flags with one chain of all cells are equal. -/
theorem eq_of_cls_univ_eq {D : Finset (Fin 4)} (hD : D = univ) {x y : Flag T}
    (h : cls D x = cls D y) : x = y := by
  refine eq_of_cls_eq (fun x : Flag T => x) ?_ h
  rintro ⟨t, π⟩ ⟨t', π'⟩ (⟨ht, hs⟩ | ⟨h3, -⟩)
  · obtain rfl : t' = t := ht
    refine Prod.ext rfl (Equiv.ext fun i => ?_)
    have h1 := (hs i (hD ▸ mem_univ i) i).2 le_rfl
    have h2 := (hs (π.symm (π' i)) (hD ▸ mem_univ _) i).1 le_rfl
    exact (π.eq_symm_apply.1 (le_antisymm h2 h1))
  · exact absurd (hD ▸ mem_univ 3) h3

/-- The first coordinate of a point with decreasing coordinates is at most `2 / 3`, with equality
at height zero. -/
theorem ofDrops_drop_zero_eq_iff {q : Fin 4 → ℝ} {s : ℝ} (h : IsPrismWeight q s) :
    ofDrops (drop q s) 0 = 2 / 3 ↔ s = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := drop_apply q s
  have hs := h.sum
  rw [Fin.sum_univ_four, h.zero] at hs
  have := h.nonneg 1; have := h.nonneg 2; have := h.nonneg 3
  have e : ofDrops (drop q s) 0 = 2 / 3 - s * (2 / 3 - q 1 / 2 - q 2 / 3 - q 3 / 4) := by
    rw [ofDrops_eq]
    simp only [Matrix.cons_val_zero, h0, h1, h2, h3]
    ring
  rw [e, sub_eq_self, mul_eq_zero, or_iff_left (by intro e; linarith)]

variable (hI : ∀ t a, T.ideal t a)

include hI in
/-- **A point of a simplex is on a cusp torus** when the weighted sets contain `0` and the flag
starts at that cusp. -/
theorem shapePoint_mem_cuspTorus_iff {n : ℕ} (c : Shape n) (x : Flag T)
    (l : stdSimplex ℝ (Fin (n + 1))) {h : T.Cusp} :
    shapePoint c x l ∈ T.cuspTorus h ↔
      (∀ i, l.1 i ≠ 0 → (0 : Fin 4) ∈ (c.1 i).1) ∧ T.cuspAt x.1 (x.2 0) = h := by
  have hp := isPrismWeight_shapeWeight c l.2
  set p := truncPoint c x l with hpdef
  have hp0 : (p : Fin 4 → ℝ) (x.2 0) =
      ofDrops (drop (dimWeight (shapeWeight c l.1)) (heightWeight (shapeWeight c l.1))) 0 := by
    simp [p, truncPoint]
  have hheight : heightWeight (shapeWeight c l.1) = 0 ↔
      ∀ i, l.1 i ≠ 0 → (0 : Fin 4) ∈ (c.1 i).1 := by
    rw [heightWeight_shapeWeight,
      sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs <;> simp [l.2.1 i]]
    refine ⟨fun e i hi => by_contra fun hm => hi ?_, fun e i _ => ?_⟩
    · simpa [hm] using e i (mem_univ i)
    · by_cases hi : l.1 i = 0
      · simp [hi]
      · simp [e i hi]
  constructor
  · intro hmem
    have hsurf : shapePoint c x l ∈ T.truncationSurface :=
      Peripheral.iUnion_cuspTorus hI ▸ Set.mem_iUnion.2 ⟨h, hmem⟩
    rw [← tetMap_truncPoint c x l] at hsurf
    have hmax : Peripheral.maxCoord (p : Fin 4 → ℝ) = 2 / 3 :=
      (Peripheral.level_tetMap (T := T) x.1 p).symm.trans
        ((Peripheral.mem_truncationSurface_iff hI).1 hsurf)
    obtain ⟨a, ha⟩ := Peripheral.exists_maxCoord_eq (p : Fin 4 → ℝ)
    have hle : (p : Fin 4 → ℝ) a ≤ (p : Fin 4 → ℝ) (x.2 0) := by
      rw [hp0]
      exact antitone_ofDrops hp.drop_nonneg (Fin.zero_le _)
    have h23 : (p : Fin 4 → ℝ) (x.2 0) = 2 / 3 :=
      le_antisymm (p.2.2 _ (hI _ _)) (by rw [← hmax, ha]; exact hle)
    refine ⟨hheight.1 ((ofDrops_drop_zero_eq_iff hp).1 (hp0.symm.trans h23)), ?_⟩
    exact (Peripheral.surfaceMap_mem_cuspTorus_iff hI
      (⟨(x.1, x.2 0), p.1, p.2.1, h23⟩ : SurfacePoint T)).1
      (by rw [surfaceMap_apply]; exact hmem)
  · rintro ⟨h0, rfl⟩
    exact mem_cuspTorus_iff.2 ⟨x.1, p, x.2 0, hI _ _, rfl,
      hp0.trans ((ofDrops_drop_zero_eq_iff hp).2 (hheight.2 h0)), rfl⟩

/-- The points of the closed simplex on some vertices of a simplex. -/
theorem mem_carrier_image_iff {n : ℕ} (c : Shape n) (x : Flag T) (J : Finset (Fin (n + 1)))
    {m : M} :
    m ∈ (triangulation hI).carrier (J.image fun i => number T ((cellAt c x).vertex i)) ↔
      ∃ l : stdSimplex ℝ (Fin (n + 1)), (∀ i ∉ J, l.1 i = 0) ∧ shapePoint c x l = m := by
  classical
  set a := cellAt c x with ha
  have hinj := (strictMono_number_vertex a).injective
  have hsub : J.image (fun i => number T (a.vertex i)) ⊆ a.support := image_subset_image
      (subset_univ J)
  constructor
  · rintro ⟨⟨w, hw'⟩, hw, rfl⟩
    obtain ⟨l, hl, rfl⟩ := exists_cellVec_eq a
      ⟨hw.1, fun j hj => hw.2 j fun e => hj (hsub e)⟩
    refine ⟨⟨l, hl⟩, fun i hi => ?_, (toHomeomorph_cellVec hI c x ⟨l, hl⟩ hw').symm⟩
    have := hw.2 (number T (a.vertex i)) fun e => hi ?_
    · simp only [cellVec] at this
      rwa [sum_eq_single i (fun k _ hk => if_neg fun e => hk (hinj e)) (by simp),
        if_pos rfl] at this
    · obtain ⟨k, hk, e⟩ := mem_image.1 e
      exact hinj e ▸ hk
  · rintro ⟨l, hl, rfl⟩
    have hw := cellVec_mem_closedFace a l.2
    refine ⟨⟨cellVec a l.1, Set.mem_biUnion ⟨n, a, rfl⟩ hw⟩,
      ⟨hw.1, fun j hj => ?_⟩, toHomeomorph_cellVec hI c x l _⟩
    show cellVec a l.1 j = 0
    simp only [cellVec]
    refine sum_eq_zero fun i _ => ite_eq_right_iff.2 fun e => ?_
    exact hl i fun hi => hj (mem_image.2 ⟨i, hi, e⟩)

/-- The vertices of a simplex at the weights of a single one. -/
theorem vertex_eq_shapePoint {n : ℕ} (c : Shape n) (x : Flag T) (i : Fin (n + 1)) :
    (triangulation hI).vertex (number T ((cellAt c x).vertex i)) =
      shapePoint c x (vertexWeights i) := by
  rw [← tetMap_truncPoint, truncPoint_vertexWeights]
  exact vertex_eq_tetMap hI (c.1 i) x

/-- A vertex on a cusp torus has `0` in its set, at that cusp. -/
theorem vertex_mem_cuspTorus_iff {n : ℕ} (c : Shape n) (x : Flag T) (i : Fin (n + 1))
    {h : T.Cusp} :
    (triangulation hI).vertex (number T ((cellAt c x).vertex i)) ∈ T.cuspTorus h ↔
      (0 : Fin 4) ∈ (c.1 i).1 ∧ T.cuspAt x.1 (x.2 0) = h := by
  rw [vertex_eq_shapePoint hI, shapePoint_mem_cuspTorus_iff hI]
  refine and_congr_left fun _ => ⟨fun e => e i (by simp [vertexWeights]), fun e j hj => ?_⟩
  obtain rfl : j = i := by_contra fun hne => hj (by simp [vertexWeights, hne])
  exact e

/-- **The simplices in a cusp torus.** -/
theorem carrier_subset_cuspTorus_iff {n : ℕ} (c : Shape n) (x : Flag T) {h : T.Cusp} :
    (triangulation hI).carrier (cellAt c x).support ⊆ T.cuspTorus h ↔
      (∀ i, (0 : Fin 4) ∈ (c.1 i).1) ∧ T.cuspAt x.1 (x.2 0) = h := by
  constructor
  · intro hs
    have hv : ∀ i, (0 : Fin 4) ∈ (c.1 i).1 ∧ T.cuspAt x.1 (x.2 0) = h := fun i =>
      (vertex_mem_cuspTorus_iff hI c x i).1 <| hs <|
        (mem_carrier_image_iff hI c x univ).2
          ⟨vertexWeights i, fun _ h => absurd (mem_univ _) h, (vertex_eq_shapePoint hI c x i).symm⟩
    exact ⟨fun i => (hv i).1, (hv 0).2⟩
  · rintro ⟨h0, hh⟩ m hm
    obtain ⟨l, -, rfl⟩ := (mem_carrier_image_iff hI c x univ).1 hm
    exact (shapePoint_mem_cuspTorus_iff hI c x l).2 ⟨fun i _ => h0 i, hh⟩

/-- **A cusp torus is a subcomplex.** -/
theorem exists_carrier_subset_cuspTorus {h : T.Cusp} {m : M} (hm : m ∈ T.cuspTorus h) :
    ∃ s ∈ (triangulation hI).faces, (triangulation hI).carrier s ⊆ T.cuspTorus h ∧
      m ∈ (triangulation hI).carrier s := by
  classical
  obtain ⟨c, x, l, rfl⟩ := exists_shapePoint_eq hI m
  obtain ⟨h0, hh⟩ := (shapePoint_mem_cuspTorus_iff hI c x l).1 hm
  set J := univ.filter fun i => (0 : Fin 4) ∈ (c.1 i).1 with hJ
  have hJl : ∀ i ∉ J, l.1 i = 0 := fun i hi =>
    by_contra fun e => hi (mem_filter.2 ⟨mem_univ i, h0 i e⟩)
  have hne : J.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    exact zero_ne_one ((sum_eq_zero fun i _ => hJl i (by simp [hn])).symm.trans l.2.2)
  refine ⟨J.image fun i => number T ((cellAt c x).vertex i),
    mem_faces_of_subset _ ⟨3, cellAt c x, rfl⟩ _ (image_subset_image (subset_univ J))
      (hne.image _), fun m' hm' => ?_, (mem_carrier_image_iff hI c x J).2 ⟨l, hJl, rfl⟩⟩
  obtain ⟨l', hl', rfl⟩ := (mem_carrier_image_iff hI c x J).1 hm'
  exact (shapePoint_mem_cuspTorus_iff hI c x l').2
    ⟨fun i hi => (mem_filter.1 (by_contra fun e => hi (hl' i e) : i ∈ J)).2, hh⟩

variable {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (V : VertexLift T)

/-- The null vector at the first vertex of a flag. -/
def flagVec (x : Flag T) : Fin 3 → ℂ :=
  nullVec (V.vec x.1 (x.2 0))

/-- The null vectors correspond across the faces. -/
theorem adjointMatrixHom_mulVec_flagVec (x : Flag T) :
    Hyperbolic.adjointMatrixHom (V.sideMat x.1 (x.2 3)) *ᵥ flagVec V x =
      flagVec V (crossFlag x) := by
  rw [flagVec, adjointMatrixHom_mulVec_nullVec, flagVec]
  have h := V.sideMat_vec (t := x.1) (b := x.2 3) (x.2.injective.ne (by decide : (0 : Fin 4) ≠ 3))
  simp only [crossFlag, Perm.mul_apply]
  rcases h with e | e <;> rw [e]
  rw [nullVec_neg]

/-- **The parallel section**: at a vertex with `0` in its set, the null vector of the first vertex
of a flag, carried to the chosen classes. -/
def cuspSection (v : Fin (triangulation hI).numVertices) : Fin 3 → ℂ :=
  if (0 : Fin 4) ∈ ((number T).symm v).1.1 then
    corr hI γ ρ ((number T).symm v).1 (cls_surjective _ ((number T).symm v).2).choose *ᵥ
      flagVec V (cls_surjective _ ((number T).symm v).2).choose
  else 0

variable {V}
  (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))

include hρ in
/-- The section at a vertex, seen at any of its flags. -/
theorem cuspSection_number {D : Dims} (h0 : (0 : Fin 4) ∈ D.1) (x : Flag T) :
    cuspSection hI γ ρ V (number T ⟨D, cls D.1 x⟩) = corr hI γ ρ D x *ᵥ flagVec V x := by
  have key : ∀ y y' : Flag T, cls D.1 y = cls D.1 y' →
      corr hI γ ρ D y *ᵥ flagVec V y = corr hI γ ρ D y' *ᵥ flagVec V y' := by
    refine fun y y' => eq_of_cls_eq (fun y => corr hI γ ρ D y *ᵥ flagVec V y) ?_
    rintro ⟨t, π⟩ ⟨t', π'⟩ (⟨ht, hs⟩ | ⟨h3, hy⟩)
    · obtain rfl : t' = t := ht
      have h00 : π' 0 = π 0 :=
        π.symm_apply_eq.1 (le_antisymm ((hs 0 h0 0).2 le_rfl) (Fin.zero_le _))
      show _ = _ *ᵥ flagVec V (t', π')
      rw [corr_eq_of_sameTet hI γ ρ hs]
      simp [flagVec, h00]
    · show _ = _
      rw [hy, corr_crossFlag hI hρ h3, ← mulVec_mulVec, adjointMatrixHom_mulVec_flagVec]
  have hgen : ∀ v : Vertex T, v = ⟨D, cls D.1 x⟩ →
      (if (0 : Fin 4) ∈ v.1.1 then
        corr hI γ ρ v.1 (cls_surjective _ v.2).choose *ᵥ flagVec V (cls_surjective _ v.2).choose
      else 0) = corr hI γ ρ D x *ᵥ flagVec V x := by
    rintro v rfl
    rw [if_pos h0]
    exact key _ _ (cls_surjective D.1 (cls D.1 x)).choose_spec
  exact hgen _ ((number T).symm_apply_apply _)

include hρ in
/-- The section does not vanish on a cusp torus. -/
theorem cuspSection_ne_zero {h : T.Cusp} {v : Fin (triangulation hI).numVertices}
    (hv : (triangulation hI).vertex v ∈ T.cuspTorus h) : cuspSection hI γ ρ V v ≠ 0 := by
  obtain ⟨⟨D, q⟩, rfl⟩ := (number T).surjective v
  obtain ⟨x, rfl⟩ := cls_surjective _ q
  have h0 := ((vertex_mem_cuspTorus_iff hI (pointShape D) x 0).1 hv).1
  erw [cuspSection_number hI γ ρ hρ (D := D) h0 x]
  intro e
  obtain ⟨b, hb⟩ := exists_ne (x.2 0)
  refine nullVec_ne_zero (ne_zero_of_brk_ne_zero (V.brk_ne_zero x.1 (x.2 0) b hb.symm)) ?_
  exact Matrix.eq_zero_of_mulVec_eq_zero
    (IsUnit.ne_zero (isUnit_det_corr hI γ ρ D x)) e

include hρ in
/-- **The section is parallel** along the edges with `0` in both sets. -/
theorem edgeLoop_mulVec_cuspSection {h h' : T.Cusp} {v w : Fin (triangulation hI).numVertices}
    (hvw : {v, w} ∈ (triangulation hI).faces) (hv : (triangulation hI).vertex v ∈ T.cuspTorus h)
    (hw : (triangulation hI).vertex w ∈ T.cuspTorus h') :
    (Hyperbolic.adjointPSL (ρ ((triangulation hI).edgeLoop (lifts γ) v w)) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ cuspSection hI γ ρ V v = cuspSection hI γ ρ V w := by
  classical
  obtain ⟨n, a, ha⟩ := hvw
  obtain ⟨x, hx⟩ := exists_cellAt_eq a
  obtain ⟨c, q⟩ := a
  rw [← hx] at ha
  obtain ⟨i, -, rfl⟩ := mem_image.1 (show v ∈ (cellAt c x).support by rw [ha]; simp)
  obtain ⟨j, -, rfl⟩ := mem_image.1 (show w ∈ (cellAt c x).support by rw [ha]; simp)
  have hi := ((vertex_mem_cuspTorus_iff hI c x i).1 hv).1
  have hj := ((vertex_mem_cuspTorus_iff hI c x j).1 hw).1
  rw [vertex_cellAt, vertex_cellAt, cuspSection_number hI γ ρ hρ hi x,
    cuspSection_number hI γ ρ hρ hj x, ← vertex_cellAt, ← vertex_cellAt,
    edgeLoop_eq hI γ c x i j, map_mul, map_inv, map_mul, map_inv, Units.val_mul, mulVec_mulVec,
    corr, mul_assoc, Units.inv_mul, mul_one]
  rfl

/-- The sign of a flag at a cusp: that of its order of the vertices, zero away from the cusp. -/
def flagSign (h : T.Cusp) (x : Flag T) : ℤ :=
  open Classical in if T.cuspAt x.1 (x.2 0) = h then (Perm.sign x.2 : ℤ) else 0

/-- **The signs of the triangles at a cusp**: minus the sign of the order of the vertices times
that of the order of the dimensions. -/
def cuspSigning (h : T.Cusp) (s : (triangulation hI).Simplex 2) : ℤ :=
  -∑ σ : Perm (Fin 3), ∑ x : Flag T,
    if s.1 = (cellAt (cuspTri σ) x).support then (Perm.sign σ : ℤ) * flagSign h x else 0

/-- A triangle on a truncation triangle determines the order and the flag. -/
theorem support_cuspTri_injective {σ τ : Perm (Fin 3)} {x y : Flag T}
    (h : (cellAt (cuspTri σ) x).support = (cellAt (cuspTri τ) y).support) : σ = τ ∧ x = y := by
  have hcell := eq_of_support_eq h
  obtain rfl := cuspTri_injective (congrArg Sigma.fst hcell)
  refine ⟨rfl, eq_of_cls_univ_eq ?_ (eq_of_heq (Sigma.mk.inj_iff.1 hcell).2)⟩
  have key : ∀ σ, ((cuspTri σ).1 0).1 = univ := by decide +kernel
  exact key σ

/-- **The signs lie on the torus of the cusp.** -/
theorem isTriangleSigning_cuspSigning (h : T.Cusp) :
    (triangulation hI).IsTriangleSigning (T.cuspTorus h) (cuspSigning hI h) := by
  classical
  intro s
  obtain ⟨n, a, ha⟩ := s.2.1
  obtain rfl : n = 2 := by
    have := s.2.2
    rw [← ha, card_support] at this
    omega
  obtain ⟨x, hx⟩ := exists_cellAt_eq a
  obtain ⟨c, q⟩ := a
  rw [← hx] at ha
  rw [← ha, carrier_subset_cuspTorus_iff hI]
  have heval : ∀ σ, cuspTri σ = c →
      cuspSigning hI h s = -((Perm.sign σ : ℤ) * flagSign h x) := by
    rintro σ rfl
    rw [cuspSigning, Fintype.sum_eq_single σ fun τ hτ => sum_eq_zero fun y _ =>
      if_neg fun e => hτ (support_cuspTri_injective (ha.trans e)).1.symm,
      Fintype.sum_eq_single x fun y hy =>
        if_neg fun e => hy (support_cuspTri_injective (ha.trans e)).2.symm, if_pos ha.symm]
  constructor
  · rintro ⟨h0, hh⟩
    obtain ⟨σ, hσ⟩ := exists_cuspTri_eq h0
    rw [heval σ hσ, flagSign, if_pos hh]
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;>
      rcases Int.units_eq_one_or (Perm.sign x.2) with e' | e' <;> simp [e, e']
  · intro hne
    by_cases hσ : ∃ σ, cuspTri σ = c
    · obtain ⟨σ, hσ⟩ := hσ
      rw [heval σ hσ, flagSign, if_neg fun hh => hne ⟨fun i => hσ ▸ zero_mem_cuspTri σ i, hh⟩]
      simp
    · rw [cuspSigning, neg_eq_zero]
      refine sum_eq_zero fun σ _ => sum_eq_zero fun y _ => if_neg fun e => hσ ⟨σ, ?_⟩
      exact (congrArg Sigma.fst (eq_of_support_eq (ha.trans e))).symm

end SpineCalculus.OneLoop.Truncated

end
