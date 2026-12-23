/-
Linear subdivisions of triangulations, and the transports along their simplices.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Near
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# Linear subdivisions

A triangulation subdivides another linearly when the coordinates in the second are linear on each
simplex of the first.  Each simplex is then carried by a least simplex, of at least its dimension;
the closed simplices of the coarse triangulation are unions of fine ones.  Along the paths in a
closed simplex a representation has well-defined transports, and they give the twisted boundary of
both triangulations.

## Main definitions

* `SpineCalculus.IsLinearSubdivision`: linear subdivision.
* `SpineCalculus.carrierFace`: the least simplex carrying a set of vertices.
* `SpineCalculus.faceTransport`: the transport in a closed simplex.

## Main results

* `SpineCalculus.IsLinearSubdivision.carrierFace_mem`, `card_le`, `exists_mem_carrier`,
  `exists_vertex_eq`
* `SpineCalculus.faceTransport_trans`, `SpineCalculus.IsLinearSubdivision.edgeLoop_eq`
-/

noncomputable section

namespace SpineCalculus

open Set AbstractSimplicialComplex Singular

variable {X : Type*} [TopologicalSpace X] (T A : TriangulationB X)

/-- The coordinates in `T` are linear on every simplex of `A`. -/
def IsLinearSubdivision : Prop :=
  ∀ y : A.complex.stdRealization,
    coords T (A.toHomeomorph y) = ∑ i, (y : Fin A.numVertices → ℝ) i • coords T (A.vertex i)

/-- The vertices of `T` at which one of the vertices `s` of `A` has a coordinate. -/
def carrierFace (s : Finset (Fin A.numVertices)) : Finset (Fin T.numVertices) :=
  Finset.univ.filter fun v => ∃ i ∈ s, coords T (A.vertex i) v ≠ 0

/-- A larger set of vertices has a larger carrier. -/
theorem carrierFace_mono {s s' : Finset (Fin A.numVertices)} (h : s ⊆ s') :
    carrierFace T A s ⊆ carrierFace T A s' := fun v hv => by
  obtain ⟨i, hi, hiv⟩ := (Finset.mem_filter.1 hv).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ v, i, h hi, hiv⟩

variable {T A}

/-- The carrier is the least set of vertices whose closed face has all the vertices. -/
theorem carrierFace_subset_iff {s : Finset (Fin A.numVertices)}
    {t : Finset (Fin T.numVertices)} :
    carrierFace T A s ⊆ t ↔ ∀ i ∈ s, coords T (A.vertex i) ∈ closedFace t := by
  refine ⟨fun h i hi => ⟨coords_mem_stdSimplex T _, fun v hv => by_contra fun hne =>
    hv (h (Finset.mem_filter.2 ⟨Finset.mem_univ v, i, hi, hne⟩))⟩, fun h v hv => ?_⟩
  obtain ⟨i, hi, hiv⟩ := (Finset.mem_filter.1 hv).2
  exact mem_of_mem_closedFace_of_ne_zero (h i hi) hiv

/-- A vertex lies in the closed face of its own carrier. -/
theorem coords_vertex_mem_closedFace {s : Finset (Fin A.numVertices)} {i : Fin A.numVertices}
    (hi : i ∈ s) : coords T (A.vertex i) ∈ closedFace (carrierFace T A s) :=
  carrierFace_subset_iff.1 subset_rfl i hi

namespace IsLinearSubdivision

variable (h : IsLinearSubdivision T A)
include h

/-- A point of a fine simplex lies in the carrier of the simplex. -/
theorem coords_mem_closedFace {s : Finset (Fin A.numVertices)} {t : Finset (Fin T.numVertices)}
    (hst : carrierFace T A s ⊆ t) {x : X} (hx : x ∈ A.carrier s) :
    coords T x ∈ closedFace t := by
  classical
  obtain ⟨y, hy, rfl⟩ := hx
  rw [h y, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hy.2 i hi, zero_smul]]
  refine (convex_closedFace t).sum_mem (fun i _ => hy.1.1 i) ?_
    fun i hi => carrierFace_subset_iff.1 hst i hi
  rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hy.2 i hi]
  exact hy.1.2

/-- The carrier of a simplex lies in a coarse closed simplex exactly when the simplex does. -/
theorem carrier_subset_iff {s : Finset (Fin A.numVertices)}
    {t : Finset (Fin T.numVertices)} :
    A.carrier s ⊆ T.carrier t ↔ carrierFace T A s ⊆ t := by
  refine ⟨fun hst => carrierFace_subset_iff.2 fun i hi => ?_,
    fun hst x hx => (mem_carrier_iff T).2 (h.coords_mem_closedFace hst hx)⟩
  refine (mem_carrier_iff T).1 (hst ((mem_carrier_iff A).2 ?_))
  rw [TriangulationB.vertex, coords_toHomeomorph, coe_vertex]
  exact single_mem_closedFace hi

omit h in
/-- The barycentre of a simplex. -/
theorem exists_pos_mem_carrier {s : Finset (Fin A.numVertices)} (hs : s ∈ A.faces) :
    ∃ y : A.complex.stdRealization, A.toHomeomorph y ∈ A.carrier s ∧
      (y : Fin A.numVertices → ℝ) ∈ closedFace s ∧
      ∀ i ∈ s, 0 < (y : Fin A.numVertices → ℝ) i := by
  classical
  have hc : (0 : ℝ) < s.card := by exact_mod_cast (A.nonempty_of_mem s hs).card_pos
  let b : Fin A.numVertices → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hb : b ∈ closedFace s := by
    refine ⟨⟨fun i => by simp only [b]; split_ifs <;> positivity, ?_⟩, fun i hi => by simp [b, hi]⟩
    simp [b, hc.ne']
  exact ⟨⟨b, closedFace_subset_realization A.complex hs hb⟩, ⟨_, hb, rfl⟩, hb,
    fun i hi => by simp only [b, hi, if_true]; positivity⟩

/-- The carrier of a simplex is a simplex. -/
theorem carrierFace_mem {s : Finset (Fin A.numVertices)} (hs : s ∈ A.faces) :
    carrierFace T A s ∈ T.faces := by
  classical
  obtain ⟨y, -, hy, hpos⟩ := exists_pos_mem_carrier hs
  obtain ⟨t, ht, hyt⟩ := exists_coords_mem_closedFace T (A.toHomeomorph y)
  refine T.down_closed t ht _ (fun v hv => mem_of_mem_closedFace_of_ne_zero hyt ?_) ?_
  · obtain ⟨i, hi, hiv⟩ := (Finset.mem_filter.1 hv).2
    rw [h y, Finset.sum_apply]
    refine ne_of_gt (lt_of_lt_of_le (mul_pos (hpos i hi)
      (lt_of_le_of_ne ((coords_mem_stdSimplex T _).1 v) (Ne.symm hiv))) ?_)
    exact Finset.single_le_sum (f := fun j => (y : Fin A.numVertices → ℝ) j *
      coords T (A.vertex j) v) (fun j _ => mul_nonneg (hy.1.1 j) ((coords_mem_stdSimplex T _).1 v))
      (Finset.mem_univ i)
  · obtain ⟨i, hi⟩ := A.nonempty_of_mem s hs
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((coords_mem_stdSimplex T (A.vertex i)).2.trans_ne one_ne_zero)
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, i, hi, hv⟩⟩

/-- A fine simplex has at most the dimension of a coarse one that carries it. -/
theorem card_le {s : Finset (Fin A.numVertices)} (hs : s ∈ A.faces)
    {t : Finset (Fin T.numVertices)} (hst : carrierFace T A s ⊆ t) : s.card ≤ t.card := by
  classical
  obtain ⟨y, -, hy, hpos⟩ := exists_pos_mem_carrier hs
  let Φ : (↥s → ℝ) →ₗ[ℝ] ↥t → ℝ :=
    Fintype.linearCombination ℝ fun i : ↥s => fun v : ↥t => coords T (A.vertex i) v
  suffices hinj : Function.Injective Φ by
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hinj
  refine (injective_iff_map_eq_zero Φ).2 fun w hw => ?_
  let w' : Fin A.numVertices → ℝ := fun i => if hi : i ∈ s then w ⟨i, hi⟩ else 0
  have hw'0 : ∀ i ∉ s, w' i = 0 := fun i hi => dif_neg hi
  have hsum : ∑ i, w' i • (coords T (A.vertex i) : Fin T.numVertices → ℝ) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hw'0 i hi, zero_smul],
      ← Finset.sum_coe_sort]
    funext v
    rw [Finset.sum_apply]
    by_cases hv : v ∈ t
    · refine Eq.trans ?_ (congrFun hw ⟨v, hv⟩)
      simp [Φ, Fintype.linearCombination_apply, w', Finset.sum_apply]
    · exact Finset.sum_eq_zero fun i _ => by
        simp [(carrierFace_subset_iff.1 hst i i.2).2 v hv]
  have hw1 : ∑ i, w' i = 0 := by
    have := congrArg (fun f : Fin T.numVertices → ℝ => ∑ v, f v) hsum
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.sum_const_zero] at this
    rw [Finset.sum_comm] at this
    simpa [← Finset.mul_sum, (coords_mem_stdSimplex T _).2] using this
  -- two points of the simplex with the same coordinates
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, 0 ≤ (y : Fin A.numVertices → ℝ) i + ε * w' i := by
    have hpos' : ∀ i : ↥s, (0 : ℝ) < (y : Fin A.numVertices → ℝ) i := fun i => hpos i i.2
    obtain ⟨i₀, hi₀⟩ := A.nonempty_of_mem s hs
    obtain ⟨j, hj, hmin⟩ := s.exists_min_image
      (fun i => (y : Fin A.numVertices → ℝ) i / (|w' i| + 1)) ⟨i₀, hi₀⟩
    refine ⟨_, div_pos (hpos j hj) (by positivity : (0 : ℝ) < |w' j| + 1), fun i hi => ?_⟩
    have h1 := hmin i hi
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (0 : ℝ) ≤ (y : Fin A.numVertices → ℝ) j / (|w' j| + 1) :=
      div_nonneg (hy.1.1 j) (by positivity)
    nlinarith [neg_abs_le (w' i), abs_nonneg (w' i)]
  have hy' : (y : Fin A.numVertices → ℝ) + ε • w' ∈ closedFace s := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [hy.2 i hi, hw'0 i hi]⟩
    · by_cases hi : i ∈ s
      · simpa using hεs i hi
      · simp [hy.2 i hi, hw'0 i hi]
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hy.1.2, hw1]
  let y₂ : A.complex.stdRealization := ⟨_, closedFace_subset_realization A.complex hs hy'⟩
  have heq : y = y₂ := A.toHomeomorph.injective (coords_injective T (by
    rw [h y, h y₂]
    simp only [y₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum, hsum, smul_zero, add_zero]))
  funext i
  have := congrFun (congrArg Subtype.val heq) (i : Fin A.numVertices)
  simp only [y₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, left_eq_add, mul_eq_zero] at this
  simpa [w'] using this.resolve_left hε.ne'

/-- A coarse closed simplex is a union of fine ones. -/
theorem exists_mem_carrier {t : Finset (Fin T.numVertices)} {x : X} (hx : x ∈ T.carrier t) :
    ∃ s ∈ A.faces, carrierFace T A s ⊆ t ∧ x ∈ A.carrier s := by
  classical
  obtain ⟨u, hu, hxu⟩ := exists_coords_mem_closedFace A x
  let s := u.filter fun i => coords A x i ≠ 0
  have hs : coords A x ∈ closedFace s := ⟨hxu.1, fun i hi => by_contra fun hne =>
    hi (Finset.mem_filter.2 ⟨mem_of_mem_closedFace_of_ne_zero hxu hne, hne⟩)⟩
  have hsne : s.Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxu.1.2.trans_ne one_ne_zero)
    exact ⟨i, Finset.mem_filter.2 ⟨mem_of_mem_closedFace_of_ne_zero hxu hi, hi⟩⟩
  refine ⟨s, A.down_closed u hu s (Finset.filter_subset _ _) hsne,
    carrierFace_subset_iff.2 fun i hi => ⟨coords_mem_stdSimplex T _, fun v hv => ?_⟩,
    (mem_carrier_iff A).2 hs⟩
  have h0 := ((mem_carrier_iff T).1 hx).2 v hv
  have hxy : A.toHomeomorph (A.toHomeomorph.symm x) = x := A.toHomeomorph.apply_symm_apply x
  rw [← hxy, h, Finset.sum_apply] at h0
  change ∑ j, coords A x j * coords T (A.vertex j) v = 0 at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hxu.1.1 j) ((coords_mem_stdSimplex T _).1 v)] at h0
  exact (mul_eq_zero.1 (h0 i (Finset.mem_univ i))).resolve_left (Finset.mem_filter.1 hi).2

/-- Every coarse vertex is a fine one. -/
theorem exists_vertex_eq (v : Fin T.numVertices) : ∃ i, A.vertex i = T.vertex v := by
  classical
  have hv : coords T (T.vertex v) = Pi.single v 1 := by
    exact coords_vertex T v
  obtain ⟨s, hs, hsv, -⟩ := h.exists_mem_carrier (t := {v}) (x := T.vertex v)
    ((mem_carrier_iff T).2 (hv ▸ single_mem_closedFace (Finset.mem_singleton_self v)))
  obtain ⟨i, hi⟩ := A.nonempty_of_mem s hs
  refine ⟨i, coords_injective T (hv.symm ▸ ?_)⟩
  have h1 := carrierFace_subset_iff.1 hsv i hi
  funext w
  by_cases hw : w = v
  · subst hw
    rw [Pi.single_eq_same, ← h1.1.2,
      Finset.sum_eq_single w (fun u _ hu => h1.2 u (by simpa using hu)) (by simp)]
  · rw [Pi.single_eq_of_ne hw]
    exact h1.2 w (by simpa using hw)

end IsLinearSubdivision

variable {x₀ : X} {G : Type*} [Monoid G] (ρ : FundamentalGroup X x₀ →* G)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (t : T.faces)

open Classical in
/-- The value of the representation on a path within a closed simplex, closed up by the chosen
paths; `1` outside the simplex. -/
def faceTransport (x y : X) : G :=
  if hxy : coords T x ∈ closedFace t.1 ∧ coords T y ∈ closedFace t.1 then
    ρ (FundamentalGroup.fromPath (((γ x).trans (Path.Homotopic.Quotient.mk
      (((T.complex.linePath ⟨coords T x, closedFace_subset_realization T.complex t.2 hxy.1⟩
        ⟨coords T y, closedFace_subset_realization T.complex t.2 hxy.2⟩ fun r =>
          closedFace_subset_realization T.complex t.2 (convex_closedFace t.1 hxy.1 hxy.2
            (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _))).map
        T.toHomeomorph.continuous).cast (T.toHomeomorph.apply_symm_apply x).symm
          (T.toHomeomorph.apply_symm_apply y).symm))).trans (γ y).symm))
  else 1

/-- The transport is the value on any path within the closed simplex. -/
theorem faceTransport_eq {x y : X} (p : Path x y) (hp : ∀ r, coords T (p r) ∈ closedFace t.1) :
    faceTransport ρ γ t x y = ρ (FundamentalGroup.fromPath
      (((γ x).trans (Path.Homotopic.Quotient.mk p)).trans (γ y).symm)) := by
  have hx : coords T x ∈ closedFace t.1 := by simpa using hp 0
  have hy : coords T y ∈ closedFace t.1 := by simpa using hp 1
  rw [faceTransport, dif_pos ⟨hx, hy⟩]
  congr 4
  refine Path.Homotopic.Quotient.eq.2 ?_
  let q : Path (⟨coords T x, closedFace_subset_realization T.complex t.2 hx⟩ :
      T.complex.stdRealization) ⟨coords T y, closedFace_subset_realization T.complex t.2 hy⟩ :=
    { toFun := fun r => ⟨coords T (p r), closedFace_subset_realization T.complex t.2 (hp r)⟩
      continuous_toFun := ((coords T).continuous.comp p.continuous).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hq := ((T.complex.homotopic_of_mem_closedFace t.2 (T.complex.linePath
    ⟨coords T x, closedFace_subset_realization T.complex t.2 hx⟩
    ⟨coords T y, closedFace_subset_realization T.complex t.2 hy⟩ fun r =>
      closedFace_subset_realization T.complex t.2 (convex_closedFace t.1 hx hy
        (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _))) q
    (fun r => by
      rw [linePath_apply]
      exact convex_closedFace t.1 hx hy (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _))
    fun r => hp r).map (⟨T.toHomeomorph, T.toHomeomorph.continuous⟩ :
      C(T.complex.stdRealization, X))).pathCast (T.toHomeomorph.apply_symm_apply x).symm
        (T.toHomeomorph.apply_symm_apply y).symm
  convert hq using 1
  ext r
  exact (T.toHomeomorph.apply_symm_apply (p r)).symm

/-- Transports in a closed simplex compose. -/
theorem faceTransport_trans {x y z : X} (hx : coords T x ∈ closedFace t.1)
    (hy : coords T y ∈ closedFace t.1) (hz : coords T z ∈ closedFace t.1) :
    faceTransport ρ γ t y z * faceTransport ρ γ t x y = faceTransport ρ γ t x z := by
  have hpath : ∀ a b : X, coords T a ∈ closedFace t.1 → coords T b ∈ closedFace t.1 →
      ∃ p : Path a b, ∀ r, coords T (p r) ∈ closedFace t.1 := fun a b ha hb =>
    ⟨((T.complex.linePath ⟨coords T a, closedFace_subset_realization T.complex t.2 ha⟩
        ⟨coords T b, closedFace_subset_realization T.complex t.2 hb⟩ fun r =>
          closedFace_subset_realization T.complex t.2 (convex_closedFace t.1 ha hb
            (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _))).map
        T.toHomeomorph.continuous).cast (T.toHomeomorph.apply_symm_apply a).symm
          (T.toHomeomorph.apply_symm_apply b).symm, fun r => by
      show coords T (T.toHomeomorph _) ∈ _
      rw [coords_toHomeomorph, linePath_apply]
      exact convex_closedFace t.1 ha hb (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)⟩
  obtain ⟨p, hp⟩ := hpath x y hx hy
  obtain ⟨q, hq⟩ := hpath y z hy hz
  rw [faceTransport_eq ρ γ t p hp, faceTransport_eq ρ γ t q hq,
    faceTransport_eq ρ γ t (p.trans q) (fun r => by
      rw [Path.trans_apply]
      split_ifs
      exacts [hp _, hq _]), ← map_mul, FundamentalGroup.mul_def]
  congr 1
  rw [Path.Homotopic.Quotient.mk_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (γ y).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The transport of a point to itself is trivial. -/
theorem faceTransport_self {x : X} (hx : coords T x ∈ closedFace t.1) :
    faceTransport ρ γ t x x = 1 := by
  rw [faceTransport_eq ρ γ t (Path.refl x) fun _ => hx, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  exact map_one ρ

/-- In a face the transports are those in the simplex. -/
theorem faceTransport_congr (u : T.faces) {x y : X} (hut : u.1 ⊆ t.1)
    (hx : coords T x ∈ closedFace u.1) (hy : coords T y ∈ closedFace u.1) :
    faceTransport ρ γ u x y = faceTransport ρ γ t x y := by
  let p : Path x y := ((T.complex.linePath
    ⟨coords T x, closedFace_subset_realization T.complex u.2 hx⟩
    ⟨coords T y, closedFace_subset_realization T.complex u.2 hy⟩ fun r =>
      closedFace_subset_realization T.complex u.2 (convex_closedFace u.1 hx hy
        (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _))).map
    T.toHomeomorph.continuous).cast (T.toHomeomorph.apply_symm_apply x).symm
      (T.toHomeomorph.apply_symm_apply y).symm
  have hp : ∀ r, coords T (p r) ∈ closedFace u.1 := fun r => by
    show coords T (T.toHomeomorph _) ∈ _
    rw [coords_toHomeomorph, linePath_apply]
    exact convex_closedFace u.1 hx hy (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)
  rw [faceTransport_eq ρ γ u p hp, faceTransport_eq ρ γ t p fun r => closedFace_mono hut (hp r)]

/-- The value on an edge loop of the fine triangulation is a transport. -/
theorem IsLinearSubdivision.edgeLoop_eq (h : IsLinearSubdivision T A)
    {s : Finset (Fin A.numVertices)} (hs : s ∈ A.faces) (hst : carrierFace T A s ⊆ t.1)
    {a b : Fin A.numVertices} (ha : a ∈ s) (hb : b ∈ s) :
    ρ (A.edgeLoop γ a b) = faceTransport ρ γ t (A.vertex a) (A.vertex b) := by
  rw [A.edgeLoop_of_mem γ (A.pair_mem_faces hs ha hb),
    faceTransport_eq ρ γ t (A.edgePath (A.pair_mem_faces hs ha hb)) fun r => ?_]
  exact h.coords_mem_closedFace hst ⟨_, A.linePath_vertex_mem_closedFace
    (A.segment_vertex_mem_realization (A.pair_mem_faces hs ha hb)) ha hb r, rfl⟩

end SpineCalculus

end
