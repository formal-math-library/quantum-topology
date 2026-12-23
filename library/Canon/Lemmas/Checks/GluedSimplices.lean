/-
The geometric realisation of an abstract simplicial complex, glued from standard simplices.
-/
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Triangulations by abstract simplicial complexes

The geometric realisation of an abstract simplicial complex is glued from standard simplices, one
for each simplex, along the face maps. Placing the vertices in a normed space identifies it with the
polyhedron of a geometric complex, in its weak topology. So the triangulations of the library, by
complexes of a normed space, are the homeomorphisms from such realisations.

## Main definitions and results

* `Checks.GluedSimplices.Realization`: the geometric realisation.
* `Checks.GluedSimplices.IsPlacement.exists_homeomorph`: it is the polyhedron of a geometric complex
  with the same simplices.
* `Checks.GluedSimplices.exists_spaceTriangulation_iff`: the spaces with a triangulation.
-/

open Geometry Set Topology

noncomputable section

namespace Checks.GluedSimplices

universe u

variable {V : Type*}

/-- The disjoint union of standard simplices, one for each simplex of an abstract complex. -/
abbrev Simplices (K : AbstractSimplicialComplex V) : Type _ :=
  Σ s : K.faces, stdSimplex ℝ (s : Finset V)

/-- The face map of the standard simplices of two simplices `s ⊆ t`. -/
def faceMap {s t : Finset V} (h : s ⊆ t) : stdSimplex ℝ s → stdSimplex ℝ t :=
  stdSimplex.map fun v => ⟨v, h v.2⟩

/-- The points identified in the realisation: a point of the standard simplex of `s` and its image
under the face map in the standard simplex of `t`, when `s` is `t` with one vertex left out. -/
def IsGlued (K : AbstractSimplicialComplex V) (x y : Simplices K) : Prop :=
  ∃ h : (x.1 : Finset V) ⊆ y.1, (y.1 : Finset V).card = (x.1 : Finset V).card + 1 ∧
    y.2 = faceMap h x.2

/-- **The geometric realisation** of an abstract simplicial complex: the disjoint union of standard
simplices with the points identified that correspond under a face map. -/
def Realization (K : AbstractSimplicialComplex V) : Type _ :=
  Quot (IsGlued K)

/-- The realisation carries the quotient topology. -/
instance (K : AbstractSimplicialComplex V) : TopologicalSpace (Realization K) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The barycentric coordinates of a point of a standard simplex, as a function of all vertices. -/
def coords {s : Finset V} (x : stdSimplex ℝ s) (v : V) : ℝ :=
  open Classical in if h : v ∈ s then x ⟨v, h⟩ else 0

/-- The face maps keep the barycentric coordinates. -/
theorem coords_faceMap {s t : Finset V} (h : s ⊆ t) (x : stdSimplex ℝ s) :
    coords (faceMap h x) = coords x := by
  classical
  ext v
  by_cases hv : v ∈ t
  · have e : coords (faceMap h x) v = ∑ w : s, if (w : V) = v then x w else 0 := by
      rw [coords, dif_pos hv, faceMap, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun w _ => by simp only [Subtype.mk.injEq]
    rw [e, coords]
    split_ifs with hs
    · rw [Finset.sum_eq_single ⟨v, hs⟩ (fun w _ hne => if_neg fun h => hne (Subtype.ext h))
        fun hn => absurd (Finset.mem_univ _) hn, if_pos rfl]
    · exact Finset.sum_eq_zero fun w _ => if_neg fun (e : (w : V) = v) => hs (e ▸ w.2)
  · rw [coords, coords, dif_neg hv, dif_neg fun hs => hv (h hs)]

/-- Barycentric coordinates determine a point of a standard simplex. -/
theorem ext_coords {s : Finset V} {x y : stdSimplex ℝ s} (h : coords x = coords y) : x = y := by
  ext v
  have e := congrFun h v
  rwa [coords, coords, dif_pos v.2, dif_pos v.2] at e

/-- Barycentric coordinates are not negative. -/
theorem coords_nonneg {s : Finset V} (x : stdSimplex ℝ s) (v : V) : 0 ≤ coords x v := by
  rw [coords]
  split_ifs
  exacts [stdSimplex.zero_le x _, le_rfl]

/-- Barycentric coordinates have sum one. -/
theorem sum_coords {s : Finset V} (x : stdSimplex ℝ s) : ∑ v ∈ s, coords x v = 1 := by
  rw [← stdSimplex.sum_eq_one x, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun v _ => dif_pos v.2

/-- Barycentric coordinates vanish outside the simplex. -/
theorem mem_of_coords_ne_zero {s : Finset V} {x : stdSimplex ℝ s} {v : V} (h : coords x v ≠ 0) :
    v ∈ s := by
  by_contra hv
  exact h (dif_neg hv)

/-- The point of the standard simplex with given barycentric coordinates. -/
def ofCoords (s : Finset V) (w : V → ℝ) (h : ∀ v ∈ s, 0 ≤ w v) (h1 : ∑ v ∈ s, w v = 1) :
    stdSimplex ℝ s :=
  ⟨fun v => w v, fun v => h v v.2, (Finset.sum_coe_sort s w).trans h1⟩

/-- The barycentric coordinates of the point with given ones. -/
theorem coords_ofCoords {s : Finset V} {w : V → ℝ} (h : ∀ v ∈ s, 0 ≤ w v)
    (h1 : ∑ v ∈ s, w v = 1) (h0 : ∀ v ∉ s, w v = 0) : coords (ofCoords s w h h1) = w := by
  ext v
  rw [coords]
  split_ifs with hv
  exacts [rfl, (h0 v hv).symm]

/-- A point of the simplex of `s` is identified with its image in the simplex of every larger `t`:
one passes through simplices with one more vertex each. -/
theorem eqvGen_faceMap {K : AbstractSimplicialComplex V} (n : ℕ) : ∀ (s t : K.faces)
    (h : (s : Finset V) ⊆ t), (t : Finset V).card = (s : Finset V).card + n →
    ∀ x : stdSimplex ℝ (s : Finset V),
    Relation.EqvGen (IsGlued K) ⟨s, x⟩ ⟨t, faceMap h x⟩ := by
  classical
  induction n with
  | zero =>
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h hc x
    obtain rfl : s = t := Finset.eq_of_subset_of_card_le h hc.le
    have : faceMap h x = x := ext_coords (coords_faceMap h x)
    rw [this]
    exact .refl _
  | succ n ih =>
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h hc x
    obtain ⟨v, hvt, hvs⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2
      ⟨h, fun e => by have := congrArg Finset.card e; simp only at hc this; omega⟩)
    have h' : insert v s ⊆ t := Finset.insert_subset hvt h
    have hc' : (insert v s).card = s.card + 1 := Finset.card_insert_of_notMem hvs
    have hu : insert v s ∈ K.faces :=
      (K.isRelLowerSet_faces ht).2 h' (Finset.insert_nonempty v s)
    have e : faceMap h x = faceMap h' (faceMap (Finset.subset_insert v s) x) :=
      ext_coords (by rw [coords_faceMap, coords_faceMap, coords_faceMap])
    rw [e]
    refine .trans _ ⟨⟨_, hu⟩, faceMap (Finset.subset_insert v s) x⟩ _
      (.rel _ _ ⟨Finset.subset_insert v s, hc', rfl⟩) (ih ⟨_, hu⟩ ⟨t, ht⟩ h' ?_ _)
    simp only at hc ⊢
    omega

/-- Two points with the same barycentric coordinates are identified. -/
theorem eqvGen_of_coords_eq {K : AbstractSimplicialComplex V} {x y : Simplices K}
    (h : coords x.2 = coords y.2) : Relation.EqvGen (IsGlued K) x y := by
  classical
  obtain ⟨⟨s, hs⟩, x⟩ := x
  obtain ⟨⟨t, ht⟩, y⟩ := y
  simp only at h
  have h0 : ∀ v ∉ s ∩ t, coords x v = 0 := fun v hv => by
    by_contra hne
    exact hv (Finset.mem_inter.2 ⟨mem_of_coords_ne_zero hne, mem_of_coords_ne_zero (h ▸ hne)⟩)
  have h1 : ∑ v ∈ s ∩ t, coords x v = 1 := by
    rw [← sum_coords x]
    exact Finset.sum_subset Finset.inter_subset_left fun v _ hv => h0 v hv
  have hu : s ∩ t ∈ K.faces := (K.isRelLowerSet_faces hs).2 Finset.inter_subset_left
    (Finset.nonempty_iff_ne_empty.2 fun e => by simp [e] at h1)
  set z : stdSimplex ℝ (s ∩ t : Finset V) := ofCoords _ _ (fun v _ => coords_nonneg x v) h1
  have hz : coords z = coords x := coords_ofCoords _ _ h0
  have ex : x = faceMap Finset.inter_subset_left z := ext_coords (by rw [coords_faceMap, hz])
  have ey : y = faceMap Finset.inter_subset_right z := ext_coords (by rw [coords_faceMap, hz, h])
  rw [ex, ey]
  exact .trans _ ⟨⟨_, hu⟩, z⟩ _ (.symm _ _ (eqvGen_faceMap (s.card - (s ∩ t).card) ⟨_, hu⟩ ⟨s, hs⟩ _
    (by have := Finset.card_le_card (Finset.inter_subset_left : s ∩ t ⊆ s); simp only; omega) z))
    (eqvGen_faceMap (t.card - (s ∩ t).card) ⟨_, hu⟩ ⟨t, ht⟩ _
    (by have := Finset.card_le_card (Finset.inter_subset_right : s ∩ t ⊆ t); simp only; omega) z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertices of the abstract complex `K` are placed in the space `E` by `Φ`, so that the
simplices of the geometric complex `L` are those spanned by the images of the simplices of `K`. -/
def IsPlacement (K : AbstractSimplicialComplex V) (L : SimplicialComplex ℝ E) (Φ : V → E) : Prop :=
  Function.Injective Φ ∧ ∀ t : Finset E, t ∈ L.faces ↔ ∃ s ∈ K.faces, (t : Set E) = Φ '' s

namespace IsPlacement

variable {K : AbstractSimplicialComplex V} {L : SimplicialComplex ℝ E} {Φ : V → E}

/-- Barycentric coordinates in a placed simplex are unique. -/
theorem eq_of_sum_eq (h : IsPlacement K L Φ) {s : Finset V} (hs : s ∈ K.faces) {a b : V → ℝ}
    (ha : ∑ v ∈ s, a v = 1) (hb : ∑ v ∈ s, b v = 1)
    (hab : ∑ v ∈ s, a v • Φ v = ∑ v ∈ s, b v • Φ v) : ∀ v ∈ s, a v = b v := by
  classical
  have ht : s.image Φ ∈ L.faces := (h.2 _).2 ⟨s, hs, Finset.coe_image⟩
  let f : s ↪ (s.image Φ : Finset E) := ⟨fun v => ⟨Φ v, Finset.mem_image_of_mem Φ v.2⟩,
    fun v w e => Subtype.ext (h.1 (congrArg Subtype.val e))⟩
  have hi : AffineIndependent ℝ fun v : s => Φ v := (L.indep ht).comp_embedding f
  intro v hv
  have e := affineIndependent_iff.1 hi Finset.univ (fun v => a v - b v)
    (by rw [Finset.sum_coe_sort s fun v => a v - b v, Finset.sum_sub_distrib, ha, hb, sub_self])
    (by
      rw [Finset.sum_coe_sort s fun v => (a v - b v) • Φ v]
      simp only [sub_smul, Finset.sum_sub_distrib, hab, sub_self]) ⟨v, hv⟩ (Finset.mem_univ _)
  exact sub_eq_zero.1 e

/-- The points of a placed simplex. -/
theorem mem_convexHull_iff (h : IsPlacement K L Φ) {s : Finset V} {z : E} :
    z ∈ convexHull ℝ (Φ '' s) ↔ ∃ x : stdSimplex ℝ s, ∑ v ∈ s, coords x v • Φ v = z := by
  classical
  constructor
  · rw [← Finset.coe_image, Finset.mem_convexHull']
    rintro ⟨w, hw, hw1, rfl⟩
    rw [Finset.sum_image h.1.injOn] at hw1 ⊢
    refine ⟨ofCoords s (fun v => w (Φ v)) (fun v hv => hw _ (Finset.mem_image_of_mem Φ hv)) hw1,
      Finset.sum_congr rfl fun v hv => ?_⟩
    rw [coords, dif_pos hv]
    rfl
  · rintro ⟨x, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => coords_nonneg x v) (sum_coords x)
      fun v hv => subset_convexHull ℝ _ (mem_image_of_mem Φ hv)

/-- A placed simplex lies in the polyhedron. -/
theorem convexHull_subset (h : IsPlacement K L Φ) {s : Finset V} (hs : s ∈ K.faces) :
    convexHull ℝ (Φ '' s) ⊆ L.space := by
  classical
  rw [← Finset.coe_image]
  exact SimplicialComplex.convexHull_subset_space ((h.2 _).2 ⟨s, hs, Finset.coe_image⟩)

/-- The point of the polyhedron with given barycentric coordinates in a placed simplex. -/
def point (h : IsPlacement K L Φ) (x : Simplices K) : L.Polyhedron :=
  ⟨∑ v ∈ (x.1 : Finset V), coords x.2 v • Φ v,
    h.convexHull_subset x.1.2 (h.mem_convexHull_iff.2 ⟨x.2, rfl⟩)⟩

/-- The position of a point does not change under the face maps. -/
theorem sum_coords_smul_eq (Φ : V → E) {s t : Finset V} (h : s ⊆ t)
    (x : stdSimplex ℝ s) : ∑ v ∈ t, coords x v • Φ v = ∑ v ∈ s, coords x v • Φ v :=
  (Finset.sum_subset h fun v _ hv => by rw [coords, dif_neg hv, zero_smul]).symm

/-- A point of a face of a placed simplex has the same barycentric coordinates in both. -/
theorem coords_eq (h : IsPlacement K L Φ) {s t : Finset V} (hst : s ⊆ t) (ht : t ∈ K.faces)
    {x : stdSimplex ℝ s} {y : stdSimplex ℝ t}
    (hxy : ∑ v ∈ s, coords x v • Φ v = ∑ v ∈ t, coords y v • Φ v) : coords x = coords y := by
  rw [← coords_faceMap hst x]
  ext v
  by_cases hv : v ∈ t
  · refine h.eq_of_sum_eq ht (sum_coords _) (sum_coords _) ?_ v hv
    rw [coords_faceMap, sum_coords_smul_eq Φ hst, hxy]
  · rw [coords, coords, dif_neg hv, dif_neg hv]

/-- Two points of standard simplices have the same image in the polyhedron exactly when they are
identified in the realisation. -/
theorem point_eq_iff (h : IsPlacement K L Φ) (x y : Simplices K) :
    h.point x = h.point y ↔ Relation.EqvGen (IsGlued K) x y := by
  classical
  constructor
  · intro hxy
    obtain ⟨⟨s, hs⟩, x⟩ := x
    obtain ⟨⟨t, ht⟩, y⟩ := y
    have e : ∑ v ∈ s, coords x v • Φ v = ∑ v ∈ t, coords y v • Φ v := congrArg Subtype.val hxy
    have hz : ∑ v ∈ s, coords x v • Φ v ∈ convexHull ℝ (Φ '' (s ∩ t : Finset V)) := by
      have hi := L.inter_subset_convexHull ((h.2 (s.image Φ)).2 ⟨s, hs, Finset.coe_image⟩)
        ((h.2 (t.image Φ)).2 ⟨t, ht, Finset.coe_image⟩)
      rw [Finset.coe_image, Finset.coe_image, ← image_inter h.1, ← Finset.coe_inter] at hi
      exact hi ⟨h.mem_convexHull_iff.2 ⟨x, rfl⟩, h.mem_convexHull_iff.2 ⟨y, e.symm⟩⟩
    obtain ⟨z, hz⟩ := h.mem_convexHull_iff.1 hz
    exact eqvGen_of_coords_eq ((h.coords_eq Finset.inter_subset_left hs hz).symm.trans
      (h.coords_eq Finset.inter_subset_right ht (hz.trans e)))
  · intro hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨hsub, -, e⟩ := hxy
      refine Subtype.ext ?_
      simp only [point, e, coords_faceMap]
      exact (sum_coords_smul_eq Φ hsub x.2).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The standard simplices cover the polyhedron, which carries the quotient topology. -/
theorem isQuotientMap_point (h : IsPlacement K L Φ) : IsQuotientMap h.point := by
  classical
  refine ⟨isCoinducing_iff.2 fun U => ?_, fun z => ?_⟩
  swap
  · obtain ⟨t, ht, hz⟩ := SimplicialComplex.mem_space_iff.1 z.2
    obtain ⟨s, hs, hst⟩ := (h.2 t).1 ht
    rw [hst] at hz
    obtain ⟨x, hx⟩ := h.mem_convexHull_iff.1 hz
    exact ⟨⟨⟨s, hs⟩, x⟩, Subtype.ext hx⟩
  · rw [isOpen_sigma_iff]
    have key : ∀ (s : K.faces) (t : L.faces), (t.1 : Set E) = Φ '' s.1 →
        (IsOpen ((fun x : convexHull ℝ (t.1 : Set E) =>
          (⟨x.1, SimplicialComplex.convexHull_subset_space t.2 x.2⟩ : L.space)) ⁻¹' U) ↔
          IsOpen (Sigma.mk s ⁻¹' (h.point ⁻¹' U))) := by
      intro s t hst
      let e : stdSimplex ℝ (s : Finset V) → convexHull ℝ (t.1 : Set E) := fun x =>
        ⟨∑ v ∈ (s : Finset V), coords x v • Φ v, by
          rw [hst]
          exact h.mem_convexHull_iff.2 ⟨x, rfl⟩⟩
      have hc : Continuous e := by
        refine Continuous.subtype_mk (continuous_finsetSum _ fun v hv => ?_) _
        simp only [coords, dif_pos hv]
        exact ((continuous_apply _).comp continuous_subtype_val).smul continuous_const
      have hs : Function.Surjective e := fun z => by
        obtain ⟨x, hx⟩ := h.mem_convexHull_iff.1 (convexHull_mono hst.le z.2)
        exact ⟨x, Subtype.ext hx⟩
      have : CompactSpace (stdSimplex ℝ (s : Finset V)) :=
        isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
      exact (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.symm
    constructor
    · intro hU
      refine isOpen_iSup_iff.2 fun t => isOpen_coinduced.2 ?_
      obtain ⟨s, hs, hst⟩ := (h.2 t).1 t.2
      exact (key ⟨s, hs⟩ t hst).2 (hU _)
    · intro hU s
      exact (key s ⟨s.1.image Φ, (h.2 _).2 ⟨s, s.2, Finset.coe_image⟩⟩ Finset.coe_image).1
        (isOpen_coinduced.1 (isOpen_iSup_iff.1 hU _))

/-- **The realisation of an abstract complex and the polyhedron of a geometric one.** If the
vertices of the abstract complex `K` are placed so as to span the simplices of `L`, then the
realisation of `K` is homeomorphic to the polyhedron of `L` by the map that keeps barycentric
coordinates. -/
theorem exists_homeomorph (h : IsPlacement K L Φ) :
    ∃ e : Realization K ≃ₜ L.Polyhedron, ∀ x, e (Quot.mk _ x) = h.point x := by
  let f : Realization K → L.Polyhedron :=
    Quot.lift h.point fun x y hxy => (h.point_eq_iff x y).2 (.rel _ _ hxy)
  have hf : IsQuotientMap f := .of_comp continuous_quot_mk
    (continuous_quot_lift _ h.isQuotientMap_point.continuous) h.isQuotientMap_point
  have hi : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    exact Quot.eqvGen_sound ((h.point_eq_iff x y).1 hxy)
  exact ⟨(Equiv.ofBijective f ⟨hi, hf.surjective⟩).toHomeomorph fun _ => hf.isOpen_preimage,
    fun _ => rfl⟩

end IsPlacement

/-- The abstract complex of the vertices and simplices of a geometric complex. -/
def ofGeometric (L : SimplicialComplex ℝ E) : AbstractSimplicialComplex L.vertices where
  faces := {s | s.map (.subtype _) ∈ L.faces}
  isRelLowerSet_faces := fun s hs => by
    refine ⟨Finset.map_nonempty.1 (L.nonempty_of_mem_faces hs), fun t hts ht => ?_⟩
    exact L.down_closed hs (Finset.map_subset_map.2 hts) (ht.map)
  singleton_mem v := by
    rw [mem_ofPred_eq, Finset.map_singleton]
    exact v.2

/-- The vertices of a geometric complex lie where they are. -/
theorem isPlacement_ofGeometric (L : SimplicialComplex ℝ E) :
    IsPlacement (ofGeometric L) L Subtype.val := by
  classical
  refine ⟨Subtype.val_injective, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · have e : (t.subtype (· ∈ L.vertices)).map (.subtype _) = t :=
      Finset.subtype_map_of_mem fun v hv => SimplicialComplex.mem_vertices.2
        (L.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
    refine ⟨t.subtype (· ∈ L.vertices), ?_, ?_⟩
    · rwa [← e] at ht
    · nth_rw 1 [← e]
      exact Finset.coe_map _ _
  · rintro ⟨s, hs, hst⟩
    have e : s.map (.subtype _) = t := by
      rw [← Finset.coe_inj, Finset.coe_map, hst]
      rfl
    exact e ▸ hs

/-- The sum of the absolute values of the coordinates is a norm on the finitely supported
functions. -/
theorem normCore (V : Type*) :
    letI : Norm (V →₀ ℝ) := ⟨fun x => x.sum fun _ a => |a|⟩
    NormedSpace.Core ℝ (V →₀ ℝ) := by
  classical
  let _ : Norm (V →₀ ℝ) := ⟨fun x => x.sum fun _ a => |a|⟩
  have hn : ∀ x : V →₀ ℝ, ‖x‖ = x.sum fun _ a => |a| := fun _ => rfl
  refine { norm_nonneg := fun x => ?_, norm_smul := fun c x => ?_, norm_triangle := fun x y => ?_,
           norm_eq_zero_iff := fun x => ?_ }
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · rw [hn, hn, Finsupp.sum_smul_index' fun _ => abs_zero, Finsupp.mul_sum]
    simp [abs_mul]
  · have h : ∀ z : V →₀ ℝ, z.support ⊆ x.support ∪ y.support →
        ‖z‖ = ∑ v ∈ x.support ∪ y.support, |z v| := fun z hz =>
      Finsupp.sum_of_support_subset z hz _ fun _ _ => abs_zero
    rw [h _ Finsupp.support_add, h x Finset.subset_union_left, h y Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => abs_add_le _ _
  · rw [hn, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
    refine ⟨fun h => Finsupp.ext fun v => ?_, fun h v _ => by simp [h]⟩
    by_contra hv
    exact hv (abs_eq_zero.1 (h v (Finsupp.mem_support_iff.2 hv)))

/-- **Triangulations by abstract simplicial complexes.** A space has a triangulation, by a geometric
simplicial complex of some normed space, exactly when it is homeomorphic to the geometric
realisation of an abstract simplicial complex. -/
theorem exists_spaceTriangulation_iff (X : Type*) [TopologicalSpace X] :
    (∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nonempty (SpaceTriangulation X E)) ↔
    ∃ (V : Type u) (K : AbstractSimplicialComplex V), Nonempty (Realization K ≃ₜ X) := by
  classical
  constructor
  · rintro ⟨E, _, _, ⟨T⟩⟩
    obtain ⟨e, -⟩ := (isPlacement_ofGeometric T.complex).exists_homeomorph
    exact ⟨_, ofGeometric T.complex, ⟨e.trans T.homeo⟩⟩
  · rintro ⟨V, K, ⟨e⟩⟩
    let _ : Norm (V →₀ ℝ) := ⟨fun x => x.sum fun _ a => |a|⟩
    let _ : NormedAddCommGroup (V →₀ ℝ) := .ofCore (normCore V)
    let _ : NormedSpace ℝ (V →₀ ℝ) := .ofCore (normCore V)
    have h : IsPlacement K (SimplicialComplex.onFinsupp K.toPreAbstractSimplicialComplex)
        fun v => Finsupp.single v (1 : ℝ) := by
      refine ⟨Finsupp.single_left_injective one_ne_zero, fun t => ⟨?_, ?_⟩⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hs, Finset.coe_image⟩
      · rintro ⟨s, hs, hst⟩
        exact ⟨s, hs, Finset.coe_inj.1 (by rw [Finset.coe_image, hst])⟩
    obtain ⟨f, -⟩ := h.exists_homeomorph
    exact ⟨V →₀ ℝ, _, _, ⟨⟨_, f.symm.trans e⟩⟩⟩

end Checks.GluedSimplices
