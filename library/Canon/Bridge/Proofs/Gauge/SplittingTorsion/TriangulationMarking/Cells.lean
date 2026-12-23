/-
Star-shaped pieces of the two bodies of a triangulation.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Data
import Mathlib.Analysis.Convex.Star

/-!
# Star-shaped pieces of the bodies of a triangulation

Near a face of two or three dimensions the lower body is star-shaped about the centre of the face,
and so is the upper body near a vertex or an edge.  These pieces cover the bodies, two of the
first kind meet inside one tetrahedron and two of the second kind along one edge.

* `Gauge.SplittingTorsion.thick`, `Gauge.SplittingTorsion.heavy`: the pieces.
* `Gauge.SplittingTorsion.starConvex_thick`, `Gauge.SplittingTorsion.starConvex_heavy`.
* `Gauge.SplittingTorsion.isSimplyConnected_preimage_weightMap`: their traces on subsets of the
  manifold are simply connected.
-/

noncomputable section

open Set Function
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram Canon.OrderedSimplicialComplex

namespace Gauge.SplittingTorsion

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)}

/-- The barycentre of a set of vertices. -/
def centroid (t : Finset (Fin n)) (w : Fin n) : ℝ :=
  if w ∈ t then (t.card : ℝ)⁻¹ else 0

theorem centroid_nonneg (t : Finset (Fin n)) (w : Fin n) : 0 ≤ centroid t w := by
  unfold centroid
  split_ifs <;> positivity

theorem sum_centroid {t u : Finset (Fin n)} (ht : t.Nonempty) (h : t ⊆ u) :
    ∑ w ∈ u, centroid t w = 1 := by
  rw [← Finset.sum_subset h (f := centroid t) fun w _ hw => if_neg hw,
    Finset.sum_congr rfl (f := centroid t) (g := fun _ => (t.card : ℝ)⁻¹) fun w hw => if_pos hw,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 ht.card_pos.ne')]

theorem centroid_mem_closedSimplex {t u : Finset (Fin n)} (ht : t.Nonempty) (h : t ⊆ u) :
    centroid t ∈ closedSimplex u :=
  ⟨⟨centroid_nonneg t, sum_centroid ht (Finset.subset_univ t)⟩,
    fun _ hw => if_neg fun hwt => hw (h hwt)⟩

theorem coe_vertexPoint (v : Fin n) : (vertexPoint T v).1 = centroid {v} := by
  funext w
  rcases eq_or_ne w v with rfl | h <;> simp [vertexPoint, centroid, *]

theorem coe_centrePoint (τ : T.Simplex 3) : (centrePoint T τ).1 = centroid τ.vertices := by
  funext w
  simp only [centrePoint, centroid, Simplex.card_vertices]
  norm_num

theorem convex_closedSimplex (t : Finset (Fin n)) : Convex ℝ (closedSimplex t) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_stdSimplex ℝ (Fin n) hx.1 hy.1 ha hb hab,
    fun v hv => by simp [hx.2 v hv, hy.2 v hv]⟩

theorem closedSimplex_mono {t u : Finset (Fin n)} (h : t ⊆ u) :
    closedSimplex t ⊆ closedSimplex u :=
  fun _ hx => ⟨hx.1, fun v hv => hx.2 v fun hvt => hv (h hvt)⟩

variable (T) in
/-- The points of the lower body which are positive at the given vertices. -/
def thick (t : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | x ∈ geometricRealization T.toAbstractSimplicialComplex ∧ pairMax x ≤ 3 / 4 ∧
    ∀ v ∈ t, 0 < x v}

variable (T) in
/-- The points of the upper body which weigh more than a quarter at the given vertices. -/
def heavy (t : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | x ∈ geometricRealization T.toAbstractSimplicialComplex ∧ 3 / 4 ≤ pairMax x ∧
    ∀ v ∈ t, 1 / 4 < x v}

/-- A point of the realisation lies in a simplex on a face containing its positive vertices. -/
theorem exists_face_superset {x : Fin n → ℝ}
    (hx : x ∈ geometricRealization T.toAbstractSimplicialComplex) {t : Finset (Fin n)}
    (ht : ∀ v ∈ t, 0 < x v) : ∃ u ∈ T.faces, t ⊆ u ∧ x ∈ closedSimplex u := by
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
  exact ⟨u, hu, fun v hv => by_contra fun h => (ht v hv).ne' (hxu.2 v h), hxu⟩

/-- A nonempty set of positive vertices is a face. -/
theorem mem_faces_of_pos {x : Fin n → ℝ}
    (hx : x ∈ geometricRealization T.toAbstractSimplicialComplex) {t : Finset (Fin n)}
    (ht : ∀ v ∈ t, 0 < x v) (h0 : t.Nonempty) : t ∈ T.faces := by
  obtain ⟨u, hu, htu, -⟩ := exists_face_superset hx ht
  exact (T.isRelLowerSet_faces hu).2 htu h0

theorem pairMax_le_of_forall [Nonempty (Fin n)] {x : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u w, u ≠ w → x u + x w ≤ c) : pairMax x ≤ c :=
  ciSup_le fun ⟨u, w⟩ => by
    split_ifs with huw
    exacts [hc, h u w huw]

/-- The greatest sum of two weights is attained when it is positive. -/
theorem exists_pair_le {x : Fin n → ℝ} (h : 0 < pairMax x) :
    ∃ u w, u ≠ w ∧ pairMax x ≤ x u + x w := by
  rcases isEmpty_or_nonempty (Fin n × Fin n) with he | he
  · simp [pairMax, Real.iSup_of_isEmpty] at h
  obtain ⟨⟨u, w⟩, he'⟩ := exists_eq_ciSup_of_finite
    (f := fun p : Fin n × Fin n => if p.1 = p.2 then (0 : ℝ) else x p.1 + x p.2)
  have hp : pairMax x = if u = w then (0 : ℝ) else x u + x w := he'.symm
  split_ifs at hp with huw
  · exact absurd h (hp ▸ lt_irrefl _)
  · exact ⟨u, w, huw, hp.le⟩

/-- Where two weights reach three quarters no other exceeds a quarter. -/
theorem mem_pair_of_quarter_lt {x : Fin n → ℝ}
    (hx : x ∈ geometricRealization T.toAbstractSimplicialComplex) {u w v : Fin n} (huw : u ≠ w)
    (h : 3 / 4 ≤ x u + x w) (hv : 1 / 4 < x v) : v ∈ ({u, w} : Finset (Fin n)) := by
  by_contra hne
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  obtain ⟨h0, h1⟩ := nonneg_and_sum_eq_one hx
  have := Finset.sum_le_univ_sum_of_nonneg (s := {v, u, w}) h0
  rw [h1, Finset.sum_insert (by simp [hne]), Finset.sum_pair huw] at this
  linarith

/-- The lower body is star-shaped about the centre of a face of dimension at least two near it. -/
theorem starConvex_thick {t : Finset (Fin n)} (h3 : 3 ≤ t.card) :
    StarConvex ℝ (centroid t) (thick T t) := by
  intro x hx a b ha hb hab
  have ht : t.Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty (Fin n) := ⟨ht.choose⟩
  obtain ⟨u, hu, htu, hxu⟩ := exists_face_superset hx.1 hx.2.2
  refine ⟨mem_iUnion₂.2 ⟨u, hu, convex_closedSimplex u (centroid_mem_closedSimplex ht htu) hxu ha
    hb hab⟩, pairMax_le_of_forall (by norm_num) fun i j hij => ?_, fun v hv => ?_⟩
  · have hle : ∀ i, centroid t i ≤ 1 / 3 := fun i => by
      unfold centroid
      split_ifs
      · rw [one_div]
        gcongr
        exact_mod_cast h3
      · norm_num
    have hxij := (add_le_pairMax x hij).trans hx.2.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (add_le_add (hle i) (hle j)) ha
    have := mul_le_mul_of_nonneg_left hxij hb
    nlinarith
  · have hc : centroid t v = (t.card : ℝ)⁻¹ := if_pos hv
    have hpos : 0 < centroid t v := hc ▸ by positivity
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hx.2.2 v hv
    · have := hx.2.2 v hv
      nlinarith [mul_pos ha' hpos]

theorem centroid_mem_thick {t : Finset (Fin n)} (h3 : 3 ≤ t.card) (ht : t ∈ T.faces) :
    centroid t ∈ thick T t := by
  have hne : t.Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty (Fin n) := ⟨hne.choose⟩
  have hv : ∀ i, centroid t i ≤ 1 / 3 := fun i => by
    unfold centroid
    split_ifs
    · rw [one_div]
      gcongr
      exact_mod_cast h3
    · norm_num
  refine ⟨mem_iUnion₂.2 ⟨t, ht, centroid_mem_closedSimplex hne subset_rfl⟩,
    pairMax_le_of_forall (by norm_num) fun i j _ => by linarith [hv i, hv j], fun v hvt => ?_⟩
  show 0 < centroid t v
  unfold centroid
  rw [if_pos hvt]
  positivity

/-- The upper body is star-shaped about the centre of a vertex or an edge near it. -/
theorem starConvex_heavy {t : Finset (Fin n)} (ht : t.Nonempty) :
    StarConvex ℝ (centroid t) (heavy T t) := by
  intro x hx a b ha hb hab
  obtain ⟨u, hu, htu, hxu⟩ := exists_face_superset hx.1 fun v hv =>
    (show (0 : ℝ) < 1 / 4 by norm_num).trans (hx.2.2 v hv)
  obtain ⟨i, j, hij, hle⟩ := exists_pair_le (lt_of_lt_of_le (by norm_num) hx.2.1)
  have hxij : 3 / 4 ≤ x i + x j := hx.2.1.trans hle
  have hsub : t ⊆ {i, j} := fun v hv => mem_pair_of_quarter_lt hx.1 hij hxij (hx.2.2 v hv)
  have hc : centroid t i + centroid t j = 1 := by
    rw [← Finset.sum_pair hij, sum_centroid ht hsub]
  refine ⟨mem_iUnion₂.2 ⟨u, hu, convex_closedSimplex u (centroid_mem_closedSimplex ht htu) hxu ha
    hb hab⟩, ?_, fun v hv => ?_⟩
  · refine le_trans ?_ (add_le_pairMax _ hij)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · have hcard : (t.card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_pair hij)
    have hcv : 1 / 2 ≤ centroid t v := by
      unfold centroid
      rw [if_pos hv, one_div]
      gcongr
    have := hx.2.2 v hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [show b = 1 by linarith]; linarith
    · have := mul_lt_mul_of_pos_left (show 1 / 4 < centroid t v by linarith) ha'
      nlinarith

theorem centroid_mem_heavy {t : Finset (Fin n)} (ht : t ∈ T.faces) (h2 : t.card ≤ 2)
    [Nontrivial (Fin n)] : centroid t ∈ heavy T t := by
  have hne : t.Nonempty := (T.isRelLowerSet_faces ht).1
  obtain ⟨i, hi⟩ := hne
  refine ⟨mem_iUnion₂.2 ⟨t, ht, centroid_mem_closedSimplex ⟨i, hi⟩ subset_rfl⟩, ?_,
    fun v hv => ?_⟩
  · obtain ⟨j, hij, hsub⟩ : ∃ j, i ≠ j ∧ t ⊆ {i, j} := by
      rcases (t.erase i).eq_empty_or_nonempty with he | ⟨j, hj⟩
      · obtain ⟨j, hj⟩ := exists_ne i
        exact ⟨j, hj.symm, fun v hv => Finset.mem_insert.2 (.inl (by_contra fun h =>
          Finset.notMem_empty v (he ▸ Finset.mem_erase.2 ⟨h, hv⟩)))⟩
      · obtain ⟨hji, hjt⟩ := Finset.mem_erase.1 hj
        exact ⟨j, hji.symm, (Finset.eq_of_subset_of_card_le (Finset.insert_subset hi
          (Finset.singleton_subset_iff.2 hjt)) (by rw [Finset.card_pair hji.symm]; exact h2)).ge⟩
    refine le_trans ?_ (add_le_pairMax _ hij)
    rw [← Finset.sum_pair hij, sum_centroid ⟨i, hi⟩ hsub]
    norm_num
  · have hcard : (t.card : ℝ) ≤ 2 := by exact_mod_cast h2
    show 1 / 4 < centroid t v
    unfold centroid
    rw [if_pos hv]
    have : (2 : ℝ)⁻¹ ≤ (t.card : ℝ)⁻¹ := by
      gcongr
      exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hv⟩)
    linarith

theorem thick_union (t t' : Finset (Fin n)) : thick T (t ∪ t') = thick T t ∩ thick T t' := by
  ext x
  simp only [thick, mem_inter_iff, mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
  tauto

theorem heavy_union (t t' : Finset (Fin n)) : heavy T (t ∪ t') = heavy T t ∩ heavy T t' := by
  ext x
  simp only [heavy, mem_inter_iff, mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
  tauto

theorem thick_anti {t t' : Finset (Fin n)} (h : t ⊆ t') : thick T t' ⊆ thick T t :=
  fun _ hx => ⟨hx.1, hx.2.1, fun v hv => hx.2.2 v (h hv)⟩

/-- The pieces of the triangles cover the lower body. -/
theorem exists_mem_thick [Nontrivial (Fin n)] {x : Fin n → ℝ}
    (hx : x ∈ geometricRealization T.toAbstractSimplicialComplex) (hp : pairMax x ≤ 3 / 4) :
    ∃ s : T.Simplex 2, x ∈ thick T s.vertices := by
  obtain ⟨h0, h1⟩ := nonneg_and_sum_eq_one hx
  set t := Finset.univ.filter fun v => 0 < x v with ht
  have hsum : ∑ v ∈ t, x v = 1 := by
    rw [← h1]
    refine Finset.sum_subset (Finset.subset_univ t) fun v _ hv => ?_
    exact le_antisymm (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)) (h0 v)
  have hc : 3 ≤ t.card := by
    by_contra hlt
    obtain ⟨u, w, huw, hsub⟩ : ∃ u w, u ≠ w ∧ t ⊆ {u, w} := by
      have h2 : t.card ≤ 2 := by omega
      have hcard : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ]
        exact Fintype.one_lt_card
      obtain ⟨p, htp, -, hp⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.subset_univ t) h2 hcard
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 hp
      exact ⟨u, w, huw, htp⟩
    have hle : ∑ v ∈ t, x v ≤ ∑ v ∈ ({u, w} : Finset (Fin n)), x v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => h0 v
    rw [Finset.sum_pair huw, hsum] at hle
    linarith [(add_le_pairMax x huw).trans hp]
  obtain ⟨p, hpt, hp3⟩ := Finset.exists_subset_card_eq hc
  have hpos : ∀ v ∈ p, 0 < x v := fun v hv => (Finset.mem_filter.1 (hpt hv)).2
  obtain ⟨s, rfl⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 2)
    (mem_faces_of_pos hx hpos (Finset.card_pos.1 (by omega))) hp3
  exact ⟨s, hx, hp, hpos⟩

/-- The pieces of the vertices cover the upper body. -/
theorem exists_mem_heavy {x : Fin n → ℝ}
    (hx : x ∈ geometricRealization T.toAbstractSimplicialComplex) (hp : 3 / 4 ≤ pairMax x) :
    ∃ v, x ∈ heavy T {v} := by
  obtain ⟨i, j, -, hle⟩ := exists_pair_le (lt_of_lt_of_le (by norm_num) hp)
  by_cases hi : 1 / 4 < x i
  · exact ⟨i, hx, hp, by simpa using hi⟩
  · exact ⟨j, hx, hp, fun v hv => by
      rw [Finset.mem_singleton] at hv
      subst hv
      linarith⟩

/-- A tetrahedron at a triangle is one of the two sides of it. -/
theorem exists_sideTet_eq {s : T.Simplex 2} {τ : T.Simplex 3} (h : s.vertices ⊆ τ.vertices) :
    ∃ b, sideTet s b = τ := by
  obtain ⟨i, hi⟩ := exists_face_eq T h
  rcases Int.units_eq_one_or (T.inducedSign (τ, i)) with hε | hε
  · exact ⟨true, by rw [sideTet, if_pos rfl, ← eq_coface T (q := (τ, i)) hi hε]⟩
  · exact ⟨false, by rw [sideTet, if_neg Bool.false_ne_true, ← eq_coface T (q := (τ, i)) hi hε]⟩

theorem vertices_subset_sideTet (s : T.Simplex 2) (b : Bool) :
    s.vertices ⊆ (sideTet s b).vertices :=
  vertices_sideTet s b ▸ Finset.subset_insert _ _

/-- Two pieces of different triangles meet inside one tetrahedron at both. -/
theorem exists_sideTet_of_mem_thick {x : Fin n → ℝ} {s s' : T.Simplex 2} (hne : s ≠ s')
    (h : x ∈ thick T s.vertices) (h' : x ∈ thick T s'.vertices) :
    ∃ b b', sideTet s b = sideTet s' b' ∧ x ∈ thick T (sideTet s b).vertices := by
  have hx : x ∈ thick T (s.vertices ∪ s'.vertices) := by rw [thick_union]; exact ⟨h, h'⟩
  have hf := mem_faces_of_pos hx.1 hx.2.2
    (Finset.card_pos.1 (by rw [s.card_vertices]; omega) |>.mono Finset.subset_union_left)
  have h4 := T.isSingularManifold.card_le _ hf
  have hlt : s.vertices.card < (s.vertices ∪ s'.vertices).card := by
    refine Finset.card_lt_card (lt_of_le_of_ne Finset.subset_union_left fun e => hne ?_)
    refine Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · rw [e]; exact Finset.subset_union_right
    · rw [s.card_vertices, s'.card_vertices]
  rw [s.card_vertices] at hlt
  obtain ⟨τ, hτ⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 3) hf (by omega)
  obtain ⟨b, hb⟩ := exists_sideTet_eq (τ := τ) (hτ ▸ Finset.subset_union_left :
    s.vertices ⊆ τ.vertices)
  obtain ⟨b', hb'⟩ := exists_sideTet_eq (τ := τ) (hτ ▸ Finset.subset_union_right :
    s'.vertices ⊆ τ.vertices)
  exact ⟨b, b', hb.trans hb'.symm, by rw [hb, hτ]; exact hx⟩

theorem vertices_edge (e : T.Simplex 1) : e.vertices = {e.1 0, e.1 1} := by
  ext w
  simp [Simplex.vertices, Fin.exists_fin_two, eq_comm]

/-- Two pieces of different vertices meet along the edge that joins them. -/
theorem exists_edge_of_mem_heavy {x : Fin n → ℝ} {u w : Fin n} (hne : u ≠ w)
    (h : x ∈ heavy T {u}) (h' : x ∈ heavy T {w}) :
    ∃ e : T.Simplex 1, e.vertices = {u, w} ∧ x ∈ heavy T e.vertices := by
  have hx : x ∈ heavy T {u, w} := by
    rw [Finset.insert_eq, heavy_union]; exact ⟨h, h'⟩
  obtain ⟨e, he⟩ := exists_simplex (K := T.toOrderedSimplicialComplex) (n := 1)
    (mem_faces_of_pos hx.1 (fun v hv => (show (0 : ℝ) < 1 / 4 by norm_num).trans (hx.2.2 v hv))
      (Finset.insert_nonempty _ _)) (Finset.card_pair hne)
  exact ⟨e, he, he.symm ▸ hx⟩

section Manifold

variable {M : Type*} [TopologicalSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)

/-- The weights of a point of the manifold. -/
def weightMap (x : M) : Fin n → ℝ := (f.symm x).1

theorem continuous_weightMap : Continuous (weightMap f) :=
  continuous_subtype_val.comp f.symm.continuous

theorem weightMap_apply (p : geometricRealization T.toAbstractSimplicialComplex) :
    weightMap f (f p) = p.1 := by simp [weightMap]

theorem mem_image_iff_weightMap {S : Set (geometricRealization T.toAbstractSimplicialComplex)}
    {x : M} : x ∈ f '' S ↔ f.symm x ∈ S :=
  ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun h => ⟨_, h, f.apply_symm_apply x⟩⟩

theorem mem_lowerPiece_iff {x : M} : x ∈ lowerPiece f ↔ pairMax (weightMap f x) ≤ 3 / 4 :=
  mem_image_iff_weightMap f

theorem mem_upperPiece_iff {x : M} : x ∈ upperPiece f ↔ 3 / 4 ≤ pairMax (weightMap f x) :=
  mem_image_iff_weightMap f

theorem mem_cellImage_iff {x : M} {t : Finset (Fin n)} :
    x ∈ cellImage f t ↔ weightMap f x ∈ closedSimplex t :=
  mem_image_iff_weightMap f

theorem isEmbedding_weightMap_val (A : Set M) :
    Topology.IsEmbedding fun y : A => weightMap f y :=
  (Topology.IsEmbedding.subtypeVal.comp f.symm.isEmbedding).comp Topology.IsEmbedding.subtypeVal

/-- A star-convex set of weights of points of a subset has a simply connected trace on it. -/
theorem isSimplyConnected_preimage_weightMap {A : Set M} {S : Set (Fin n → ℝ)} {c : Fin n → ℝ}
    (hS : StarConvex ℝ c S) (hc : c ∈ S)
    (hR : S ⊆ geometricRealization T.toAbstractSimplicialComplex)
    (hA : ∀ x, weightMap f x ∈ S → x ∈ A) :
    IsSimplyConnected ((fun y : A => weightMap f y) ⁻¹' S) :=
  hS.isSimplyConnected_preimage (isEmbedding_weightMap_val f A) hc fun p hp =>
    ⟨⟨f ⟨p, hR hp⟩, hA _ (by rwa [weightMap_apply])⟩, weightMap_apply f ⟨p, hR hp⟩⟩

theorem isSimplyConnected_cellImage {t : Finset (Fin n)} (ht : t ∈ T.faces) :
    IsSimplyConnected (cellImage f t) := by
  have hne := (T.isRelLowerSet_faces ht).1
  have he : Topology.IsEmbedding (weightMap f) :=
    Topology.IsEmbedding.subtypeVal.comp f.symm.isEmbedding
  rw [show cellImage f t = weightMap f ⁻¹' closedSimplex t from
    Set.ext fun x => mem_cellImage_iff f]
  refine ((convex_closedSimplex t).starConvex (centroid_mem_closedSimplex hne subset_rfl)
    ).isSimplyConnected_preimage he (centroid_mem_closedSimplex hne subset_rfl) fun p hp => ?_
  exact ⟨f ⟨p, mem_iUnion₂.2 ⟨t, ht, hp⟩⟩, weightMap_apply f _⟩

/-- The two tetrahedra at a triangle form a simply connected set. -/
theorem isSimplyConnected_cellImage_union (s : T.Simplex 2) :
    IsSimplyConnected (cellImage f (sideTet s false).vertices ∪
      cellImage f (sideTet s true).vertices) := by
  have hne : s.vertices.Nonempty := Finset.card_pos.1 (by rw [s.card_vertices]; omega)
  have he : Topology.IsEmbedding (weightMap f) :=
    Topology.IsEmbedding.subtypeVal.comp f.symm.isEmbedding
  have hm : ∀ b, centroid s.vertices ∈ closedSimplex (sideTet s b).vertices := fun b =>
    centroid_mem_closedSimplex hne (vertices_subset_sideTet s b)
  rw [show cellImage f (sideTet s false).vertices ∪ cellImage f (sideTet s true).vertices =
      weightMap f ⁻¹' (closedSimplex (sideTet s false).vertices ∪
        closedSimplex (sideTet s true).vertices) from
    Set.ext fun x => or_congr (mem_cellImage_iff f) (mem_cellImage_iff f)]
  refine (((convex_closedSimplex _).starConvex (hm false)).union
    ((convex_closedSimplex _).starConvex (hm true))).isSimplyConnected_preimage he (.inl (hm false))
    fun p hp => ?_
  rcases hp with hp | hp <;>
    exact ⟨f ⟨p, mem_iUnion₂.2 ⟨_, (sideTet s _).2.2, hp⟩⟩, weightMap_apply f _⟩

end Manifold

end Gauge.SplittingTorsion
