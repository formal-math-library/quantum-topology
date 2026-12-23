/-
Four 4-balls on a common 3-sphere, two of whose apices are joined by an edge: two orientations
that no piecewise linear homeomorphism exchanges.
-/
import Canon.Lemmas.DouglasReutter.OrientedPLHomeomorphic
import Canon.Lemmas.DouglasReutter.MarkedSheets.Complex
import Mathlib.Analysis.Convex.PathConnected

/-!
# Marked sheets on a common sphere

The cones from the apices `5, 6, 7, 8` over the boundary of the simplex `01234` are four sheets
with a common boundary sphere, the rim, and the edge `56` marks the first two.  A cycle gives two
sheets each sign.  The marked sheets have the same sign in `alike` and opposite signs in
`unlike`.

A piecewise linear homeomorphism of this complex maps the rim to itself, since only there three
affine pieces meet along a tetrahedron; it maps the edge to itself, since elsewhere the complex
is four-dimensional; so it maps the marked sheets to marked sheets, and it multiplies the signs
of all sheets by one sign.

## Main results

* `AbstractSimplicialComplex.SingularExamples.MarkedSheets.not_isOrientedPLHomeomorphic`.
-/

open Filter Topology Matrix Geometry.SimplicialComplex

noncomputable section

namespace AbstractSimplicialComplex.SingularExamples.MarkedSheets

variable {g : Finset (Fin 9)}

/-- The facet of the sheet at `b` over a facet of the rim. -/
def sheet (hg : g ∈ rim.powersetCard 4) (b : Fin 9) (hb : 5 ≤ b) :
    complex.stdTriangulation.Simplex 4 :=
  ⟨insert b g, ⟨Finset.insert_nonempty b g, _, (insert_mem_facets g hg b hb).1, subset_rfl⟩,
    (insert_mem_facets g hg b hb).2⟩

theorem notMem_of_five_le (hg : g ∈ rim.powersetCard 4) {b : Fin 9} (hb : 5 ≤ b) : b ∉ g :=
  fun h => not_five_le b ((Finset.mem_powersetCard.1 hg).1 h) hb

theorem rim_mem_faces (hg : g ∈ rim.powersetCard 4) : g ∈ complex.faces :=
  ⟨Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hg).2]; norm_num), _,
    (insert_mem_facets g hg 5 le_rfl).1, Finset.subset_insert _ _⟩

theorem insert_mem_faces (hg : g ∈ rim.powersetCard 4) {b : Fin 9} (hb : 5 ≤ b) :
    insert b g ∈ complex.faces :=
  ⟨Finset.insert_nonempty b g, _, (insert_mem_facets g hg b hb).1, subset_rfl⟩

/-- The listing of a facet of the rim. -/
def listing (hg : g ∈ rim.powersetCard 4) : Fin 4 ↪o Fin 9 :=
  g.orderEmbOfFin (Finset.mem_powersetCard.1 hg).2

theorem listing_mem (hg : g ∈ rim.powersetCard 4) (j : Fin 4) : listing hg j ∈ g :=
  Finset.orderEmbOfFin_mem _ _ _

theorem exists_listing (hg : g ∈ rim.powersetCard 4) {v : Fin 9} (hv : v ∈ g) :
    ∃ j, listing hg j = v := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin g (Finset.mem_powersetCard.1 hg).2] at hv
  exact hv

/-- The apex is the last vertex of a facet of a sheet. -/
theorem sheet_vertex (hg : g ∈ rim.powersetCard 4) {b : Fin 9} (hb : 5 ≤ b) :
    ⇑(sheet hg b hb).vertex = Fin.snoc (listing hg) b := by
  refine (Finset.orderEmbOfFin_unique (sheet hg b hb).2.2 (fun j => ?_) ?_).symm
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      simp [sheet]
    · simp [sheet, listing_mem]
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_lt_of_le (lt_of_not_ge
          (not_five_le _ ((Finset.mem_powersetCard.1 hg).1 (listing_mem hg i)))) hb
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last _))
      | cast i => simpa using (listing hg).strictMono (Fin.castSucc_lt_castSucc_iff.1 hij)

/-- The apices of the three sheets that the proof looks at. -/
def side : Fin 3 → Fin 9 := ![5, 6, 7]

theorem five_le_side : ∀ k, 5 ≤ side k := by decide

theorem side_injective : Function.Injective side := by decide

variable {e : PLEquiv complex.toPreAbstractSimplicialComplex.realization
  complex.toPreAbstractSimplicialComplex.realization}

/-- Four points in a facet of the rim and one point above them in each of three sheets, such that
the map is affine on each of the three hulls and sends it into one simplex. -/
structure Pieces (e : PLEquiv complex.toPreAbstractSimplicialComplex.realization
    complex.toPreAbstractSimplicialComplex.realization) (hg : g ∈ rim.powersetCard 4) where
  /-- The four points of the rim. -/
  base : Fin 4 → complex.toPreAbstractSimplicialComplex.realization.space
  /-- The points in the sheets. -/
  top : Fin 3 → complex.toPreAbstractSimplicialComplex.realization.space
  /-- The simplices with the images. -/
  target : Fin 3 → complex.stdTriangulation.Simplex 4
  base_zero : ∀ j, ∀ v ∉ g, (base j : Fin 9 →₀ ℝ) v = 0
  top_zero : ∀ k, ∀ v ∉ insert (side k) g, (top k : Fin 9 →₀ ℝ) v = 0
  top_pos : ∀ k, 0 < (top k : Fin 9 →₀ ℝ) (side k)
  det_base_ne_zero :
    (Matrix.of fun i j => (base i : Fin 9 →₀ ℝ) (listing hg j)).det ≠ 0
  image_zero : ∀ k i, ∀ v ∉ (target k).1,
    (e.toEquiv ((Fin.snoc base (top k) : Fin 5 → _) i) : Fin 9 →₀ ℝ) v = 0
  affine : ∀ k, ∀ w ∈ _root_.stdSimplex ℝ (Fin 5),
    ∀ y : complex.toPreAbstractSimplicialComplex.realization.space,
      (y : Fin 9 →₀ ℝ) = ∑ i, w i •
          (((Fin.snoc base (top k) : Fin 5 → _) i :
            complex.toPreAbstractSimplicialComplex.realization.space) : Fin 9 →₀ ℝ) →
        (e.toEquiv y : Fin 9 →₀ ℝ) = ∑ i, w i •
          (e.toEquiv ((Fin.snoc base (top k) : Fin 5 → _) i) : Fin 9 →₀ ℝ)

/-- Convex combinations of convex weights are convex weights. -/
theorem vecMul_mem_stdSimplex {d : ℕ} {u : Fin d → ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hu : u ∈ _root_.stdSimplex ℝ (Fin d)) (hP : ∀ i, P i ∈ _root_.stdSimplex ℝ (Fin d)) :
    Matrix.vecMul u P ∈ _root_.stdSimplex ℝ (Fin d) := by
  constructor
  · intro j
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hu.1 l) ((hP l).1 j)
  · simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hP _).2, mul_one, hu.2]

/-- A point of a facet of the rim from its coordinates. -/
def rimPoint (hg : g ∈ rim.powersetCard 4) (w : _root_.stdSimplex ℝ (Fin 4)) :
    complex.toPreAbstractSimplicialComplex.realization.space :=
  facePoint (rim_mem_faces hg) (listing hg) (listing_mem hg) w

theorem rimPoint_apply_listing (hg : g ∈ rim.powersetCard 4)
    (w : _root_.stdSimplex ℝ (Fin 4)) (j : Fin 4) :
    (rimPoint hg w : Fin 9 →₀ ℝ) (listing hg j) = w.1 j :=
  facePoint_apply_self _ _ (listing hg).injective w j

theorem rimPoint_zero (hg : g ∈ rim.powersetCard 4) (w : _root_.stdSimplex ℝ (Fin 4)) {v : Fin 9}
    (hv : v ∉ g) : (rimPoint hg w : Fin 9 →₀ ℝ) v = 0 := by
  rw [rimPoint, facePoint_apply]
  exact Finset.sum_eq_zero fun j _ => if_neg fun (h : listing hg j = v) =>
    hv (h ▸ listing_mem hg j)

variable (e) in
/-- Pieces are found in every nondegenerate tetrahedron in a facet of the rim. -/
theorem exists_pieces (hg : g ∈ rim.powersetCard 4) {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP1 : ∀ i, P i ∈ _root_.stdSimplex ℝ (Fin 4)) (hP : P.det ≠ 0) :
    ∃ (A : Pieces e hg) (u : Fin 4 → ℝ) (hu : u ∈ _root_.stdSimplex ℝ (Fin 4)),
      A.base 0 = rimPoint hg ⟨_, vecMul_mem_stdSimplex hu hP1⟩ := by
  classical
  obtain ⟨-, T, hT, hTK, hTg⟩ := e.isPLMap_toFun
  have := hT.to_subtype
  obtain ⟨μ, hμ, hμdet⟩ := exists_seq_mem_stdSimplex_det_ne_zero 3
  let x : ℕ → complex.toPreAbstractSimplicialComplex.realization.space := fun i =>
    rimPoint hg ⟨_, vecMul_mem_stdSimplex (hμ i) hP1⟩
  let C : Fin 3 → complex.toPreAbstractSimplicialComplex.realization.space := fun k =>
    facePoint (insert_mem_faces hg (five_le_side k)) (fun _ : Fin 1 => side k)
      (fun _ => Finset.mem_insert_self _ _) ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have hC : ∀ k v, (C k : Fin 9 →₀ ℝ) v = if side k = v then 1 else 0 := fun k v => by
    simp only [C]
    rw [facePoint_apply]
    simp
  have hseg := fun i k => e.exists_segment_piece hT hTK (sheet hg (side k) (five_le_side k)).2.1
    (x := x i) (c := C k) (fun v hv => rimPoint_zero hg _ fun h => hv (Finset.mem_insert_of_mem h))
    (fun v hv => by
      rw [hC, if_neg fun (h : side k = v) => hv (h ▸ Finset.mem_insert_self _ _)])
  choose σ F h z hh hz hσx hσz hFx hFz using hseg
  obtain ⟨key, hinf⟩ := Finite.exists_infinite_fiber fun i k => (σ i k, F i k)
  let ι := Infinite.natEmbedding ((fun i k => (σ i k, F i k)) ⁻¹' {key})
  let a : Fin 4 → ℕ := fun j => (ι j.1).1
  have ha : ∀ j k, σ (a j) k = (key k).1 ∧ F (a j) k = (key k).2 := fun j k =>
    Prod.ext_iff.1 (congrFun (ι j.1).2 k)
  let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j i => μ (a j) i
  have hWP : (W * P).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hμdet a fun j j' hj => Fin.ext (ι.injective (Subtype.ext hj))) hP
  let p : Fin 3 → Fin 5 → complex.toPreAbstractSimplicialComplex.realization.space := fun k =>
    Fin.snoc (fun j => x (a j)) (z (a 0) k)
  have hlast : ∀ k, p k (Fin.last 4) = z (a 0) k := fun k => Fin.snoc_last _ _
  have hcast : ∀ k j, p k (Fin.castSucc j) = x (a j) := fun k j => Fin.snoc_castSucc _ _ _
  have hbase : (Matrix.of fun i j => (x (a i) : Fin 9 →₀ ℝ) (listing hg j)).det ≠ 0 := by
    rw [show (Matrix.of fun i j => (x (a i) : Fin 9 →₀ ℝ) (listing hg j)) = W * P from
      Matrix.ext fun i j => by
        simp [x, rimPoint_apply_listing, W, Matrix.mul_apply, Matrix.vecMul, dotProduct]]
    exact hWP
  have hz0 : ∀ k, ∀ v ∉ insert (side k) g, (z (a 0) k : Fin 9 →₀ ℝ) v = 0 := fun k v hv => by
    rw [hz]
    simp [hC, x, rimPoint_zero hg _ fun h => hv (Finset.mem_insert_of_mem h),
      show side k ≠ v from fun h => hv (h ▸ Finset.mem_insert_self _ _)]
  have hzside : ∀ k, (z (a 0) k : Fin 9 →₀ ℝ) (side k) = h (a 0) k := fun k => by
    rw [hz]
    simp [hC, x, rimPoint_zero hg _ (notMem_of_five_le hg (five_le_side k))]
  have hps : ∀ k i, ∀ v ∉ insert (side k) g, (p k i : Fin 9 →₀ ℝ) v = 0 := fun k i v hv => by
    induction i using Fin.lastCases with
    | last => rw [hlast]; exact hz0 k v hv
    | cast j => rw [hcast]; exact rimPoint_zero hg _ fun h => hv (Finset.mem_insert_of_mem h)
  have hpσ : ∀ k i, (p k i : Fin 9 →₀ ℝ) ∈ convexHull ℝ ((key k).1.1 : Set (Fin 9 →₀ ℝ)) :=
    fun k i => by
      induction i using Fin.lastCases with
      | last => rw [hlast, ← (ha 0 k).1]; exact hσz (a 0) k
      | cast j => rw [hcast, ← (ha j k).1]; exact hσx (a j) k
  have hyF : ∀ k i, ∀ v ∉ (key k).2.1, (e.toEquiv (p k i) : Fin 9 →₀ ℝ) v = 0 := fun k i v => by
    induction i using Fin.lastCases with
    | last => rw [hlast, ← (ha 0 k).2]; exact hFz (a 0) k v
    | cast j => rw [hcast, ← (ha j k).2]; exact hFx (a j) k v
  have haff : ∀ k, ∀ w ∈ _root_.stdSimplex ℝ (Fin 5),
      ∀ y : complex.toPreAbstractSimplicialComplex.realization.space,
        (y : Fin 9 →₀ ℝ) = ∑ i, w i • (p k i : Fin 9 →₀ ℝ) →
          (e.toEquiv y : Fin 9 →₀ ℝ) = ∑ i, w i • (e.toEquiv (p k i) : Fin 9 →₀ ℝ) := by
    intro k w hw y hy
    obtain ⟨g₀, hg₀⟩ := hTg (key k).1.1 (key k).1.2
    exact e.image_sum_smul (σ := (key k).1.1) ⟨g₀, fun x hx => hg₀ x hx⟩ (p := p k) (hpσ k) hw hy
  have hcard : ∀ k, 5 ≤ (key k).2.1.card := fun k => by
    refine PLEquiv.le_card_of_indep (hyF k) fun c => ?_
    refine e.eq_zero_of_sum_smul_image_eq_zero (sheet hg (side k) (five_le_side k)).2.1 (hps k)
      (haff k) fun c => PLEquiv.eq_zero_of_sum_smul_eq_zero_of_det
        (φ := (sheet hg (side k) (five_le_side k)).vertex) ?_
    rw [sheet_vertex, Matrix.det_of_last_column_eq_zero _ fun j => by
      rw [Matrix.of_apply, hcast, Fin.snoc_last]
      exact rimPoint_zero hg _ (notMem_of_five_le hg (five_le_side k))]
    refine mul_ne_zero ?_ ?_
    · refine (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans_ne hbase
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, hcast, Fin.snoc_castSucc]
    · rw [Matrix.of_apply, Fin.snoc_last, hlast, hzside]
      exact (hh (a 0) k).ne'
  exact ⟨⟨fun j => x (a j), fun k => z (a 0) k, fun k => ⟨(key k).2.1, (key k).2.2,
      le_antisymm (card_le_of_mem (key k).2.2) (hcard k)⟩,
    fun j v hv => rimPoint_zero hg _ hv, hz0, fun k => hzside k ▸ hh _ k, hbase, hyF, haff⟩,
    μ (a 0), hμ _, rfl⟩

namespace Pieces

variable {hg : g ∈ rim.powersetCard 4} (A : Pieces e hg)

/-- The five points in one sheet. -/
def points (k : Fin 3) : Fin 5 → complex.toPreAbstractSimplicialComplex.realization.space :=
  Fin.snoc A.base (A.top k)

theorem points_last (k : Fin 3) : A.points k (Fin.last 4) = A.top k := Fin.snoc_last _ _

theorem points_castSucc (k : Fin 3) (j : Fin 4) : A.points k j.castSucc = A.base j :=
  Fin.snoc_castSucc _ _ _

theorem points_zero (k : Fin 3) (i : Fin 5) {v : Fin 9}
    (hv : v ∉ (sheet hg (side k) (five_le_side k)).1) : (A.points k i : Fin 9 →₀ ℝ) v = 0 := by
  induction i using Fin.lastCases with
  | last => rw [points_last]; exact A.top_zero k v hv
  | cast j => rw [points_castSucc]; exact A.base_zero j v fun h => hv (Finset.mem_insert_of_mem h)

theorem det_points (k : Fin 3) :
    (Matrix.of fun i j =>
      (A.points k i : Fin 9 →₀ ℝ) ((sheet hg (side k) (five_le_side k)).vertex j)).det =
      (Matrix.of fun i j => (A.base i : Fin 9 →₀ ℝ) (listing hg j)).det *
        (A.top k : Fin 9 →₀ ℝ) (side k) := by
  rw [sheet_vertex, Matrix.det_of_last_column_eq_zero _ fun j => by
    rw [Matrix.of_apply, points_castSucc, Fin.snoc_last]
    exact A.base_zero _ _ (notMem_of_five_le hg (five_le_side k))]
  refine congrArg₂ (· * ·) (congrArg Matrix.det (Matrix.ext fun i j => ?_)) ?_
  · rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, points_castSucc,
      Fin.snoc_castSucc]
  · rw [Matrix.of_apply, points_last, Fin.snoc_last]

theorem indep_image (k : Fin 3) (c : Fin 5 → ℝ)
    (hc : ∑ i, c i • (e.toEquiv (A.points k i) : Fin 9 →₀ ℝ) = 0) : c = 0 :=
  e.eq_zero_of_sum_smul_image_eq_zero (sheet hg (side k) (five_le_side k)).2.1
    (fun i _ hv => A.points_zero k i hv) (A.affine k)
    (fun _ => PLEquiv.eq_zero_of_sum_smul_eq_zero_of_det
      (φ := (sheet hg (side k) (five_le_side k)).vertex)
      (by rw [A.det_points]; exact mul_ne_zero A.det_base_ne_zero (A.top_pos k).ne')) hc

theorem image_zero_vertex (k : Fin 3) (i : Fin 5) (v : Fin 9)
    (hv : ∀ j, (A.target k).vertex j ≠ v) : (e.toEquiv (A.points k i) : Fin 9 →₀ ℝ) v = 0 :=
  A.image_zero k i v fun hvF => by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1
      ((Finset.map_orderEmbOfFin_univ (A.target k).1 (A.target k).2.2).symm ▸ hvF)
    exact hv j hj

theorem det_image_ne_zero (k : Fin 3) :
    (Matrix.of fun i j =>
      (e.toEquiv (A.points k i) : Fin 9 →₀ ℝ) ((A.target k).vertex j)).det ≠ 0 :=
  PLEquiv.det_ne_zero_of_indep (A.image_zero_vertex k) (A.indep_image k)

/-- Two sheets that land in one simplex land on opposite sides. -/
theorem det_mul_det_neg {k l : Fin 3} (hkl : k ≠ l) (ht : A.target l = A.target k) :
    (Matrix.of fun i j =>
        (e.toEquiv (A.points k i) : Fin 9 →₀ ℝ) ((A.target k).vertex j)).det *
      (Matrix.of fun i j =>
        (e.toEquiv (A.points l i) : Fin 9 →₀ ℝ) ((A.target k).vertex j)).det < 0 := by
  refine e.det_mul_det_neg (p := A.points k) (p' := A.points l) (a := side k)
    (fun j => by rw [points_castSucc, points_castSucc])
    (fun j => by
      rw [points_castSucc]
      exact A.base_zero j _ (notMem_of_five_le hg (five_le_side k)))
    (by rw [points_last]; exact A.top_pos k) ?_ (fun w hw => ?_) (A.affine k) (A.affine l)
    (A.image_zero_vertex k) (fun i v hv => A.image_zero_vertex l i v (by rwa [ht]))
    (A.det_image_ne_zero k) (by rw [← ht]; exact A.det_image_ne_zero l)
  · rw [points_last]
    refine A.top_zero l _ fun hmem => ?_
    rcases Finset.mem_insert.1 hmem with h1 | h1
    · exact hkl (side_injective h1)
    · exact notMem_of_five_le hg (five_le_side k) h1
  · exact ⟨sum_smul_mem_space_realization (sheet hg (side k) (five_le_side k)).2.1
        (fun i _ hv => A.points_zero k i hv) hw,
      sum_smul_mem_space_realization (sheet hg (side l) (five_le_side l)).2.1
        (fun i _ hv => A.points_zero l i hv) hw⟩

/-- The three sheets land in three simplices. -/
theorem target_injective : Function.Injective A.target := by
  intro k l ht
  by_contra hkl
  obtain ⟨r, hrk, hrl⟩ : ∃ r, r ≠ k ∧ r ≠ l := by clear ht; revert k l; decide
  have h1 := A.det_mul_det_neg hkl ht.symm
  by_cases hr : A.target r = A.target k
  · have h2 := A.det_mul_det_neg hrk.symm hr
    have h3 := A.det_mul_det_neg hrl.symm (hr.trans ht)
    rw [← ht] at h3
    generalize (Matrix.of fun i j =>
      (e.toEquiv (A.points k i) : Fin 9 →₀ ℝ) ((A.target k).vertex j)).det = a at h1 h2
    generalize (Matrix.of fun i j =>
      (e.toEquiv (A.points l i) : Fin 9 →₀ ℝ) ((A.target k).vertex j)).det = b at h1 h3
    nlinarith [mul_pos_of_neg_of_neg h1 h2, mul_self_nonneg a]
  · obtain ⟨j, hj⟩ : ∃ j, (A.target k).vertex j ∉ (A.target r).1 := by
      by_contra hcon
      refine hr (Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
        ((A.target r).2.2.trans (A.target k).2.2.symm).le).symm)
      rw [← Finset.map_orderEmbOfFin_univ (A.target k).1 (A.target k).2.2, Finset.mem_map] at hv
      obtain ⟨j, -, rfl⟩ := hv
      exact not_not.1 fun hj => hcon ⟨j, hj⟩
    have h0 : ∀ m (i : Fin 4),
        (e.toEquiv (A.points m i.castSucc) : Fin 9 →₀ ℝ) ((A.target k).vertex j) = 0 :=
      fun m i => by
      rw [points_castSucc, ← points_castSucc A r]
      exact A.image_zero r _ _ hj
    have hnn : ∀ m,
        0 ≤ (e.toEquiv (A.points m (Fin.last 4)) : Fin 9 →₀ ℝ) ((A.target k).vertex j) := fun m =>
      (sum_eq_one_of_mem_space_onFinsupp (e.toEquiv _).2).1 _
    rw [Matrix.det_succ_column (Matrix.of fun i j =>
      (e.toEquiv (A.points k i) : Fin 9 →₀ ℝ) ((A.target k).vertex j)) j,
      Matrix.det_succ_column (Matrix.of fun i j =>
      (e.toEquiv (A.points l i) : Fin 9 →₀ ℝ) ((A.target k).vertex j)) j,
      Fin.sum_univ_castSucc (n := 4), Fin.sum_univ_castSucc (n := 4)] at h1
    simp only [Matrix.of_apply, h0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add] at h1
    have hsub : (Matrix.of fun i j => (e.toEquiv (A.points l i) : Fin 9 →₀ ℝ)
          ((A.target k).vertex j)).submatrix (Fin.last 4).succAbove j.succAbove =
        (Matrix.of fun i j => (e.toEquiv (A.points k i) : Fin 9 →₀ ℝ)
          ((A.target k).vertex j)).submatrix (Fin.last 4).succAbove j.succAbove := by
      ext i i'
      simp [-Fin.reduceLast, Fin.succAbove_last, points_castSucc]
    rw [hsub] at h1
    generalize ((Matrix.of fun i j => (e.toEquiv (A.points k i) : Fin 9 →₀ ℝ)
      ((A.target k).vertex j)).submatrix (Fin.last 4).succAbove j.succAbove).det = M at h1
    generalize (-1 : ℝ) ^ _ = ε at h1
    nlinarith [mul_nonneg (mul_nonneg (hnn k) (hnn l)) (mul_self_nonneg (ε * M))]

/-- The images of the four points lie in a facet of the rim, and those of the other three in
different sheets above it. -/
theorem exists_rim_target : ∃ (g' : Finset (Fin 9)) (hg' : g' ∈ rim.powersetCard 4)
    (b : Fin 3 → Fin 9) (hb : ∀ k, 5 ≤ b k), Function.Injective b ∧
      (∀ k, A.target k = sheet hg' (b k) (hb k)) ∧
      (∀ j, ∀ v ∉ g', (e.toEquiv (A.base j) : Fin 9 →₀ ℝ) v = 0) ∧
      ∀ k, 0 < (e.toEquiv (A.top k) : Fin 9 →₀ ℝ) (b k) := by
  let g' : Finset (Fin 9) := ((A.target 0).1 ∩ (A.target 1).1) ∩ (A.target 2).1
  have hg't : ∀ k, g' ⊆ (A.target k).1 := fun k => by
    fin_cases k
    · exact Finset.inter_subset_left.trans Finset.inter_subset_left
    · exact Finset.inter_subset_left.trans Finset.inter_subset_right
    · exact Finset.inter_subset_right
  have hτ : ∀ j k v, v ∉ (A.target k).1 → (e.toEquiv (A.base j) : Fin 9 →₀ ℝ) v = 0 :=
    fun j k v hv => A.points_castSucc k j ▸ A.image_zero k j.castSucc v hv
  have hτg : ∀ j, ∀ v ∉ g', (e.toEquiv (A.base j) : Fin 9 →₀ ℝ) v = 0 := fun j v hv => by
    by_contra hne0
    refine hv (Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨?_, ?_⟩, ?_⟩) <;>
      exact not_not.1 fun hv' => hne0 (hτ j _ v hv')
  have hinj : Function.Injective fun k => (A.target k).1 := fun k l hkl =>
    A.target_injective (Subtype.ext hkl)
  have hg'4 : g'.card = 4 := by
    refine le_antisymm ?_ (PLEquiv.le_card_of_indep hτg fun c hc => ?_)
    · by_contra hlt
      have h5 : ∀ k, g' = (A.target k).1 := fun k =>
        Finset.eq_of_subset_of_card_le (hg't k) ((A.target k).2.2.trans_le (by omega))
      exact absurd (hinj ((h5 0).symm.trans (h5 1))) (by decide)
    · have h5 := A.indep_image 0 (Fin.snoc c 0)
        (by
          rw [Fin.sum_univ_castSucc]
          simpa [-Fin.reduceLast, points_castSucc] using hc)
      exact funext fun j => by simpa using congrFun h5 j.castSucc
  have hg'rim : g' ⊆ rim := by
    by_contra hnot
    have h2 := card_cofaces_le_two g'
      (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hg'4⟩) hnot
    have h3 : (Finset.univ.image fun k => (A.target k).1).card ≤ 2 :=
      (Finset.card_le_card fun F hF => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hF
        exact Finset.mem_filter.2 ⟨mem_facets_of_card (A.target k).2.1 (A.target k).2.2,
          (A.target k).2.2, hg't k⟩).trans h2
    rw [Finset.card_image_of_injective _ hinj] at h3
    simp at h3
  have hg' : g' ∈ rim.powersetCard 4 := Finset.mem_powersetCard.2 ⟨hg'rim, hg'4⟩
  choose b hbF hb htb using fun k =>
    exists_apex (A.target k).1 (mem_facets_of_card (A.target k).2.1 (A.target k).2.2)
      (A.target k).2.2 g' (Finset.mem_powersetCard.2 ⟨hg't k, hg'4⟩) hg'rim
  have hts : ∀ k, A.target k = sheet hg' (b k) (hb k) := fun k => Subtype.ext (htb k)
  refine ⟨g', hg', b, hb, fun k l hkl => hinj ?_, hts, hτg, fun k => ?_⟩
  · exact (htb k).trans (hkl ▸ (htb l).symm)
  refine lt_of_le_of_ne ((sum_eq_one_of_mem_space_onFinsupp (e.toEquiv _).2).1 _) fun h0 =>
    A.det_image_ne_zero k ?_
  rw [hts, sheet_vertex, Matrix.det_of_last_column_eq_zero _ fun j => by
    rw [Matrix.of_apply, points_castSucc, Fin.snoc_last]
    exact hτg j _ (notMem_of_five_le hg' (hb k))]
  rw [Matrix.of_apply, points_last, Fin.snoc_last, ← h0, mul_zero]

/-- The signs of all the sheets change alike. -/
theorem sign_mul_eq {o o' : complex.stdTriangulation.Orientation 4}
    (he : IsOrientationPreservingPL e o o') {g' : Finset (Fin 9)}
    (hg' : g' ∈ rim.powersetCard 4) {b : Fin 3 → Fin 9} (hb : ∀ k, 5 ≤ b k)
    (ht : ∀ k, A.target k = sheet hg' (b k) (hb k))
    (hτ : ∀ j, ∀ v ∉ g', (e.toEquiv (A.base j) : Fin 9 →₀ ℝ) v = 0)
    (hqb : ∀ k, 0 < (e.toEquiv (A.top k) : Fin 9 →₀ ℝ) (b k)) (k l : Fin 3) :
    o.sign (sheet hg (side k) (five_le_side k)) * o'.sign (sheet hg' (b k) (hb k)) =
      o.sign (sheet hg (side l) (five_le_side l)) * o'.sign (sheet hg' (b l) (hb l)) := by
  have himg : ∀ m, (Matrix.of fun i j =>
      (e.toEquiv (A.points m i) : Fin 9 →₀ ℝ) ((sheet hg' (b m) (hb m)).vertex j)).det =
      (Matrix.of fun i j => (e.toEquiv (A.base i) : Fin 9 →₀ ℝ) (listing hg' j)).det *
        (e.toEquiv (A.top m) : Fin 9 →₀ ℝ) (b m) := fun m => by
    rw [sheet_vertex, Matrix.det_of_last_column_eq_zero _ fun j => by
      rw [Matrix.of_apply, points_castSucc, Fin.snoc_last]
      exact hτ j _ (notMem_of_five_le hg' (hb m))]
    refine congrArg₂ (· * ·) (congrArg Matrix.det (Matrix.ext fun i j => ?_)) ?_
    · rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, points_castSucc,
        Fin.snoc_castSucc]
    · rw [Matrix.of_apply, points_last, Fin.snoc_last]
  have key : ∀ m, 0 ≤ (((o.sign (sheet hg (side m) (five_le_side m)) *
      o'.sign (sheet hg' (b m) (hb m)) : ℤˣ) : ℤ) : ℝ) *
      ((Matrix.of fun i j => (A.base i : Fin 9 →₀ ℝ) (listing hg j)).det *
        (Matrix.of fun i j => (e.toEquiv (A.base i) : Fin 9 →₀ ℝ) (listing hg' j)).det) :=
    fun m => by
    have h1 := he _ (sheet hg' (b m) (hb m)) (A.points m) (fun i _ hv => A.points_zero m i hv)
      (fun i v hv => A.image_zero m i v (by rwa [ht])) (A.affine m)
    rw [A.det_points, himg] at h1
    refine nonneg_of_mul_nonneg_left ?_ (mul_pos (A.top_pos m) (hqb m))
    push_cast
    linarith
  have hne : (Matrix.of fun i j => (A.base i : Fin 9 →₀ ℝ) (listing hg j)).det *
      (Matrix.of fun i j => (e.toEquiv (A.base i) : Fin 9 →₀ ℝ) (listing hg' j)).det ≠ 0 :=
    mul_ne_zero A.det_base_ne_zero fun h0 => A.det_image_ne_zero k (by
      rw [ht, himg, h0, zero_mul])
  have hk := key k
  have hl := key l
  rcases Int.units_eq_one_or (o.sign (sheet hg (side k) (five_le_side k)) *
      o'.sign (sheet hg' (b k) (hb k))) with e1 | e1 <;>
    rcases Int.units_eq_one_or (o.sign (sheet hg (side l) (five_le_side l)) *
      o'.sign (sheet hg' (b l) (hb l))) with e2 | e2 <;>
    rw [e1] at hk ⊢ <;> rw [e2] at hl ⊢ <;> simp at hk hl ⊢ <;>
    exact hne (le_antisymm (by linarith) (by linarith))

end Pieces

variable (e : PLEquiv complex.toPreAbstractSimplicialComplex.realization
  complex.toPreAbstractSimplicialComplex.realization)

/-- The rim is mapped to itself. -/
theorem image_rim {y : complex.toPreAbstractSimplicialComplex.realization.space}
    (hy : ∀ v, 5 ≤ v → (y : Fin 9 →₀ ℝ) v = 0) (v : Fin 9) (hv : 5 ≤ v) :
    (e.toEquiv y : Fin 9 →₀ ℝ) v = 0 := by
  obtain ⟨f, ⟨-, f', hf', hff'⟩, -, -, hf0⟩ := (mem_space_onFinsupp _ _).1 y.2
  obtain ⟨g, hg, hfg⟩ := exists_rim_facet f' hf'
  have hy0 : ∀ u ∉ g, (y : Fin 9 →₀ ℝ) u = 0 := fun u hu => by
    by_cases huf : u ∈ f
    · exact hy u ((mem_rim_or_five_le u).resolve_left fun hr =>
        hu (hfg (Finset.mem_inter.2 ⟨hff' huf, hr⟩)))
    · exact hf0 u huf
  have hsum := sum_eq_one_of_mem_space_onFinsupp y.2
  let w : _root_.stdSimplex ℝ (Fin 4) := ⟨fun j => (y : Fin 9 →₀ ℝ) (listing hg j),
    fun j => hsum.1 _, by
      rw [← hsum.2, ← Finset.sum_subset (Finset.subset_univ g) fun u _ hu => hy0 u hu]
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ g (Finset.mem_powersetCard.1 hg).2,
        Finset.sum_map]
      rfl⟩
  let pt := rimPoint hg
  have hwy : pt w = y := Subtype.ext (Finsupp.ext fun u => by
    by_cases hu : u ∈ g
    · obtain ⟨j, rfl⟩ := exists_listing hg hu
      exact rimPoint_apply_listing hg w j
    · exact (rimPoint_zero hg w hu).trans (hy0 u hu).symm)
  let Z := {w : _root_.stdSimplex ℝ (Fin 4) | (e.toEquiv (pt w) : Fin 9 →₀ ℝ) v = 0}
  have hZ : IsClosed Z := isClosed_eq
    (e.continuous_image_apply
      (fun u => continuous_facePoint_apply (rim_mem_faces hg) (listing_mem hg) u) v)
          continuous_const
  have hnear : ∀ i : ℕ, ∃ w' ∈ Z, ∀ j, |w'.1 j - w.1 j| ≤ 1 / ((i : ℝ) + 1) := fun i => by
    have hε : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have hε1 : 1 / ((i : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    obtain ⟨hP1, hP⟩ := mem_stdSimplex_det_shrink_ne_zero w.2 hε hε1
    let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun l j =>
      (1 - 1 / ((i : ℝ) + 1)) * w.1 j + if l = j then 1 / ((i : ℝ) + 1) else 0
    obtain ⟨A, u, hu1, hbase⟩ := exists_pieces e hg (P := P) hP1 hP
    obtain ⟨g', hg', b, hb, -, -, hτ, -⟩ := A.exists_rim_target
    refine ⟨⟨Matrix.vecMul u P, vecMul_mem_stdSimplex hu1 hP1⟩, ?_, fun j => ?_⟩
    · exact (congrArg (fun x => (e.toEquiv x : Fin 9 →₀ ℝ) v) hbase.symm).trans
        (hτ 0 v (notMem_of_five_le hg' hv))
    have hj : Matrix.vecMul u P j =
        (1 - 1 / ((i : ℝ) + 1)) * w.1 j + u j * (1 / ((i : ℝ) + 1)) := by
      simp [P, Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hu1.2]
    show |Matrix.vecMul u P j - _| ≤ _
    rw [hj, show (1 - 1 / ((i : ℝ) + 1)) * w.1 j + u j * (1 / ((i : ℝ) + 1)) - w.1 j =
      (1 / ((i : ℝ) + 1)) * (u j - w.1 j) by ring, abs_mul, abs_of_pos hε]
    refine mul_le_of_le_one_right hε.le (abs_sub_le_iff.2 ⟨?_, ?_⟩)
    · linarith [w.2.1 j, (mem_Icc_of_mem_stdSimplex hu1 j).2]
    · linarith [hu1.1 j, (mem_Icc_of_mem_stdSimplex w.2 j).2]
  choose w' hw' hdist using hnear
  have hlim : Tendsto w' atTop (𝓝 w) := tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun i => norm_nonneg _)
      (fun i => hdist i j) tendsto_one_div_add_atTop_nhds_zero_nat))
  have h := hZ.mem_of_tendsto hlim (Eventually.of_forall hw')
  rwa [← hwy]

/-- An inner point of the edge stays on the edge. -/
theorem image_inner_edge {y : complex.toPreAbstractSimplicialComplex.realization.space}
    (h5 : 0 < (y : Fin 9 →₀ ℝ) 5) (h6 : 0 < (y : Fin 9 →₀ ℝ) 6) (v : Fin 9)
    (hv : v ∉ ({5, 6} : Finset (Fin 9))) : (e.toEquiv y : Fin 9 →₀ ℝ) v = 0 := by
  obtain ⟨f, ⟨-, f', hf', hff'⟩, -, -, hf0⟩ := (mem_space_onFinsupp _ _).1 (e.toEquiv y).2
  rcases eq_edge_or_card f' hf' with rfl | hc
  · exact hf0 v fun h => hv (hff' h)
  exfalso
  let t : complex.stdTriangulation.Simplex 4 :=
    ⟨f', ⟨Finset.card_pos.1 (by omega), f', hf', subset_rfl⟩, hc⟩
  have hsum := sum_eq_one_of_mem_space_onFinsupp (e.toEquiv y).2
  have hy0 : ∀ u ∉ t.1, (e.toEquiv y : Fin 9 →₀ ℝ) u = 0 := fun u hu =>
    hf0 u fun h => hu (hff' h)
  let w : _root_.stdSimplex ℝ (Fin 5) := ⟨fun j => (e.toEquiv y : Fin 9 →₀ ℝ) (t.vertex j),
    fun j => hsum.1 _, by
      rw [← hsum.2, ← Finset.sum_subset (Finset.subset_univ t.1) fun u _ hu => hy0 u hu]
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ t.1 t.2.2, Finset.sum_map]
      rfl⟩
  have hf'mem : f' ∈ complex.faces := ⟨Finset.card_pos.1 (by omega), f', hf', subset_rfl⟩
  let pt := facePoint (P := complex.toPreAbstractSimplicialComplex) hf'mem
    (t.vertex : Fin 5 → Fin 9) fun j => t.1.orderEmbOfFin_mem t.2.2 j
  have hwy : pt w = e.toEquiv y := Subtype.ext (Finsupp.ext fun u => by
    by_cases hu : u ∈ t.1
    · rw [← Finset.map_orderEmbOfFin_univ t.1 t.2.2, Finset.mem_map] at hu
      obtain ⟨j, -, rfl⟩ := hu
      exact facePoint_apply_self _ _ t.vertex.injective w j
    · refine Eq.trans ?_ (hy0 u hu).symm
      exact (facePoint_apply hf'mem _ _ _).trans (Finset.sum_eq_zero fun j _ =>
        if_neg fun (h : t.vertex j = u) => hu (h ▸ t.1.orderEmbOfFin_mem t.2.2 j)))
  let Z := {w : _root_.stdSimplex ℝ (Fin 5) | (e.symm.toEquiv (pt w) : Fin 9 →₀ ℝ) 5 *
    (e.symm.toEquiv (pt w) : Fin 9 →₀ ℝ) 6 = 0}
  have hcont := fun u => e.symm.continuous_image_apply (f := pt)
    (fun u => continuous_facePoint_apply _ _ u) u
  have hZ : IsClosed Z := isClosed_eq ((hcont 5).mul (hcont 6)) continuous_const
  have hnear : ∀ i : ℕ, ∃ w' ∈ Z, ∀ j, |w'.1 j - w.1 j| ≤ 1 / ((i : ℝ) + 1) := fun i => by
    have hε : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have hε1 : 1 / ((i : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    obtain ⟨hP1, hP⟩ := mem_stdSimplex_det_shrink_ne_zero w.2 hε hε1
    let P : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun l j =>
      (1 - 1 / ((i : ℝ) + 1)) * w.1 j + if l = j then 1 / ((i : ℝ) + 1) else 0
    obtain ⟨W, t', p', -, hW1, hp', ht', -⟩ := exists_affine_piece
      (fun _ hu => card_le_of_mem hu) e.symm t (p := fun l => pt ⟨P l, hP1 l⟩)
      (fun l u hu => (facePoint_apply hf'mem _ _ _).trans (Finset.sum_eq_zero fun j _ =>
        if_neg fun (h : t.vertex j = u) => hu (h ▸ t.1.orderEmbOfFin_mem t.2.2 j)))
      (by
        rw [show (Matrix.of fun i j => (pt ⟨P i, hP1 i⟩ : Fin 9 →₀ ℝ) (t.vertex j)) = P from
          Matrix.ext fun l j => facePoint_apply_self hf'mem
            (fun i => t.1.orderEmbOfFin_mem t.2.2 i) t.vertex.injective _ j]
        exact hP)
    have hu : Matrix.vecMul (W 0) P ∈ _root_.stdSimplex ℝ (Fin 5) :=
      vecMul_mem_stdSimplex (hW1 0) hP1
    have hp0 : p' 0 = pt ⟨_, hu⟩ := Subtype.ext (by
      simp only [hp', pt, facePoint, Matrix.vecMul, dotProduct, Finset.smul_sum, smul_smul,
        Finset.sum_smul]
      exact Finset.sum_comm)
    refine ⟨⟨_, hu⟩, ?_, fun j => ?_⟩
    · show _ * _ = (0 : ℝ)
      rw [← hp0]
      by_cases ht5 : (5 : Fin 9) ∈ t'.1
      · rw [ht' 0 6 fun ht6 => not_five_six _ (mem_facets_of_card t'.2.1 t'.2.2) t'.2.2 ⟨ht5, ht6⟩,
          mul_zero]
      · rw [ht' 0 5 ht5, zero_mul]
    have hj : Matrix.vecMul (W 0) P j =
        (1 - 1 / ((i : ℝ) + 1)) * w.1 j + W 0 j * (1 / ((i : ℝ) + 1)) := by
      simp [P, Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        (hW1 0).2]
    show |Matrix.vecMul (W 0) P j - _| ≤ _
    rw [hj, show (1 - 1 / ((i : ℝ) + 1)) * w.1 j + W 0 j * (1 / ((i : ℝ) + 1)) - w.1 j =
      (1 / ((i : ℝ) + 1)) * (W 0 j - w.1 j) by ring, abs_mul, abs_of_pos hε]
    refine mul_le_of_le_one_right hε.le (abs_sub_le_iff.2 ⟨?_, ?_⟩)
    · linarith [w.2.1 j, (mem_Icc_of_mem_stdSimplex (hW1 0) j).2]
    · linarith [(hW1 0).1 j, (mem_Icc_of_mem_stdSimplex w.2 j).2]
  choose w' hw' hdist using hnear
  have hlim : Tendsto w' atTop (𝓝 w) := tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun i => norm_nonneg _)
      (fun i => hdist i j) tendsto_one_div_add_atTop_nhds_zero_nat))
  have h : (e.symm.toEquiv (pt w) : Fin 9 →₀ ℝ) 5 * (e.symm.toEquiv (pt w) : Fin 9 →₀ ℝ) 6 = 0 :=
    hZ.mem_of_tendsto hlim (Eventually.of_forall hw')
  rw [hwy, show e.symm.toEquiv (e.toEquiv y) = y from e.toEquiv.symm_apply_apply y] at h
  exact absurd h (mul_pos h5 h6).ne'

/-- A marked sheet goes to a marked sheet. -/
theorem marked_apex (hg : g ∈ rim.powersetCard 4) {a b : Fin 9} (ha : a = 5 ∨ a = 6)
    {q : complex.toPreAbstractSimplicialComplex.realization.space}
    (hq : ∀ v ∉ insert a g, (q : Fin 9 →₀ ℝ) v = 0) (hqa : 0 < (q : Fin 9 →₀ ℝ) a)
    (hb : 5 ≤ b) (hqb : 0 < (e.toEquiv q : Fin 9 →₀ ℝ) b) : b = 5 ∨ b = 6 := by
  have ha5 : 5 ≤ a := by rcases ha with rfl | rfl <;> decide
  let f := sheet hg a ha5
  have hedge : ({5, 6} : Finset (Fin 9)) ∈ complex.faces := edge_mem_faces
  -- the apex goes to the edge
  let φ : Fin 2 → Fin 9 := if a = 5 then ![5, 6] else ![6, 5]
  have hφ : ∀ i, φ i ∈ ({5, 6} : Finset (Fin 9)) := by
    rcases ha with rfl | rfl <;> simp [φ, Fin.forall_fin_two]
  have hφinj : Function.Injective φ := by
    rcases ha with rfl | rfl <;> simp [φ]
  have hφ0 : φ 0 = a := by rcases ha with rfl | rfl <;> simp [φ]
  let wt : Set.Icc (0 : ℝ) 1 → _root_.stdSimplex ℝ (Fin 2) := fun u => ⟨![1 - u.1, u.1],
    fun i => by fin_cases i <;> simp [u.2.1, u.2.2], by simp⟩
  have hwt : Continuous wt := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop
  let seg := fun u => facePoint (P := complex.toPreAbstractSimplicialComplex) hedge φ hφ (wt u)
  have hseg : ∀ v, Continuous fun u => (seg u : Fin 9 →₀ ℝ) v := fun v =>
    (continuous_facePoint_apply _ _ v).comp hwt
  let corner := seg ⟨0, le_rfl, zero_le_one⟩
  have hcorner : ∀ v, (corner : Fin 9 →₀ ℝ) v = if a = v then 1 else 0 := fun v => by
    simp [corner, seg, facePoint_apply, wt, Fin.sum_univ_two, hφ0]
  have hout : ∀ v ∉ ({5, 6} : Finset (Fin 9)), (e.toEquiv corner : Fin 9 →₀ ℝ) v = 0 := by
    intro v hv
    have hZ : IsClosed {u | (e.toEquiv (seg u) : Fin 9 →₀ ℝ) v = 0} :=
      isClosed_eq (e.continuous_image_apply hseg v) continuous_const
    let u : ℕ → Set.Icc (0 : ℝ) 1 := fun i => ⟨1 / (((i + 1 : ℕ) : ℝ) + 1), by positivity,
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg (i + 1) : (0 : ℝ) ≤ _)])⟩
    show (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈
      {u | (e.toEquiv (seg u) : Fin 9 →₀ ℝ) v = 0}
    refine hZ.mem_of_tendsto (f := u) (b := atTop) (tendsto_subtype_rng.2
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)))
      (Eventually.of_forall fun i => image_inner_edge e ?_ ?_ v hv)
    all_goals
      have h0 : 0 < (u i).1 := by positivity
      have h1 : (u i).1 < 1 := (div_lt_one (by positivity)).2 (by push_cast; linarith)
      rcases ha with rfl | rfl <;>
        simp [seg, facePoint_apply, wt, φ, Fin.sum_univ_two, h0, h1]
  -- the segment to the point avoids the rim
  have hmem : ∀ u : Set.Icc (0 : ℝ) 1, (1 - u.1) • (corner : Fin 9 →₀ ℝ) + u.1 • (q : Fin 9 →₀ ℝ)
      ∈ complex.toPreAbstractSimplicialComplex.realization.space := fun u => by
    have hc : ∀ v ∉ f.1, (corner : Fin 9 →₀ ℝ) v = 0 := fun v hv => by
      rw [hcorner, if_neg fun (h : a = v) => hv (h ▸ Finset.mem_insert_self a g)]
    refine (mem_space_onFinsupp _ _).2 ⟨f.1, f.2.1, fun v => ?_, ?_, fun v hv => ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 u.2.2)
        ((sum_eq_one_of_mem_space_onFinsupp corner.2).1 v))
        (mul_nonneg u.2.1 ((sum_eq_one_of_mem_space_onFinsupp q.2).1 v))
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum,
        (Finset.sum_subset (Finset.subset_univ f.1) fun v _ hv => hc v hv).trans
          (sum_eq_one_of_mem_space_onFinsupp corner.2).2,
        (Finset.sum_subset (Finset.subset_univ f.1) fun v _ hv => hq v hv).trans
          (sum_eq_one_of_mem_space_onFinsupp q.2).2]
      ring
    · simp [hc v hv, hq v hv]
  let path : Set.Icc (0 : ℝ) 1 → complex.toPreAbstractSimplicialComplex.realization.space :=
    fun u => ⟨_, hmem u⟩
  have hpath : ∀ v, Continuous fun u => (path u : Fin 9 →₀ ℝ) v := fun v => by
    simp only [path, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    fun_prop
  let G : Set.Icc (0 : ℝ) 1 → ℝ := fun u =>
    (e.toEquiv (path u) : Fin 9 →₀ ℝ) 5 + (e.toEquiv (path u) : Fin 9 →₀ ℝ) 6 -
      ((e.toEquiv (path u) : Fin 9 →₀ ℝ) 7 + (e.toEquiv (path u) : Fin 9 →₀ ℝ) 8)
  have hGc : Continuous G := ((e.continuous_image_apply hpath 5).add
    (e.continuous_image_apply hpath 6)).sub
      ((e.continuous_image_apply hpath 7).add (e.continuous_image_apply hpath 8))
  have hexcl : ∀ u, ((e.toEquiv (path u) : Fin 9 →₀ ℝ) 5 = 0 ∧
      (e.toEquiv (path u) : Fin 9 →₀ ℝ) 6 = 0) ∨ ((e.toEquiv (path u) : Fin 9 →₀ ℝ) 7 = 0 ∧
      (e.toEquiv (path u) : Fin 9 →₀ ℝ) 8 = 0) := fun u => by
    obtain ⟨F, ⟨-, F', hF', hFF'⟩, -, -, hF0⟩ := (mem_space_onFinsupp _ _).1 (e.toEquiv (path u)).2
    by_cases h56 : 5 ∈ F' ∨ 6 ∈ F'
    · obtain ⟨h7, h8⟩ := not_both_groups F' hF' h56
      exact Or.inr ⟨hF0 7 fun h => h7 (hFF' h), hF0 8 fun h => h8 (hFF' h)⟩
    · exact Or.inl ⟨hF0 5 fun h => h56 (Or.inl (hFF' h)), hF0 6 fun h => h56 (Or.inr (hFF' h))⟩
  have hnz : ∀ u, G u ≠ 0 := fun u h0 => by
    have hnn := (sum_eq_one_of_mem_space_onFinsupp (e.toEquiv (path u)).2).1
    have hzero : ∀ v, 5 ≤ v → (e.toEquiv (path u) : Fin 9 →₀ ℝ) v = 0 := fun v hv => by
      rcases hexcl u with ⟨h5, h6⟩ | ⟨h7, h8⟩ <;>
        rcases five_le_cases v hv with rfl | rfl | rfl | rfl <;>
        simp only [G] at h0 <;> linarith [hnn 5, hnn 6, hnn 7, hnn 8]
    have h := image_rim e.symm hzero a ha5
    rw [show e.symm.toEquiv (e.toEquiv (path u)) = path u from e.toEquiv.symm_apply_apply _] at h
    simp only [path, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcorner, if_true,
      mul_one] at h
    rcases u.2.2.lt_or_eq with h1 | h1
    · linarith [mul_nonneg u.2.1 hqa.le]
    · rw [h1] at h
      linarith
  have hG0 : 0 < G ⟨0, le_rfl, zero_le_one⟩ := by
    have hp : path ⟨0, le_rfl, zero_le_one⟩ = corner := Subtype.ext (by simp [path])
    have h1 : (e.toEquiv corner : Fin 9 →₀ ℝ) 5 + (e.toEquiv corner : Fin 9 →₀ ℝ) 6 = 1 := by
      rw [← (sum_eq_one_of_mem_space_onFinsupp (e.toEquiv corner).2).2,
        ← Finset.sum_subset (Finset.subset_univ {5, 6}) fun v _ hv => hout v hv,
        Finset.sum_pair (by decide)]
    simp [G, hp, h1, hout 7 (by decide), hout 8 (by decide)]
  have hG1 : 0 < G ⟨1, zero_le_one, le_rfl⟩ := by
    by_contra hneg
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨u, hu⟩ := intermediate_value_univ _ _ hGc ⟨not_lt.1 hneg, hG0.le⟩
    exact hnz u hu
  have hp : path ⟨1, zero_le_one, le_rfl⟩ = q := Subtype.ext (by simp [path])
  simp only [G, hp] at hG1
  have hnn := (sum_eq_one_of_mem_space_onFinsupp (e.toEquiv q).2).1
  have hx := hexcl ⟨1, zero_le_one, le_rfl⟩
  rw [hp] at hx
  rcases five_le_cases b hb with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals rcases hx with ⟨h5, h6⟩ | ⟨h7, h8⟩ <;> linarith [hnn 7, hnn 8]

/-- No piecewise linear homeomorphism carries the orientation with alike marked sheets to the one
with unlike marked sheets. -/
theorem not_isOrientedPLHomeomorphic : ¬ TriangulationB.IsOrientedPLHomeomorphic alike unlike := by
  rintro ⟨e, he⟩
  have hg : ({0, 1, 2, 3} : Finset (Fin 9)) ∈ rim.powersetCard 4 := by decide +kernel
  obtain ⟨A, -, -, -⟩ := exists_pieces e hg (P := 1)
    (fun i => ⟨fun j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
      by simp [Matrix.one_apply]⟩) (by simp)
  obtain ⟨g', hg', b, hb, hbinj, ht, hτ, hqb⟩ := A.exists_rim_target
  have h0 : b 0 = 5 ∨ b 0 = 6 :=
    marked_apex e hg (Or.inl rfl) (A.top_zero 0) (A.top_pos 0) (hb 0) (hqb 0)
  have h1 : b 1 = 5 ∨ b 1 = 6 :=
    marked_apex e hg (Or.inr rfl) (A.top_zero 1) (A.top_pos 1) (hb 1) (hqb 1)
  have hne : b 0 ≠ b 1 := fun h => absurd (hbinj h) (by decide)
  have h := A.sign_mul_eq he hg' hb ht hτ hqb 0 1
  simp only [alike, unlike, orientationOfSigns, sheet,
    side, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hA := (signs_mul _ hg).1
  have hB : signs 7 (insert (b 0) g') * signs 7 (insert (b 1) g') = -1 := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hne ⊢
    · exact absurd rfl hne
    · exact (signs_mul g' hg').2
    · rw [mul_comm]; exact (signs_mul g' hg').2
    · exact absurd rfl hne
  revert h hA hB
  generalize signs 6 (insert 5 _) = u
  generalize signs 6 (insert 6 _) = u'
  generalize signs 7 (insert (b 0) _) = w
  generalize signs 7 (insert (b 1) _) = w'
  revert u u' w w'
  decide

end AbstractSimplicialComplex.SingularExamples.MarkedSheets

end
