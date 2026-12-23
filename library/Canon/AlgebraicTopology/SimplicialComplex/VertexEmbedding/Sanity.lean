import Canon.AlgebraicTopology.SimplicialComplex.VertexEmbedding
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Canon.AlgebraicTopology.SimplicialComplex.Constructible

namespace AbstractSimplicialComplex

open Set

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A non-injective vertex map is not a realizing embedding. -/
theorem test_not_injective (K : AbstractSimplicialComplex Bool) (f : Bool → E)
    (h : f true = f false) : ¬ K.IsRealizingEmbedding f :=
  fun hf => Bool.noConfusion (hf.injective h)

/-- Separating (negative): a vertex sent to `0` is never allowed. -/
theorem test_vertex_at_zero (K : AbstractSimplicialComplex V) (f : V → E) (v : V)
    (h0 : f v = 0) : ¬ K.IsRealizingEmbedding f := by
  intro hf
  have hli := hf.linearIndependent {v} (K.singleton_mem v)
  exact hli.ne_zero ⟨v, by simp⟩ h0

/-- Separating (linear, not affine): the vertex map of the one-point complex to `0 : ℝ` has
affinely independent image but is not a realizing embedding. -/
theorem test_linear_not_affine (K : AbstractSimplicialComplex Unit) :
    AffineIndependent ℝ (fun _ : Unit => (0 : ℝ)) ∧
      ¬ K.IsRealizingEmbedding (fun _ : Unit => (0 : ℝ)) :=
  ⟨affineIndependent_of_subsingleton ℝ _, test_vertex_at_zero K _ () rfl⟩

/-- Separating (negative): two edges of `K` sent to the crossing segments `(1,0)–(1,2)` and
`(0,1)–(2,1)` of `ℝ × ℝ` (meeting at `(1,1)`, off the vertices) break the ⸢face of each⸣ clause. -/
theorem test_crossing_edges (K : AbstractSimplicialComplex (Fin 4))
    (hσ : ({0, 1} : Finset (Fin 4)) ∈ K) (hτ : ({2, 3} : Finset (Fin 4)) ∈ K) :
    ¬ K.IsRealizingEmbedding ![((1 : ℝ), (0 : ℝ)), (1, 2), (0, 1), (2, 1)] := by
  intro hf
  obtain ⟨ρ, hρ, h⟩ := hf.inter_face_left _ hσ _ hτ
  set f : Fin 4 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (1, 2), (0, 1), (2, 1)] with hfdef
  have hc : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ (f '' ↑({0, 1} : Finset (Fin 4))) ∩
      convexHull ℝ (f '' ↑({2, 3} : Finset (Fin 4))) := by
    constructor
    · refine segment_subset_convexHull (x := f 0) (y := f 1) (by simp) (by simp) ?_
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp [hfdef]; norm_num
    · refine segment_subset_convexHull (x := f 2) (y := f 3) (by simp) (by simp) ?_
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp [hfdef]; norm_num
  rw [h] at hc
  have hne : (f '' ↑ρ).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, convexHull_empty] at hc
    exact hc
  obtain ⟨_, ⟨w, hw, rfl⟩⟩ := hne
  have hwτ : f w ∈ convexHull ℝ (f '' ↑({2, 3} : Finset (Fin 4))) := by
    have : f w ∈ convexHull ℝ (f '' ↑ρ) := subset_convexHull ℝ _ ⟨w, hw, rfl⟩
    rw [← h] at this
    exact this.2
  have hconv : Convex ℝ {z : ℝ × ℝ | z.2 = 1} :=
    (convex_singleton (1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hsub : f '' ↑({2, 3} : Finset (Fin 4)) ⊆ {z : ℝ × ℝ | z.2 = 1} := by
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> simp [hfdef]
  have h1 := convexHull_min hsub hconv hwτ
  have hwσ := hρ hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwσ
  rcases hwσ with rfl | rfl <;> simp [hfdef] at h1

/-- `|K|` determined by `f` is the union of the convex hulls of the embedded simplices. -/
theorem test_mem_space_toGeometric {K : AbstractSimplicialComplex V} {f : V → E}
    (hf : K.IsRealizingEmbedding f) (x : E) :
    x ∈ (K.toGeometric f hf).space ↔ ∃ σ ∈ K, x ∈ convexHull ℝ (f '' σ) := by
  classical
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hx⟩
    exact ⟨σ, hσ, by simpa [Finset.coe_image] using hx⟩
  · rintro ⟨σ, hσ, hx⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, by simpa [Finset.coe_image] using hx⟩

/-- The embedded vertices are the vertices of the geometric complex. -/
theorem test_vertices_toGeometric {K : AbstractSimplicialComplex V} {f : V → E}
    (hf : K.IsRealizingEmbedding f) : (K.toGeometric f hf).vertices = range f := by
  classical
  ext x
  rw [Geometry.SimplicialComplex.mem_vertices]
  constructor
  · rintro ⟨σ, hσ, hσx⟩
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    have h := (Finset.ext_iff.1 hσx (f v)).1 (Finset.mem_image.2 ⟨v, hv, rfl⟩)
    exact ⟨v, Finset.mem_singleton.1 h⟩
  · rintro ⟨v, rfl⟩
    exact ⟨{v}, K.singleton_mem v, by simp⟩

/-- The standard basis of `ℝ^{K0}` is a realizing embedding, and the realization it
determines is the standard realization `polyhedron K` (as a set). -/
theorem test_std_isRealizingEmbedding {ι : Type} [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    K.IsRealizingEmbedding (fun i : ι => (Pi.single i (1 : ℝ) : ι → ℝ)) := by
  have hli := Pi.linearIndependent_single_one ι ℝ
  exact isRealizingEmbedding_of_affineIndependent hli.affineIndependent
    (fun σ _ => hli.comp (fun v : (σ : Set ι) => (v : ι)) Subtype.val_injective)

/-- The realization determined by the standard basis is, as a set, the standard
realization `polyhedron K`, the union of the open simplices of the faces of `K`. -/
theorem test_std_space {ι : Type} [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    (K.toGeometric _ (test_std_isRealizingEmbedding K)).space =
      {x : ι → ℝ | ∃ σ ∈ K, x ∈ openSimplex σ} := by
  ext x
  rw [test_mem_space_toGeometric]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, hx⟩
    have hC : convexHull ℝ ((fun i : ι => (Pi.single i (1 : ℝ) : ι → ℝ)) '' σ) ⊆
        {y : ι → ℝ | (∀ p ∉ σ, y p = 0) ∧ (∀ p, 0 ≤ y p) ∧ ∑ p ∈ σ, y p = 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        have hq' : q ∈ σ := Finset.mem_coe.1 hq
        refine ⟨fun p hp => ?_, fun p => ?_, ?_⟩
        · have hpq : p ≠ q := fun h => hp (h ▸ hq')
          simp [hpq]
        · by_cases h : p = q <;> simp [h]
        · simp [Pi.single_apply, hq']
      · intro y hy z hz a b ha hb hab
        refine ⟨fun p hp => ?_, fun p => ?_, ?_⟩
        · simp [hy.1 p hp, hz.1 p hp]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hy.2.1 p)) (mul_nonneg hb (hz.2.1 p))
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hy.2.2, hz.2.2, mul_one, hab]
    obtain ⟨h0, hnn, hsum⟩ := hC hx
    have hne : (σ.filter (fun p => 0 < x p)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have h' : ∑ p ∈ σ, x p = 0 :=
        Finset.sum_eq_zero fun p hp => le_antisymm (not_lt.1 (h hp)) (hnn p)
      rw [hsum] at h'
      exact one_ne_zero h'
    refine ⟨σ.filter (fun p => 0 < x p),
      (K.isRelLowerSet_faces hσ).2 (Finset.filter_subset _ _) hne, ?_⟩
    simp only [openSimplex, Set.mem_ofPred_eq]
    refine ⟨fun p hp => ?_, fun p hp => (Finset.mem_filter.1 hp).2, ?_⟩
    · by_cases hpσ : p ∈ σ
      · exact le_antisymm (not_lt.1 fun h => hp (Finset.mem_filter.2 ⟨hpσ, h⟩)) (hnn p)
      · exact h0 p hpσ
    · rw [Finset.sum_filter_of_ne fun p _ hp => lt_of_le_of_ne (hnn p) (Ne.symm hp)]
      exact hsum
  · rintro ⟨σ, hσ, hx⟩
    simp only [openSimplex, Set.mem_ofPred_eq] at hx
    obtain ⟨h0, hpos, hsum⟩ := hx
    refine ⟨σ, hσ, ?_⟩
    have hxe : x = ∑ p ∈ σ, x p • (Pi.single p (1 : ℝ) : ι → ℝ) := by
      ext q
      by_cases hq : q ∈ σ <;> simp [Pi.single_apply, Finset.sum_apply, hq, h0]
    rw [hxe]
    exact (convex_convexHull ℝ _).sum_mem (fun p hp => (hpos p hp).le) hsum
      (fun p hp => subset_convexHull ℝ _ ⟨p, Finset.mem_coe.2 hp, rfl⟩)

/-- The empty vertex embedding realizes the bottom complex on an empty vertex type as `∅`. -/
theorem test_empty_space (K : AbstractSimplicialComplex Empty) (f : Empty → E)
    (hf : K.IsRealizingEmbedding f) : (K.toGeometric f hf).space = ∅ := by
  ext x
  rw [test_mem_space_toGeometric]
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨σ, _, hx⟩
  rw [Finset.eq_empty_of_isEmpty σ, Finset.coe_empty, Set.image_empty, convexHull_empty] at hx
  exact hx

/-- The boundary of a triangle: the nonempty sets of at most two of its three vertices. -/
def test_triangleBoundary : AbstractSimplicialComplex (Fin 3) where
  faces := {s ∈ {s : Finset (Fin 3) | s.card ≤ 2} | s.Nonempty}
  isRelLowerSet_faces :=
    IsLowerSet.isRelLowerSet_sep Finset.Nonempty fun _ _ hba ha =>
      (Finset.card_le_card hba).trans ha
  singleton_mem v := ⟨by simp, Finset.singleton_nonempty v⟩

/-- Non-standard inhabitant: the boundary of a triangle, its three vertices sent to `(1, 0)`,
`(0, 1)`, `(1, 1)` in `ℝ × ℝ` (off the origin, not on one line), is a realizing embedding. -/
theorem test_triangleBoundary_isRealizingEmbedding :
    test_triangleBoundary.IsRealizingEmbedding ![((1 : ℝ), (0 : ℝ)), (0, 1), (1, 1)] := by
  refine isRealizingEmbedding_of_affineIndependent ?_ ?_
  · rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (Set.mem_insert _ _)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv ((0 : ℝ), (1 : ℝ)) (by simp)
    obtain ⟨t, ht⟩ := hv ((1 : ℝ), (1 : ℝ)) (by simp)
    simp only [Prod.ext_iff, vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hr ht
    have ht0 : t = 0 := by linear_combination (-t) * hr.1 + r * ht.1
    have h1 := ht.2
    rw [ht0] at h1
    norm_num at h1
  · intro σ hσ
    obtain ⟨hcard, hne⟩ : σ.card ≤ 2 ∧ σ.Nonempty := hσ
    show LinearIndepOn ℝ ![((1 : ℝ), (0 : ℝ)), (0, 1), (1, 1)] (σ : Set (Fin 3))
    have h12 : σ.card = 1 ∨ σ.card = 2 := by
      have := hne.card_pos
      omega
    rcases h12 with h | h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
      fin_cases a <;> simp
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
      rw [Finset.coe_pair, linearIndepOn_pair_iff _ hab (by fin_cases a <;> simp)]
      intro c hc
      fin_cases a <;> fin_cases b <;> simp [Prod.ext_iff] at hab hc <;> linarith [hc.1, hc.2]

end AbstractSimplicialComplex
