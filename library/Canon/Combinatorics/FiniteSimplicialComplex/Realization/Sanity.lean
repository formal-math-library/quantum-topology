import Canon.Combinatorics.FiniteSimplicialComplex.Realization
import Canon.Lemmas.Combinatorics.SimplexHull

/-!
# Tests for geometric realizations of finite simplicial complexes

* The basis vectors `v ↦ e_v` of `ℝ^V` determine a geometric realization of every complex `K`:
  the standard geometric realization `|K|`, the union of the geometric simplices `|σ|`. It
  consists of the points of the standard simplex whose support is a simplex of `K`, and it is the
  standard simplex when `K` is a full simplex.
* The realization determined by a map of the vertices is unique, it contains the images of the
  vertices, and it lies in the convex hull of these images, with equality for a full simplex.
* An affinely independent family of points determines a realization of every complex.
* Two isolated vertices: a map determines a realization exactly when the two image points are
  distinct, and the realization is the set of the two points, not the segment between them.
* Two disjoint edges placed on the crossing diagonals of a square have no realization, although
  the four corners are distinct and the ends of each edge are affinely independent.
* An edge with its vertices at `0` and `1` on the real line has the unit interval as realization.
-/

namespace FiniteSimplicialComplex

section Standard

variable {V : Type*} [Fintype V] [DecidableEq V] (K : FiniteSimplicialComplex V)

/-- The basis vectors `v ↦ e_v` of `ℝ^V` determine a geometric realization of `K`, the standard
geometric realization `|K|`: the union of the geometric simplices `|σ|`, where `|σ|` is the convex
hull of the `e_v` with `v ∈ σ`. -/
theorem isGeometricRealization_single :
    K.IsGeometricRealization (fun v : V => (Pi.single v 1 : V → ℝ))
      (⋃ σ ∈ K.simplices, convexHull ℝ ((fun v : V => (Pi.single v 1 : V → ℝ)) '' σ)) :=
  ⟨injective_single, fun σ _ => affineIndependent_single σ, fun σ _ τ _ =>
    ⟨⟨σ ∩ τ, Set.inter_subset_left, convexHull_single_image_inter σ τ⟩,
      σ ∩ τ, Set.inter_subset_right, convexHull_single_image_inter σ τ⟩, rfl⟩

/-- The classical description of the standard geometric realization `|K|`: it consists of the
points of `ℝ^V` whose coordinates are nonnegative with sum `1` and whose nonzero coordinates sit
at the vertices of a simplex of `K`. -/
theorem isGeometricRealization_single_iff (X : Set (V → ℝ)) :
    K.IsGeometricRealization (fun v : V => (Pi.single v 1 : V → ℝ)) X ↔
      X = {x | x ∈ stdSimplex ℝ V ∧ {v | x v ≠ 0} ∈ K.simplices} := by
  have e : (⋃ σ ∈ K.simplices, convexHull ℝ ((fun v : V => (Pi.single v 1 : V → ℝ)) '' σ)) =
      {x | x ∈ stdSimplex ℝ V ∧ {v | x v ≠ 0} ∈ K.simplices} := by
    ext x
    simp only [Set.mem_iUnion, convexHull_single_image, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨σ, hσ, hx, hsupp⟩
      exact ⟨hx, K.subset_mem hσ hsupp⟩
    · rintro ⟨hx, hsupp⟩
      exact ⟨_, hsupp, hx, fun v hv => hv⟩
  constructor
  · intro h
    exact h.2.2.2.trans e
  · rintro rfl
    exact e ▸ isGeometricRealization_single K

/-- If the whole vertex set is a simplex, the standard geometric realization is the standard
simplex of `ℝ^V`. -/
theorem isGeometricRealization_single_stdSimplex (h : Set.univ ∈ K.simplices) :
    K.IsGeometricRealization (fun v : V => (Pi.single v 1 : V → ℝ)) (stdSimplex ℝ V) := by
  rw [isGeometricRealization_single_iff]
  ext x
  exact ⟨fun hx => ⟨hx, K.subset_mem h (Set.subset_univ _)⟩, fun hx => hx.1⟩

end Standard

section General

variable {V : Type*} [Finite V] (K : FiniteSimplicialComplex V)
  {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The geometric realization determined by a map of the vertices is unique. -/
theorem IsGeometricRealization.unique {f : V → E} {X Y : Set E}
    (hX : K.IsGeometricRealization f X) (hY : K.IsGeometricRealization f Y) : X = Y :=
  hX.2.2.2.trans hY.2.2.2.symm

/-- The image of each vertex lies in the realization. -/
theorem IsGeometricRealization.apply_mem {f : V → E} {X : Set E}
    (h : K.IsGeometricRealization f X) (v : V) : f v ∈ X := by
  rw [h.2.2.2]
  exact Set.mem_iUnion₂.2 ⟨{v}, K.singleton_mem v, subset_convexHull ℝ _ ⟨v, rfl, rfl⟩⟩

/-- The realization lies in the convex hull of the image points. -/
theorem IsGeometricRealization.subset_convexHull_range {f : V → E} {X : Set E}
    (h : K.IsGeometricRealization f X) : X ⊆ convexHull ℝ (Set.range f) := by
  rw [h.2.2.2]
  exact Set.iUnion₂_subset fun _ _ => convexHull_mono (Set.image_subset_range f _)

/-- If the whole vertex set is a simplex, the realization is the convex hull of all the image
points. -/
theorem IsGeometricRealization.eq_convexHull_range {f : V → E} {X : Set E}
    (h : K.IsGeometricRealization f X) (huniv : Set.univ ∈ K.simplices) :
    X = convexHull ℝ (Set.range f) :=
  (h.subset_convexHull_range K).antisymm fun x hx => by
    rw [h.2.2.2]
    exact Set.mem_iUnion₂.2 ⟨Set.univ, huniv, by rwa [Set.image_univ]⟩

/-- If all the image points `f v` together are affinely independent, then `f` determines a
geometric realization of every complex `K` on `V`: the geometric simplices `f(σ)` and `f(τ)` meet
in `f(σ ∩ τ)`. -/
theorem isGeometricRealization_of_affineIndependent (f : V → E) (hf : AffineIndependent ℝ f) :
    K.IsGeometricRealization f (⋃ σ ∈ K.simplices, convexHull ℝ (f '' σ)) :=
  ⟨hf.injective, fun _ _ => hf.comp_embedding (Function.Embedding.subtype _), fun σ _ τ _ =>
    ⟨⟨σ ∩ τ, Set.inter_subset_left, convexHull_image_inter_of_affineIndependent f hf σ τ⟩,
      σ ∩ τ, Set.inter_subset_right, convexHull_image_inter_of_affineIndependent f hf σ τ⟩, rfl⟩

end General

section TwoPoints

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two isolated vertices: a map of the vertices determines a geometric realization exactly when
the two image points are distinct, and the realization then consists of the two image points,
not of the segment between them. -/
theorem isGeometricRealization_twoPoints_iff (f : Fin 2 → E) (X : Set E) :
    twoPoints.IsGeometricRealization f X ↔ f 0 ≠ f 1 ∧ X = {f 0, f 1} := by
  have hX : (⋃ σ ∈ twoPoints.simplices, convexHull ℝ (f '' σ)) = {f 0, f 1} := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, hσ, hx⟩
      have hσ' : σ.Subsingleton := hσ
      rw [convexHull_image_of_subsingleton f hσ'] at hx
      obtain ⟨v, -, rfl⟩ := hx
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨{0}, Set.subsingleton_singleton, subset_convexHull ℝ _ ⟨0, rfl, rfl⟩⟩
      · exact ⟨{1}, Set.subsingleton_singleton, subset_convexHull ℝ _ ⟨1, rfl, rfl⟩⟩
  constructor
  · rintro ⟨hinj, -, -, rfl⟩
    exact ⟨fun h => absurd (hinj h) (by decide), hX⟩
  · rintro ⟨h, rfl⟩
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h | exact absurd hab.symm h
    refine ⟨hinj, fun σ hσ => ?_, fun σ hσ τ hτ => ?_, hX.symm⟩
    · have : Subsingleton σ := (Set.subsingleton_coe σ).2 hσ
      exact affineIndependent_of_subsingleton ℝ _
    · have hσ' : σ.Subsingleton := hσ
      have hτ' : τ.Subsingleton := hτ
      have key : convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ) = convexHull ℝ (f '' (σ ∩ τ)) := by
        rw [convexHull_image_of_subsingleton f hσ', convexHull_image_of_subsingleton f hτ',
          convexHull_image_of_subsingleton f (hσ'.anti Set.inter_subset_left),
          Set.image_inter hinj]
      exact ⟨⟨σ ∩ τ, Set.inter_subset_left, key⟩, σ ∩ τ, Set.inter_subset_right, key⟩

end TwoPoints

section Crossing

/-- Non-example: the two diagonals of a square cross in a point which is a vertex of neither, so
placing two disjoint edges on them determines no geometric realization, although the four corners
are distinct and the two ends of each edge are affinely independent. -/
theorem not_isGeometricRealization_crossing (X : Set (Fin 2 → ℝ)) :
    ¬ twoEdges.IsGeometricRealization crossing X := by
  rintro ⟨-, -, hface, -⟩
  have hσ : ({0, 2} : Set (Fin 4)) ∈ twoEdges.simplices := by
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  have hτ : ({1, 3} : Set (Fin 4)) ∈ twoEdges.simplices := by
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  obtain ⟨⟨ρ, hρ, h⟩, -⟩ := hface _ hσ _ hτ
  have h0σ : (0 : Fin 2 → ℝ) ∈ convexHull ℝ (crossing '' {0, 2}) := by
    rw [Set.image_pair, convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [crossing]
  have h0τ : (0 : Fin 2 → ℝ) ∈ convexHull ℝ (crossing '' {1, 3}) := by
    rw [Set.image_pair, convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [crossing]
  have h0 : (0 : Fin 2 → ℝ) ∈ convexHull ℝ (crossing '' ρ) := h ▸ ⟨h0σ, h0τ⟩
  have hfirst : ∀ x ∈ convexHull ℝ (crossing '' {1, 3}), x 0 = 0 := by
    have hsub : convexHull ℝ (crossing '' {1, 3}) ⊆ {x : Fin 2 → ℝ | x 0 = 0} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        rcases hv with rfl | rfl <;> simp [crossing]
      · intro x hx y hy a b _ _ _
        have hx' : x 0 = 0 := hx
        have hy' : y 0 = 0 := hy
        simp [hx', hy']
    exact fun x hx => hsub hx
  have h0ρ : (0 : Fin 4) ∉ ρ := fun hv => by
    have hm : crossing 0 ∈ convexHull ℝ (crossing '' ρ) := subset_convexHull ℝ _ ⟨0, hv, rfl⟩
    rw [← h] at hm
    have h1 := hfirst _ hm.2
    have e : crossing 0 0 = -1 := rfl
    rw [e] at h1
    norm_num at h1
  have h2ρ : (2 : Fin 4) ∉ ρ := fun hv => by
    have hm : crossing 2 ∈ convexHull ℝ (crossing '' ρ) := subset_convexHull ℝ _ ⟨2, hv, rfl⟩
    rw [← h] at hm
    have h1 := hfirst _ hm.2
    have e : crossing 2 0 = 1 := rfl
    rw [e] at h1
    norm_num at h1
  have hρe : ρ = ∅ := by
    ext v
    constructor
    · intro hv
      rcases hρ hv with rfl | rfl
      · exact h0ρ hv
      · exact h2ρ hv
    · exact fun hv => hv.elim
  rw [hρe, Set.image_empty, convexHull_empty] at h0
  exact h0

end Crossing

section Interval

/-- Example: placing the two vertices of an edge at `0` and `1` on the real line determines a
geometric realization of the edge, the unit interval. -/
theorem isGeometricRealization_edge :
    edge.IsGeometricRealization ![(0 : ℝ), 1] (Set.Icc 0 1) := by
  have h : AffineIndependent ℝ ![(0 : ℝ), 1] := affineIndependent_of_ne ℝ zero_ne_one
  have h1 := isGeometricRealization_of_affineIndependent edge _ h
  have h2 := h1.eq_convexHull_range edge trivial
  have hr : Set.range ![(0 : ℝ), 1] = {0, 1} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [hr, convexHull_pair, segment_eq_Icc zero_le_one] at h2
  exact h2 ▸ h1

end Interval

end FiniteSimplicialComplex
