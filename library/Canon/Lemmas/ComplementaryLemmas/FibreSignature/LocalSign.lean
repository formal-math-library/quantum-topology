/-
Local signs of piecewise linear maps between manifolds of the same dimension.
-/
import Canon.Lemmas.ComplementaryLemmas.FibreSignature.LowerDimensional
import Canon.Lemmas.ComplementaryLemmas.FibreSignature.PointSignature
import Canon.Lemmas.RegularNeighbourhood.Coordinates

/-!
# Local signs

Let `f` be a map from the polyhedron of an oriented complex `K` of dimension `n` to that of an
oriented complex `M` of the same dimension.  At a point near which `K` is one `n`-simplex and `f` is
affine, with an invertible linear part, `f` has a local sign (`ComplementaryLemmas.HasLocalSign`): it is
`1` when `f` preserves the orientations there and `-1` when it reverses them.

* `ComplementaryLemmas.HasLocalSign.eventually_eq`: a point with a local sign is isolated in its fibre.
* `ComplementaryLemmas.HasLocalSign.unique`: the local sign is unique.
* `ComplementaryLemmas.exists_matrix_of_hasFrameSign`, `ComplementaryLemmas.hasFrameSign_edge`: local signs in
  terms of signs of frames.
-/

open AlgebraicTopology Geometry Topology ComparisonTheorems.RegularNeighbourhood

namespace ComplementaryLemmas

section Edges

variable {E : Type} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {n : ℕ}

/-- The edge `vₖ₊₁ - v₀` of an `n`-simplex of a complex, its vertices taken in increasing order. -/
def edge (s : K.abstractComplex.Simplex n) (k : Fin n) : E :=
  (s.vertex k.succ : E) - s.vertex 0

/-- The vertices of a simplex of a complex are affinely independent. -/
theorem affineIndependent_vertex (s : K.abstractComplex.Simplex n) :
    AffineIndependent ℝ fun k => (s.vertex k : E) := by
  let φ : Fin (n + 1) ↪ ((s.vertices.map (Function.Embedding.subtype _) : Finset E) : Set E) :=
    ⟨fun k => ⟨(s.vertex k : E), Finset.mem_coe.2 (Finset.mem_map_of_mem _ (s.vertex_mem k))⟩,
      fun _ _ hab => s.vertex.injective (Subtype.ext (Subtype.mk.inj hab))⟩
  exact (K.indep s.mem).comp_embedding φ

/-- The edges of a simplex from its first vertex are linearly independent. -/
theorem linearIndependent_edge (s : K.abstractComplex.Simplex n) :
    LinearIndependent ℝ (edge s) := by
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ _ 0).1 (affineIndependent_vertex s)
  exact h.comp (fun k : Fin n => (⟨k.succ, Fin.succ_ne_zero k⟩ : {x : Fin (n + 1) // x ≠ 0}))
    fun a b hab => Fin.succ_injective _ (congrArg Subtype.val hab)

/-- The difference of two points of a simplex is a combination of its edges. -/
theorem sub_mem_span_edge (s : K.abstractComplex.Simplex n) {p q : E}
    (hp : p ∈ convexHull ℝ (Set.range fun k => (s.vertex k : E)))
    (hq : q ∈ convexHull ℝ (Set.range fun k => (s.vertex k : E))) :
    p - q ∈ Submodule.span ℝ (Set.range (edge s)) := by
  have h := AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hp)
    (convexHull_subset_affineSpan _ hq)
  rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ _ 0] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨k, rfl⟩
  refine Fin.cases ?_ (fun k => Submodule.subset_span ⟨k, rfl⟩) k
  simp

/-- The simplex of a complex as the convex hull of its vertices, listed in increasing order. -/
theorem convexHull_range_vertex (s : K.abstractComplex.Simplex n) :
    convexHull ℝ (Set.range fun k => (s.vertex k : E)) =
      convexHull ℝ ((s.vertices.map (Function.Embedding.subtype _) : Finset E) : Set E) := by
  congr 1
  ext x
  simp only [Set.mem_range, Finset.coe_map, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨s.vertex k, s.vertex_mem k, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have : v ∈ Set.range s.vertex := by
      rw [AbstractSimplicialComplex.Simplex.vertex, Finset.range_orderEmbOfFin]
      exact hv
    obtain ⟨k, rfl⟩ := this
    exact ⟨k, rfl⟩

end Edges

section Near

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {K : SimplicialComplex ℝ E}

/-- What holds at all points of a complex near a point `x` of a simplex holds at some point of the
half-open segment from `x` to any other point of the simplex. -/
theorem exists_pos_of_eventually {x : K.space} {P : K.space → Prop} (h : ∀ᶠ p in 𝓝 x, P p)
    {s : Finset E} (hs : s ∈ K.faces) (hx : (x : E) ∈ convexHull ℝ (s : Set E)) {q : E}
    (hq : q ∈ convexHull ℝ (s : Set E)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ hp : (1 - t) • (x : E) + t • q ∈ K.space, P ⟨_, hp⟩ := by
  have hmem : ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • (x : E) + (t : ℝ) • q ∈ K.space := fun t =>
    SimplicialComplex.convexHull_subset_space hs
      (convex_convexHull ℝ _ hx hq (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))
  let γ : Set.Icc (0 : ℝ) 1 → K.space := fun t => ⟨_, hmem t⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hγ0 : γ 0 = x := Subtype.ext (by simp [γ])
  have hev : ∀ᶠ t in 𝓝 (0 : Set.Icc (0 : ℝ) 1), P (γ t) :=
    hγ.continuousAt.eventually (hγ0.symm ▸ h)
  let τ : ℕ → Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨1 / ((n : ℝ) + 1), by positivity, (div_le_one (by positivity)).2 (by simp)⟩
  have hτ : Filter.Tendsto τ Filter.atTop (𝓝 0) :=
    tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hτ.eventually hev).exists
  exact ⟨τ n, by positivity, (τ n).2.2, hmem _, hn⟩

/-- A simplex of a complex that contains all points of the complex near a point of it is determined
by this point and the number of its vertices. -/
theorem eq_of_eventually_mem {x : K.space} {s s' : Finset E} (hs : s ∈ K.faces)
    (hs' : s' ∈ K.faces) (hcard : s'.card ≤ s.card)
    (h : ∀ᶠ p : K.space in 𝓝 x, (p : E) ∈ convexHull ℝ (s : Set E))
    (h' : ∀ᶠ p : K.space in 𝓝 x, (p : E) ∈ convexHull ℝ (s' : Set E)) : s = s' := by
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) hcard
  have hx := h.self_of_nhds
  have hvs : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hv
  obtain ⟨t, ht0, ht1, hp, hp'⟩ := exists_pos_of_eventually h' hs hx hvs
  refine support_coord_subset hs' hp' (Finsupp.mem_support_iff.2 (ne_of_gt ?_))
  have hvK : v ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  rw [coord_combo hs hx hvs (sub_nonneg.2 ht1) ht0.le (sub_add_cancel _ _), coord_vertex hvK]
  simpa using add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht1) (coord_nonneg K x v)) ht0

end Near

section Frames

variable {E : Type} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {E' : Type} [AddCommGroup E'] [Module ℝ E'] {M : SimplicialComplex ℝ E'}
  [LinearOrder M.vertices] {n : ℕ}

/-- Combinations of combinations have the coefficients of the product of the matrices. -/
theorem sum_smul_sum_smul (P Q : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → E) (k : Fin n) :
    ∑ j, P k j • ∑ l, Q j l • e l = ∑ l, (P * Q) k l • e l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- A linear map that takes a frame of an `n`-simplex with the sign `δ * ε` to a frame of another
one with the sign `δ` takes the edges of the first to combinations of the edges of the second, and
the determinant of the coefficients has the sign of `ε` times the two orientations. -/
theorem exists_matrix_of_hasFrameSign {o : K.CycleOrientation n} {o' : M.CycleOrientation n}
    {s : K.abstractComplex.Simplex n} {u : M.abstractComplex.Simplex n} {g : E →ₗ[ℝ] E'}
    {w : Fin n → E} {δ ε : ℤˣ} (h : HasFrameSign o s w (δ * ε))
    (h' : HasFrameSign o' u (g ∘ w) δ) : ∃ G : Matrix (Fin n) (Fin n) ℝ,
      (∀ k, g (edge s k) = ∑ l, G k l • edge u l) ∧
      0 < (((ε * o.sign s * o'.sign u : ℤˣ) : ℤ) : ℝ) * G.det := by
  obtain ⟨A, hA, hA'⟩ := h
  obtain ⟨B, hB, hB'⟩ := h'
  have hdet : A.det ≠ 0 := fun h0 => by simp [h0] at hA'
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)
  refine ⟨A⁻¹ * B, fun k => ?_, ?_⟩
  · have hk : edge s k = ∑ j, A⁻¹ k j • w j := by
      simp only [hA]
      refine Eq.trans ?_ (sum_smul_sum_smul A⁻¹ A (edge s) k).symm
      simp [hinv, Matrix.one_apply]
    rw [hk, map_sum, ← sum_smul_sum_smul]
    exact Finset.sum_congr rfl fun j _ => (map_smul g _ _).trans (congrArg _ (hB j))
  · have hA2 : 0 < A.det * A.det := mul_self_pos.2 hdet
    have hδ : (((δ : ℤˣ) : ℤ) : ℝ) * ((δ : ℤˣ) : ℤ) = 1 := by
      rcases Int.units_eq_one_or δ with h | h <;> simp [h]
    have hmul := mul_pos hA' hB'
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have : (((ε * o.sign s * o'.sign u : ℤˣ) : ℤ) : ℝ) * (A.det⁻¹ * B.det) * (A.det * A.det) =
        (((δ * ε * o.sign s : ℤˣ) : ℤ) : ℝ) * A.det *
          ((((δ * o'.sign u : ℤˣ) : ℤ) : ℝ) * B.det) := by
      push_cast
      linear_combination (((ε : ℤ) : ℝ) * ((o.sign s : ℤ) : ℝ) * ((o'.sign u : ℤ) : ℝ)) *
        A.det * B.det * (inv_mul_cancel₀ hdet - hδ)
    exact (mul_pos_iff_of_pos_right hA2).1 (this ▸ hmul)

/-- Conversely, when a linear map takes the edges of an `n`-simplex to combinations of the edges of
another one and the determinant of the coefficients has the sign of `ε` times the two orientations,
the edges are a frame of the first simplex with a sign `δ * ε` that the map takes to a frame of the
second one with the sign `δ`. -/
theorem hasFrameSign_edge {o : K.CycleOrientation n} {o' : M.CycleOrientation n}
    {s : K.abstractComplex.Simplex n} {u : M.abstractComplex.Simplex n} {g : E →ₗ[ℝ] E'}
    {G : Matrix (Fin n) (Fin n) ℝ} {ε : ℤˣ} (hG : ∀ k, g (edge s k) = ∑ l, G k l • edge u l)
    (h : 0 < (((ε * o.sign s * o'.sign u : ℤˣ) : ℤ) : ℝ) * G.det) :
    HasFrameSign o s (edge s) (ε * o.sign s * ε) ∧
      HasFrameSign o' u (g ∘ edge s) (ε * o.sign s) := by
  refine ⟨⟨1, fun j => by simp [Matrix.one_apply, edge], ?_⟩, G, hG, h⟩
  have : ε * o.sign s * ε * o.sign s = 1 := by
    rw [mul_right_comm, mul_assoc ε, Int.units_mul_self, mul_one, Int.units_mul_self]
  rw [this]
  simp

end Frames

section Sign

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {E' : Type} [AddCommGroup E'] [Module ℝ E'] {M : SimplicialComplex ℝ E'}
  [LinearOrder M.vertices] {n : ℕ}

/-- A map `f` from the polyhedron of an oriented complex `K` of dimension `n` to that of an oriented
complex `M` of the same dimension has the local sign `ε` at the point `x`: near `x` the complex `K`
is one `n`-simplex `s` and `f` is affine there, and the linear part of `f` takes the edges of `s` to
the combinations of the edges of an `n`-simplex `u` of `M` at `f x` with the coefficients of a
matrix whose determinant has the sign of `ε` times the orientations of `s` and `u`. -/
def HasLocalSign (o : K.CycleOrientation n) (o' : M.CycleOrientation n) (f : K.space → E')
    (x : K.space) (ε : ℤˣ) : Prop :=
  ∃ (s : K.abstractComplex.Simplex n) (u : M.abstractComplex.Simplex n) (g : E →ₗ[ℝ] E')
    (G : Matrix (Fin n) (Fin n) ℝ),
    (∀ᶠ p : K.space in 𝓝 x, (p : E) ∈ convexHull ℝ (Set.range fun k => (s.vertex k : E)) ∧
      f p = f x + g (p - x)) ∧
    f x ∈ convexHull ℝ (Set.range fun k => (u.vertex k : E')) ∧
    (∀ k, g (edge s k) = ∑ l, G k l • edge u l) ∧
    0 < (((ε * o.sign s * o'.sign u : ℤˣ) : ℤ) : ℝ) * G.det

variable {o : K.CycleOrientation n} {o' : M.CycleOrientation n} {f : K.space → E'} {x : K.space}
  {ε ε' : ℤˣ}

/-- A point with a local sign is isolated in its fibre. -/
theorem HasLocalSign.eventually_eq (h : HasLocalSign o o' f x ε) :
    ∀ᶠ p : K.space in 𝓝 x, f p = f x → p = x := by
  obtain ⟨s, u, g, G, hnear, -, hG, hdet⟩ := h
  refine hnear.mono fun p hp hfp => ?_
  have hg : g (p - x) = 0 := by simpa [hfp] using hp.2.symm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (sub_mem_span_edge s hp.1 hnear.self_of_nhds.1)
  have hsum : ∑ l, (Matrix.vecMul c G) l • edge u l = 0 := by
    rw [← hg, ← hc, map_sum]
    simp only [map_smul, hG, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have hzero : Matrix.vecMul c G = 0 :=
    funext (Fintype.linearIndependent_iff.1 (linearIndependent_edge u) _ hsum)
  have hc0 : c = 0 := Matrix.eq_zero_of_vecMul_eq_zero (fun h0 => by simp [h0] at hdet) hzero
  refine Subtype.ext (sub_eq_zero.1 ?_)
  rw [← hc, hc0]
  simp

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The local sign at a point is unique, when the image of the point lies in the interior of a
simplex of the target. -/
theorem HasLocalSign.unique (h : HasLocalSign o o' f x ε) (h' : HasLocalSign o o' f x ε')
    (hx : ∀ u u' : M.abstractComplex.Simplex n,
      f x ∈ convexHull ℝ (Set.range fun k => (u.vertex k : E')) →
      f x ∈ convexHull ℝ (Set.range fun k => (u'.vertex k : E')) → u = u') : ε = ε' := by
  obtain ⟨s, u, g, G, hnear, hu, hG, hdet⟩ := h
  obtain ⟨s', u', g', G', hnear', hu', hG', hdet'⟩ := h'
  obtain rfl := hx u u' hu hu'
  have hmap : s.vertices.map (Function.Embedding.subtype _) =
      s'.vertices.map (Function.Embedding.subtype _) := by
    refine eq_of_eventually_mem (x := x) s.mem s'.mem ?_ ?_ ?_
    · rw [Finset.card_map, Finset.card_map, s.card_eq, s'.card_eq]
    · exact hnear.mono fun p hp => convexHull_range_vertex s ▸ hp.1
    · exact hnear'.mono fun p hp => convexHull_range_vertex s' ▸ hp.1
  obtain rfl : s = s' := AbstractSimplicialComplex.Simplex.ext (Finset.map_injective _ hmap)
  have hgg : ∀ k, g ((s.vertex k : E) - x) = g' ((s.vertex k : E) - x) := by
    intro k
    obtain ⟨t, ht0, -, hp, hp'⟩ := exists_pos_of_eventually (hnear.and hnear') s.mem
      (q := (s.vertex k : E)) (convexHull_range_vertex s ▸ hnear.self_of_nhds.1)
      (convexHull_range_vertex s ▸ subset_convexHull ℝ _ ⟨k, rfl⟩)
    have heq := add_left_cancel (hp'.1.2.symm.trans hp'.2.2)
    have hsub : (1 - t) • (x : E) + t • (s.vertex k : E) - x = t • ((s.vertex k : E) - x) := by
      module
    simp only [hsub, map_smul] at heq
    exact smul_right_injective _ ht0.ne' heq
  have hGG : G = G' := by
    refine Matrix.ext fun k l => ?_
    have hk : ∑ l, (G k l - G' k l) • edge u l = 0 := by
      have hedge : edge s k = ((s.vertex k.succ : E) - x) - ((s.vertex 0 : E) - x) := by
        rw [edge, sub_sub_sub_cancel_right]
      have hk : g (edge s k) = g' (edge s k) := by
        rw [hedge]
        exact (map_sub g _ _).trans ((congrArg₂ _ (hgg _) (hgg _)).trans (map_sub g' _ _).symm)
      simp only [sub_smul, Finset.sum_sub_distrib, ← hG, ← hG', hk, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_edge u) _ hk l)
  subst hGG
  rcases Int.units_eq_one_or ε with h1 | h1 <;> rcases Int.units_eq_one_or ε' with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1] at hdet
    rw [h2] at hdet'
    simp only [one_mul, neg_mul, Units.val_neg, Int.cast_neg] at hdet hdet'
    linarith
  · exfalso
    rw [h1] at hdet
    rw [h2] at hdet'
    simp only [one_mul, neg_mul, Units.val_neg, Int.cast_neg] at hdet hdet'
    linarith
  · rw [h1, h2]

end Sign

end ComplementaryLemmas
