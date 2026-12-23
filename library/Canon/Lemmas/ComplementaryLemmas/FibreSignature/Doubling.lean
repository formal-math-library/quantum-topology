/-
A map of degree two from a triangulated circle to itself.
-/
import Canon.Lemmas.ComplementaryLemmas.FibreSignature.Examples
import Canon.Lemmas.HandleCalculus.Collapse.Stellar
import Canon.Lemmas.SimplicialComplex.ChainReorder

/-!
# A map of degree two

The piecewise linear map `ComplementaryLemmas.doubling` wraps the boundary of a triangle twice around
itself.  A point in the interior of an edge has two preimages (`ComplementaryLemmas.doubling_eq_iff`), at
both of which the map preserves the orientation, so that its signature is `2`
(`ComplementaryLemmas.exists_fibreSignature_doubling`).
-/

open AlgebraicTopology Geometry Topology

namespace ComplementaryLemmas

/-- The map that wraps the boundary of a triangle twice around itself: it takes the vertices `0`,
`1`, `2` to `0`, `2`, `1` and the midpoints of the edges `{0, 1}`, `{1, 2}`, `{2, 0}` to `1`, `0`,
`2`. -/
noncomputable def doubling (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  max 0 (x (2 * j) - x (2 * j + 1) - x (2 * j + 2)) + 2 * min (x (2 * j + 1)) (x (2 * j + 2))

/-- The linear map that agrees with `doubling` on the half of the edge from `i` to `i + 1` next to
`i`. -/
def firstHalf (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := (x i - x (i + 1)) • Pi.single (2 * i) 1 + (2 * x (i + 1)) • Pi.single (2 * i + 1) 1
  map_add' x y := by
    simp only [Pi.add_apply]
    module
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

/-- The linear map that agrees with `doubling` on the half of the edge from `i` to `i + 1` next to
`i + 1`. -/
def secondHalf (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := (2 * x i) • Pi.single (2 * i + 1) 1 + (x (i + 1) - x i) • Pi.single (2 * i + 2) 1
  map_add' x y := by
    simp only [Pi.add_apply]
    module
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

/-- On the first half of an edge the doubling map is linear. -/
theorem doubling_eq_firstHalf {x : Fin 3 → ℝ} (hx : x ∈ (simplexSphereComplex 1).space) {i : Fin 3}
    (hi : x (i + 2) = 0) (h : x (i + 1) ≤ x i) : doubling x = firstHalf i x := by
  obtain ⟨h0, hsum, -⟩ := mem_space_simplexSphereComplex.1 hx
  have h00 := h0 0
  have h01 := h0 1
  have h02 := h0 2
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  have h2m : (2 : Fin 3) * 2 = 1 := rfl
  fin_cases i <;> refine funext fun j => ?_ <;> fin_cases j <;>
    simp [doubling, firstHalf, h21, h22, h2m] at hi h ⊢ <;> simp only [max_def, min_def] <;>
    split_ifs <;> linarith

/-- On the second half of an edge the doubling map is linear. -/
theorem doubling_eq_secondHalf {x : Fin 3 → ℝ} (hx : x ∈ (simplexSphereComplex 1).space) {i : Fin 3}
    (hi : x (i + 2) = 0) (h : x i ≤ x (i + 1)) : doubling x = secondHalf i x := by
  obtain ⟨h0, hsum, -⟩ := mem_space_simplexSphereComplex.1 hx
  have h00 := h0 0
  have h01 := h0 1
  have h02 := h0 2
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  have h2m : (2 : Fin 3) * 2 = 1 := rfl
  fin_cases i <;> refine funext fun j => ?_ <;> fin_cases j <;>
    simp [doubling, secondHalf, h21, h22, h2m] at hi h ⊢ <;> simp only [max_def, min_def] <;>
    split_ifs <;> linarith

/-- The coordinates of a point of the boundary of the triangle with a vanishing coordinate. -/
theorem add_eq_one_of_eq_zero {x : Fin 3 → ℝ} (hx : x ∈ (simplexSphereComplex 1).space) {i : Fin 3}
    (hi : x (i + 2) = 0) : x i + x (i + 1) = 1 := by
  obtain ⟨-, hsum, -⟩ := mem_space_simplexSphereComplex.1 hx
  rw [← hsum]
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;> simp [h21, h22] at hi ⊢ <;> refine Eq.trans ?_ (Fin.sum_univ_three x).symm <;>
    linarith

/-- The edge of the boundary of the triangle between two different vertices. -/
theorem pair_mem_faces {j l : Fin 3} :
    ({j, l} : Finset (Fin 3)).image (fun m => (Pi.single m 1 : Fin 3 → ℝ)) ∈
      (simplexSphereComplex 1).faces := by
  refine ((isBasisRealization_simplexSphereComplex 1).image_mem_faces_iff _).2 ⟨⟨j, by simp⟩, ?_⟩
  revert j l
  decide

/-- A convex combination of two vertices lies on the edge between them. -/
theorem combo_mem_convexHull {j l : Fin 3} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • (Pi.single j 1 : Fin 3 → ℝ) + b • (Pi.single l 1 : Fin 3 → ℝ) ∈ convexHull ℝ
      ((({j, l} : Finset (Fin 3)).image fun m => (Pi.single m 1 : Fin 3 → ℝ) : Finset _) :
        Set (Fin 3 → ℝ)) :=
  convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha hb
    hab

/-- The image of the first half of an edge. -/
theorem firstHalf_mem {x : Fin 3 → ℝ} (hx : x ∈ (simplexSphereComplex 1).space) {i : Fin 3}
    (hi : x (i + 2) = 0) (h : x (i + 1) ≤ x i) : firstHalf i x ∈ convexHull ℝ
      ((({2 * i, 2 * i + 1} : Finset (Fin 3)).image fun m => (Pi.single m 1 : Fin 3 → ℝ) :
        Finset _) : Set (Fin 3 → ℝ)) := by
  have h1 := add_eq_one_of_eq_zero hx hi
  have h2 := (mem_space_simplexSphereComplex.1 hx).1 (i + 1)
  exact combo_mem_convexHull (by linarith) (by linarith) (by linarith)

/-- The image of the second half of an edge. -/
theorem secondHalf_mem {x : Fin 3 → ℝ} (hx : x ∈ (simplexSphereComplex 1).space) {i : Fin 3}
    (hi : x (i + 2) = 0) (h : x i ≤ x (i + 1)) : secondHalf i x ∈ convexHull ℝ
      ((({2 * i + 1, 2 * i + 2} : Finset (Fin 3)).image fun m => (Pi.single m 1 : Fin 3 → ℝ) :
        Finset _) : Set (Fin 3 → ℝ)) := by
  have h1 := add_eq_one_of_eq_zero hx hi
  have h2 := (mem_space_simplexSphereComplex.1 hx).1 i
  exact combo_mem_convexHull (by linarith) (by linarith) (by linarith)

/-- The doubling map takes the boundary of the triangle to itself. -/
theorem doubling_mem {x : Fin 3 → ℝ} (hx : x ∈ (simplexSphereComplex 1).space) :
    doubling x ∈ (simplexSphereComplex 1).space := by
  obtain ⟨-, -, k, hk⟩ := mem_space_simplexSphereComplex.1 hx
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i + 2 = k := ⟨k + 1, (by decide : ∀ k : Fin 3, k + 1 + 2 = k) k⟩
  rcases le_total (x (i + 1)) (x i) with h | h
  · rw [doubling_eq_firstHalf hx hk h]
    exact SimplicialComplex.convexHull_subset_space pair_mem_faces (firstHalf_mem hx hk h)
  · rw [doubling_eq_secondHalf hx hk h]
    exact SimplicialComplex.convexHull_subset_space pair_mem_faces (secondHalf_mem hx hk h)

/-- On a simplex of the boundary of the triangle some coordinate vanishes. -/
theorem exists_forall_apply_eq_zero {t : Finset (Fin 3 → ℝ)}
    (ht : t ∈ (simplexSphereComplex 1).faces) :
    ∃ k : Fin 3, ∀ x ∈ convexHull ℝ (t : Set (Fin 3 → ℝ)), x k = 0 := by
  have ht' := ht
  rw [isBasisRealization_simplexSphereComplex 1] at ht'
  obtain ⟨u, hu, rfl⟩ := ht'
  obtain ⟨k, hk⟩ : ∃ k, k ∉ u := by
    by_contra! h
    exact hu.2 (Finset.eq_univ_iff_forall.2 h)
  refine ⟨k, fun x hx => convexHull_min (fun p hp => ?_)
    (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k)).convex hx⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
  change (Pi.single m 1 : Fin 3 → ℝ) k = 0
  refine Pi.single_eq_of_ne ?_ _
  rintro rfl
  exact hk hm

/-- The doubling map of the boundary of the triangle is piecewise linear. -/
theorem isPiecewiseLinear_doubling :
    (simplexSphereComplex 1).IsPiecewiseLinear (simplexSphereComplex 1)
      fun x => ⟨doubling x, doubling_mem x.2⟩ := by
  classical
  have hfin := (isBasisRealization_simplexSphereComplex 1).finite_faces
  let ℓ : Fin 3 → (Fin (1 + 2) → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i - LinearMap.proj (i + 1)).toAffineMap
  obtain ⟨T, -, hT, hspace, href, hsign⟩ := HandleCalculus.exists_sign_subdivision_of_invariant
    (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (simplexSphereComplex 1) hfin trivial
    (Set.finite_range ℓ)
  refine ⟨T, hspace, fun s hs => ?_, fun t _ => hT.subset (Set.sep_subset _ _), fun s hs => ?_⟩
  · obtain ⟨t, ht, hst⟩ := href s hs
    exact ⟨t, ht, AffineMap.id ℝ _, fun x hx => ⟨rfl, hst hx⟩⟩
  · obtain ⟨t, ht, hst⟩ := href s hs
    obtain ⟨k, hk⟩ := exists_forall_apply_eq_zero ht
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i + 2 = k := ⟨k + 1, (by decide : ∀ k : Fin 3, k + 1 + 2 = k) k⟩
    rcases hsign s hs (ℓ i) ⟨i, rfl⟩ with h | h
    · refine ⟨_, pair_mem_faces (j := 2 * i) (l := 2 * i + 1), (firstHalf i).toAffineMap,
        fun x hx => ?_⟩
      have hxK : (x : Fin 3 → ℝ) ∈ (simplexSphereComplex 1).space := hspace ▸ x.2
      have hle : (x : Fin 3 → ℝ) (i + 1) ≤ (x : Fin 3 → ℝ) i := sub_nonneg.1 (h x hx)
      exact ⟨doubling_eq_firstHalf hxK (hk x (hst hx)) hle, firstHalf_mem hxK (hk x (hst hx)) hle⟩
    · refine ⟨_, pair_mem_faces (j := 2 * i + 1) (l := 2 * i + 2), (secondHalf i).toAffineMap,
        fun x hx => ?_⟩
      have hxK : (x : Fin 3 → ℝ) ∈ (simplexSphereComplex 1).space := hspace ▸ x.2
      have hle : (x : Fin 3 → ℝ) i ≤ (x : Fin 3 → ℝ) (i + 1) := sub_nonpos.1 (h x hx)
      exact ⟨doubling_eq_secondHalf hxK (hk x (hst hx)) hle, secondHalf_mem hxK (hk x (hst hx)) hle⟩

/-- The coordinates of the image of a point in the first half of an edge. -/
theorem firstHalf_apply (i : Fin 3) (x : Fin 3 → ℝ) : firstHalf i x (2 * i) = x i - x (i + 1) ∧
    firstHalf i x (2 * i + 1) = 2 * x (i + 1) ∧ firstHalf i x (2 * i + 2) = 0 := by
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  have h2m : (2 : Fin 3) * 2 = 1 := rfl
  fin_cases i <;> simp [firstHalf, h21, h22, h2m]

/-- The coordinates of the image of a point in the second half of an edge. -/
theorem secondHalf_apply (i : Fin 3) (x : Fin 3 → ℝ) : secondHalf i x (2 * i) = 0 ∧
    secondHalf i x (2 * i + 1) = 2 * x i ∧ secondHalf i x (2 * i + 2) = x (i + 1) - x i := by
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  have h2m : (2 : Fin 3) * 2 = 1 := rfl
  fin_cases i <;> simp [secondHalf, h21, h22, h2m]

/-- The point of the edge from `i` to `i + 1` with the coordinates `a` at `i` and `b` at `i + 1`. -/
def edgePoint (i : Fin 3) (a b : ℝ) : Fin 3 → ℝ := a • Pi.single i 1 + b • Pi.single (i + 1) 1

/-- The coordinates of a point of an edge. -/
theorem edgePoint_apply (i : Fin 3) (a b : ℝ) : edgePoint i a b i = a ∧
    edgePoint i a b (i + 1) = b ∧ edgePoint i a b (i + 2) = 0 := by
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;> simp [edgePoint, h21, h22]

/-- The points of an edge lie in the boundary of the triangle. -/
theorem edgePoint_mem (i : Fin 3) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    edgePoint i a b ∈ (simplexSphereComplex 1).space :=
  SimplicialComplex.convexHull_subset_space pair_mem_faces (combo_mem_convexHull ha hb hab)

/-- Two points with the same coordinates at `i`, `i + 1` and `i + 2` are equal. -/
theorem ext_three (i : Fin 3) {x y : Fin 3 → ℝ} (h0 : x i = y i) (h1 : x (i + 1) = y (i + 1))
    (h2 : x (i + 2) = y (i + 2)) : x = y := by
  refine funext fun j => ?_
  rcases (by decide : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j with rfl | rfl | rfl
  exacts [h0, h1, h2]

/-- **The fibres of the doubling map.** A point in the interior of the edge opposite to `k` has two
preimages, one in the first half of an edge and one in the second half of an edge. -/
theorem doubling_eq_iff {x y : Fin 3 → ℝ} (hx : x ∈ (simplexSphereComplex 1).space) {k : Fin 3}
    (hk : y k = 0) (hpos : ∀ j ≠ k, 0 < y j) :
    doubling x = y ↔
      x = edgePoint (2 * k + 2) (y (k + 1) + y (k + 2) / 2) (y (k + 2) / 2) ∨
      x = edgePoint (2 * k) (y (k + 1) / 2) (y (k + 2) + y (k + 1) / 2) := by
  constructor
  · rintro rfl
    obtain ⟨-, -, l, hl⟩ := mem_space_simplexSphereComplex.1 hx
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i + 2 = l := ⟨l + 1, (by decide : ∀ k : Fin 3, k + 1 + 2 = k) l⟩
    rcases le_total (x (i + 1)) (x i) with h | h
    · left
      obtain ⟨e0, e1, e2⟩ := firstHalf_apply i x
      rw [← doubling_eq_firstHalf hx hl h] at e0 e1 e2
      obtain rfl : 2 * i + 2 = k := by
        by_contra hne
        exact (hpos _ hne).ne' e2
      obtain ⟨h1, h2, h3⟩ := (by decide : ∀ i : Fin 3, 2 * (2 * i + 2) + 2 = i ∧
        2 * i + 2 + 1 = 2 * i ∧ 2 * i + 2 + 2 = 2 * i + 1) i
      rw [h1, h2, h3]
      obtain ⟨p0, p1, p2⟩ := edgePoint_apply i (doubling x (2 * i) + doubling x (2 * i + 1) / 2)
        (doubling x (2 * i + 1) / 2)
      exact ext_three i (by rw [p0, e0, e1]; ring) (by rw [p1, e1]; ring) (by rw [p2, hl])
    · right
      obtain ⟨e0, e1, e2⟩ := secondHalf_apply i x
      rw [← doubling_eq_secondHalf hx hl h] at e0 e1 e2
      obtain rfl : 2 * i = k := by
        by_contra hne
        exact (hpos _ hne).ne' e0
      have h1 := (by decide : ∀ i : Fin 3, 2 * (2 * i) = i) i
      rw [h1]
      obtain ⟨p0, p1, p2⟩ := edgePoint_apply i (doubling x (2 * i + 1) / 2)
        (doubling x (2 * i + 2) + doubling x (2 * i + 1) / 2)
      exact ext_three i (by rw [p0, e1]; ring) (by rw [p1, e1, e2]; ring) (by rw [p2, hl])
  · have hpos1 := hpos (k + 1) ((by decide : ∀ k : Fin 3, k + 1 ≠ k) k)
    have hpos2 := hpos (k + 2) ((by decide : ∀ k : Fin 3, k + 2 ≠ k) k)
    rintro (rfl | rfl)
    · obtain ⟨p0, p1, p2⟩ := edgePoint_apply (2 * k + 2) (y (k + 1) + y (k + 2) / 2) (y (k + 2) / 2)
      rw [doubling_eq_firstHalf hx p2 (by rw [p0, p1]; linarith)]
      obtain ⟨e0, e1, e2⟩ := firstHalf_apply (2 * k + 2)
        (edgePoint (2 * k + 2) (y (k + 1) + y (k + 2) / 2) (y (k + 2) / 2))
      obtain ⟨h1, h2, h3⟩ := (by decide : ∀ k : Fin 3, 2 * (2 * k + 2) = k + 1 ∧
        2 * (2 * k + 2) + 1 = k + 2 ∧ 2 * (2 * k + 2) + 2 = k) k
      rw [h1, p0, p1] at e0
      rw [h2, p1] at e1
      rw [h3] at e2
      exact ext_three k (by rw [e2, hk]) (by rw [e0]; ring) (by rw [e1]; ring)
    · obtain ⟨p0, p1, p2⟩ := edgePoint_apply (2 * k) (y (k + 1) / 2) (y (k + 2) + y (k + 1) / 2)
      rw [doubling_eq_secondHalf hx p2 (by rw [p0, p1]; linarith)]
      obtain ⟨e0, e1, e2⟩ := secondHalf_apply (2 * k)
        (edgePoint (2 * k) (y (k + 1) / 2) (y (k + 2) + y (k + 1) / 2))
      have h1 := (by decide : ∀ k : Fin 3, 2 * (2 * k) = k) k
      rw [h1] at e0
      rw [h1, p0] at e1
      rw [h1, p0, p1] at e2
      exact ext_three k (by rw [e0, hk]) (by rw [e1]; ring) (by rw [e2]; ring)

section EdgeSum

variable {E : Type} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices]

/-- In an oriented complex of dimension one the edges, each taken in the direction of its
orientation, have the sum zero. -/
theorem sum_sign_smul_edge (o : K.CycleOrientation 1) [Fintype (K.abstractComplex.Simplex 1)] :
    ∑ s, ((o.sign s : ℤ) : ℝ) • edge s 0 = 0 := by
  let Φ : (K.abstractComplex.Simplex 0 →₀ ℤ) →ₗ[ℤ] E :=
    Finsupp.linearCombination ℤ fun t => (t.vertex 0 : E)
  have h : AbstractSimplicialComplex.simplicialBoundaryMap K.abstractComplex ℤ 0
      (K.signedSum 1 o.sign) = 0 := by
    rw [← AbstractSimplicialComplex.d_hom_succ]
    exact o.d_signedSum
  rw [SimplicialComplex.signedSum, finsum_eq_sum_of_fintype, map_sum] at h
  have h' := congrArg Φ h
  rw [map_sum, map_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h'
  rw [AbstractSimplicialComplex.simplicialBoundaryMap, Finsupp.linearCombination_single, map_smul,
    Fin.sum_univ_two, map_add, map_smul, map_smul]
  simp only [Φ, Finsupp.linearCombination_single,
    AbstractSimplicialComplex.Simplex.vertex_deleteVertex_apply, edge]
  simp [← Int.cast_smul_eq_zsmul ℝ, sub_eq_add_neg]

end EdgeSum

section Circle

variable [LinearOrder (simplexSphereComplex 1).vertices]

/-- The edge from `k + 1` to `k + 2` of the boundary of the triangle, as a vector. -/
def side (k : Fin 3) : Fin 3 → ℝ := Pi.single (k + 2) 1 - Pi.single (k + 1) 1

/-- The edge of the boundary of the triangle opposite to `k` is, up to a sign, the vector from
`k + 1` to `k + 2`. -/
theorem exists_edge_facetSimplex (k : Fin 3) :
    ∃ η : ℤˣ, edge (facetSimplex (r := 1) k) 0 = ((η : ℤ) : ℝ) • side k := by
  have hmem : ∀ m : Fin 2, ∃ i ≠ k,
      (Pi.single i 1 : Fin 3 → ℝ) = (facetSimplex (r := 1) k).vertex m := by
    intro m
    have h : ((facetSimplex (r := 1) k).vertex m : Fin 3 → ℝ) ∈
        (facetSimplex (r := 1) k).vertices.map (Function.Embedding.subtype _) :=
      Finset.mem_map_of_mem _ ((facetSimplex (r := 1) k).vertex_mem m)
    rw [map_vertices_facetSimplex] at h
    obtain ⟨i, hi, him⟩ := Finset.mem_image.1 h
    exact ⟨i, by simpa using hi, him⟩
  obtain ⟨i, hi, hi'⟩ := hmem 0
  obtain ⟨j, hj, hj'⟩ := hmem 1
  have hij : i ≠ j := by
    rintro rfl
    have := (facetSimplex (r := 1) k).vertex.injective (Subtype.ext (hi'.symm.trans hj'))
    exact absurd this (by decide)
  have hcases : ∀ k i j : Fin 3, i ≠ k → j ≠ k → i ≠ j →
      (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by decide
  have hedge : edge (facetSimplex (r := 1) k) 0 = Pi.single j 1 - Pi.single i 1 := by
    rw [edge, hi', hj']
    rfl
  rw [hedge]
  rcases hcases k i j hi hj hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, by simp [side]⟩
  · exact ⟨-1, by simp [side]⟩

/-- The edges of the boundary of the triangle, each taken in the direction of its orientation, run
all three in the same sense around the triangle. -/
theorem exists_sign_smul_edge (o : (simplexSphereComplex 1).CycleOrientation 1) : ∃ c : ℤˣ,
    ∀ k : Fin 3, edge (facetSimplex (r := 1) k) 0 =
      (((c * o.sign (facetSimplex k) : ℤˣ) : ℤ) : ℝ) • side k := by
  classical
  have := Fintype.ofBijective _ (bijective_facetSimplex (r := 1))
  have hsum := sum_sign_smul_edge o
  rw [← (Equiv.ofBijective _ (bijective_facetSimplex (r := 1))).sum_comp] at hsum
  choose η hη using exists_edge_facetSimplex
  have hsum' : ∑ k : Fin 3, (((o.sign (facetSimplex k) * η k : ℤˣ) : ℤ) : ℝ) • side k = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hsum
    rw [Equiv.ofBijective_apply, hη, smul_smul]
    push_cast
    rfl
  have h0 := congrFun hsum' 0
  have h1 := congrFun hsum' 1
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  simp [Fin.sum_univ_three, side, h21, h22] at h0 h1
  have hcast : ∀ a b : ℤˣ, ((a : ℤ) : ℝ) = ((b : ℤ) : ℝ) → a = b := fun a b h =>
    Units.ext (Int.cast_injective h)
  have h12 := hcast (o.sign (facetSimplex 1) * η 1) (o.sign (facetSimplex 2) * η 2)
    (by push_cast; linarith)
  have h20 := hcast (o.sign (facetSimplex 2) * η 2) (o.sign (facetSimplex 0) * η 0)
    (by push_cast; linarith)
  have hall : ∀ k : Fin 3, o.sign (facetSimplex k) * η k = o.sign (facetSimplex 0) * η 0 := by
    intro k
    fin_cases k
    · rfl
    · exact h12.trans h20
    · exact h20
  refine ⟨o.sign (facetSimplex 0) * η 0, fun k => ?_⟩
  rw [hη, ← hall k, mul_right_comm, Int.units_mul_self, one_mul]

omit [LinearOrder (simplexSphereComplex 1).vertices] in
/-- The linear pieces of the doubling map double the edges. -/
theorem firstHalf_side (i : Fin 3) : firstHalf i (side (i + 2)) = (2 : ℝ) • side (2 * i + 2) := by
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  have h2m : (2 : Fin 3) * 2 = 1 := rfl
  fin_cases i <;> refine funext fun j => ?_ <;> fin_cases j <;>
    simp [firstHalf, side, h21, h22, h2m] <;> norm_num

omit [LinearOrder (simplexSphereComplex 1).vertices] in
/-- The linear pieces of the doubling map double the edges. -/
theorem secondHalf_side (i : Fin 3) : secondHalf i (side (i + 2)) = (2 : ℝ) • side (2 * i) := by
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  have h2m : (2 : Fin 3) * 2 = 1 := rfl
  fin_cases i <;> refine funext fun j => ?_ <;> fin_cases j <;>
    simp [secondHalf, side, h21, h22, h2m] <;> norm_num

/-- A map of the boundary of the triangle that near a point of the edge opposite to `l` is linear
and doubles this edge onto the edge opposite to `k` has there the local sign given by the senses in
which the two orientations run. -/
theorem hasLocalSign_of_double {o o' : (simplexSphereComplex 1).CycleOrientation 1} {c c' : ℤˣ}
    (hc : ∀ k : Fin 3, edge (facetSimplex (r := 1) k) 0 =
      (((c * o.sign (facetSimplex k) : ℤˣ) : ℤ) : ℝ) • side k)
    (hc' : ∀ k : Fin 3, edge (facetSimplex (r := 1) k) 0 =
      (((c' * o'.sign (facetSimplex k) : ℤˣ) : ℤ) : ℝ) • side k)
    {f : (simplexSphereComplex 1).space → Fin 3 → ℝ} {x : (simplexSphereComplex 1).space}
    {k l : Fin 3} (hpos : ∀ j ≠ l, 0 < (x : Fin 3 → ℝ) j) {g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hf : ∀ᶠ p in 𝓝 x, f p = g p) (hg : g (side l) = (2 : ℝ) • side k)
    (hfx : f x ∈ (simplexSphereComplex 1).space) (hk : f x k = 0) :
    HasLocalSign o o' f x (c * c') := by
  have hunit : ∀ a : ℤˣ, ((a : ℤ) : ℝ) * ((a : ℤ) : ℝ) = 1 := fun a => by
    rcases Int.units_eq_one_or a with h | h <;> simp [h]
  refine ⟨facetSimplex l, facetSimplex k, g,
    Matrix.of fun _ _ =>
      2 * (((c * o.sign (facetSimplex l) * (c' * o'.sign (facetSimplex k)) : ℤˣ) : ℤ) : ℝ),
    ((eventually_mem_facetSimplex hpos).and hf).mono fun p hp => ⟨hp.1, ?_⟩,
    mem_convexHull_facetSimplex hfx hk, fun j => ?_, ?_⟩
  · rw [hp.2, hf.self_of_nhds, map_sub, add_sub_cancel]
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [hc l, map_smul, hg, Fin.sum_univ_one, hc' k, smul_smul, smul_smul, Matrix.of_apply]
    congr 1
    have := hunit (c' * o'.sign (facetSimplex k))
    push_cast at this ⊢
    linear_combination (-2 * ((c : ℤ) : ℝ) * ((o.sign (facetSimplex l) : ℤ) : ℝ)) * this
  · rw [Matrix.det_fin_one, Matrix.of_apply]
    have := hunit (c * o.sign (facetSimplex l) * (c' * o'.sign (facetSimplex k)))
    push_cast at this ⊢
    linarith

/-- Near a point with positive coordinates on an edge the coordinate off the edge vanishes. -/
theorem eventually_apply_eq_zero {l : Fin 3} {x : (simplexSphereComplex 1).space}
    (hpos : ∀ j ≠ l, 0 < (x : Fin 3 → ℝ) j) :
    ∀ᶠ p : (simplexSphereComplex 1).space in 𝓝 x, (p : Fin 3 → ℝ) l = 0 := by
  refine (eventually_mem_facetSimplex hpos).mono fun p hp => ?_
  rw [convexHull_range_vertex, map_vertices_facetSimplex] at hp
  refine convexHull_min (fun q hq => ?_)
    (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l)).convex hp
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
  change (Pi.single m 1 : Fin 3 → ℝ) l = 0
  refine Pi.single_eq_of_ne ?_ _
  rintro rfl
  simp at hm

/-- **The doubling map has signature two.** The piecewise linear map that wraps the boundary of a
triangle twice around itself has the signature `2`, when both sides carry the same orientation. -/
theorem signature_eq_two_of_doubling {F : FibreSignature (simplexSphereComplex 1) 1 0}
    (hF : ∀ x, (F.toFun x : Fin 3 → ℝ) = doubling x)
    (ho : ∀ s : (simplexSphereComplex 1).abstractComplex.Simplex 1,
      F.orientation.sign s = F.sphereOrientation.sign s) : F.signature = 2 := by
  classical
  obtain ⟨c, hc'⟩ := exists_sign_smul_edge F.sphereOrientation
  have hc : ∀ k : Fin 3, edge (facetSimplex (r := 1) k) 0 =
      (((c * F.orientation.sign (facetSimplex (r := 1) k) : ℤˣ) : ℤ) : ℝ) • side k := fun k => by
    rw [ho]
    exact hc' k
  refine signature_eq_of_localSign (B := ∅) ⟨∅, by simp, by simp⟩ fun y k hk hpos hsum _ => ?_
  have hy : y ∈ (simplexSphereComplex 1).space := mem_space_simplexSphereComplex.2
    ⟨fun j => by
      by_cases hj : j = k
      · rw [hj, hk]
      · exact (hpos j hj).le, hsum, k, hk⟩
  have hpos1 : 0 < y (k + 1) := hpos (k + 1) ((by decide : ∀ k : Fin 3, k + 1 ≠ k) k)
  have hpos2 : 0 < y (k + 2) := hpos (k + 2) ((by decide : ∀ k : Fin 3, k + 2 ≠ k) k)
  have hone : y (k + 1) + y (k + 2) = 1 := by
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i + 2 = k := ⟨k + 1, (by decide : ∀ k : Fin 3, k + 1 + 2 = k) k⟩
    have := add_eq_one_of_eq_zero hy hk
    obtain ⟨h1, h2⟩ := (by decide : ∀ i : Fin 3, i + 2 + 1 = i ∧ i + 2 + 2 = i + 1) i
    rw [h1, h2, this]
  let a : (simplexSphereComplex 1).space :=
    ⟨edgePoint (2 * k + 2) (y (k + 1) + y (k + 2) / 2) (y (k + 2) / 2),
      edgePoint_mem _ (by linarith) (by linarith) (by linarith)⟩
  let b : (simplexSphereComplex 1).space :=
    ⟨edgePoint (2 * k) (y (k + 1) / 2) (y (k + 2) + y (k + 1) / 2),
      edgePoint_mem _ (by linarith) (by linarith) (by linarith)⟩
  obtain ⟨a0, a1, a2⟩ := edgePoint_apply (2 * k + 2) (y (k + 1) + y (k + 2) / 2) (y (k + 2) / 2)
  obtain ⟨b0, b1, b2⟩ := edgePoint_apply (2 * k) (y (k + 1) / 2) (y (k + 2) + y (k + 1) / 2)
  change (a : Fin 3 → ℝ) _ = _ at a0 a1 a2
  change (b : Fin 3 → ℝ) _ = _ at b0 b1 b2
  have hfib : ∀ x, ambientMap F x = y ↔ x = a ∨ x = b := fun x => by
    rw [ambientMap, hF]
    exact (doubling_eq_iff x.2 hk hpos).trans
      (or_congr (Subtype.ext_iff (a1 := x) (a2 := a)).symm
        (Subtype.ext_iff (a1 := x) (a2 := b)).symm)
  have hab : a ≠ b := fun h => by
    have h' := congrFun (congrArg Subtype.val h) (2 * k + 2)
    rw [a0, b2] at h'
    linarith
  refine ⟨{a, b}, fun _ => c * c, fun x => ?_, fun x hx => ?_, ?_⟩
  · rw [hfib]
    simp
  · have hfx : ambientMap F x = y := (hfib x).2 (by simpa using hx)
    have hpos' : ∀ (x : (simplexSphereComplex 1).space) (i : Fin 3), 0 < (x : Fin 3 → ℝ) i →
        0 < (x : Fin 3 → ℝ) (i + 1) → ∀ j ≠ i + 2, 0 < (x : Fin 3 → ℝ) j := fun x i h0 h1 j hj => by
      rcases (by decide : ∀ i j : Fin 3, j ≠ i + 2 → j = i ∨ j = i + 1) i j hj with rfl | rfl
      exacts [h0, h1]
    have hlt : ∀ (x : (simplexSphereComplex 1).space) (i j : Fin 3),
        (x : Fin 3 → ℝ) i < (x : Fin 3 → ℝ) j →
        ∀ᶠ p : (simplexSphereComplex 1).space in 𝓝 x, (p : Fin 3 → ℝ) i < (p : Fin 3 → ℝ) j :=
      fun x i j h => ((continuous_apply i).comp continuous_subtype_val).continuousAt.eventually_lt
        ((continuous_apply j).comp continuous_subtype_val).continuousAt h
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have hposa := hpos' a (2 * k + 2) (by rw [a0]; linarith) (by rw [a1]; linarith)
      refine hasLocalSign_of_double hc hc' hposa (g := firstHalf (2 * k + 2)) ?_ ?_ (hfx ▸ hy)
        (hfx ▸ hk)
      · refine ((eventually_apply_eq_zero hposa).and (hlt a (2 * k + 2 + 1) (2 * k + 2) ?_)).mono
          fun p hp => (hF p).trans (doubling_eq_firstHalf p.2 hp.1 hp.2.le)
        rw [a0, a1]
        linarith
      · rw [firstHalf_side, (by decide : ∀ k : Fin 3, 2 * (2 * k + 2) + 2 = k) k]
    · obtain rfl := Finset.mem_singleton.1 hx
      have hposb := hpos' b (2 * k) (by rw [b0]; linarith) (by rw [b1]; linarith)
      refine hasLocalSign_of_double hc hc' hposb (g := secondHalf (2 * k)) ?_ ?_ (hfx ▸ hy)
        (hfx ▸ hk)
      · refine ((eventually_apply_eq_zero hposb).and (hlt b (2 * k) (2 * k + 1) ?_)).mono
          fun p hp => (hF p).trans (doubling_eq_secondHalf p.2 hp.1 hp.2.le)
        rw [b0, b1]
        linarith
      · rw [secondHalf_side, (by decide : ∀ k : Fin 3, 2 * (2 * k) = k) k]
  · rw [Finset.sum_pair hab, Int.units_mul_self]
    rfl

/-- The doubling map of the boundary of a triangle, with the same orientation on both sides, is a
map whose fibres have a signature, and its signature is `2`. -/
theorem exists_fibreSignature_doubling (o : (simplexSphereComplex 1).CycleOrientation 1) :
    ∃ F : FibreSignature (simplexSphereComplex 1) 1 0,
      (∀ x, (F.toFun x : Fin 3 → ℝ) = doubling x) ∧ F.orientation = o ∧ F.sphereOrientation = o ∧
        F.signature = 2 := by
  let F : FibreSignature (simplexSphereComplex 1) 1 0 :=
    ⟨isRationalHomologyManifold_simplexSphereComplex 1, o, o,
      fun x => ⟨doubling x, doubling_mem x.2⟩, isPiecewiseLinear_doubling⟩
  exact ⟨F, fun _ => rfl, rfl, rfl,
    signature_eq_two_of_doubling (F := F) (fun _ => rfl) fun _ => rfl⟩

end Circle

end ComplementaryLemmas
