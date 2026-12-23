/-
Unions of facets of the boundary of a simplex as oriented piecewise linear manifolds.
-/
import Canon.Lemmas.SimplicialComplex.FacetUnion
import Canon.Lemmas.SimplicialComplex.ImageBoundary
import Canon.Lemmas.SimplicialComplex.ImageOrientation
import Canon.Topology.ThreeManifold.Extended.Walker

/-!
# Unions of facets of a simplex as oriented piecewise linear manifolds

The standard simplex in `ℝᴺ` has the unit vectors as vertices. The union of its facets opposite to
the vertices in a set `A` is a piecewise linear manifold of dimension `N - 2`, oriented as part of
the boundary of the simplex.

* `facets`, `piece`, `orientation`: the complex, the manifold and the orientation.
* `mem_space_facets`, `mem_boundarySet_piece`: the polyhedron and its boundary in coordinates.
* `toFun_orientation_eq_iff`: the positive and the negative simplices, by permutations.
-/

open Set Geometry Geometry.SimplicialComplex
open scoped Classical

noncomputable section

namespace ComplementaryLemmas.TetrahedronCap

variable {m : ℕ}

/-- The finitely supported functions on `N` points as the Euclidean space `ℝᴺ`. -/
def toEuclidean (N : ℕ) : (Fin N →₀ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin N)).trans (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm

/-- The unit vector in the direction `i`. -/
abbrev unit {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1

theorem toEuclidean_single {N : ℕ} (i : Fin N) :
    toEuclidean N (Finsupp.single i 1) = unit i := by
  ext j
  simp [toEuclidean]

theorem unit_injective {N : ℕ} : Function.Injective (unit (N := N)) := fun i j h => by
  rw [← toEuclidean_single, ← toEuclidean_single] at h
  exact single_one_injective ((toEuclidean N).injective h)

/-- The union of the facets, opposite to the vertices in `A`, of the standard simplex with `m + 3`
vertices, as a complex in `ℝ^(m + 3)`. -/
def facets (A : Finset (Fin (m + 3))) : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m + 3))) :=
  (onFinsupp (omittingFaces Finset.univ A)).imageOfInjOn (toEuclidean (m + 3)).toLinearMap
    (toEuclidean (m + 3)).injective.injOn

variable {A : Finset (Fin (m + 3))}

/-- The faces are the sets of unit vectors that omit one with index in `A`. -/
theorem mem_faces_facets {t : Finset (EuclideanSpace ℝ (Fin (m + 3)))} :
    t ∈ (facets A).faces ↔
      ∃ s : Finset (Fin (m + 3)), s.Nonempty ∧ (∃ k ∈ A, k ∉ s) ∧ s.image unit = t := by
  have himg : ∀ s : Finset (Fin (m + 3)), (s.image fun i => Finsupp.single i (1 : ℝ)).image
      (toEuclidean (m + 3)).toLinearMap = s.image unit := fun s => by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => toEuclidean_single i
  constructor
  · rintro ⟨_, ⟨s, ⟨hs, -, hk⟩, rfl⟩, rfl⟩
    exact ⟨s, hs, hk, (himg s).symm⟩
  · rintro ⟨s, hs, hk, rfl⟩
    exact ⟨_, ⟨s, ⟨hs, Finset.subset_univ s, hk⟩, rfl⟩, himg s⟩

/-- The polyhedron consists of the points with nonnegative coordinates of sum `1`, one of which,
with index in `A`, is zero. -/
theorem mem_space_facets (x : EuclideanSpace ℝ (Fin (m + 3))) :
    x ∈ (facets A).space ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ k ∈ A, x k = 0 := by
  have hsum : ∀ y : Fin (m + 3) →₀ ℝ, coordSum _ y = ∑ i, y i := fun y =>
    coordSum_eq_sum fun i hi => absurd (Finset.mem_univ i) hi
  rw [facets, space_imageOfInjOn]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h0, h1, -, hk⟩ := (mem_space_onFinsupp_omittingFaces y).1 hy
    exact ⟨h0, (hsum y).symm.trans h1, hk⟩
  · rintro ⟨h0, h1, hk⟩
    refine ⟨(toEuclidean (m + 3)).symm x, (mem_space_onFinsupp_omittingFaces _).2
      ⟨h0, (hsum _).trans h1, fun i hi => absurd (Finset.mem_univ i) hi, hk⟩,
      (toEuclidean (m + 3)).apply_symm_apply x⟩

/-- The faces of the boundary are the sets of unit vectors that omit one with index in `A` and one
with index outside `A`. -/
theorem mem_faces_boundary_facets {t : Finset (EuclideanSpace ℝ (Fin (m + 3)))} :
    t ∈ ((facets A).boundary (m + 1)).faces ↔ ∃ s : Finset (Fin (m + 3)), s.Nonempty ∧
      (∃ k ∈ A, k ∉ s) ∧ (∃ l ∉ A, l ∉ s) ∧ s.image unit = t := by
  have hsub : ∀ {s t : Finset (Fin (m + 3))}, s.image unit ⊆ t.image unit ↔ s ⊆ t :=
    Finset.image_subset_image_iff unit_injective
  have hcard : ∀ s : Finset (Fin (m + 3)), (s.image unit).card = s.card :=
    fun s => Finset.card_image_of_injective s unit_injective
  -- a set that omits `k` and has `m + 2` elements is the complement of `k`
  have herase : ∀ {w : Finset (Fin (m + 3))} {k : Fin (m + 3)}, k ∉ w → w.card = m + 1 + 1 →
      w = Finset.univ.erase k := fun {w k} hk hw =>
    Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_erase.2
      ⟨fun h => hk (h ▸ hi), Finset.mem_univ i⟩) (by simp [hw])
  constructor
  · rintro ⟨ht, u, hu, htu, huc, w, ⟨hw, huw, hwc⟩, huniq⟩
    obtain ⟨s, hs, -, rfl⟩ := mem_faces_facets.1 ht
    obtain ⟨u, hu0, -, rfl⟩ := mem_faces_facets.1 hu
    obtain ⟨w, -, ⟨k, hkA, hkw⟩, rfl⟩ := mem_faces_facets.1 hw
    rw [hcard] at huc hwc
    rw [hsub] at htu huw
    obtain ⟨l, hlw, hlu⟩ := Finset.exists_of_ssubset
      (huw.ssubset_of_ne fun h => by rw [h] at huc; omega)
    refine ⟨s, hs, ⟨k, hkA, fun h => hkw (huw (htu h))⟩, ⟨l, fun hlA => ?_,
      fun h => hlu (htu h)⟩, rfl⟩
    have h := huniq ((Finset.univ.erase l).image unit) ⟨mem_faces_facets.2
      ⟨_, ⟨k, Finset.mem_erase.2 ⟨fun h => hkw (h ▸ hlw), Finset.mem_univ k⟩⟩,
        ⟨l, hlA, Finset.notMem_erase l _⟩, rfl⟩, hsub.2 fun i hi => Finset.mem_erase.2
        ⟨fun h => hlu (h ▸ hi), Finset.mem_univ i⟩, by rw [hcard]; simp⟩
    exact Finset.notMem_erase l _ ((Finset.image_injective unit_injective h).symm ▸ hlw)
  · rintro ⟨s, hs, ⟨k, hkA, hks⟩, ⟨l, hlA, hls⟩, rfl⟩
    have hkl : l ≠ k := fun h => hlA (h ▸ hkA)
    refine ⟨mem_faces_facets.2 ⟨s, hs, ⟨k, hkA, hks⟩, rfl⟩,
      ((Finset.univ.erase k).erase l).image unit, mem_faces_facets.2 ⟨_, ?_, ⟨k, hkA, fun h =>
        Finset.notMem_erase k _ (Finset.mem_of_mem_erase h)⟩, rfl⟩, hsub.2 fun i hi => ?_, ?_,
      (Finset.univ.erase k).image unit, ⟨mem_faces_facets.2 ⟨_, ⟨l, ?_⟩, ⟨k, hkA,
        Finset.notMem_erase k _⟩, rfl⟩, hsub.2 (Finset.erase_subset l _), ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ := hs
      exact ⟨i, Finset.mem_erase.2 ⟨fun h => hls (h ▸ hi), Finset.mem_erase.2
        ⟨fun h => hks (h ▸ hi), Finset.mem_univ i⟩⟩⟩
    · exact Finset.mem_erase.2 ⟨fun h => hls (h ▸ hi), Finset.mem_erase.2
        ⟨fun h => hks (h ▸ hi), Finset.mem_univ i⟩⟩
    · rw [hcard, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hkl, Finset.mem_univ l⟩)]
      simp
    · exact Finset.mem_erase.2 ⟨hkl, Finset.mem_univ l⟩
    · rw [hcard]
      simp
    · rintro w ⟨hw, huw, hwc⟩
      obtain ⟨w, -, ⟨j, hjA, hjw⟩, rfl⟩ := mem_faces_facets.1 hw
      rw [hcard] at hwc
      rw [hsub] at huw
      have hjk : j = k := by
        by_contra hjk
        exact hjw (huw (Finset.mem_erase.2 ⟨fun h => hlA (h ▸ hjA), Finset.mem_erase.2
          ⟨hjk, Finset.mem_univ j⟩⟩))
      rw [herase (hjk ▸ hjw) hwc]

/-- The union of facets as a piecewise linear manifold, triangulated by its own simplices. -/
def piece (A : Finset (Fin (m + 3))) : PLManifold (m + 1) (facets A).space where
  N := m + 3
  complex := facets A
  isCombinatorialManifoldWithBoundary :=
    (isCombinatorialManifoldWithBoundary_onFinsupp_omittingFaces A).imageOfInjOn _
      (toEuclidean (m + 3)).injective
  homeo := Homeomorph.refl _

/-- The boundary consists of the points with a coordinate `0` whose index is outside `A`. -/
theorem mem_boundarySet_piece (x : (facets A).space) :
    x ∈ (piece A).boundarySet ↔ ∃ l ∉ A, (x : EuclideanSpace ℝ (Fin (m + 3))) l = 0 := by
  have h1 : x ∈ (piece A).boundarySet ↔
      (x : EuclideanSpace ℝ (Fin (m + 3))) ∈ ((facets A).boundary (m + 1)).space :=
    ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  obtain ⟨h0, hsum, k, hkA, hk⟩ := (mem_space_facets _).1 x.2
  have hull : ∀ s : Finset (Fin (m + 3)), (x : EuclideanSpace ℝ (Fin (m + 3))) ∈
      convexHull ℝ ((s.image unit : Finset _) : Set (EuclideanSpace ℝ (Fin (m + 3)))) ↔
        ∀ i ∉ s, (x : EuclideanSpace ℝ (Fin (m + 3))) i = 0 := fun s => by
    have himg : ((s.image unit : Finset _) : Set (EuclideanSpace ℝ (Fin (m + 3)))) =
        (toEuclidean (m + 3)).toLinearMap '' (s.image fun i => Finsupp.single i (1 : ℝ)) := by
      rw [Finset.coe_image, Finset.coe_image, Set.image_image]
      exact Set.image_congr fun i _ => (toEuclidean_single i).symm
    rw [himg, ← LinearMap.image_convexHull]
    refine ⟨fun ⟨y, hy, h⟩ i hi => h ▸ ((mem_convexHull_image_single s y).1 hy).2.2 i hi,
      fun h => ⟨(toEuclidean (m + 3)).symm x, (mem_convexHull_image_single s _).2 ⟨h0, ?_, h⟩,
        (toEuclidean (m + 3)).apply_symm_apply _⟩⟩
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h i hi).trans hsum
  rw [h1, mem_space_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨s, -, -, ⟨l, hlA, hls⟩, rfl⟩ := mem_faces_boundary_facets.1 ht
    exact ⟨l, hlA, (hull s).1 hx l hls⟩
  · rintro ⟨l, hlA, hl⟩
    refine ⟨_, mem_faces_boundary_facets.2 ⟨Finset.univ.filter fun i =>
      (x : EuclideanSpace ℝ (Fin (m + 3))) i ≠ 0, ?_, ⟨k, hkA, by simp [hk]⟩,
      ⟨l, hlA, by simp [hl]⟩, rfl⟩, (hull _).2 fun i hi => by simpa using hi⟩
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have h0 : ∑ i, (x : EuclideanSpace ℝ (Fin (m + 3))) i = 0 :=
      Finset.sum_eq_zero fun i hi => not_not.1 (hcon hi)
    exact zero_ne_one (h0.symm.trans hsum)

/-- The orientation of the union of facets as part of the boundary of the standard simplex. -/
def orientation (A : Finset (Fin (m + 3))) : (facets A).Orientation (m + 1) :=
  ((stdSimplexBoundary.orientation (m + 1)).restrict
    (faces_onFinsupp_omittingFaces_subset A)).imageOfInjOn _ (toEuclidean (m + 3)).symm.toLinearMap
      (toEuclidean (m + 3)).left_inv

/-- The lists of vertices of sign `ε` are those of the unit vectors other than one with index in
`A`, in the order of a permutation of sign `ε` that starts with this index. -/
theorem toFun_orientation_eq_iff (v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 3))) (ε : ℤˣ) :
    (orientation A).toFun v = (ε : ℤ) ↔ ∃ π : Equiv.Perm (Fin (m + 3)), π 0 ∈ A ∧
      Equiv.Perm.sign π = ε ∧ v = fun i => unit (π i.succ) := by
  have key : ∀ π : Equiv.Perm (Fin (m + 3)), π 0 ∈ A →
      (orientation A).toFun (fun i => unit (π i.succ)) = (Equiv.Perm.sign π : ℤ) := fun π hπ => by
    have hinj : Function.Injective fun i : Fin (m + 2) => π i.succ :=
      π.injective.comp (Fin.succ_injective _)
    have h0 : π 0 ∉ Finset.univ.image fun i : Fin (m + 2) => π i.succ := fun h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact Fin.succ_ne_zero i (π.injective hi)
    have h1 : (facets A).IsOrderedFace fun i => unit (π i.succ) :=
      ⟨unit_injective.comp hinj, mem_faces_facets.2 ⟨_, Finset.univ_nonempty.image _, ⟨_, hπ, h0⟩,
        Finset.image_image⟩⟩
    have h2 : (toEuclidean (m + 3)).symm.toLinearMap ∘ (fun i : Fin (m + 2) => unit (π i.succ)) =
        fun i => Finsupp.single (π i.succ) (1 : ℝ) :=
      funext fun i => (LinearEquiv.symm_apply_eq _).2 (toEuclidean_single _).symm
    have h3 := ((isOrderedFace_imageOfInjOn_iff _ _ (toEuclidean (m + 3)).symm.toLinearMap
      (toEuclidean (m + 3)).left_inv _).1 h1).1
    refine (if_pos h1).trans ((if_pos h3).trans ?_)
    rw [h2]
    exact stdSimplexBoundary.orientation_toFun_perm π
  constructor
  · intro h
    obtain ⟨hinj, hface⟩ : (facets A).IsOrderedFace v := by_contra fun hv =>
      ε.ne_zero (h.symm.trans ((orientation A).toFun_eq_zero v hv))
    obtain ⟨s, -, ⟨k, hkA, hks⟩, hsv⟩ := mem_faces_facets.1 hface
    choose g hgs hg using fun i => Finset.mem_image.1
      (hsv ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
    have hbij := Finite.injective_iff_bijective.1 (Fin.cons_injective_iff.2
      ⟨fun ⟨i, hi⟩ => hks (hi ▸ hgs i), fun i j hij => hinj (by rw [← hg i, ← hg j, hij])⟩ :
      Function.Injective (Fin.cons k g : Fin (m + 3) → Fin (m + 3)))
    have hv : v = fun i => unit (Equiv.ofBijective _ hbij i.succ) := funext fun i => (hg i).symm
    exact ⟨Equiv.ofBijective _ hbij, hkA,
      Units.ext ((key _ hkA).symm.trans ((congrArg _ hv.symm).trans h)), hv⟩
  · rintro ⟨π, hπ, rfl, rfl⟩
    exact key π hπ

end ComplementaryLemmas.TetrahedronCap
