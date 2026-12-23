/-
Tests for slice surfaces and the slice genus.
-/
import Canon.Knot.Slice
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.FoldedTrefoil
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertSlice
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SliceChart
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Knot.SpunDisc
import Canon.Lemmas.Knot.SummandGroup
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Lee.KnotValues
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Tests for `Knot.IsSliceSurface` and `Knot.sliceGenus`

Throughout, `unknot.toSphere` is the unknot of the three-sphere, the great circle
`t ↦ (cos t, sin t, 0, 0)`.

* The example is the flat disc, the closed unit disc of the plane `x₂ = x₃ = 0` of `ℝ⁴`: it is a
  slice surface of genus zero of the unknot, so the slice genus of the unknot is zero.
* A slice surface lies in the closed unit ball, it is compact and connected, and its points on the
  unit sphere are the points of the knot.  If a knot has a slice surface, the slice genus is the
  genus of one of them.
* Surfaces that are not slice surfaces: a disc that does not reach the sphere, a surface that
  lies in the sphere, a disc in the ball that is tangent to the sphere along the unknot, and the
  cone on a knot that does not lie in a plane through the origin, a disc that is not smooth at the
  origin.
* The slice genus depends only on the points of the knot, not on its orientation, and is invariant
  under the linear isometries of `ℝ⁴`; in particular a knot of `ℝ³` and its mirror image have the
  same slice genus.
* The slice genus is an isotopy invariant.  So every unknot bounds a slice disc and has slice
  genus zero, for instance the torus knots `T(p, 1)` and `T(1, q)`, and `T(p, q)` and `T(q, p)`
  have the same slice genus.
* A Seifert surface pushed into the ball is a slice surface: the slice genus of a knot with a
  Seifert surface is at most its genus.  The unknot also bounds a slice surface of genus one.
* Every knot of the three-sphere has a Seifert surface, hence a slice surface: the slice genus
  of every knot is the genus of one of its slice surfaces, and it is at most the genus of the
  knot.
* The genus of a slice surface is determined by the surface.  The trefoil `T(3, 2)` bounds a
  slice surface of genus one, a Milnor fibre pushed into the ball, so its slice genus is at most
  one; by Rasmussen's bound the slice genus of `T(2, 3)` is exactly one, so it bounds no slice
  disc.
* A knot that is concordant to the unknot bounds a slice disc.
* A knot that is not trivial and bounds a slice disc: the folded trefoil, the preimage of the left
  trefoil under the fold `(u, y, z) ↦ (x₀ - u², y, z)` of `ℝ³`.  Its slice genus is zero, it is not
  isotopic to the unknot and it bounds no disc in the three-sphere, so its slice genus is less
  than its genus.
* Every connected sum of a knot of `ℝ³` with its reversed mirror image has slice genus zero.  So
  the square knots, the connected sums of the left and the right trefoil, have slice genus zero,
  and they are not isotopic to the unknot.
-/

namespace Knot

open scoped Manifold ContDiff InnerProductSpace

variable {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))} {g g' : ℕ}

/-! ### The flat disc and the unknot -/

/-- The slice genus is at most the genus of any slice surface. -/
theorem sliceGenus_le_of_isSliceSurface (h : IsSliceSurface K S g) : sliceGenus K ≤ g :=
  Nat.sInf_le ⟨S, h⟩

/-- The flat disc, the closed unit disc of the plane `x₂ = x₃ = 0`, is a slice surface of genus
zero of the unknot of the three-sphere, and the slice genus of the unknot is zero. -/
theorem isSliceSurface_flatDisc :
    IsSliceSurface unknot.toSphere {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} 0 ∧
      sliceGenus unknot.toSphere = 0 := by
  have h : IsSliceSurface unknot.toSphere flatDisc 0 :=
    ⟨fun _ hp => exists_chart_flatDisc hp, flatDisc_inter_sphere, isOfType_flatDisc⟩
  exact ⟨h, Nat.le_zero.1 (sliceGenus_le_of_isSliceSurface h)⟩

/-! ### Slice surfaces lie in the ball and end on the knot -/

/-- A slice surface lies in the closed unit ball. -/
theorem isSliceSurface_subset_closedBall (h : IsSliceSurface K S g) :
    S ⊆ Metric.closedBall 0 1 := by
  intro p hp
  obtain ⟨φ, hps, -, -, hB, hS⟩ := h.1 p hp
  have h1 : φ p ∈ φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
    rw [← hS]
    exact ⟨p, ⟨hps, hp⟩, rfl⟩
  have h2 : φ p ∈ φ.target ∩ {y | 0 ≤ y 0} := ⟨h1.1, h1.2.1⟩
  rw [← hB] at h2
  obtain ⟨x, ⟨hxs, hx⟩, hxp⟩ := h2
  rwa [φ.injOn hxs hps hxp] at hx

/-- A slice surface is compact and connected. -/
theorem isSliceSurface_isCompact (h : IsSliceSurface K S g) : IsCompact S ∧ IsConnected S :=
  ⟨isCompact_iff_compactSpace.2 h.2.2.compactSpace,
    isConnected_iff_connectedSpace.2 h.2.2.connectedSpace⟩

/-- A slice surface determines the points of the knot: knots with a common slice surface have the
same points, whatever the two genera. -/
theorem carrier_eq_of_isSliceSurface (h : IsSliceSurface K S g) (h' : IsSliceSurface K' S g') :
    K.carrier = K'.carrier :=
  Set.image_injective.2 Subtype.val_injective (h.2.1.symm.trans h'.2.1)

/-- If a knot has a slice surface, then the slice genus is the genus of one of its slice surfaces.
Such a surface is compact and connected, it lies in the closed unit ball, and its points on the
unit sphere are exactly the points of the knot. -/
theorem exists_isSliceSurface_sliceGenus (h : IsSliceSurface K S g) :
    ∃ S', IsSliceSurface K S' (sliceGenus K) ∧ IsCompact S' ∧ IsConnected S' ∧
      S' ⊆ Metric.closedBall 0 1 ∧ ∀ x ∈ S', ‖x‖ = 1 ↔ x ∈ Subtype.val '' K.carrier := by
  obtain ⟨S', h'⟩ : ∃ S', IsSliceSurface K S' (sliceGenus K) :=
    Nat.sInf_mem (s := {g | ∃ S, IsSliceSurface K S g}) ⟨g, S, h⟩
  refine ⟨S', h', (isSliceSurface_isCompact h').1, (isSliceSurface_isCompact h').2,
    isSliceSurface_subset_closedBall h', fun x hx => ?_⟩
  rw [← h'.2.1, Set.mem_inter_iff, mem_sphere_zero_iff_norm]
  exact ⟨fun h1 => ⟨hx, h1⟩, fun h1 => h1.2⟩

/-- The slice genus of a knot that has a slice surface is `g` exactly when the knot has a slice
surface of genus `g` and none of smaller genus. -/
theorem sliceGenus_eq_iff (h : IsSliceSurface K S g') :
    sliceGenus K = g ↔ (∃ S', IsSliceSurface K S' g) ∧
      ∀ g'' S'', IsSliceSurface K S'' g'' → g ≤ g'' := by
  constructor
  · rintro rfl
    obtain ⟨S', h', -⟩ := exists_isSliceSurface_sliceGenus h
    exact ⟨⟨S', h'⟩, fun g'' S'' h'' => sliceGenus_le_of_isSliceSurface h''⟩
  · rintro ⟨⟨S', h'⟩, hmin⟩
    obtain ⟨S₀, h₀, -⟩ := exists_isSliceSurface_sliceGenus h
    exact le_antisymm (sliceGenus_le_of_isSliceSurface h') (hmin _ _ h₀)

/-! ### Surfaces that are not slice surfaces -/

/-- The disc of radius one half of the plane `x₂ = x₃ = 0` does not reach the unit sphere: it is
not a slice surface of any knot, so it never realises the slice genus. -/
theorem not_isSliceSurface_halfDisc :
    ¬ IsSliceSurface K {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 4} (sliceGenus K) := by
  intro h
  have hmem : (K 0 0 : EuclideanSpace ℝ (Fin 4)) ∈ Subtype.val '' K.carrier :=
    ⟨K 0 0, Link.apply_mem_carrier K 0 0, rfl⟩
  rw [← h.2.1] at hmem
  obtain ⟨⟨h2, h3, h01⟩, hn⟩ := hmem
  have hsq := norm_sq_eq_sum_four (K 0 0 : EuclideanSpace ℝ (Fin 4))
  rw [mem_sphere_zero_iff_norm] at hn
  rw [hn, h2, h3] at hsq
  linarith

/-- A slice surface determines the points of its knot, so with them the slice genus: one surface
is no slice surface of two knots with different points. -/
theorem sliceGenus_eq_and_carrier_eq_of_isSliceSurface (h : IsSliceSurface K S g)
    (h' : IsSliceSurface K' S g') : sliceGenus K = sliceGenus K' ∧ K.carrier = K'.carrier := by
  have e := carrier_eq_of_isSliceSurface h h'
  refine ⟨congrArg sInf (Set.ext fun n => exists_congr fun T => ?_), e⟩
  rw [IsSliceSurface, IsSliceSurface, e]

/-- A surface that lies in the three-sphere, such as a surface that the knot bounds in the sphere,
is not a slice surface, so it never realises the slice genus: a slice surface leaves the sphere
transversally along the knot. -/
theorem not_isSliceSurface_of_subset_sphere (hS : S ⊆ Metric.sphere 0 1) :
    ¬ IsSliceSurface K S (sliceGenus K) := by
  intro h
  have hp : (K 0 0 : EuclideanSpace ℝ (Fin 4)) ∈ S := by
    have hmem : (K 0 0 : EuclideanSpace ℝ (Fin 4)) ∈ Subtype.val '' K.carrier :=
      ⟨K 0 0, Link.apply_mem_carrier K 0 0, rfl⟩
    rw [← h.2.1] at hmem
    exact hmem.1
  obtain ⟨φ, hps, hφ, hφ', hB, hS₁⟩ := h.1 _ hp
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2)
      (2 • innerSL ℝ (K 0 0 : EuclideanSpace ℝ (Fin 4))) (K 0 0 : EuclideanSpace ℝ (Fin 4)) :=
    (hasStrictFDerivAt_norm_sq _).hasFDerivAt
  refine false_of_chart_tangent hp hps (hS hp) hφ hφ' hB hS₁ hf ?_ ?_
  · intro x hx
    rw [mem_sphere_zero_iff_norm.1 (hS hx), mem_sphere_zero_iff_norm.1 (hS hp)]
  · intro w hw
    simpa using hw

/-- A disc that touches the sphere is not a slice surface.  Let `S` be the half `x₂ ≥ 0` of the
ellipsoid `x₀² + x₁² + 2 x₂² = 1` of the hyperplane `x₃ = 0`.  Its points on the unit sphere are
exactly the points of the unknot and it is a disc, a surface whose genus is the slice genus of the
unknot, but it is tangent to the sphere along the unknot, and it is not a slice surface of the
unknot for any genus. -/
theorem not_isSliceSurface_tangentDisc
    (hS : S = {x | x 3 = 0 ∧ 0 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 = 1}) :
    S ∩ Metric.sphere 0 1 = Subtype.val '' unknot.toSphere.carrier ∧
      Surface.IsOfType ↥S (sliceGenus unknot.toSphere) 1 0 ∧
      ∀ g, ¬ IsSliceSurface unknot.toSphere S g := by
  subst hS
  rw [isSliceSurface_flatDisc.2]
  exact ⟨tangentDisc_inter_sphere, isOfType_tangentDisc, fun g h =>
    not_exists_chart_tangentDisc (h.1 _ e0_mem_tangentDisc)⟩

/-! ### Symmetries -/

/-- Whether a surface is a slice surface of a knot depends only on the points of the knot. -/
theorem isSliceSurface_congr (hK : K.carrier = K'.carrier) :
    IsSliceSurface K S g ↔ IsSliceSurface K' S g := by
  unfold IsSliceSurface
  rw [hK]

/-- The slice genus depends only on the points of the knot. -/
theorem sliceGenus_congr (hK : K.carrier = K'.carrier) : sliceGenus K = sliceGenus K' := by
  unfold sliceGenus
  simp only [isSliceSurface_congr hK]

/-- The slice genus does not change when the orientation of the knot is reversed. -/
theorem sliceGenus_reverse : sliceGenus K.reverse = sliceGenus K :=
  sliceGenus_congr (Link.carrier_reverse K)

/-- A linear isometry `A` of `ℝ⁴` carries the slice surfaces of a knot `K` to the slice surfaces
of any knot whose points are the images under `A` of the points of `K`. -/
theorem isSliceSurface_image_linearIsometry
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hK : Subtype.val '' K'.carrier = A '' (Subtype.val '' K.carrier))
    (h : IsSliceSurface K S g) : IsSliceSurface K' (A '' S) g :=
  h.image_of_norm_eq A.contDiff A.symm.contDiff A.symm_apply_apply A.apply_symm_apply
    A.norm_map hK

/-- The slice genus is invariant under the linear isometries of `ℝ⁴`, reflections included: two
knots whose sets of points correspond under a linear isometry have the same slice genus. -/
theorem sliceGenus_eq_of_linearIsometry
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hK : Subtype.val '' K'.carrier = A '' (Subtype.val '' K.carrier)) :
    sliceGenus K' = sliceGenus K := by
  have hK' : Subtype.val '' K.carrier = A.symm '' (Subtype.val '' K'.carrier) := by
    rw [hK, Set.image_image]
    simp
  unfold sliceGenus
  congr 1
  ext g
  exact ⟨fun ⟨S, hS⟩ => ⟨_, isSliceSurface_image_linearIsometry A.symm hK' hS⟩,
    fun ⟨S, hS⟩ => ⟨_, isSliceSurface_image_linearIsometry A hK hS⟩⟩

/-- A knot of `ℝ³` and its mirror image have the same slice genus. -/
theorem sliceGenus_mirror_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    sliceGenus L.mirror.toSphere = sliceGenus L.toSphere := by
  have hnorm : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  -- the reflection of `ℝ⁴` in the hyperplane `x₂ = 0` commutes with the stereographic projection
  have key : ∀ p : EuclideanSpace ℝ (Fin 3),
      (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
        (stereoInv p : EuclideanSpace ℝ (Fin 4)) = stereoInv (mirrorMap p) := by
    intro p
    have hp : ‖mirrorMap p‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three, mirrorMap_apply]
      simp
    rw [InnerProductGeometry.reflection_orthogonal_singleton_apply hnorm, stereoInv_apply,
      stereoInv_apply, hp, mirrorMap_apply]
    ext i
    fin_cases i <;> simp [EuclideanSpace.inner_single_left]
    ring
  refine sliceGenus_eq_of_linearIsometry
    (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection ?_
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hy
    exact ⟨_, ⟨L.toSphere i t, Link.apply_mem_carrier _ i t, rfl⟩, key (L i t)⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hy
    exact ⟨L.mirror.toSphere i t, Link.apply_mem_carrier _ i t, (key (L i t)).symm⟩

/-! ### Isotopy invariance -/

/-- The slice genus is an isotopy invariant: isotopic knots of the three-sphere have the same
slice genus. -/
theorem sliceGenus_eq_of_isotopic (h : K.IsotopicB K') : sliceGenus K = sliceGenus K' :=
  h.sliceGenus_eq

/-- The slice genus is an invariant of unoriented knots: it is the same for two knots of the
three-sphere that are isotopic after a change of orientation. -/
theorem sliceGenus_eq_of_unorientedEquivalent (h : K.UnorientedEquivalent K') :
    sliceGenus K = sliceGenus K' := by
  obtain ⟨σ, ε, h⟩ := h
  rw [← h.sliceGenus_eq]
  exact sliceGenus_congr (by simp)

/-- Every unknot bounds a slice disc: a knot of the three-sphere that is isotopic to the great
circle has a slice surface of genus zero, and its slice genus is zero. -/
theorem sliceGenus_eq_zero_of_isotopic_unknot (h : K.IsotopicB unknot.toSphere) :
    (∃ S, IsSliceSurface K S 0) ∧ sliceGenus K = 0 :=
  ⟨h.symm.exists_isSliceSurface isSliceSurface_flatDisc.1,
    h.sliceGenus_eq.trans isSliceSurface_flatDisc.2⟩

/-- The torus knots `T(p, 1)` and `T(1, q)` are unknots: each of them bounds a slice disc, and
their slice genus is zero. -/
theorem sliceGenus_torusKnot_one (p q : ℤ) (h : Int.gcd p 1 = 1) (h' : Int.gcd 1 q = 1) :
    ((∃ S, IsSliceSurface (torusKnot p 1 h) S 0) ∧ sliceGenus (torusKnot p 1 h) = 0) ∧
      (∃ S, IsSliceSurface (torusKnot 1 q h') S 0) ∧ sliceGenus (torusKnot 1 q h') = 0 :=
  ⟨sliceGenus_eq_zero_of_isotopic_unknot (torusKnot_one_right_isotopic_unknot p h),
    sliceGenus_eq_zero_of_isotopic_unknot (torusKnot_one_left_isotopic_unknot q h')⟩

/-- The torus knots `T(p, q)` and `T(q, p)` have the same slice genus. -/
theorem sliceGenus_torusKnot_swap (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd q p = 1) :
    sliceGenus (torusKnot p q h) = sliceGenus (torusKnot q p h') :=
  (torusKnot_isotopic_swap p q h h').sliceGenus_eq

/-! ### The cone on a knot -/

/-- A disc that is not smooth is not a slice surface.  The cone on a knot, the union of the
segments from the origin to the points of the knot, is a disc in the ball whose points on the
unit sphere are exactly the points of the knot.  If the knot does not lie in a plane through the
origin, that is, if three of its points are linearly independent, then the cone is not a slice
surface of the knot for any genus: it is not smooth at the origin. -/
theorem not_isSliceSurface_cone {a : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : ∀ i, a i ∈ K.carrier)
    (hli : LinearIndependent ℝ fun i => (a i : EuclideanSpace ℝ (Fin 4)))
    (hS : S = {y | ∃ x ∈ K.carrier, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      y = t • (x : EuclideanSpace ℝ (Fin 4))}) :
    S ∩ Metric.sphere 0 1 = Subtype.val '' K.carrier ∧ Surface.IsOfType ↥S 0 1 0 ∧
      ∀ g, ¬ IsSliceSurface K S g := by
  subst hS
  refine ⟨cone_inter_sphere K, isOfType_cone K, fun g h => ?_⟩
  obtain ⟨φ, h0, hφ, hφ', -, hS⟩ := h.1 0 (zero_mem_cone K)
  exact false_of_chart_three_segments h0 hφ hφ' hS
    (fun i t ht => smul_mem_cone K (ha i) ht) hli

/-- The cone on the torus knot `T(2, 1)`.  This knot is an unknot, of slice genus zero, and the
cone on it is a disc in the ball whose points on the unit sphere are exactly the points of the
knot: a surface whose genus is the slice genus of the knot.  But the cone is not a slice surface
of the knot for any genus, because it is not smooth at the origin. -/
theorem not_isSliceSurface_cone_torusKnot
    (hS : S = {y | ∃ x ∈ (torusKnot 2 1 (by decide)).carrier, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      y = t • (x : EuclideanSpace ℝ (Fin 4))}) :
    S ∩ Metric.sphere 0 1 = Subtype.val '' (torusKnot 2 1 (by decide)).carrier ∧
      Surface.IsOfType ↥S (sliceGenus (torusKnot 2 1 (by decide))) 1 0 ∧
      ∀ g, ¬ IsSliceSurface (torusKnot 2 1 (by decide)) S g := by
  rw [(sliceGenus_torusKnot_one 2 1 (by decide) (by decide)).1.2]
  refine not_isSliceSurface_cone
    (a := ![torusKnot 2 1 (by decide) 0 0, torusKnot 2 1 (by decide) 0 (Real.pi / 2),
      torusKnot 2 1 (by decide) 0 Real.pi])
    (fun i => by fin_cases i <;> exact Link.apply_mem_carrier _ _ _) ?_ hS
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have hs : ((√2)⁻¹ : ℝ) ≠ 0 := by positivity
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hc
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hc
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hc
  simp [coe_torusKnot, torusPoint, h2] at e0 e1 e2
  rw [e1] at e2
  have h02 : c 0 - c 2 = 0 := by
    have h : (c 0 - c 2) * (√2)⁻¹ = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right hs
  have h02' : c 0 + c 2 = 0 := by
    have h : (c 0 + c 2) * (√2)⁻¹ = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right hs
  intro i
  fin_cases i
  · show c 0 = 0
    linarith
  · exact e1
  · show c 2 = 0
    linarith

/-! ### Seifert surfaces pushed into the ball -/

/-- A Seifert surface of a knot of the three-sphere, pushed into the ball, is a slice surface of
the same genus.  So a knot that has a Seifert surface has a slice surface whose genus is the
genus of the knot, and its slice genus is at most its genus. -/
theorem sliceGenus_le_genus_of_isSeifertSurface
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : IsSeifertSurface K F) :
    (∃ S, IsSliceSurface K S (genus K)) ∧ sliceGenus K ≤ genus K := by
  obtain ⟨F', hF', hg'⟩ := exists_isSeifertSurface_genus hF
  exact ⟨hF'.exists_isSliceSurface hg', sliceGenus_le_genus ⟨F, hF⟩⟩

/-- **The slice genus is attained, and it is at most the genus.**  Every knot of the
three-sphere has a Seifert surface, and this surface pushed into the ball is a slice surface.  So
every knot has a slice surface whose genus is its slice genus (the value `0` that the definition
gives to a knot without slice surface is never used), and the slice genus of every knot is at
most its genus. -/
theorem exists_isSliceSurface_sliceGenus_and_le_genus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ S, IsSliceSurface K S (sliceGenus K)) ∧ sliceGenus K ≤ genus K := by
  obtain ⟨S, g, h⟩ := exists_isSliceSurface K
  obtain ⟨S', h', -⟩ := exists_isSliceSurface_sliceGenus h
  exact ⟨⟨S', h'⟩, sliceGenus_le_genus (exists_isSeifertSurface_sphere K)⟩

/-- Not every slice surface realises the slice genus.  The unknot of the three-sphere also bounds
a slice surface of genus one, a torus with one hole in the sphere pushed into the ball, while its
slice genus is zero. -/
theorem exists_isSliceSurface_unknot_genus_one :
    (∃ S, IsSliceSurface unknot.toSphere S 1) ∧ sliceGenus unknot.toSphere < 1 :=
  ⟨isSeifertSurface_unknot_toSphere_handleSurface.exists_isSliceSurface
      isOfType_stereoInv_image_handleSurface,
    by rw [isSliceSurface_flatDisc.2]; exact Nat.zero_lt_one⟩

/-- The genus of a slice surface is determined by the surface: a slice surface of genus `g` of a
knot is a slice surface of genus the slice genus of the knot only if `g` is the slice genus. -/
theorem isSliceSurface_sliceGenus_iff (h : IsSliceSurface K S g) :
    IsSliceSurface K S (sliceGenus K) ↔ g = sliceGenus K :=
  ⟨fun h' => h.2.2.genus_eq_of_isOfType h'.2.2, fun e => e ▸ h⟩

/-- **The trefoil bounds a slice surface of genus one.**  The closed Milnor fibres of the trefoil
`T(3, 2)` of the three-sphere are Seifert surfaces of genus one, the genus of the trefoil.  A
fibre pushed into the ball is a slice surface of genus one, so the slice genus of `T(3, 2)`, and
of `T(2, 3)`, is at most one. -/
theorem sliceGenus_torusKnot_three_two_le (h : Int.gcd 3 2 = 1) (h' : Int.gcd 2 3 = 1) :
    (∃ S, IsSliceSurface (torusKnot 3 2 h) S 1) ∧ sliceGenus (torusKnot 3 2 h) ≤ 1 ∧
      sliceGenus (torusKnot 2 3 h') ≤ 1 := by
  have hs := sliceGenus_le_genus_of_isSeifertSurface
    (TrefoilFibre.isSeifertSurface_closedFibre h 1)
  rw [TrefoilFibre.genus_torusKnot_three_two h] at hs
  exact ⟨hs.1, hs.2, (sliceGenus_torusKnot_swap 2 3 h' h).trans_le hs.2⟩

/-- **The trefoil is not slice.**  The slice genus of the torus knot `T(2, 3)` is one: it bounds
no slice disc, although it bounds a slice surface of genus one. -/
theorem sliceGenus_trefoil_eq_one (h : Int.gcd 2 3 = 1) :
    sliceGenus (torusKnot 2 3 h) = 1 ∧ ¬ ∃ S, IsSliceSurface (torusKnot 2 3 h) S 0 :=
  ⟨sliceGenus_torusKnot_two_three h, fun ⟨_, hS⟩ => by
    have h0 := sliceGenus_le_of_isSliceSurface hS
    rw [sliceGenus_torusKnot_two_three h] at h0
    omega⟩

/-! ### Knots that bound a disc in the ball -/

/-- A knot of the three-sphere that is concordant to the unknot bounds a slice surface of genus
zero, the annulus of a concordance capped with the flat disc, so its slice genus is zero. -/
theorem sliceGenus_eq_zero_of_concordant (h : Concordant K unknot.toSphere) :
    (∃ S, IsSliceSurface K S 0) ∧ sliceGenus K = 0 :=
  ⟨h.exists_isSliceSurface, h.sliceGenus_eq_zero⟩

/-- **A knot that is not trivial and has slice genus zero.**  The folded trefoil is the knot of
`ℝ³` whose points `(u, y, z)` are those for which `(x₀ - u², y, z)` lies on the left trefoil,
where `x₀ = 21894742 / 9765625`: two copies of the arc `x ≤ x₀` of the trefoil, mirror images of
each other in the plane `u = 0`.  Seen in the three-sphere, it bounds a slice surface of genus
zero, the disc swept by one of the copies when it is rotated about the plane through the fourth
dimension, so its slice genus is zero.  But it is not isotopic to the unknot, and it bounds no
disc in the three-sphere: it has no Seifert surface of genus zero. -/
theorem sliceGenus_foldedTrefoil :
    foldedTrefoil.carrier =
        {p | !₂[21894742 / 9765625 - p 0 ^ 2, p 1, p 2] ∈ leftTrefoil.carrier} ∧
      (∃ S, IsSliceSurface foldedTrefoil.toSphere S 0) ∧
      sliceGenus foldedTrefoil.toSphere = 0 ∧
      ¬ foldedTrefoil.toSphere.IsotopicB unknot.toSphere ∧
      ¬ ∃ G, IsSeifertSurface foldedTrefoil.toSphere G ∧ Surface.IsOfType G 0 1 0 :=
  ⟨carrier_foldedTrefoil_eq_preimage, ⟨_, isSliceSurface_foldedTrefoil⟩,
    Nat.le_zero.1 (sliceGenus_le_of_isSliceSurface isSliceSurface_foldedTrefoil),
    not_isotopic_foldedTrefoil_toSphere_unknot, not_isSeifertSurface_foldedTrefoil_toSphere_disc⟩

/-- The slice genus can be less than the genus: the slice genus of the folded trefoil of the
three-sphere, which is zero, is less than its genus. -/
theorem sliceGenus_foldedTrefoil_lt_genus :
    sliceGenus foldedTrefoil.toSphere < genus foldedTrefoil.toSphere := by
  obtain ⟨G, hG⟩ := exists_isSeifertSurface_sphere foldedTrefoil.toSphere
  rw [sliceGenus_foldedTrefoil.2.2.1]
  by_contra h0
  obtain ⟨G', hG', hg'⟩ := exists_isSeifertSurface_genus hG
  rw [Nat.eq_zero_of_not_pos h0] at hg'
  exact not_isSeifertSurface_foldedTrefoil_toSphere_disc ⟨G', hG', hg'⟩

/-- **The sum of a knot with its reversed mirror image is slice.**  Every connected sum of a knot
of `ℝ³` with its reversed mirror image bounds, in the three-sphere, a slice surface of genus
zero: such a sum can be placed symmetrically in a plane that it crosses twice, and one half of
it, rotated about the plane through the fourth dimension, sweeps a disc.  So its slice genus is
zero. -/
theorem sliceGenus_eq_zero_of_isConnectedSum_mirror_reverse
    {k J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum k k.mirror.reverse J) :
    (∃ S, IsSliceSurface J.toSphere S 0) ∧ sliceGenus J.toSphere = 0 :=
  ⟨h.exists_isSliceSurface_of_mirror_reverse, h.sliceGenus_eq_zero_of_mirror_reverse⟩

/-- **The square knot is slice.**  The left and the right trefoil have connected sums, the square
knots; the right trefoil is the mirror image of the left trefoil, and it is isotopic to its
reverse.  Every square knot has slice genus zero, although it is not isotopic to the unknot. -/
theorem sliceGenus_squareKnot :
    (∃ J, IsConnectedSum leftTrefoil rightTrefoil J) ∧
      ∀ J, IsConnectedSum leftTrefoil rightTrefoil J →
        sliceGenus J.toSphere = 0 ∧ ¬ J.toSphere.IsotopicB unknot.toSphere := by
  refine ⟨exists_isConnectedSum leftTrefoil rightTrefoil, fun J h => ⟨?_, fun hi => ?_⟩⟩
  · exact (h.congr (Link.IsotopicB.refl _) rightTrefoil_isotopic_reverse
      (Link.IsotopicB.refl _)).sliceGenus_eq_zero_of_mirror_reverse
  · exact h.not_isotopic_unknot_of_leftTrefoil (Link.isotopic_toSphere_iff.1 hi)

end Knot
