import Canon.AlgebraicTopology.InstantonFloer.Cube.Resolution
import Canon.Knot.Complement
import Canon.Knot.SaddleCobordism.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.InstantonFloer.CubeExample.Morse
import Canon.Lemmas.InstantonFloer.CubeExample.Orbifold
import Canon.Lemmas.InstantonFloer.CubeExample.Sphere
import Canon.Lemmas.Knot.CubeOfResolutions.Model
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Corner
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Handedness
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Circle
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Singular
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Tests for the cube of resolutions and its edge cobordisms

* The `ℓ¹` norm: values and the laws of a norm.
* Cubes: the conditions are those of `Knot.IsCubeOfResolutions`; the links agree outside the
  balls, meet the balls in arcs isotopic to the pictures, are different at different vertices;
  `linkAt` has period `3`; the turn about any corner lowers the index and the quarter turns have
  the signs of the source; the model cube in the 3-sphere; a family with two equal links is not
  a cube.
* Saddles: the model saddles in the 3-sphere; an edge cobordism has the ends `K_v`, `K_u`,
  is `Knot.IsEdgeCobordism`, is the product for `v = u` and outside the saddles, is no product
  when there is a saddle; empty pieces are no saddles.
* Metrics: the completed surface has the cylindrical ends; the circle in `ℝ³` with no ball has a
  completed metric and coherent metrics; the end metrics agree outside the changing balls and are
  no zero forms; coherent metrics have period `3`; a
  saddle cobordism with its metric gives a completed edge.
* A cube with one ball, first in `ℝ³`, then in the 3-sphere, a closed manifold: its three saddle
  cobordisms with metrics, completed edges whose ends have cone angle `π`, coherent metrics with
  collars and with the dependence on residues on real edges, completed metrics with orbifold
  charts, which fold along the completed surface.
* The metric of a vertex tells its link, so the two ends of a saddle and the metrics of two
  different vertices differ, and the product metric over the link of a vertex is that of no edge.
* For a closed `M` the data over the compact slab `[0, 1] × M` have the ends, the cone angle along
  the surface, the collars and the product of the source, and they determine the continuation.
-/

namespace InstantonFloer.L1NormTests

/-- A computed value: `|(3, -4)|₁ = 7`. -/
theorem l1Norm_three_neg_four : l1Norm ![3, -4] = 7 := by decide

/-- The `ℓ¹` norm of `(1, 1)` is `2`, not the sup norm `1`. -/
theorem l1Norm_one_one : l1Norm ![1, 1] = 2 := by decide

/-- The sup norm of `(1, 1)` is `1`, so the two norms differ. -/
theorem norm_one_one : ‖(![1, 1] : Fin 2 → ℤ)‖ = 1 := by
  rw [Pi.norm_def]
  simp [Fin.univ_succ]

/-- The zero vector has `ℓ¹` norm zero. -/
theorem l1Norm_zero (N : ℕ) : l1Norm (0 : Fin N → ℤ) = 0 := by
  simp [l1Norm]

/-- The `ℓ¹` norm is nonnegative. -/
theorem l1Norm_nonneg {N : ℕ} (v : Fin N → ℤ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun i _ => abs_nonneg (v i)

/-- The `ℓ¹` norm vanishes only at the zero vector. -/
theorem l1Norm_eq_zero_iff {N : ℕ} (v : Fin N → ℤ) : l1Norm v = 0 ↔ v = 0 := by
  unfold l1Norm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (v i)]
  constructor
  · intro h
    funext i
    exact abs_eq_zero.mp (h i (Finset.mem_univ i))
  · rintro rfl i -
    simp

/-- The triangle inequality. -/
theorem l1Norm_add_le {N : ℕ} (u v : Fin N → ℤ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)

/-- Homogeneity: `|c • v|₁ = |c| * |v|₁`. -/
theorem l1Norm_smul {N : ℕ} (c : ℤ) (v : Fin N → ℤ) : l1Norm (c • v) = |c| * l1Norm v := by
  unfold l1Norm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [abs_mul]

/-- The norm is invariant under `v ↦ -v`. -/
theorem l1Norm_neg {N : ℕ} (v : Fin N → ℤ) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm]

/-- A standard basis vector has `ℓ¹` norm `1`. -/
theorem l1Norm_single {N : ℕ} (i : Fin N) : l1Norm (Pi.single i 1) = 1 := by
  unfold l1Norm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Every coordinate is bounded by the `ℓ¹` norm, so the sup norm is at most the `ℓ¹` norm. -/
theorem abs_apply_le_l1Norm {N : ℕ} (v : Fin N → ℤ) (i : Fin N) : |v i| ≤ l1Norm v :=
  Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

/-- The sup norm is at most the `ℓ¹` norm. -/
theorem norm_le_l1Norm {N : ℕ} (v : Fin N → ℤ) : ‖v‖ ≤ (l1Norm v : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by exact_mod_cast l1Norm_nonneg v)]
  intro i
  rw [Int.norm_eq_abs]
  exact_mod_cast abs_apply_le_l1Norm v i

/-- The `ℓ¹` norm is at most `N` times the sup norm. -/
theorem l1Norm_le_mul_norm {N : ℕ} (v : Fin N → ℤ) : (l1Norm v : ℝ) ≤ N * ‖v‖ := by
  unfold l1Norm
  push_cast
  calc ∑ i : Fin N, |(v i : ℝ)| ≤ ∑ _i : Fin N, ‖v‖ :=
        Finset.sum_le_sum fun i _ => by
          have h := norm_le_pi_norm v i
          rwa [Int.norm_eq_abs] at h
    _ = N * ‖v‖ := by simp

/-- For `u ≤ v` in the product order, `|v - u|₁` is the sum of the coordinate differences. -/
theorem l1Norm_sub_of_le {N : ℕ} {u v : Fin N → ℤ} (h : u ≤ v) :
    l1Norm (v - u) = ∑ i, (v i - u i) :=
  Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr (h i))

end InstantonFloer.L1NormTests

namespace InstantonFloer.CubeResolutionTests

open Set Metric
open scoped Manifold ContDiff

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)} {N : ℕ}

/-! ### Cubes -/

/-- **The two forms of the notion.**  Links are the links of a cube of resolutions with named
balls exactly when they are a cube of resolutions in the sense of `Knot.IsCubeOfResolutions`. -/
theorem isCubeOfResolutions_iff {n : (Fin N → ZMod 3) → ℕ}
    (K : ∀ v, Knot.Link (𝓡 3) M.carrier (n v)) :
    Knot.IsCubeOfResolutions M.orientation K ↔
      ∃ C : CubeOfResolutions M N, ∀ v, C.link v = (K v).carrier := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := Knot.SaddleCobordismSanity.isCubeOfResolutions_iff.1 h
    exact ⟨⟨fun v => (K v).carrier, φ, n, K, fun _ => rfl, hφ⟩, fun _ => rfl⟩
  · rintro ⟨C, hC⟩
    obtain ⟨n', K', hK', hφ, hd, ⟨T, hT, hI⟩, ho⟩ := C.isCube
    refine ⟨C.ball, T, hφ, hd, hT, fun v i => ?_, fun v w => ?_⟩
    · rw [← hC, ← hK', hI]
    · rw [← hC, ← hC, ← hK', ← hK']
      exact ho v w

/-- The balls are oriented coordinate balls and no two of the closed balls meet. -/
theorem balls (C : CubeOfResolutions M N) :
    (∀ i, Skein.IsOrientedBall M.orientation (C.ball i)) ∧
      Pairwise fun i j =>
        Disjoint (C.ball i '' closedBall 0 1) (C.ball j '' closedBall 0 1) := by
  obtain ⟨n, K, -, hφ, hd, -⟩ := C.isCube
  exact ⟨hφ, hd⟩

/-- Outside the balls all the links are one set. -/
theorem link_diff (C : CubeOfResolutions M N) (v w : Fin N → ℤ) :
    C.linkAt v \ ⋃ i, C.ball i '' closedBall 0 1 =
      C.linkAt w \ ⋃ i, C.ball i '' closedBall 0 1 := by
  obtain ⟨n, K, hK, -, -, -, ho⟩ := C.isCube
  rw [CubeOfResolutions.linkAt, CubeOfResolutions.linkAt, ← hK, ← hK]
  exact ho _ _

/-- In the ball `Bᵢ` the link `K_v` is a pair of arcs isotopic to the picture with the number
`v i` modulo `3`. -/
theorem link_inter (C : CubeOfResolutions M N) (v : Fin N → ℤ) (i : Fin N) :
    ∃ T, Knot.IsBallIsotopic (Knot.skeinPicture (v i : ZMod 3)) T ∧
      C.linkAt v ∩ C.ball i '' closedBall 0 1 = C.ball i '' T := by
  obtain ⟨n, K, hK, -, -, ⟨T, hT, hI⟩, -⟩ := C.isCube
  exact ⟨T i _, hT i _, by rw [CubeOfResolutions.linkAt, ← hK, hI]⟩

/-- A third of a turn about the vertex `v₀` carries the picture `j` to the picture `j - 1`. -/
theorem thirdTurn_picture (j : ZMod 3) :
    Knot.thirdTurn '' Knot.skeinPicture j = Knot.skeinPicture (j - 1) :=
  Knot.image_thirdTurn_skeinPicture j

/-- **The cyclic order.**  Let `R` be the third of a turn that is right-handed for the axis from
the corner `vⱼ` to the centre, `p ↦ cos θ • p + sin θ • (u × p) + (1 - cos θ) ⟪u, p⟫ • u` with
`θ = 2π/3` and `u = -vⱼ`.  In every ball it carries the picture of the link `K_v` to that of the
link whose coordinate at the ball is smaller by `1`. -/
theorem corner_turn (C : CubeOfResolutions M N) (v : Fin N → ℤ) (i : Fin N) (j : Fin 4)
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : ∀ p, R p =
      Real.cos (2 * Real.pi / 3) • p +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp (-Knot.tetraVertex j)) (WithLp.ofLp p)) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-Knot.tetraVertex j) p) •
          -Knot.tetraVertex j) :
    ∃ T, Knot.IsBallIsotopic (R '' Knot.skeinPicture (v i : ZMod 3)) T ∧
      C.linkAt (Function.update v i (v i - 1)) ∩ C.ball i '' closedBall 0 1 = C.ball i '' T := by
  obtain ⟨T, hT, hI⟩ := link_inter C (Function.update v i (v i - 1)) i
  refine ⟨T, ?_, hI⟩
  rw [Knot.image_skeinPicture_of_rotation j R hR]
  rwa [Function.update_self, Int.cast_sub, Int.cast_one] at hT

/-- **The quarter turns.**  For a coordinate `2` the arcs in the ball are isotopic to the edges
`v₀v₁`, `v₂v₃`, for `1` to `v₀v₃`, `v₁v₂`, for `0` to `v₀v₂`, `v₃v₁`; the twisted rectangle
between the first two makes a right-handed quarter turn, that between the last two a left-handed
one. -/
theorem quarter_turns (C : CubeOfResolutions M N) (v : Fin N → ℤ) (i : Fin N) :
    ((v i : ZMod 3) = 2 → ∃ T, Knot.IsBallIsotopic
        (segment ℝ (Knot.tetraVertex 0) (Knot.tetraVertex 1) ∪
          segment ℝ (Knot.tetraVertex 2) (Knot.tetraVertex 3)) T ∧
        C.linkAt v ∩ C.ball i '' closedBall 0 1 = C.ball i '' T) ∧
      ((v i : ZMod 3) = 1 → ∃ T, Knot.IsBallIsotopic
        (segment ℝ (Knot.tetraVertex 0) (Knot.tetraVertex 3) ∪
          segment ℝ (Knot.tetraVertex 1) (Knot.tetraVertex 2)) T ∧
        C.linkAt v ∩ C.ball i '' closedBall 0 1 = C.ball i '' T) ∧
      ((v i : ZMod 3) = 0 → ∃ T, Knot.IsBallIsotopic
        (segment ℝ (Knot.tetraVertex 0) (Knot.tetraVertex 2) ∪
          segment ℝ (Knot.tetraVertex 3) (Knot.tetraVertex 1)) T ∧
        C.linkAt v ∩ C.ball i '' closedBall 0 1 = C.ball i '' T) ∧
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![Knot.tetraVertex 3 - Knot.tetraVertex 0, Knot.tetraVertex 2 - Knot.tetraVertex 1,
          midpoint ℝ (Knot.tetraVertex 1) (Knot.tetraVertex 2) -
            midpoint ℝ (Knot.tetraVertex 0) (Knot.tetraVertex 3)] ∧
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![Knot.tetraVertex 3 - Knot.tetraVertex 0, Knot.tetraVertex 1 - Knot.tetraVertex 2,
            midpoint ℝ (Knot.tetraVertex 2) (Knot.tetraVertex 1) -
              midpoint ℝ (Knot.tetraVertex 0) (Knot.tetraVertex 3)] < 0 := by
  obtain ⟨T, hT, hI⟩ := link_inter C v i
  refine ⟨fun h => ⟨T, ?_, hI⟩, fun h => ⟨T, ?_, hI⟩, fun h => ⟨T, ?_, hI⟩,
    Knot.det_tetraVertex_quarterTurn_pos.1, Knot.det_tetraVertex_quarterTurn_neg.1⟩
  · rw [h] at hT
    exact hT
  · rw [h, show Knot.skeinPicture 1 = Knot.thirdTurn '' Knot.tetraEdgePair from rfl,
      Knot.image_thirdTurn_tetraEdgePair] at hT
    exact hT
  · rw [h, show Knot.skeinPicture 0 = Knot.thirdTurn '' (Knot.thirdTurn '' Knot.tetraEdgePair)
      from rfl, Knot.image_thirdTurn_image_thirdTurn_tetraEdgePair] at hT
    exact hT

/-- Links at different vertices of `(ℤ/3)^N` are different sets. -/
theorem link_injective (C : CubeOfResolutions M N) : Function.Injective C.link := by
  obtain ⟨n, K, hK, h⟩ := C.isCube
  intro v w e
  by_contra hne
  refine (Knot.SaddleCobordismSanity.isCubeOfResolutions_iff.2 ⟨C.ball, h⟩).carrier_ne hne ?_
  rw [hK, hK, e]

/-- `linkAt` has period `3` in every coordinate and is `link` on `{0, 1, 2}^N`. -/
theorem linkAt_periodic (C : CubeOfResolutions M N) (v k : Fin N → ℤ) (w : Fin N → Fin 3) :
    C.linkAt (fun i => v i + 3 * k i) = C.linkAt v ∧
      C.linkAt (fun i => ((w i : ℕ) : ℤ)) = C.link fun i => ((w i : ℕ) : ZMod 3) := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  constructor <;> simp [CubeOfResolutions.linkAt, h3]

/-- The points of `ℤ^N` with the same link are those congruent modulo `3`. -/
theorem linkAt_eq_iff (C : CubeOfResolutions M N) (v w : Fin N → ℤ) :
    C.linkAt v = C.linkAt w ↔ ∀ i, (v i : ZMod 3) = (w i : ZMod 3) :=
  ⟨fun h i => congrFun (link_injective C h) i, fun h => congrArg C.link (funext h)⟩

/-- The model links in the 3-sphere. -/
noncomputable abbrev sphereLink (v : Fin 1 → ZMod 3) :=
  (Knot.Link.ofTriple Knot.tetraLinkZero Knot.tetraLinkOne Knot.tetraLinkTwo (v 0)).toSphere

/-- **Example.**  The model cube in the 3-sphere. -/
noncomputable def sphereCube : CubeOfResolutions CubeExample.threeSphere 1 where
  link v := (sphereLink v).carrier
  ball _ x := Knot.stereoInv x
  isCube := ⟨_, sphereLink, fun _ => rfl,
    (Knot.SaddleCobordismSanity.isEdgeCobordism_tetra_toSphere 2).1⟩

/-- In the example `K_5` is the two-component link with the index `2` and `K_{-3}` the knot with
the index `0`, and they differ. -/
theorem sphereCube_linkAt :
    sphereCube.linkAt (fun _ => 5) = Knot.tetraLinkTwo.toSphere.carrier ∧
      sphereCube.linkAt (fun _ => -3) = Knot.tetraLinkZero.toSphere.carrier ∧
        sphereCube.linkAt (fun _ => 5) ≠ sphereCube.linkAt (fun _ => -3) := by
  have h5 : ((5 : ℤ) : ZMod 3) = 2 := rfl
  have h3 : ((-3 : ℤ) : ZMod 3) = 0 := rfl
  refine ⟨?_, ?_, fun e => ?_⟩
  · show (sphereLink fun _ => ((5 : ℤ) : ZMod 3)).carrier = _
    rw [h5]
    rfl
  · show (sphereLink fun _ => ((-3 : ℤ) : ZMod 3)).carrier = _
    rw [h3]
    rfl
  · have := (linkAt_eq_iff sphereCube _ _).1 e 0
    revert this
    decide

/-- What fails: a family with the same link at two vertices is not the family of a cube. -/
theorem not_cube_of_eq (C : CubeOfResolutions M N) {L : (Fin N → ZMod 3) → Set M.carrier}
    {v w : Fin N → ZMod 3} (hne : v ≠ w) (he : L v = L w) : C.link ≠ L := fun h =>
  hne (link_injective C (by rw [h, he]))

/-- The orientation of a closed connected 3-manifold is the standard one of `ℝ³`, in the
preferred chart, exactly at the points of sign `1`. -/
theorem tangentOrientation_apply (X : OrientedThreeManifold) (y : X.Y) :
    X.tangentOrientation.toFun y =
      if 0 < ((X.orientation.sign y : ℤ) : ℝ) then
        (show Orientation ℝ (EuclideanSpace ℝ (Fin 3))
            (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) from
          (Manifold.Orientation.euclidean 3).toFun (0 : (EuclideanSpace ℝ (Fin 3))))
      else -(show Orientation ℝ (EuclideanSpace ℝ (Fin 3))
            (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) from
          (Manifold.Orientation.euclidean 3).toFun (0 : (EuclideanSpace ℝ (Fin 3)))) :=
  (Manifold.Orientation.exists_of_sign _ _ X.eventually_sign_mul_det_pos).choose_spec y

/-! ### Saddles -/

variable {C : CubeOfResolutions M N} (D : CubeSaddleData C)

/-- On the edges of the cube a coordinate of `v` is the one of `u` or the next one, modulo `3`
as in `ℤ`. -/
theorem residue_edge {v u : Fin N → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1) (i : Fin N) :
    ((v i : ZMod 3) = u i ∨ (v i : ZMod 3) = u i + 1) ∧
      ((v i : ZMod 3) = u i + 1 ↔ v i = u i + 1) := by
  rcases h i with e | e <;> rw [e]
  · exact ⟨Or.inl rfl, by simp⟩
  · exact ⟨Or.inr (by push_cast; rfl), by simp⟩

/-- **The edge cobordism is an edge cobordism** in the sense of `Knot.IsEdgeCobordism`, for
parametrizations of the links, with the height last. -/
theorem isEdgeCobordism_edgeSurface {v u : Fin N → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1) :
    ∃ (n : (Fin N → ZMod 3) → ℕ) (K : ∀ w, Knot.Link (𝓡 3) M.carrier (n w)),
      (∀ w, (K w).carrier = C.link w) ∧
        Knot.IsEdgeCobordism M.orientation K C.ball (fun i => (v i : ZMod 3))
          (fun i => (u i : ZMod 3)) (Prod.swap ⁻¹' D.edgeSurface v u) :=
  D.isEdge _ _ fun i => (residue_edge h i).1

/-- The edge cobordism runs from `K_v` at the time `0` to `K_u` at the time `1`. -/
theorem edgeSurface_ends {v u : Fin N → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1) :
    {y | (0, y) ∈ D.edgeSurface v u} = C.linkAt v ∧
      {y | (1, y) ∈ D.edgeSurface v u} = C.linkAt u := by
  obtain ⟨n, K, hK, hE⟩ := isEdgeCobordism_edgeSurface D h
  exact ⟨hE.2.2.1.trans (hK _), hE.2.2.2.1.trans (hK _)⟩

/-- The edge cobordism lies over the times `[0, 1]` and is a smooth surface there. -/
theorem edgeSurface_smooth {v u : Fin N → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1) :
    D.edgeSurface v u ⊆ Icc 0 1 ×ˢ univ ∧
      Knot.IsSlabSurface (𝓡 3) (Prod.swap ⁻¹' D.edgeSurface v u) := by
  obtain ⟨n, K, -, hE⟩ := isEdgeCobordism_edgeSurface D h
  refine ⟨?_, hE.2.2.2.2.2.2⟩
  rintro ⟨t, y⟩ hy
  exact ⟨(Knot.SaddleCobordismSanity.subset_Icc hE (show (y, t) ∈ _ from hy)).2, mem_univ _⟩

/-- `S_vv` is the product `[0, 1] × K_v`. -/
theorem edgeSurface_self (v : Fin N → ℤ) :
    D.edgeSurface v v = Icc 0 1 ×ˢ C.linkAt v := by
  ext ⟨t, y⟩
  simp [CubeSaddleData.edgeSurface, CubeOfResolutions.pieceSurface, CubeOfResolutions.linkAt]

/-- Outside the balls of the saddles the edge cobordism is the product of `K_v`. -/
theorem edgeSurface_outside {v u : Fin N → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1) {t : ℝ}
    {y : M.carrier} (hy : ∀ i, v i = u i + 1 → y ∉ C.ball i '' closedBall 0 1) :
    (t, y) ∈ D.edgeSurface v u ↔ t ∈ Icc 0 1 ∧ y ∈ C.linkAt v := by
  obtain ⟨n, K, hK, hE⟩ := isEdgeCobordism_edgeSurface D h
  have hy' : y ∉ ⋃ i ∈ {i | (v i : ZMod 3) = u i + 1}, C.ball i '' closedBall 0 1 := by
    simp only [mem_iUnion, mem_ofPred_eq, not_exists]
    exact fun i hi => hy i ((residue_edge h i).2.1 hi)
  have e := Set.ext_iff.1 hE.2.2.2.2.1 (y, t)
  simp only [mem_sdiff, mem_prod, mem_preimage, Prod.swap_prod_mk, mem_univ, and_true, hy',
    not_false_eq_true, hK] at e
  exact e.trans and_comm

/-- What fails: with a saddle the edge cobordism is not the product of `K_v`. -/
theorem edgeSurface_ne_product {v u : Fin N → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1) {i : Fin N}
    (hi : v i = u i + 1) : D.edgeSurface v u ≠ Icc 0 1 ×ˢ C.linkAt v := fun e => by
  obtain ⟨h0, h1⟩ := edgeSurface_ends D h
  have h2 : {y | ((1 : ℝ), y) ∈ D.edgeSurface v u} = C.linkAt v := by
    rw [e]
    ext y
    simp
  have h3 := (linkAt_eq_iff C v u).1 (h2.symm.trans h1) i
  rw [hi] at h3
  simp at h3

/-- **Example.**  The squeezed model saddles in the 3-sphere. -/
noncomputable def sphereSaddle : CubeSaddleData sphereCube where
  piece _ j := Prod.map Knot.saddleSqueeze id '' Knot.saddlePicture j
  isEdge v u h := by
    refine ⟨_, sphereLink, fun _ => rfl, ?_⟩
    have hE := (Knot.SaddleCobordismSanity.isEdgeCobordism_tetra_toSphere (v 0))
    rcases h 0 with e | e
    · obtain rfl : v = u := funext fun i => by rw [Subsingleton.elim i 0, e]
      refine Knot.SaddleCobordismSanity.isEdgeCobordism_self_iff.2 ⟨hE.1, ?_⟩
      ext ⟨y, t⟩
      simp [CubeOfResolutions.pieceSurface, sphereCube]
    · have hv : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have hu : u = fun _ => v 0 - 1 := funext fun i => by
        rw [Subsingleton.elim i 0, e, add_sub_cancel_right]
      have hU : (⋃ i ∈ {i : Fin 1 | v i = u i + 1}, sphereCube.ball i '' closedBall 0 1) =
          Knot.stereoInv '' closedBall 0 1 := by
        ext y
        simp [sphereCube, e]
      have hV : ∀ A : Fin 1 → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ),
          (⋃ i ∈ {i : Fin 1 | v i = u i + 1}, A i) = A 0 := by
        intro A
        ext y
        simp [e]
      have hS : sphereCube.pieceSurface
          (fun _ j => Prod.map Knot.saddleSqueeze id '' Knot.saddlePicture j) v u =
            Prod.map Knot.stereoInv id '' Knot.tetraSaddle (v 0) := by
        conv_rhs => rw [← sdiff_union_inter (Knot.tetraSaddle (v 0)) (closedBall 0 1 ×ˢ univ),
          Knot.SaddleCobordismSanity.tetra_diff, Knot.SaddleCobordismSanity.tetra_inter,
          image_union, prodMap_image_prod, image_id, image_sdiff Knot.stereoInv_injective]
        rw [CubeOfResolutions.pieceSurface, hU, hV]
        congr 2
        show (sphereLink v).carrier \ _ = _
        rw [Knot.Link.carrier_eq_image_of_apply_eq (g := Knot.stereoInv) fun _ _ => rfl,
          ← image_sdiff Knot.stereoInv_injective, Knot.SaddleCobordismSanity.carrier_ofTriple_tetra,
          Knot.image_ballSqueeze_union_diff
            (Knot.SaddleCobordismSanity.skeinPicture_subset_closedBall _),
          image_sdiff Knot.stereoInv_injective]
      rw [hS, hv, hu]
      exact hE

/-- In the example the centre of the ball lies on the saddle at the time `1/2`. -/
theorem sphereSaddle_centre :
    ((1 / 2 : ℝ), Knot.stereoInv 0) ∈ sphereSaddle.edgeSurface (fun _ => 2) (fun _ => 1) := by
  refine Or.inr (mem_iUnion₂.2 ⟨0, ?_, ((0 : (EuclideanSpace ℝ (Fin 3))), (1 / 2 : ℝ)), ?_, rfl⟩)
  · show ((2 : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) + 1
    rfl
  · refine ⟨_, Knot.SaddleCobordismSanity.zero_half_mem_saddlePicture _, Prod.ext ?_ rfl⟩
    show Knot.saddleSqueeze 0 = 0
    simp [Knot.saddleSqueeze_apply]

/-- What fails: no saddle is empty. -/
theorem piece_ne_empty (i : Fin N) : D.piece i 1 ≠ ∅ := by
  intro h0
  obtain ⟨n, K, -, hE⟩ := D.isEdge (Function.update 0 i 1) 0 fun k => by
    rcases eq_or_ne k i with rfl | hk
    · exact Or.inr (by simp)
    · exact Or.inl (Function.update_of_ne hk _ _)
  have hi : Function.update (0 : Fin N → ZMod 3) i 1 i = (0 : Fin N → ZMod 3) i + 1 := by simp
  obtain ⟨H, -, -, e⟩ := hE.2.2.2.2.2.1 i hi
  have hm : Prod.map (C.ball i) id (H ((0 : (EuclideanSpace ℝ (Fin 3))), (1 / 2 : ℝ))) ∈
      C.pieceSurface D.piece (Function.update 0 i 1) 0 ∩ (C.ball i '' closedBall 0 1) ×ˢ univ := by
    rw [e]
    exact mem_image_of_mem _ (mem_image_of_mem _
      (Knot.SaddleCobordismSanity.zero_half_mem_saddlePicture _))
  rcases hm.1 with ⟨hne, -⟩ | hA
  · exact hne.2 (mem_iUnion₂.2 ⟨i, hi, hm.2.1⟩)
  · obtain ⟨k, hk, q, hq, hqe⟩ := mem_iUnion₂.1 hA
    rcases eq_or_ne k i with rfl | hki
    · rw [hi] at hq
      simp [h0] at hq
    · rw [mem_ofPred_eq, Function.update_of_ne hki] at hk
      simp at hk

/-- Saddles exist: some cube with one ball has them. -/
theorem exists_saddleData :
    ∃ (X : Manifold.OrientedManifold.{0} (𝓡 3)) (C : CubeOfResolutions X 1),
      Nonempty (CubeSaddleData C) :=
  ⟨CubeExample.threeSphere, sphereCube, ⟨sphereSaddle⟩⟩

/-! ### Metrics -/

/-- The value of a cylindrical form. -/
theorem cylinderForm_apply (h : SliceForm M) (x : ℝ × M.carrier)
    (a b : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (show (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ from
        cylinderForm h x) a b =
      a.1 * b.1 + (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        h x.2) a.2 b.2 :=
  rfl

/-- A form is determined by its cylinder. -/
theorem eq_of_cylinderForm_eq {h h' : SliceForm M} {x : ℝ × M.carrier}
    (e : cylinderForm h x = cylinderForm h' x) : h x.2 = h' x.2 := by
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  have e' := congrArg (fun T : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ => T (0, a) (0, b)) e
  have e1 := cylinderForm_apply h x (0, a) (0, b)
  have e2 := cylinderForm_apply h' x (0, a) (0, b)
  simp only [zero_mul, zero_add] at e1 e2
  exact e1.symm.trans (e'.trans e2)

/-- The completed surface is the edge cobordism over `[0, 1]`, `K_v` before and `K_u` after. -/
theorem completion_slices {v u : Fin N → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1) (t : ℝ)
    (y : M.carrier) :
    (t, y) ∈ cylindricalCompletion (D.edgeSurface v u) (C.linkAt v) (C.linkAt u) ↔
      (t ≤ 0 ∧ y ∈ C.linkAt v) ∨ (0 < t ∧ t < 1 ∧ (t, y) ∈ D.edgeSurface v u) ∨
        (1 ≤ t ∧ y ∈ C.linkAt u) := by
  have h0 := Set.ext_iff.1 (edgeSurface_ends D h).1 y
  have h1 := Set.ext_iff.1 (edgeSurface_ends D h).2 y
  constructor
  · rintro ((h' | h') | h')
    · exact Or.inl h'
    · obtain ⟨⟨ht0, ht1⟩, -⟩ := (edgeSurface_smooth D h).1 h'
      rcases eq_or_lt_of_le ht0 with rfl | ht0
      · exact Or.inl ⟨le_rfl, h0.1 h'⟩
      rcases eq_or_lt_of_le ht1 with rfl | ht1
      · exact Or.inr (Or.inr ⟨le_rfl, h1.1 h'⟩)
      exact Or.inr (Or.inl ⟨ht0, ht1, h'⟩)
    · exact Or.inr (Or.inr h')
  · rintro (h' | ⟨-, -, h'⟩ | h')
    · exact Or.inl (Or.inl h')
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'

/-- Euclidean 3-space as an oriented 3-manifold. -/
noncomputable abbrev euclideanSpace : Manifold.OrientedManifold.{0} (𝓡 3) where
  carrier := EuclideanSpace ℝ (Fin 3)
  orientation := Manifold.Orientation.euclidean 3

/-- The plane circle is the carrier of the standard unknot. -/
theorem carrier_unknot : Knot.unknot.carrier = Manifold.planeCircle := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
    show Manifold.circleEquation (Knot.unknotCurve s) = 0
    simp [Manifold.circleEquation, Knot.unknotCurve]
  · intro hp
    obtain ⟨θ, hθ⟩ := Manifold.exists_circleChart_zero hp
    refine mem_iUnion.2 ⟨0, θ, ?_⟩
    show Knot.unknotCurve θ = p
    rw [← hθ]
    simp [Manifold.circleChart, Knot.unknotCurve]

/-- **Example.**  The plane circle as a cube of resolutions with no ball. -/
noncomputable def circleCube : CubeOfResolutions euclideanSpace 0 where
  link _ := Manifold.planeCircle
  ball i := i.elim0
  isCube := ⟨fun _ => 1, fun _ => Knot.unknot, fun _ => carrier_unknot,
    fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩,
    fun _ _ => rfl⟩

/-- **Example.**  With no ball no saddle is needed. -/
noncomputable def circleSaddle : CubeSaddleData circleCube where
  piece i := i.elim0
  isEdge v u _ := by
    obtain rfl : v = u := Subsingleton.elim _ _
    obtain ⟨n, K, hK, hcube⟩ := circleCube.isCube
    refine ⟨n, K, hK, Knot.SaddleCobordismSanity.isEdgeCobordism_self_iff.2 ⟨hcube, ?_⟩⟩
    ext ⟨y, t⟩
    simp [CubeOfResolutions.pieceSurface, hK]

/-- The completed surface of the circle is the cylinder over it. -/
theorem circle_completion (v : Fin 0 → ℤ) :
    cylindricalCompletion (circleSaddle.edgeSurface v v) (circleCube.linkAt v)
      (circleCube.linkAt v) = univ ×ˢ Manifold.planeCircle := by
  rw [edgeSurface_self]
  ext ⟨t, y⟩
  constructor
  · rintro ((h | h) | h) <;> exact ⟨mem_univ _, h.2⟩
  · rintro ⟨-, h⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (Or.inl ⟨ht, h⟩)
    · rcases le_or_gt t 1 with ht1 | ht1
      · exact Or.inl (Or.inr ⟨⟨ht.le, ht1⟩, h⟩)
      · exact Or.inr ⟨ht1.le, h⟩

/-- **Example.**  The completion of the product cobordism of the circle, with the cylinder of a
metric of cone angle `π`. -/
noncomputable def circleCompleted : CompletedEdgeMetric circleSaddle 0 0 where
  left := Manifold.circleConeForm
  right := Manifold.circleConeForm
  metric := Manifold.circleCylinderForm
  metric_isCone := by
    rw [circle_completion]
    exact Manifold.isConeAnglePiMetric_circleCylinder
  metric_of_nonpos _ _ := rfl
  metric_of_one_le _ _ := rfl
  product_off _ _ := rfl

/-- **Example.**  Coherent metrics for the circle with no ball. -/
noncomputable def circleCoherent : CoherentMetrics circleSaddle where
  vertex _ := Manifold.circleConeForm
  vertex_isCone _ := Manifold.isConeAnglePiMetric_circle
  vertex_off _ _ _ _ := rfl
  vertex_ball _ _ i := i.elim0
  edge v u h := absurd (Subsingleton.elim u v) h.ne
  edge_ends v u h := absurd (Subsingleton.elim u v) h.ne
  edge_collar v u h := absurd (Subsingleton.elim u v) h.ne
  edge_ball v u _ _ h := absurd (Subsingleton.elim u v) h.ne

variable {D}

/-- Outside the balls with `v i ≠ u i` the two end metrics are one. -/
theorem completed_right_eq_left {v u : Fin N → ℤ} (g : CompletedEdgeMetric D v u) {y : M.carrier}
    (hy : y ∉ ⋃ i ∈ {i | v i ≠ u i}, C.ball i '' closedBall 0 1) : g.right y = g.left y :=
  eq_of_cylinderForm_eq (x := ((2 : ℝ), y))
    ((g.metric_of_one_le _ one_le_two).symm.trans (g.product_off _ hy))

/-- What fails: off the surface the completed metric is no degenerate form, so it is not the
cylinder of the form `0`. -/
theorem completed_metric_pos {v u : Fin N → ℤ} (g : CompletedEdgeMetric D v u)
    {x : ℝ × M.carrier}
    (hx : x ∉ cylindricalCompletion (D.edgeSurface v u) (C.linkAt v) (C.linkAt u))
    {a : ℝ × EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    0 < (show (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ from
      g.metric x) a a :=
  g.metric_isCone.pos x ⟨by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _, hx⟩ a ha

/-- What fails: a coherent metric of a vertex does not vanish off its link. -/
theorem coherent_vertex_ne_zero (g : CoherentMetrics D) {v : Fin N → ℤ} {y : M.carrier}
    (hy : y ∉ C.linkAt v) : g.vertex v y ≠ 0 := fun h0 => by
  obtain ⟨a, ha⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  have := (g.vertex_isCone v).pos y
    ⟨by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _, hy⟩ a ha
  rw [h0] at this
  exact lt_irrefl (0 : ℝ) this

/-- Before the time `0` the completed metric does not change in time. -/
theorem completed_metric_translate {v u : Fin N → ℤ} (g : CompletedEdgeMetric D v u) {t t' : ℝ}
    (ht : t ≤ 0) (ht' : t' ≤ 0) (y : M.carrier)
    (a b : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (show (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ from
        g.metric (t, y)) a b =
      (show (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ from
        g.metric (t', y)) a b := by
  rw [g.metric_of_nonpos _ ht, g.metric_of_nonpos _ ht']
  rfl

/-- Coherent metrics of vertices have period `3` in every coordinate. -/
theorem coherent_vertex_periodic (g : CoherentMetrics D) {v u : Fin N → ℤ}
    (h : ∀ i, (v i : ZMod 3) = u i) : g.vertex v = g.vertex u := by
  funext y
  by_cases hy : y ∈ ⋃ i, C.ball i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact g.vertex_ball v u i y hi (h i)
  · exact g.vertex_off v u y hy

/-- Coherent metrics of edges are products on the complement of the balls, of one metric. -/
theorem coherent_edge_off (g : CoherentMetrics D) {v u w : Fin N → ℤ} (h : u < v)
    (h' : ‖v - u‖ ≤ 1) {x : ℝ × M.carrier}
    (hx : x.2 ∉ ⋃ i, C.ball i '' closedBall 0 1) :
    (g.edge v u h h').metric x = cylinderForm (g.vertex w) x := by
  rw [(g.edge v u h h').product_off x fun hm => hx (iUnion₂_subset_iUnion _ _ hm),
    (g.edge_ends v u h h').1]
  unfold cylinderForm
  rw [g.vertex_off v w x.2 hx]

/-- A saddle cobordism has the two links as its ends. -/
theorem saddle_ends {C : CubeOfResolutions M 1} {i : ℤ} (S : SaddleCobordism C i) :
    {y | (0, y) ∈ S.surface} = C.linkAt (fun _ => i) ∧
      {y | (1, y) ∈ S.surface} = C.linkAt (fun _ => i - 1) ∧
        S.surface ≠ Icc 0 1 ×ˢ C.linkAt (fun _ => i) := by
  obtain ⟨n, K, hK, hE⟩ := S.isSaddle
  have h1 : {y | (1, y) ∈ S.surface} = C.linkAt (fun _ => i - 1) := hE.2.2.2.1.trans (hK _)
  refine ⟨hE.2.2.1.trans (hK _), h1, fun e => ?_⟩
  have h2 : {y | ((1 : ℝ), y) ∈ S.surface} = C.linkAt fun _ => i := by
    rw [e]
    ext y
    simp
  have h3 := (linkAt_eq_iff C _ _).1 (h2.symm.trans h1) 0
  simp only [Int.cast_sub, Int.cast_one] at h3
  exact one_ne_zero (sub_eq_self.1 h3.symm)

/-- The two end metrics of a saddle cobordism are one outside the ball. -/
theorem saddle_right_eq_left {C : CubeOfResolutions M 1} {i : ℤ} (S : SaddleCobordism C i)
    {y : M.carrier} (hy : y ∉ C.ball 0 '' closedBall 0 1) : S.right y = S.left y := by
  obtain ⟨ε, hε, h⟩ := S.collar
  exact eq_of_cylinderForm_eq (x := ((1 : ℝ), y))
    (((h _).2 (by simp [hε.le])).symm.trans (S.product_off _ hy))

/-- A saddle cobordism with its metric completes the edge `(i, i - 1)` of saddles with the same
surface. -/
noncomputable def saddle_completed {C : CubeOfResolutions M 1} {D : CubeSaddleData C} {i : ℤ}
    (S : SaddleCobordism C i) (e : D.edgeSurface (fun _ => i) (fun _ => i - 1) = S.surface) :
    CompletedEdgeMetric D (fun _ => i) (fun _ => i - 1) where
  left := S.left
  right := S.right
  metric := S.metric
  metric_isCone := by rw [e]; exact S.metric_isCone
  metric_of_nonpos x hx := by
    obtain ⟨ε, hε, h⟩ := S.collar
    exact (h x).1 (hx.trans hε.le)
  metric_of_one_le x hx := by
    obtain ⟨ε, hε, h⟩ := S.collar
    exact (h x).2 (by linarith)
  product_off x hx := S.product_off x fun hm =>
    hx (mem_iUnion₂.2 ⟨0, (show i ≠ i - 1 by omega), hm⟩)

/-- Coherent metrics of an edge of a cube with one ball are a saddle cobordism. -/
noncomputable def coherent_saddle {C : CubeOfResolutions M 1} {D : CubeSaddleData C}
    (g : CoherentMetrics D) (i : ℤ) (h : (fun _ : Fin 1 => i - 1) < fun _ => i)
    (h' : ‖(fun _ : Fin 1 => i) - fun _ => i - 1‖ ≤ 1)
    (hm : ∀ S, S = D.edgeSurface (fun _ => i) (fun _ => i - 1) → ∃ p ∈ S, p.1 = 1 / 2 ∧
      (∃ (W : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × M.carrier), IsOpen W ∧ 0 ∈ W ∧ ψ 0 = p ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ψ W ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ψ 0) ∧
        ∀ q ∈ W, ψ q ∈ S ∧ (ψ q).1 = 1 / 2 + q.1 ^ 2 - q.2 ^ 2) ∧
      ∀ x ∈ cylindricalCompletion S (C.linkAt fun _ => i) (C.linkAt fun _ => i - 1), x ≠ p →
        ∃ γ : ℝ → ℝ × M.carrier, γ 0 = x ∧
          MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) γ 0 ∧
          (∀ᶠ r in nhds 0,
            γ r ∈ cylindricalCompletion S (C.linkAt fun _ => i) (C.linkAt fun _ => i - 1)) ∧
          deriv (fun r => (γ r).1) 0 ≠ 0) : SaddleCobordism C i where
  surface := D.edgeSurface (fun _ => i) (fun _ => i - 1)
  left := g.vertex fun _ => i
  right := g.vertex fun _ => i - 1
  metric := (g.edge _ _ h h').metric
  isSaddle := by
    have he : ∀ k : Fin 1, (fun _ : Fin 1 => i) k = (fun _ : Fin 1 => i - 1) k ∨
        (fun _ : Fin 1 => i) k = (fun _ : Fin 1 => i - 1) k + 1 := fun _ => Or.inr (by simp)
    exact isEdgeCobordism_edgeSurface D he
  morse := hm _ rfl
  left_isCone := g.vertex_isCone _
  right_isCone := g.vertex_isCone _
  metric_isCone := (g.edge _ _ h h').metric_isCone
  collar := g.edge_collar _ _ h h'
  product_off x hx := by
    refine ((g.edge _ _ h h').product_off x fun hm => hx ?_).trans ?_
    · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hm
      rwa [Subsingleton.elim k 0] at hk
    · rw [(g.edge_ends _ _ h h').1]

/-- Coherent metrics contain a completed metric for every 1-simplex. -/
theorem coherent_completed (g : CoherentMetrics D) (v u : Fin N → ℤ) (h : u < v)
    (h' : ‖v - u‖ ≤ 1) : Nonempty (CompletedEdgeMetric D v u) :=
  ⟨g.edge v u h h'⟩

/-- **Example.**  Completed metrics with charts for the cube with no ball. -/
noncomputable def circleMetrics : CubeMetrics circleSaddle where
  vertex _ := Manifold.circleConeForm
  completed v u _ _ := Subsingleton.elim (0 : Fin 0 → ℤ) v ▸ Subsingleton.elim (0 : Fin 0 → ℤ) u ▸
    circleCompleted
  completed_ends v u _ _ := by
    obtain rfl : (0 : Fin 0 → ℤ) = v := Subsingleton.elim _ _
    obtain rfl : (0 : Fin 0 → ℤ) = u := Subsingleton.elim _ _
    exact ⟨rfl, rfl⟩
  orbifold v u h := absurd (Subsingleton.elim u v) h.ne
  contMDiff_chart v u h := absurd (Subsingleton.elim u v) h.ne
  metric_chart v u h := absurd (Subsingleton.elim u v) h.ne

/-- Two simplices with a common first vertex have one metric on their incoming half-cylinders. -/
theorem metrics_common_vertex (g : CubeMetrics D) {v u w : Fin N → ℤ} (h₁ : u ≤ v)
    (h₁' : ‖v - u‖ ≤ 1) (h₂ : w ≤ v) (h₂' : ‖v - w‖ ≤ 1) :
    (g.completed v u h₁ h₁').left = (g.completed v w h₂ h₂').left :=
  (g.completed_ends v u h₁ h₁').1.trans (g.completed_ends v w h₂ h₂').1.symm

/-! ### The cube with one ball in `ℝ³` -/

/-- The links of a cube of resolutions are closed. -/
theorem isClosed_linkAt (C : CubeOfResolutions M N) (v : Fin N → ℤ) : IsClosed (C.linkAt v) := by
  obtain ⟨n, K, hK, -⟩ := C.isCube
  rw [CubeOfResolutions.linkAt, ← hK]
  exact (K _).isClosed_carrier

/-- The metric of cone angle `π` of a link of a cube tells the link: one metric is singular along
the links of two vertices only if the vertices agree modulo `3`. -/
theorem vertex_metric_tells_link (C : CubeOfResolutions M N) {v w : Fin N → ℤ} {g : SliceForm M}
    (hv : Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt v) g)
    (hw : Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt w) g) (i : Fin N) :
    (v i : ZMod 3) = w i :=
  (linkAt_eq_iff C v w).1 ((hv.subset hw (isClosed_linkAt C w)).antisymm
    (hw.subset hv (isClosed_linkAt C v))) i

/-- The two end metrics of a saddle cobordism differ. -/
theorem saddle_left_ne_right {C : CubeOfResolutions M 1} {i : ℤ} (S : SaddleCobordism C i) :
    S.left ≠ S.right := fun e => by
  have h := vertex_metric_tells_link C S.left_isCone (e ▸ S.right_isCone) 0
  simp only [Int.cast_sub, Int.cast_one] at h
  exact one_ne_zero (sub_eq_self.1 h.symm)

/-- What fails: the metric of an edge with a saddle is no product metric of cone angle `π` along the
cylinder over `K_v`. -/
theorem completed_metric_ne_cylinderForm {v u : Fin N → ℤ} (h : ∀ i, v i = u i ∨ v i = u i + 1)
    {i : Fin N} (hi : v i = u i + 1) (g : CompletedEdgeMetric D v u) {a : SliceForm M}
    (ha : Manifold.IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (univ ×ˢ C.linkAt v)
      (cylinderForm a)) : g.metric ≠ cylinderForm a := fun e => by
  have hg := e ▸ g.metric_isCone
  have key : C.linkAt v = C.linkAt u := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · by_contra hn
      obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, hm⟩ := mem_closure_iff.1
        (ha.mem_closure_of_eventuallyEq hg (p := ((2 : ℝ), y)) ⟨trivial, hy⟩
          (Filter.Eventually.of_forall fun _ => rfl)) (Ioi 1 ×ˢ (C.linkAt u)ᶜ)
        (isOpen_Ioi.prod (isClosed_linkAt C u).isOpen_compl) ⟨one_lt_two, hn⟩
      rcases (completion_slices D h t z).1 hm with h' | h' | h'
      · exact absurd ht (not_lt.2 (h'.1.trans zero_le_one))
      · exact absurd ht (not_lt.2 h'.2.1.le)
      · exact hz h'.2
    · exact (hg.subset ha (isClosed_univ.prod (isClosed_linkAt C v))
        (show ((1 : ℝ), y) ∈ _ from Or.inr ⟨mem_Ici.2 le_rfl, hy⟩)).2
  have h3 := (linkAt_eq_iff C v u).1 key i
  rw [(residue_edge h i).2.2 hi] at h3
  simp at h3

/-- Coherent metrics of two vertices that differ modulo `3` differ. -/
theorem coherent_vertex_ne (g : CoherentMetrics D) {v w : Fin N → ℤ} {i : Fin N}
    (h : (v i : ZMod 3) ≠ w i) : g.vertex v ≠ g.vertex w := fun e =>
  h (vertex_metric_tells_link C (g.vertex_isCone v) (e ▸ g.vertex_isCone w) i)

/-- **Example.**  A cube with one ball has all three elementary skein cobordisms with their
metrics. -/
theorem exists_saddleCobordism :
    ∃ (X : Manifold.OrientedManifold.{0} (𝓡 3)) (C : CubeOfResolutions X 1),
      ∀ i : ℤ, Nonempty (SaddleCobordism C i) :=
  ⟨_, CubeExample.exampleCube, fun i => ⟨CubeExample.exampleSaddleCobordism i⟩⟩

/-! ### The cube with one ball in the 3-sphere -/

section

open CubeExample Filter Topology

/-- **Example.**  The cube of the example in the 3-sphere. -/
noncomputable def sphereExampleCube : CubeOfResolutions CubeExample.threeSphere 1 where
  link w := Knot.stereoInv '' exampleSet (w 0)
  ball _ x := Knot.stereoInv x
  isCube := by
    obtain ⟨n, K, hK⟩ := exists_links
    exact ⟨n, fun w => (K w).toSphere, carrier_toSphere_of_eq hK,
      (Knot.SaddleCobordismSanity.isEdgeCobordism_toSphere
        (isEdgeCobordism_exampleSlab hK (v := fun _ => 1) (u := fun _ => 0) rfl)).1⟩

/-- Outside the ball the metric of an edge is the cylinder of the metric of its vertex. -/
theorem sphereEdgeForm_of_outside (j : ZMod 3) {z : ℝ × S₃}
    (hz : z.2 ∉ Knot.stereoInv '' closedBall 0 1) :
    sphereEdgeForm j z = cylinderForm (M := threeSphere) (sphereVertexForm j) z := by
  refine sphereEdgeForm_eq_cylinderForm _ _ z
    ((eq_or_ne (poleCutoff z.2) 0).imp_right fun h0 => ?_)
  obtain ⟨x, hx⟩ := exists_stereoInv_eq h0
  refine edgeForm_of_outside _ (not_le.1 fun hle => hz ⟨x, mem_closedBall_zero_iff.2 ?_, hx⟩)
  rwa [← hx, Knot.stereoProj_stereoInv] at hle

/-- **Example.**  The elementary skein cobordisms of the example, with their metrics, in the
3-sphere. -/
noncomputable def sphereSaddleCobordism (i : ℤ) : SaddleCobordism sphereExampleCube i where
  surface := Prod.map id Knot.stereoInv '' (exampleSaddleCobordism i).surface
  left := sphereVertexForm (i : ZMod 3)
  right := sphereVertexForm ((i - 1 : ℤ) : ZMod 3)
  metric := sphereEdgeForm (i : ZMod 3)
  isSaddle := by
    obtain ⟨n, K, hK, hE⟩ := (exampleSaddleCobordism i).isSaddle
    refine ⟨n, fun w => (K w).toSphere, carrier_toSphere_of_eq hK, ?_⟩
    have e : Prod.swap ⁻¹' (Prod.map id Knot.stereoInv '' (exampleSaddleCobordism i).surface) =
        Prod.map Knot.stereoInv id '' (Prod.swap ⁻¹' (exampleSaddleCobordism i).surface) := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨⟨s, x⟩, hx, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨(x, s), hx, rfl⟩
      · rintro ⟨⟨x, s⟩, hx, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨(s, x), hx, rfl⟩
    rw [e]
    exact Knot.SaddleCobordismSanity.isEdgeCobordism_toSphere hE
  morse := by
    obtain ⟨p, hp, hp1, ⟨W, ψ, hW, hW0, hψ0, hψ, hinj, hq⟩, hcurve⟩ :=
      (exampleSaddleCobordism i).morse
    have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (Prod.map (id : ℝ → ℝ) Knot.stereoInv) :=
      contMDiff_fst.prodMk (Knot.contMDiff_stereoInv.comp contMDiff_snd)
    have hinjΦ : ∀ x, Function.Injective
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
          (Prod.map (id : ℝ → ℝ) Knot.stereoInv) x) :=
      fun x a b h => by
        have h' : (a.1, stereoDiff x.2 a.2) = (b.1, stereoDiff x.2 b.2) :=
          (mfderiv_cylinderStereo x a).symm.trans (h.trans (mfderiv_cylinderStereo x b))
        exact Prod.ext (congrArg Prod.fst h' :)
          (Knot.mfderiv_stereoInv_injective x.2 (congrArg Prod.snd h'))
    have hC : Prod.map id Knot.stereoInv ''
        cylindricalCompletion (exampleSaddleCobordism i).surface
          (exampleCube.linkAt fun _ => i) (exampleCube.linkAt fun _ => i - 1) =
        cylindricalCompletion (Prod.map id Knot.stereoInv '' (exampleSaddleCobordism i).surface)
          (sphereExampleCube.linkAt fun _ => i) (sphereExampleCube.linkAt fun _ => i - 1) :=
      image_cylindricalCompletion _ _ _
    refine ⟨Prod.map id Knot.stereoInv p, mem_image_of_mem _ hp, hp1,
      ⟨W, Prod.map id Knot.stereoInv ∘ ψ, hW, hW0, congrArg _ hψ0, hΦ.comp_contMDiffOn hψ, ?_,
        fun q hqW => ⟨mem_image_of_mem _ (hq q hqW).1, (hq q hqW).2⟩⟩, fun y hy hne => ?_⟩
    · intro a b h
      refine hinj (hinjΦ (ψ 0) ?_)
      rw [← mfderiv_comp_apply 0 (hΦ.mdifferentiableAt (by simp))
          ((hψ.contMDiffAt (hW.mem_nhds hW0)).mdifferentiableAt (by simp)) a,
        ← mfderiv_comp_apply 0 (hΦ.mdifferentiableAt (by simp))
          ((hψ.contMDiffAt (hW.mem_nhds hW0)).mdifferentiableAt (by simp)) b]
      exact h
    · rw [← hC] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨γ, hγ0, hγ, hev, hd⟩ := hcurve x hx fun h => hne (congrArg _ h)
      exact ⟨Prod.map id Knot.stereoInv ∘ γ, congrArg _ hγ0,
        (hΦ.mdifferentiableAt (by simp)).comp 0 hγ, hev.mono fun r hr => mem_image_of_mem _ hr,
        hd⟩
  left_isCone := isConeAnglePiMetric_sphereVertexForm _
  right_isCone := isConeAnglePiMetric_sphereVertexForm _
  metric_isCone := by
    have e : cylindricalCompletion
        (Prod.map id Knot.stereoInv '' (exampleSaddleCobordism i).surface)
        (sphereExampleCube.linkAt fun _ => i) (sphereExampleCube.linkAt fun _ => i - 1) =
        Prod.map id Knot.stereoInv '' exampleSurface (i : ZMod 3) := by
      rw [← cylindricalCompletion_exampleSaddle (v := fun _ : Fin 1 => i) (u := fun _ => i - 1)
        (by ring), image_cylindricalCompletion]
      rfl
    rw [e]
    exact isConeAnglePiMetric_sphereEdgeForm _
  collar := ⟨1 / 16, by norm_num, fun z => ⟨fun hz =>
    sphereEdgeForm_eq_cylinderForm _ _ z (Or.inr (edgeForm_of_le _ hz)), fun hz => by
      refine (sphereEdgeForm_eq_cylinderForm _ _ z
        (Or.inr (edgeForm_of_ge _ (by linarith)))).trans ?_
      push_cast
      rfl⟩⟩
  product_off _ hz := sphereEdgeForm_of_outside _ hz

/-- In the 3-sphere the surfaces put together from the saddles of the example are the images of
those in `ℝ³`. -/
theorem pieceSurface_sphereExampleCube (v u : Fin 1 → ZMod 3) :
    sphereExampleCube.pieceSurface (fun _ => examplePiece) v u =
      Prod.map Knot.stereoInv id '' exampleCube.pieceSurface (fun _ => examplePiece) v u := by
  simp only [CubeOfResolutions.pieceSurface, image_union, prodMap_image_prod, image_id,
    image_sdiff Knot.stereoInv_injective, image_iUnion, image_image, sphereExampleCube, exampleCube]
  rfl

/-- **Example.**  The saddles of the example in the 3-sphere. -/
noncomputable def sphereExampleSaddle : CubeSaddleData sphereExampleCube where
  piece _ := examplePiece
  isEdge v u h := by
    obtain ⟨n, K, hK, hE⟩ := exampleSaddle.isEdge v u h
    refine ⟨n, fun w => (K w).toSphere, carrier_toSphere_of_eq hK, ?_⟩
    rw [pieceSurface_sphereExampleCube]
    exact Knot.SaddleCobordismSanity.isEdgeCobordism_toSphere hE

/-- The completed surfaces in the 3-sphere are the images of those in `ℝ³`. -/
theorem completion_sphereExampleSaddle (v u : Fin 1 → ℤ) :
    cylindricalCompletion (sphereExampleSaddle.edgeSurface v u) (sphereExampleCube.linkAt v)
        (sphereExampleCube.linkAt u) =
      Prod.map id Knot.stereoInv '' cylindricalCompletion (exampleSaddle.edgeSurface v u)
        (exampleCube.linkAt v) (exampleCube.linkAt u) := by
  rw [image_cylindricalCompletion]
  congr 2
  show Prod.swap ⁻¹' sphereExampleCube.pieceSurface (fun _ => examplePiece) _ _ = _
  rw [pieceSurface_sphereExampleCube]
  ext ⟨t, y⟩
  constructor
  · rintro ⟨⟨x, s⟩, hx, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨(s, x), hx, rfl⟩
  · rintro ⟨⟨s, x⟩, hx, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨(x, s), hx, rfl⟩

/-- **Example.**  The completed metric of an edge in the 3-sphere. -/
noncomputable def sphereEdgeMetric (v u : Fin 1 → ℤ) (h : v 0 = u 0 + 1) :
    CompletedEdgeMetric sphereExampleSaddle v u where
  left := sphereVertexForm (v 0 : ZMod 3)
  right := sphereVertexForm (u 0 : ZMod 3)
  metric := sphereEdgeForm (v 0 : ZMod 3)
  metric_isCone := by
    rw [completion_sphereExampleSaddle, cylindricalCompletion_exampleSaddle h]
    exact isConeAnglePiMetric_sphereEdgeForm _
  metric_of_nonpos z hz := sphereEdgeForm_eq_cylinderForm _ _ z
    (Or.inr (edgeForm_of_le _ (hz.trans (by norm_num))))
  metric_of_one_le z hz := by
    refine (sphereEdgeForm_eq_cylinderForm _ _ z
      (Or.inr (edgeForm_of_ge _ (le_trans (by norm_num) hz)))).trans ?_
    rw [h]
    push_cast
    rw [add_sub_cancel_right]
  product_off z hz := sphereEdgeForm_of_outside _ fun hm => hz (mem_iUnion₂.2 ⟨0, by simp [h], hm⟩)

/-- **Example.**  The completed metric of a simplex that stays in the 3-sphere. -/
noncomputable def sphereStillMetric (v u : Fin 1 → ℤ) (h : v = u) :
    CompletedEdgeMetric sphereExampleSaddle v u where
  left := sphereVertexForm (v 0 : ZMod 3)
  right := sphereVertexForm (u 0 : ZMod 3)
  metric := cylinderForm (sphereVertexForm (v 0 : ZMod 3))
  metric_isCone := by
    subst h
    rw [completion_sphereExampleSaddle, cylindricalCompletion_exampleSaddle_self,
      prodMap_image_prod, image_id]
    exact isConeAnglePiMetric_cylinderForm_sphere _
  metric_of_nonpos _ _ := rfl
  metric_of_one_le _ _ := by subst h; rfl
  product_off _ _ := rfl

/-- **Example.**  Coherent metrics on the cube of the example in the 3-sphere. -/
noncomputable def sphereCoherentMetrics : CoherentMetrics sphereExampleSaddle where
  vertex v := sphereVertexForm (v 0 : ZMod 3)
  vertex_isCone v := isConeAnglePiMetric_sphereVertexForm _
  vertex_off v u y hy := sphereVertexForm_of_outside _ _ fun hm => hy (mem_iUnion.2 ⟨0, hm⟩)
  vertex_ball v u i y _ h := by
    rw [Subsingleton.elim i 0] at h
    rw [h]
  edge v u h h' := sphereEdgeMetric v u (eq_add_one_of_lt h h')
  edge_ends v u h h' := ⟨rfl, rfl⟩
  edge_collar v u h h' := ⟨1 / 16, by norm_num, fun z => ⟨fun hz =>
    sphereEdgeForm_eq_cylinderForm _ _ z (Or.inr (edgeForm_of_le _ hz)), fun hz => by
      refine (sphereEdgeForm_eq_cylinderForm _ _ z
        (Or.inr (edgeForm_of_ge _ (by linarith)))).trans ?_
      rw [eq_add_one_of_lt h h']
      push_cast
      rw [add_sub_cancel_right]⟩⟩
  edge_ball v u v' u' h h₁ h' h₁' i x _ _ hv _ := by
    rw [Subsingleton.elim i 0] at hv
    show sphereEdgeForm _ x = sphereEdgeForm _ x
    rw [hv]

/-- The completed surface of an edge in the 3-sphere is the image of a surface of `ℝ × ℝ³`. -/
private theorem completion_eq (v u : Fin 1 → ℤ) (h : u < v) (h' : ‖v - u‖ ≤ 1) :
    cylindricalCompletion (sphereExampleSaddle.edgeSurface v u) (sphereExampleCube.linkAt v)
      (sphereExampleCube.linkAt u) = Prod.map id Knot.stereoInv '' exampleSurface (v 0) := by
  rw [completion_sphereExampleSaddle, cylindricalCompletion_exampleSaddle (eq_add_one_of_lt h h')]

/-- **Example.**  The completed metrics of all 1-simplices in the 3-sphere, with orbifold charts. -/
noncomputable def sphereCubeMetrics : CubeMetrics sphereExampleSaddle where
  vertex v := sphereVertexForm (v 0 : ZMod 3)
  completed v u h h' := if e : v 0 = u 0 + 1 then sphereEdgeMetric v u e
    else sphereStillMetric v u (eq_of_ne_add_one h h' e)
  completed_ends v u h h' := by split <;> exact ⟨rfl, rfl⟩
  orbifold v u h h' := (exists_sphereOrbifold (completion_eq v u h h')).choose
  contMDiff_chart v u h h' := (exists_sphereOrbifold (completion_eq v u h h')).choose_spec.1
  metric_chart v u h h' x q hq a b := by
    rw [dif_pos (eq_add_one_of_lt h h')]
    exact (exists_sphereOrbifold (completion_eq v u h h')).choose_spec.2 x q hq a b

end

/-- The 3-sphere is connected. -/
theorem connectedSpace_threeSphere : ConnectedSpace CubeExample.threeSphere.carrier :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)

/-- **Example in a closed manifold.**  The 3-sphere is compact and connected and has a cube with
one ball with all three elementary skein cobordisms and their metrics. -/
theorem exists_saddleCobordism_closed :
    ∃ X : Manifold.OrientedManifold.{0} (𝓡 3), CompactSpace X.carrier ∧
      ConnectedSpace X.carrier ∧
      ∃ C : CubeOfResolutions X 1, ∀ i : ℤ, Nonempty (SaddleCobordism C i) :=
  ⟨CubeExample.threeSphere, inferInstance, connectedSpace_threeSphere, sphereExampleCube,
    fun i => ⟨sphereSaddleCobordism i⟩⟩

/-- **Metrics in a closed manifold.**  For one cube with one ball in a closed connected 3-manifold
there are saddles with coherent metrics and with completed metrics of all 1-simplices with orbifold
charts, in which the metrics of the vertices have cone angle `π` along their links. -/
theorem exists_metrics_closed :
    ∃ X : Manifold.OrientedManifold.{0} (𝓡 3), CompactSpace X.carrier ∧
      ConnectedSpace X.carrier ∧
      ∃ (C : CubeOfResolutions X 1) (D : CubeSaddleData C), Nonempty (CoherentMetrics D) ∧
        ∃ g : CubeMetrics D, ∀ v,
          Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt v) (g.vertex v) :=
  ⟨CubeExample.threeSphere, inferInstance, connectedSpace_threeSphere, sphereExampleCube,
    sphereExampleSaddle, ⟨sphereCoherentMetrics⟩, sphereCubeMetrics,
    fun _ => CubeExample.isConeAnglePiMetric_sphereVertexForm _⟩

/-- What fails: in the 3-sphere the metric of a simplex that stays is that of no edge. -/
theorem sphereStillMetric_ne (i : ℤ)
    (g : CompletedEdgeMetric sphereExampleSaddle (fun _ => i) fun _ => i - 1) :
    g.metric ≠ (sphereStillMetric (fun _ => i) (fun _ => i) rfl).metric :=
  completed_metric_ne_cylinderForm (fun _ => Or.inr (sub_add_cancel i 1).symm) (i := 0)
    (sub_add_cancel i 1).symm g (CubeExample.isConeAnglePiMetric_cylinderForm_sphere _)

/-- **The source's regime.**  Restricted to `[0, 1] × M` for a closed `M`, a saddle cobordism is
that of the source: the cylinder is compact, the surface lies in it with the two links as its
ends and is all of the singular set there, the metric is `dt² + ǧ` on two collars with `ǧ` of
cone angle `π` along the link of that end, and outside the ball it is the product of `ǧ_Y`. -/
theorem saddle_restrict {C : CubeOfResolutions M 1} {i : ℤ} [CompactSpace M.carrier]
    (S : SaddleCobordism C i) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M.carrier)) ∧ S.surface ⊆ Icc 0 1 ×ˢ univ ∧
      cylindricalCompletion S.surface (C.linkAt fun _ => i) (C.linkAt fun _ => i - 1) ∩
        Icc 0 1 ×ˢ univ = S.surface ∧
      Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt fun _ => i) S.left ∧
      Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt fun _ => i - 1) S.right ∧
      (∃ ε > 0, ∀ x : ℝ × M.carrier,
        (x.1 ∈ Icc 0 ε → S.metric x = cylinderForm S.left x) ∧
          (x.1 ∈ Icc (1 - ε) 1 → S.metric x = cylinderForm S.right x)) ∧
      ∀ x : ℝ × M.carrier, x.1 ∈ Icc 0 1 → x.2 ∉ C.ball 0 '' closedBall 0 1 →
        S.metric x = cylinderForm S.left x := by
  obtain ⟨n, K, hK, hE⟩ := S.isSaddle
  have hsub : S.surface ⊆ Icc 0 1 ×ˢ univ := fun x hx =>
    ⟨(hE.2.2.2.2.2.2.1 (show (x.2, x.1) ∈ Prod.swap ⁻¹' S.surface from hx)).2, mem_univ _⟩
  obtain ⟨h0, h1, -⟩ := saddle_ends S
  refine ⟨isCompact_Icc.prod isCompact_univ, hsub, ?_, S.left_isCone, S.right_isCone, ?_,
    fun x _ hx => S.product_off x hx⟩
  · refine Subset.antisymm ?_ fun x hx => ⟨Or.inl (Or.inr hx), hsub hx⟩
    rintro ⟨t, y⟩ ⟨(⟨ht, hy⟩ | hx) | ⟨ht, hy⟩, htI, -⟩
    · obtain rfl : t = 0 := le_antisymm ht htI.1
      exact h0.symm.subset hy
    · exact hx
    · obtain rfl : t = 1 := le_antisymm htI.2 ht
      exact h1.symm.subset hy
  · obtain ⟨ε, hε, h⟩ := S.collar
    exact ⟨ε, hε, fun x => ⟨fun hx => (h x).1 hx.2, fun hx => (h x).2 hx.1⟩⟩

/-- **The continuation adds nothing.**  Two saddle cobordisms with one surface whose metrics agree
over `[0, 1] × M` are equal: the data of the source fix the end metrics and the cylinders. -/
theorem saddle_ext_of_restrict {C : CubeOfResolutions M 1} {i : ℤ} {S S' : SaddleCobordism C i}
    (hs : S.surface = S'.surface)
    (hm : ∀ x : ℝ × M.carrier, x.1 ∈ Icc 0 1 → S.metric x = S'.metric x) : S = S' := by
  obtain ⟨ε, hε, h⟩ := S.collar
  obtain ⟨ε', hε', h'⟩ := S'.collar
  have hl : S.left = S'.left := funext fun y => eq_of_cylinderForm_eq (x := ((0 : ℝ), y))
    (((h _).1 hε.le).symm.trans ((hm _ (left_mem_Icc.2 zero_le_one)).trans ((h' _).1 hε'.le)))
  have hr : S.right = S'.right := funext fun y => eq_of_cylinderForm_eq (x := ((1 : ℝ), y))
    (((h _).2 (by simp [hε.le])).symm.trans
      ((hm _ (right_mem_Icc.2 zero_le_one)).trans ((h' _).2 (by simp [hε'.le]))))
  have hg : S.metric = S'.metric := funext fun x => by
    rcases le_or_gt x.1 0 with hx | hx
    · rw [(h x).1 (hx.trans hε.le), (h' x).1 (hx.trans hε'.le), hl]
    rcases le_or_gt 1 x.1 with hx' | hx'
    · rw [(h x).2 (by linarith), (h' x).2 (by linarith), hr]
    exact hm x ⟨hx.le, hx'.le⟩
  cases S
  cases S'
  subst hs hl hr hg
  rfl

/-- **Example.**  A cube with one ball has completions of its edges `(i, i - 1)` whose two ends
have cone angle `π` along the links of the two vertices. -/
theorem exists_completedEdge :
    ∃ (X : Manifold.OrientedManifold.{0} (𝓡 3)) (C : CubeOfResolutions X 1)
      (D : CubeSaddleData C), ∀ i : ℤ,
      ∃ g : CompletedEdgeMetric D (fun _ => i) (fun _ => i - 1),
        Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt fun _ => i) g.left ∧
          Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt fun _ => i - 1) g.right :=
  ⟨_, sphereExampleCube, sphereExampleSaddle, fun i =>
    ⟨sphereEdgeMetric _ _ (sub_add_cancel i 1).symm,
      CubeExample.isConeAnglePiMetric_sphereVertexForm _,
      CubeExample.isConeAnglePiMetric_sphereVertexForm _⟩⟩

/-- **Example.**  A cube with one ball has coherent metrics. -/
theorem exists_coherentMetrics :
    ∃ (X : Manifold.OrientedManifold.{0} (𝓡 3)) (C : CubeOfResolutions X 1)
      (D : CubeSaddleData C), Nonempty (CoherentMetrics D) :=
  ⟨_, sphereExampleCube, sphereExampleSaddle, ⟨sphereCoherentMetrics⟩⟩

/-- **The collars of real edges.**  In the 3-sphere the metric of the edge from `i` to `i - 1` is
the cylinder of the metric of `i` up to the time `1/16`, of that of `i - 1` from the time `15/16`
on, and these two are different metrics. -/
theorem sphereCoherent_collar (i : ℤ) (h : (fun _ : Fin 1 => i - 1) < fun _ => i)
    (h' : ‖(fun _ : Fin 1 => i) - fun _ => i - 1‖ ≤ 1)
    (x : ℝ × CubeExample.threeSphere.carrier) :
    (x.1 ≤ 1 / 16 → (sphereCoherentMetrics.edge _ _ h h').metric x =
        cylinderForm (sphereCoherentMetrics.vertex fun _ => i) x) ∧
      (15 / 16 ≤ x.1 → (sphereCoherentMetrics.edge _ _ h h').metric x =
        cylinderForm (sphereCoherentMetrics.vertex fun _ => i - 1) x) ∧
      sphereCoherentMetrics.vertex (fun _ : Fin 1 => i) ≠
        sphereCoherentMetrics.vertex fun _ => i - 1 := by
  refine ⟨fun hx => CubeExample.sphereEdgeForm_eq_cylinderForm _ _ x
      (Or.inr (CubeExample.edgeForm_of_le _ hx)), fun hx => ?_,
    coherent_vertex_ne _ (i := 0) fun e => ?_⟩
  · refine (CubeExample.sphereEdgeForm_eq_cylinderForm _ _ x
      (Or.inr (CubeExample.edgeForm_of_ge _ hx))).trans ?_
    show _ = cylinderForm (M := CubeExample.threeSphere)
      (CubeExample.sphereVertexForm ((i - 1 : ℤ) : ZMod 3)) x
    push_cast
    rfl
  · simp only [Int.cast_sub, Int.cast_one] at e
    exact one_ne_zero (sub_eq_self.1 e.symm)

/-- **The dependence on residues meets real edges.**  In the 3-sphere the edges from `1` to `0` and
from `4` to `3` carry one metric over `[0, 1] × B`, and the edge from `2` to `1` carries another. -/
theorem sphereCoherent_edge_ball
    (h₁ : (fun _ : Fin 1 => (0 : ℤ)) < fun _ => 1)
    (h₁' : ‖(fun _ : Fin 1 => (1 : ℤ)) - fun _ => 0‖ ≤ 1)
    (h₂ : (fun _ : Fin 1 => (1 : ℤ)) < fun _ => 2)
    (h₂' : ‖(fun _ : Fin 1 => (2 : ℤ)) - fun _ => 1‖ ≤ 1)
    (h₄ : (fun _ : Fin 1 => (3 : ℤ)) < fun _ => 4)
    (h₄' : ‖(fun _ : Fin 1 => (4 : ℤ)) - fun _ => 3‖ ≤ 1) :
    (∀ x : ℝ × CubeExample.threeSphere.carrier, x.1 ∈ Icc 0 1 →
      x.2 ∈ Knot.stereoInv '' closedBall 0 1 →
        (sphereCoherentMetrics.edge _ _ h₁ h₁').metric x =
          (sphereCoherentMetrics.edge _ _ h₄ h₄').metric x) ∧
    ∃ x : ℝ × CubeExample.threeSphere.carrier, x.1 ∈ Icc 0 1 ∧
      x.2 ∈ Knot.stereoInv '' closedBall 0 1 ∧
        (sphereCoherentMetrics.edge _ _ h₁ h₁').metric x ≠
          (sphereCoherentMetrics.edge _ _ h₂ h₂').metric x := by
  set g := sphereCoherentMetrics
  refine ⟨fun x ht hx => g.edge_ball _ _ _ _ h₁ h₁' h₄ h₄' 0 x ht hx (by decide) (by decide), ?_⟩
  by_contra hn
  push Not at hn
  refine coherent_vertex_ne g (v := fun _ : Fin 1 => (1 : ℤ)) (w := fun _ => 2) (i := 0)
    (by decide) (funext fun y => ?_)
  by_cases hy : y ∈ Knot.stereoInv '' closedBall 0 1
  · have e := hn (0, y) (left_mem_Icc.2 zero_le_one) hy
    rw [(g.edge _ _ h₁ h₁').metric_of_nonpos _ le_rfl,
      (g.edge _ _ h₂ h₂').metric_of_nonpos _ le_rfl, (g.edge_ends _ _ h₁ h₁').1,
      (g.edge_ends _ _ h₂ h₂').1] at e
    exact eq_of_cylinderForm_eq e
  · exact g.vertex_off _ _ y fun hm => hy ((mem_iUnion.1 hm).choose_spec)

/-- **Example.**  A cube with one ball has completions of all simplices with orbifold charts, with
metrics of the vertices of cone angle `π` along their links. -/
theorem exists_cubeMetrics :
    ∃ (X : Manifold.OrientedManifold.{0} (𝓡 3)) (C : CubeOfResolutions X 1)
      (D : CubeSaddleData C) (g : CubeMetrics D),
      ∀ v, Manifold.IsConeAnglePiMetric 1 (𝓡 3) (C.linkAt v) (g.vertex v) :=
  ⟨_, sphereExampleCube, sphereExampleSaddle, sphereCubeMetrics,
    fun _ => CubeExample.isConeAnglePiMetric_sphereVertexForm _⟩

/-- **The charts of a real edge.**  In the 3-sphere the edge from `2` to `1` has a point on its
completed surface before the time `0`; the chart at it has it as centre, folds two to one away
from the surface, where it pulls the completed metric back to the form of the chart, and that
form is positive also on the surface, where the pull-back is degenerate. -/
theorem sphereCubeMetrics_chart (h : (fun _ : Fin 1 => (1 : ℤ)) < fun _ => 2)
    (h' : ‖(fun _ : Fin 1 => (2 : ℤ)) - fun _ => 1‖ ≤ 1) :
    let O := sphereCubeMetrics.orbifold _ _ h h'
    let S := cylindricalCompletion (sphereExampleSaddle.edgeSurface (fun _ => 2) fun _ => 1)
      (sphereExampleCube.linkAt fun _ => 2) (sphereExampleCube.linkAt fun _ => 1)
    ∃ x ∈ S, x.1 < (0 : ℝ) ∧ O.chart x 0 = x ∧
      (∀ q : ℂ × ℂ, O.chart x (q.1, -q.2) = O.chart x q ∧ (O.chart x q ∈ S ↔ q.2 = 0) ∧
        (q.2 ≠ 0 → ∀ a b, O.metric x q a b =
          (sphereCubeMetrics.completed _ _ h.le h').metric (O.chart x q)
            (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (O.chart x) q a)
            (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (O.chart x) q b))) ∧
      0 < O.metric x 0 (0, 1) (0, 1) := by
  intro O S
  obtain ⟨p, hp⟩ := CubeExample.nonempty_exampleSet ((2 : ℤ) : ZMod 3)
  have hx : ((-1 : ℝ), Knot.stereoInv p) ∈ S :=
    Or.inl (Or.inl ⟨show (-1 : ℝ) ≤ 0 by norm_num, mem_image_of_mem _ hp⟩)
  exact ⟨_, hx, show (-1 : ℝ) < 0 by norm_num, O.chart_zero _, fun q =>
    ⟨(O.chart_eq_iff _ hx _ _).2 ⟨rfl, neg_sq _⟩, O.chart_mem_iff _ hx q, fun hq =>
      sphereCubeMetrics.metric_chart _ _ h h' _ q hq⟩, O.metric_pos _ _ _ (by simp)⟩

/-- The curve of a cube stays out of the balls, so it meets no link inside them and meets all the
links in the same points. -/
theorem cubeCurve_inter_linkAt (γ : CubeCurve C) (v w : Fin N → ℤ) :
    γ.curve ∩ C.linkAt v = γ.curve ∩ C.linkAt w := by
  have key : ∀ a b : Fin N → ℤ, γ.curve ∩ C.linkAt a ⊆ C.linkAt b := by
    rintro a b x ⟨hx, hxa⟩
    have hout : x ∈ C.linkAt a \ ⋃ i, C.ball i '' closedBall 0 1 :=
      ⟨hxa, fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (γ.disjoint i) hx hi⟩
    rw [link_diff C a b] at hout
    exact hout.1
  exact Subset.antisymm (fun x h => ⟨h.1, key v w h⟩) fun x h => ⟨h.1, key w v h⟩

/-- The time of a saddle cobordism has a critical point at the middle time. -/
theorem saddle_critical {C : CubeOfResolutions M 1} {i : ℤ} (S : SaddleCobordism C i) :
    ∃ y, ((1 / 2 : ℝ), y) ∈ S.surface := by
  obtain ⟨p, hp, h, -, -⟩ := S.morse
  exact ⟨p.2, by rw [← h]; exact hp⟩

end InstantonFloer.CubeResolutionTests
