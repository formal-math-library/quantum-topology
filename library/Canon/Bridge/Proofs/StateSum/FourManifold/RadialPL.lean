import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.RelabelledComplex
import Canon.Other.Proofs.Lemmas.Manifold.Simplex.BoundarySphere
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization

/-!
# Complete fans give combinatorial spheres

A linear map of the coordinates of a finite complex that carries the cones over the realisation
bijectively onto a Euclidean space gives a piecewise-linear homeomorphism of the realisation with
the boundary of a simplex: the map that is affine on a subdivision and agrees at its vertices with
the radial projection onto that boundary.

## Main results

* `Canon.exists_bijOn_simplexBoundary_of_fan`: the piecewise-linear bijection from a polyhedron.
* `Canon.nonempty_plHomeomorph_simplexBoundary_of_fan`: the homeomorphism of complexes.
* `Canon.SimplicialComplex.isCombinatorialSphere_vertexLink_of_fan`: the link of a vertex whose
  neighbours form a complete fan is a combinatorial sphere.
-/

open Set Module

namespace Canon

open SimplicialComplex

variable {n : ℕ}

namespace SimplexBoundary

/-- Where the coordinate `j` of every summand extended by zero is least, moving the least coordinate
to zero commutes with non-negative combinations. -/
theorem lifted_sum {ι : Type*} {s : Finset ι} {u : ι → EuclideanSpace ℝ (Fin (n + 1))}
    {μ : ι → ℝ} {j : Fin (n + 2)}
    (hj : ∀ p ∈ s, ∀ i, Fin.snoc (α := fun _ => ℝ) (u p).ofLp 0 j ≤
      Fin.snoc (α := fun _ => ℝ) (u p).ofLp 0 i)
    (hμ : ∀ p ∈ s, 0 ≤ μ p) :
    lifted (∑ p ∈ s, μ p • u p) = ∑ p ∈ s, μ p • lifted (u p) := by
  have hsum : ∀ i, Fin.snoc (α := fun _ => ℝ) (∑ p ∈ s, μ p • u p).ofLp 0 i =
      ∑ p ∈ s, μ p * Fin.snoc (α := fun _ => ℝ) (u p).ofLp 0 i := fun i =>
    Fin.lastCases (by simp) (fun k => by simp [Finset.sum_apply]) i
  have hone : ∀ p ∈ s, least (u p) = Fin.snoc (α := fun _ => ℝ) (u p).ofLp 0 j := fun p hp =>
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ j)) (Finset.le_inf' _ _ fun i _ => hj p hp i)
  have hall : least (∑ p ∈ s, μ p • u p) =
      ∑ p ∈ s, μ p * Fin.snoc (α := fun _ => ℝ) (u p).ofLp 0 j := by
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ j)).trans_eq (hsum j))
      (Finset.le_inf' _ _ fun i _ => ?_)
    rw [hsum]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hj p hp i) (hμ p hp)
  funext i
  simp only [lifted, hsum, hall, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p hp => by rw [hone p hp, mul_sub]

end SimplexBoundary

open SimplexBoundary in
/-- A linear map that carries the rays through a polyhedron bijectively onto the rays of a
Euclidean space gives a piecewise-linear bijection of the polyhedron with the boundary of a
simplex. -/
theorem exists_bijOn_simplexBoundary_of_fan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K₀ : Geometry.SimplicialComplex ℝ E} (hK₀ : K₀.faces.Finite)
    (Φ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (hne : ∀ x ∈ K₀.space, Φ x ≠ 0)
    (hinj : ∀ x ∈ K₀.space, ∀ y ∈ K₀.space, ∀ r : ℝ, 0 < r → Φ x = r • Φ y → x = y)
    (hsurj : ∀ u : EuclideanSpace ℝ (Fin (n + 1)), u ≠ 0 →
      ∃ x ∈ K₀.space, ∃ r : ℝ, 0 < r ∧ Φ x = r • u) :
    ∃ ψ : E → Fin (n + 2) → ℝ, IsPiecewiseAffineOn ψ K₀.space ∧
      BijOn ψ K₀.space (geometricRealization (simplexBoundary n)) := by
  classical
  let coord : Fin (n + 2) → E →ₗ[ℝ] ℝ := Fin.snoc (α := fun _ => E →ₗ[ℝ] ℝ)
    (fun k => (EuclideanSpace.proj k).toLinearMap.comp Φ) 0
  have hcoord : ∀ i x, coord i x = Fin.snoc (α := fun _ => ℝ) (Φ x).ofLp 0 i := fun i x =>
    Fin.lastCases (by simp [coord]) (fun k => by simp [coord]) i
  let walls : Finset (E →ᴬ[ℝ] ℝ) := Finset.univ.image fun ij : Fin (n + 2) × Fin (n + 2) =>
    (coord ij.1 - coord ij.2).toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hK₀
  have hsub : IsSubdivision (signComplex (L ∪ walls) K₀.space) K₀ :=
    isSubdivision_signComplex (fun t ht => (hL t ht).mono Finset.subset_union_left)
      (isBounded_space hK₀)
  set K := signComplex (L ∪ walls) K₀.space with hK
  have hKfin : K.faces.Finite := finite_faces_signComplex _ _
  have hspace : ∀ {x}, x ∈ K.space ↔ x ∈ K₀.space := fun {x} => by rw [hsub.space_eq]
  -- on every face one coordinate of the image is least
  have hmin : ∀ s ∈ K.faces, ∃ j, ∀ p ∈ s, ∀ i,
      Fin.snoc (α := fun _ => ℝ) (Φ p).ofLp 0 j ≤ Fin.snoc (α := fun _ => ℝ) (Φ p).ofLp 0 i := by
    intro s hs
    obtain ⟨t, -, htop⟩ := exists_top_signComplex hs
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ
      (Fin.snoc (α := fun _ => ℝ) (Φ t).ofLp 0) Finset.univ_nonempty
    refine ⟨j, fun p hp i => ?_⟩
    have hmem : (coord j - coord i).toContinuousLinearMap.toContinuousAffineMap ∈ L ∪ walls :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, i), Finset.mem_univ _, rfl⟩)
    have ht : (coord j - coord i) t ≤ 0 := by
      rw [LinearMap.sub_apply, hcoord, hcoord]
      exact sub_nonpos.2 (hj i (Finset.mem_univ i))
    have hp' : (coord j - coord i) p ≤ 0 := by
      have h : SignType.sign ((coord j - coord i) p) = 0 ∨
          SignType.sign ((coord j - coord i) p) = SignType.sign ((coord j - coord i) t) :=
        htop p (subset_convexHull ℝ _ hp) ⟨_, hmem⟩
      rcases h with h | h
      · exact (sign_eq_zero_iff.1 h).le
      · by_contra hpos
        rw [sign_pos (not_le.1 hpos), eq_comm, sign_eq_one_iff] at h
        exact ht.not_gt h
    rw [LinearMap.sub_apply, hcoord, hcoord] at hp'
    exact sub_nonpos.1 hp'
  let c : E → ℝ := fun p => (∑ i, lifted (Φ p) i)⁻¹
  have hc : ∀ {p}, p ∈ K₀.space → 0 < c p := fun hp => inv_pos.2 (sum_lifted_pos (hne _ hp))
  have hvert : ∀ {s}, s ∈ K.faces → ∀ p ∈ s, p ∈ K₀.space := fun hs p hp =>
    hspace.1 (K.convexHull_subset_space hs (subset_convexHull ℝ _ hp))
  let ψ : E → Fin (n + 2) → ℝ := vertexMap K fun p => c p • lifted (Φ p)
  have hψsum : ∀ {s}, s ∈ K.faces → ∀ w : E → ℝ, (∀ p ∈ s, 0 ≤ w p) → ∑ p ∈ s, w p = 1 →
      ψ (∑ p ∈ s, w p • p) = ∑ p ∈ s, w p • c p • lifted (Φ p) ∧
        ψ (∑ p ∈ s, w p • p) = lifted (Φ (∑ p ∈ s, (w p * c p) • p)) := by
    intro s hs w hw hw1
    have h1 : ψ (∑ p ∈ s, w p • p) = ∑ p ∈ s, w p • c p • lifted (Φ p) := by
      refine (vertexMap_eq_sum hs (Finset.mem_convexHull'.2 ⟨w, hw, hw1, rfl⟩) _).trans
        (Finset.sum_congr rfl fun p hp => ?_)
      rw [bary_eq hs hw hw1, if_pos hp]
    obtain ⟨j, hj⟩ := hmin s hs
    refine ⟨h1, h1.trans ?_⟩
    simp only [map_sum, map_smul]
    rw [lifted_sum hj fun p hp => mul_nonneg (hw p hp) (hc (hvert hs p hp)).le]
    exact Finset.sum_congr rfl fun p _ => (mul_smul _ _ _).symm
  -- the normalised point on the ray of the image
  have hnorm : ∀ {s}, s ∈ K.faces → ∀ w : E → ℝ, (∀ p ∈ s, 0 ≤ w p) → ∑ p ∈ s, w p = 1 →
      0 < ∑ p ∈ s, w p * c p ∧
        (∑ p ∈ s, w p * c p)⁻¹ • ∑ p ∈ s, (w p * c p) • p ∈ convexHull ℝ (s : Set E) := by
    intro s hs w hw hw1
    have hpos : 0 < ∑ p ∈ s, w p * c p := by
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
      exact Finset.sum_pos' (fun q hq => mul_nonneg (hw q hq) (hc (hvert hs q hq)).le)
        ⟨p, hp, mul_pos ((hw p hp).lt_of_ne' hp0) (hc (hvert hs p hp))⟩
    refine ⟨hpos, Finset.mem_convexHull'.2 ⟨fun p => (∑ p ∈ s, w p * c p)⁻¹ * (w p * c p),
      fun p hp => mul_nonneg (inv_nonneg.2 hpos.le)
        (mul_nonneg (hw p hp) (hc (hvert hs p hp)).le), ?_, ?_⟩⟩
    · rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hpos.ne'
    · simp only [mul_smul, Finset.smul_sum]
  refine ⟨ψ, hsub.space_eq ▸ isPiecewiseAffineOn_vertexMap hKfin _, fun x hx => ?_,
    fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hspace.2 hx)
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    obtain ⟨j, hj⟩ := hmin s hs
    refine mem_geometricRealization_simplexBoundary.2 ⟨?_, j, ?_⟩
    · rw [(hψsum hs w hw hw1).1]
      refine (convex_stdSimplex ℝ _).sum_mem hw hw1 fun p hp => ⟨fun i => ?_, ?_⟩
      · exact mul_nonneg (hc (hvert hs p hp)).le (lifted_nonneg _ i)
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, c]
        exact inv_mul_cancel₀ (sum_lifted_pos (hne p (hvert hs p hp))).ne'
    · rw [(hψsum hs w hw hw1).1, Finset.sum_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hzero : lifted (Φ p) j = 0 := sub_eq_zero.2
        (le_antisymm (Finset.le_inf' _ _ fun i _ => hj p hp i)
          (Finset.inf'_le _ (Finset.mem_univ j)))
      simp [hzero]
  · obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hspace.2 hx)
    obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hspace.2 hy)
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    obtain ⟨w', hw', hw1', rfl⟩ := Finset.mem_convexHull'.1 hyt
    obtain ⟨hS, hX⟩ := hnorm hs w hw hw1
    obtain ⟨hS', hY⟩ := hnorm ht w' hw' hw1'
    rw [(hψsum hs w hw hw1).2, (hψsum ht w' hw' hw1').2] at hxy
    have hΦ : Φ (∑ p ∈ s, (w p * c p) • p) = Φ (∑ p ∈ t, (w' p * c p) • p) := by
      have key : ∀ u : EuclideanSpace ℝ (Fin (n + 1)), offsets (lifted u) = u := fun u => by
        simpa only [one_smul] using offsets_lifted u 1
      rw [← key (Φ (∑ p ∈ s, _)), hxy, key]
    have hX0 := hspace.1 (K.convexHull_subset_space hs hX)
    have hXY := hinj _ hX0 _ (hspace.1 (K.convexHull_subset_space ht hY))
      ((∑ p ∈ s, w p * c p)⁻¹ * ∑ p ∈ t, w' p * c p) (mul_pos (inv_pos.2 hS) hS') (by
        rw [map_smul, map_smul, hΦ, smul_smul, mul_assoc, mul_inv_cancel₀ hS'.ne', mul_one])
    have hSS : ∑ p ∈ s, w p * c p = ∑ p ∈ t, w' p * c p := by
      have h1 : (∑ p ∈ s, w p * c p) • Φ ((∑ p ∈ s, w p * c p)⁻¹ • ∑ p ∈ s, (w p * c p) • p) =
          (∑ p ∈ t, w' p * c p) •
            Φ ((∑ p ∈ t, w' p * c p)⁻¹ • ∑ p ∈ t, (w' p * c p) • p) := by
        rw [map_smul, map_smul, smul_inv_smul₀ hS.ne', smul_inv_smul₀ hS'.ne', hΦ]
      rw [← hXY] at h1
      exact smul_left_injective ℝ (hne _ hX0) h1
    have hcoef : ∀ v, (if v ∈ s then w v else 0) = if v ∈ t then w' v else 0 := by
      intro v
      have hb : ∀ (u : Finset E) (a : E → ℝ), u ∈ K.faces → (∀ p ∈ u, 0 ≤ a p) →
          0 < ∑ p ∈ u, a p * c p →
          bary K v ((∑ p ∈ u, a p * c p)⁻¹ • ∑ p ∈ u, (a p * c p) • p) =
            if v ∈ u then (∑ p ∈ u, a p * c p)⁻¹ * (a v * c v) else 0 := by
        intro u a hu ha hpos
        rw [Finset.smul_sum, Finset.sum_congr rfl fun p _ => smul_smul _ _ _]
        exact bary_eq hu (fun p hp => mul_nonneg (inv_nonneg.2 hpos.le)
          (mul_nonneg (ha p hp) (hc (hvert hu p hp)).le))
          (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hpos.ne') v
      have h := congrArg (bary K v) hXY
      rw [hb s w hs hw hS, hb t w' ht hw' hS', ← hSS] at h
      by_cases hvs : v ∈ s <;> by_cases hvt : v ∈ t <;>
        simp only [hvs, hvt, if_true, if_false] at h ⊢
      · exact mul_right_cancel₀ (hc (hvert hs v hvs)).ne'
          (mul_left_cancel₀ (inv_pos.2 hS).ne' h)
      · simpa [hS.ne', (hc (hvert hs v hvs)).ne'] using h
      · simpa [hS.ne', hS.ne, (hc (hvert ht v hvt)).ne', eq_comm] using h
    have hex : ∀ (u : Finset E) (a : E → ℝ), u ⊆ s ∪ t →
        ∑ p ∈ u, a p • p = ∑ p ∈ s ∪ t, (if p ∈ u then a p else 0) • p := fun u a hu => by
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hu]
    rw [hex s w Finset.subset_union_left, hex t w' Finset.subset_union_right]
    simp only [hcoef]
  · have hy' := mem_geometricRealization_simplexBoundary.1 hy
    obtain ⟨x₀, hx₀, r, hr, hΦ⟩ := hsurj _ (offsets_ne_zero hy)
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hspace.2 hx₀)
    obtain ⟨μ, hμ, hμ1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    have hT : 0 < ∑ p ∈ s, μ p / c p := by
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hμ1.trans_ne one_ne_zero)
      exact Finset.sum_pos' (fun q hq => div_nonneg (hμ q hq) (hc (hvert hs q hq)).le)
        ⟨p, hp, div_pos ((hμ p hp).lt_of_ne' hp0) (hc (hvert hs p hp))⟩
    let w : E → ℝ := fun p => (∑ p ∈ s, μ p / c p)⁻¹ * (μ p / c p)
    have hw : ∀ p ∈ s, 0 ≤ w p := fun p hp =>
      mul_nonneg (inv_nonneg.2 hT.le) (div_nonneg (hμ p hp) (hc (hvert hs p hp)).le)
    have hw1 : ∑ p ∈ s, w p = 1 := by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hT.ne'
    have hψ : ψ (∑ p ∈ s, w p • p) = ((∑ p ∈ s, μ p / c p)⁻¹ * r) • y := by
      rw [(hψsum hs w hw hw1).2,
        ← lifted_smul_offsets hy (mul_pos (inv_pos.2 hT) hr), mul_smul, ← hΦ, ← map_smul,
        Finset.smul_sum]
      refine congrArg (fun u => lifted (Φ u)) (Finset.sum_congr rfl fun p hp => ?_)
      rw [smul_smul]
      simp only [w, mul_assoc, div_mul_cancel₀ _ (hc (hvert hs p hp)).ne']
    refine ⟨∑ p ∈ s, w p • p, hspace.1 (K.convexHull_subset_space hs
      (Finset.mem_convexHull'.2 ⟨w, hw, hw1, rfl⟩)), hψ.trans ?_⟩
    have hone : ∑ i, ψ (∑ p ∈ s, w p • p) i = 1 := by
      rw [(hψsum hs w hw hw1).1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, ← hw1]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        inv_mul_cancel₀ (sum_lifted_pos (hne p (hvert hs p hp))).ne', mul_one]
    rw [hψ] at hone
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hy'.1.2, mul_one] at hone
    rw [hone, one_smul]

variable {W : Type*} [Fintype W]

/-- A linear map that carries the cones over the realisation of a finite complex bijectively onto
a Euclidean space makes the complex piecewise-linearly homeomorphic to the boundary of a
simplex. -/
theorem nonempty_plHomeomorph_simplexBoundary_of_fan (L : AbstractSimplicialComplex W)
    (Φ : (W → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hne : ∀ x ∈ geometricRealization L, Φ x ≠ 0)
    (hinj : ∀ x ∈ geometricRealization L, ∀ y ∈ geometricRealization L, ∀ r : ℝ, 0 < r →
      Φ x = r • Φ y → x = y)
    (hsurj : ∀ u : EuclideanSpace ℝ (Fin (n + 1)), u ≠ 0 →
      ∃ x ∈ geometricRealization L, ∃ r : ℝ, 0 < r ∧ Φ x = r • u) :
    Nonempty (PLHomeomorph L (simplexBoundary n)) := by
  classical
  let e := Fintype.equivFin W
  let L' : AbstractSimplicialComplex (Fin (Fintype.card W)) :=
    { faces := {t | t.map e.symm.toEmbedding ∈ L.faces}
      isRelLowerSet_faces := fun _ ht => ⟨Finset.map_nonempty.1 (L.isRelLowerSet_faces ht).1,
        fun _ hu hne => (L.isRelLowerSet_faces ht).2 (Finset.map_subset_map.2 hu) hne.map⟩
      singleton_mem := fun i => by simpa using L.singleton_mem (e.symm i) }
  let h := PLHomeomorph.ofVertexEquiv (K := L') (L := L) e.symm fun _ => Iff.rfl
  obtain ⟨K₀, hfin, hspace⟩ : ∃ K₀ : Geometry.SimplicialComplex ℝ (Fin (Fintype.card W) → ℝ),
      K₀.faces.Finite ∧ K₀.space = geometricRealization L' :=
    let T : Triangulation ↥(geometricRealization L') := ⟨_, L', Homeomorph.refl _⟩
    ⟨T.geometricComplex, T.finite_faces_geometricComplex, T.space_geometricComplex⟩
  obtain ⟨ψ, hψ, hbij⟩ := exists_bijOn_simplexBoundary_of_fan hfin
    (Φ.comp (LinearMap.funLeft ℝ ℝ e)) (fun x hx => hne _ (h.mapsTo (hspace ▸ hx)))
    (fun x hx y hy r hr hxy => by
      have := hinj _ (h.mapsTo (hspace ▸ hx)) _ (h.mapsTo (hspace ▸ hy)) r hr hxy
      exact funext fun i => by
        simpa [h, PLHomeomorph.ofVertexEquiv] using congrFun this (e.symm i))
    fun u hu => by
      obtain ⟨x, hx, r, hr, hxu⟩ := hsurj u hu
      refine ⟨h.invFun x, hspace.symm ▸ h.mapsTo_inv hx, r, hr, ?_⟩
      rw [← hxu]
      exact congrArg Φ (funext fun w => congrArg x (e.symm_apply_apply w))
  obtain ⟨-, g, -, -, hg, hgψ⟩ := exists_inverse_of_injOn hfin hψ hbij.injOn
  rw [hbij.image_eq] at hg
  have hgmem : ∀ y ∈ geometricRealization (simplexBoundary n),
      g y ∈ geometricRealization L' ∧ ψ (g y) = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hgψ hx, ← hspace]
    exact ⟨hx, rfl⟩
  rw [hspace] at hψ hbij hgψ
  exact ⟨{
    toFun := ψ ∘ h.invFun
    invFun := h.toFun ∘ g
    mapsTo := hbij.mapsTo.comp h.mapsTo_inv
    mapsTo_inv := fun y hy => h.mapsTo (hgmem y hy).1
    leftInvOn := fun x hx => by
      rw [Function.comp_apply, Function.comp_apply, hgψ (h.mapsTo_inv hx), h.rightInvOn hx]
    rightInvOn := fun y hy => by
      rw [Function.comp_apply, Function.comp_apply, h.leftInvOn (hgmem y hy).1, (hgmem y hy).2]
    isPiecewiseAffineOn := hψ.comp h.isPiecewiseAffineOn_inv h.mapsTo_inv
    isPiecewiseAffineOn_inv := h.isPiecewiseAffineOn.comp hg fun y hy => (hgmem y hy).1 }⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The link of a vertex is a combinatorial sphere when vectors at its neighbours give a bijection
from the non-negative coefficient vectors supported in its simplices onto a space one dimension
higher. -/
theorem SimplicialComplex.isCombinatorialSphere_vertexLink_of_fan
    (K : AbstractSimplicialComplex V) (v : V) [Fintype (linkVertices K {v})]
    [FiniteDimensional ℝ F] (hdim : finrank ℝ F = n + 1) (a : V → F)
    (hinj : InjOn (fun z : V → ℝ => ∑ i, z i • a i)
      {z | (∀ i, 0 ≤ z i) ∧ ∃ t ∈ K.faces, v ∈ t ∧ ∀ i ∉ t.erase v, z i = 0})
    (hsurj : SurjOn (fun z : V → ℝ => ∑ i, z i • a i)
      {z | (∀ i, 0 ≤ z i) ∧ ∃ t ∈ K.faces, v ∈ t ∧ ∀ i ∉ t.erase v, z i = 0} univ) :
    IsCombinatorialSphere n (vertexLink K v) := by
  classical
  let E := LinearEquiv.ofFinrankEq F (EuclideanSpace ℝ (Fin (n + 1)))
    (hdim.trans finrank_euclideanSpace_fin.symm)
  let Φ := Fintype.linearCombination ℝ fun w : linkVertices K {v} => E (a w)
  let ext : (linkVertices K {v} → ℝ) → V → ℝ := fun x i =>
    if h : i ∈ linkVertices K {v} then x ⟨i, h⟩ else 0
  have hext : ∀ x, Φ x = E (∑ i, ext x i • a i) := fun x => by
    have h0 : ∀ i ∈ Finset.univ, i ∉ (Finset.univ.filter fun i => i ∈ linkVertices K {v}) →
        ext x i • a i = 0 := fun i _ hi => by
      rw [show ext x i = 0 from dif_neg fun h => hi (by simp [h]), zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ _) h0,
      Finset.sum_subtype _ (p := fun i => i ∈ linkVertices K {v}) (fun i => by simp)
        (fun i => ext x i • a i), map_sum,
      Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun w _ => by
      rw [map_smul, show ext x w = x w from dif_pos w.2]
  have hset : ∀ x ∈ geometricRealization (vertexLink K v), ∀ r : ℝ, 0 ≤ r →
      r • ext x ∈ {z : V → ℝ | (∀ i, 0 ≤ z i) ∧
        ∃ t ∈ K.faces, v ∈ t ∧ ∀ i ∉ t.erase v, z i = 0} := by
    intro x hx r hr
    obtain ⟨s, hs, ⟨h0, -⟩, hzero⟩ := mem_iUnion₂.1 hx
    refine ⟨fun i => mul_nonneg hr ?_, _, hs.2, Finset.mem_insert_self _ _, fun i hi => ?_⟩
    · simp only [ext]
      split_ifs with h
      · exact h0 _
      · exact le_rfl
    · simp only [Pi.smul_apply, smul_eq_mul, ext]
      split_ifs with h
      · rw [hzero _ fun hmem => hi (Finset.mem_erase.2 ⟨fun he => h.1 (by simp [he]),
          Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hmem)⟩), mul_zero]
      · exact mul_zero r
  have hext1 : ∀ x (w : linkVertices K {v}), ext x w = x w := fun x w => dif_pos w.2
  refine nonempty_plHomeomorph_simplexBoundary_of_fan _ Φ (fun x hx h0 => ?_)
    (fun x hx y hy r hr hxy => ?_) fun u hu => ?_
  · rw [hext, E.map_eq_zero_iff] at h0
    have h := hinj (hset x hx 1 zero_le_one) (hset x hx 0 le_rfl) (by simpa using h0)
    obtain ⟨s, -, ⟨-, h1⟩, -⟩ := mem_iUnion₂.1 hx
    have hx0 : ∀ w, x w = 0 := fun w => by simpa [hext1] using congrFun h w
    simp [hx0] at h1
  · rw [hext, hext, ← map_smul, E.injective.eq_iff, Finset.smul_sum] at hxy
    have h := hinj (hset x hx 1 zero_le_one) (hset y hy r hr.le)
      (by simpa [smul_smul] using hxy)
    have hxy' : ∀ w, x w = r * y w := fun w => by simpa [hext1] using congrFun h w
    obtain ⟨-, -, ⟨-, h1⟩, -⟩ := mem_iUnion₂.1 hx
    obtain ⟨-, -, ⟨-, h1'⟩, -⟩ := mem_iUnion₂.1 hy
    simp only [hxy', ← Finset.mul_sum, h1', mul_one] at h1
    exact funext fun w => by rw [hxy', h1, one_mul]
  · obtain ⟨z, ⟨hz0, t, ht, hv, hz⟩, hzu⟩ := hsurj (mem_univ (E.symm u))
    have hne : ∃ i, z i ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hu (E.symm.map_eq_zero_iff.1 (hzu.symm.trans ?_))
      simp [hall]
    obtain ⟨i₀, hi₀⟩ := hne
    have hmem : ∀ i, i ∈ t.erase v → i ∈ linkVertices K {v} := fun i hi =>
      ⟨by simpa using Finset.ne_of_mem_erase hi, (K.isRelLowerSet_faces ht).2
        (Finset.insert_subset (Finset.mem_of_mem_erase hi) (Finset.singleton_subset_iff.2 hv))
        (Finset.insert_nonempty _ _)⟩
    have hS : 0 < ∑ i, z i :=
      Finset.sum_pos' (fun i _ => hz0 i) ⟨i₀, Finset.mem_univ _, (hz0 i₀).lt_of_ne' hi₀⟩
    let x : linkVertices K {v} → ℝ := fun w => (∑ i, z i)⁻¹ * z w
    have hx : ext x = (∑ i, z i)⁻¹ • z := funext fun i => by
      simp only [ext, Pi.smul_apply, smul_eq_mul]
      split_ifs with h
      · rfl
      · rw [hz i fun hi => h (hmem i hi), mul_zero]
    have hne' : ((t.erase v).subtype (· ∈ linkVertices K {v})).Nonempty := by
      have hi : i₀ ∈ t.erase v := not_not.1 fun h => hi₀ (hz i₀ h)
      exact ⟨⟨i₀, hmem i₀ hi⟩, Finset.mem_subtype.2 hi⟩
    refine ⟨x, mem_iUnion₂.2 ⟨(t.erase v).subtype (· ∈ linkVertices K {v}), ⟨hne', ?_⟩,
      ⟨fun w => mul_nonneg (inv_nonneg.2 hS.le) (hz0 w), ?_⟩, fun w hw => ?_⟩,
      (∑ i, z i)⁻¹, inv_pos.2 hS, ?_⟩
    · rw [Finset.subtype_map_of_mem hmem, Finset.insert_erase hv]
      exact ht
    · have hsum : ∑ w : linkVertices K {v}, z w = ∑ i, z i :=
        (Finset.sum_subtype (Finset.univ.filter fun i => i ∈ linkVertices K {v})
          (fun i => by simp) z).symm.trans (Finset.sum_subset (Finset.subset_univ _)
            fun i _ hi => hz i fun h => hi (by simp [hmem i h]))
      rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hS.ne']
    · exact mul_eq_zero_of_right _ (hz w fun h => hw (Finset.mem_subtype.2 h))
    · have hzu' : ∑ i, z i • a i = E.symm u := hzu
      have : ∑ i, ext x i • a i = (∑ i, z i)⁻¹ • ∑ i, z i • a i := by
        simp only [hx, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
      rw [hext, this, hzu', map_smul, E.apply_symm_apply]

end Canon
