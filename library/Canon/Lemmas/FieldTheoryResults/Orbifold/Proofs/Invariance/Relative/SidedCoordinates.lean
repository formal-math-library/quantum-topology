/-
Vertex maps of a triangulated space cut straight by a linear wall.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.ManifoldAtlas
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.VertexMap

/-!
# Vertex maps with a straight wall

An affine function is of one sign on each face of a finite complex, and the two parts of the space
cut out by it are topological 3-manifolds whose boundaries are its zeros.  Charts of the two parts
at a point of the wall, that of the negative part corrected to the plane coordinates of the other
and turned over, give coordinates on the whole star in which the wall is the plane.  So a
subdivision has vertex maps sided for the signs of the function.

## Main results

* `Manifold3.exists_vertexMaps_of_coordinates`: vertex maps from coordinates on the stars.
* `Manifold3.exists_vertexMaps_wall`: vertex maps sided for the signs of the function.
-/

noncomputable section

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {M : Type*} [TopologicalSpace M] {f : E → M}

/-- **Vertex maps from coordinates on the stars.**  Piecewise affine coordinates, injective on the
closed star of each vertex, give vertex maps on a subdivision on whose faces they are affine: a
vertex of the subdivision takes those of a vertex of its carrier. -/
theorem exists_vertexMaps_of_coordinates [T2Space M] [CompactSpace M] (hK : K.faces.Finite)
    (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (c : E → E → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ v, ∀ s ∈ K.faces, v ∈ s → IsPiecewiseAffineOn (c v) (convexHull ℝ (s : Set E)))
    (hcinj : ∀ v, {v} ∈ K.faces →
      InjOn (c v) (⋃ s ∈ {s ∈ K.faces | v ∈ s}, convexHull ℝ (s : Set E))) :
    ∃ (R : SimplicialComplex ℝ E) (W : Weights M E) (P : VertexMaps W) (vtx : E → E),
      R.IsSubdivisionOf K ∧ W.faces = R.faces ∧
      (∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x) ∧ (∀ u, P.pos u = c (vtx u)) ∧
      ∀ u ∈ K.space, ∃ r ∈ K.faces, u ∈ openFace r ∧ vtx u ∈ r := by
  classical
  have hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite :=
    fun C _ => hK.subset fun s hs => hs.1
  -- on each face the walls between the pieces on which the coordinates are affine
  have hdata : ∀ s ∈ K.faces, ∃ H : Set (E →ᵃ[ℝ] ℝ), H.Finite ∧ ∀ v ∈ s, ∀ σ : Finset E,
      σ.Nonempty → convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) →
      (∀ ℓ ∈ H, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0)) →
      ∃ a : E →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn (c v) a (convexHull ℝ (σ : Set E)) := by
    intro s hs
    choose P hP hPcov hPaff using fun v : s =>
      (hc v s hs v.2).exists_polyhedral_cover (convex_convexHull ℝ _)
        (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    refine ⟨⋃ v : s, ⋃ Q ∈ P v,
        ((↑) : (E →ᴬ[ℝ] ℝ) → E →ᵃ[ℝ] ℝ) '' (Q : Set (E →ᴬ[ℝ] ℝ)),
      finite_iUnion fun v => (hP v).biUnion fun Q _ => Q.finite_toSet.image _,
      fun v hv σ hσ hσs hsign => ?_⟩
    obtain ⟨Q, hQ, hcQ⟩ := hPcov ⟨v, hv⟩ _
      (hσs (openFace_subset_convexHull σ (SimplicialComplex.mean_mem_openFace hσ)))
    obtain ⟨a, ha⟩ := hPaff ⟨v, hv⟩ Q hQ
    refine ⟨a, fun z hz => ha ⟨hσs hz, fun ℓ hℓ => ?_⟩⟩
    rcases SimplicialComplex.sign_eq_zero_or_eq_of_weakSign hσ (hsign _
      (mem_iUnion.2 ⟨⟨v, hv⟩, mem_iUnion₂.2 ⟨Q, hQ, mem_image_of_mem _ hℓ⟩⟩)) hz with h | h
    · exact (sign_eq_zero_iff.1 h).ge
    · exact not_lt.1 fun hlt => (sign_eq_neg_one_iff.1 (h.symm.trans (sign_neg hlt))).not_ge
        (hcQ ℓ hℓ)
  choose! H hH hgood using hdata
  obtain ⟨R, -, hR, hsign⟩ := SimplicialComplex.exists_subdivision_sign_locallyFinite K
    (isStarFinite_of_finite_meet hfin) hK.countable H hH
  have hbijR : BijOn f R.space univ := hR.1.symm ▸ hbij
  have hcontR : ∀ σ ∈ R.faces, ContinuousOn f (convexHull ℝ (σ : Set E)) := fun σ hσ => by
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    exact (hcont s hs).mono hσs
  obtain ⟨W, hWf, hWw⟩ := exists_weights hbijR hcontR fun C hC =>
    finite_meet_of_isSubdivisionOf hR hfin hC
  -- a vertex of the given complex for each point of its space
  have hvtx : ∀ u : E, ∃ v, u ∈ K.space → ∃ r ∈ K.faces, u ∈ openFace r ∧ v ∈ r := fun u => by
    by_cases hu : u ∈ K.space
    · obtain ⟨r, hr, hur⟩ := exists_face_mem_openFace K hu
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hr
      exact ⟨v, fun _ => ⟨r, hr, hur, hv⟩⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose vtx hvtx using hvtx
  -- on the open star the map is the coordinate map of the chosen vertex
  have key : ∀ u, ∀ p ∈ W.openStar {u}, ∃ x : E, f x = p ∧
      (x ∈ ⋃ s ∈ {s ∈ K.faces | vtx u ∈ s}, convexHull ℝ (s : Set E)) ∧
      {vtx u} ∈ K.faces ∧ W.linearMapAt (fun y => c (vtx u) y) u p = c (vtx u) x := by
    intro u p hp
    obtain ⟨x, hx, rfl⟩ := hbijR.surjOn (mem_univ p)
    obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R hx
    have hcar : W.carrier (f x) = σ := by
      ext y
      rw [W.mem_carrier, hWw y x hx, bary_pos_iff hσ hxσ]
    have huσ : u ∈ σ := hcar ▸ hp (Finset.mem_singleton_self u)
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    have hus : u ∈ convexHull ℝ (s : Set E) := hσs (subset_convexHull ℝ _ huσ)
    obtain ⟨r, hr, hur, hvr⟩ := hvtx u (K.convexHull_subset_space hs hus)
    have hv : vtx u ∈ s := face_subset_of_mem hr hs hur hus hvr
    obtain ⟨a, ha⟩ := hgood s hs (vtx u) hv σ (R.nonempty_of_mem_faces hσ) hσs
      fun ℓ hℓ => hsign σ hσ s hs hσs ℓ hℓ
    obtain ⟨-, -, h2, h3⟩ := bary_spec hσ (openFace_subset_convexHull σ hxσ)
    refine ⟨x, rfl, mem_iUnion₂.2 ⟨s, ⟨hs, hv⟩, hσs (openFace_subset_convexHull σ hxσ)⟩,
      K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _), ?_⟩
    rw [Weights.linearMapAt_eq_carrier _ hp, hcar, ha (openFace_subset_convexHull σ hxσ)]
    conv_rhs => rw [← h3, affine_sum_smul a h2]
    exact Finset.sum_congr rfl fun y hy => by rw [hWw y x hx, ha (subset_convexHull ℝ _ hy)]
  refine ⟨R, W, ⟨fun u y => c (vtx u) y, fun u p hp q hq h => ?_⟩, vtx, hR, hWf, hWw,
    fun u => rfl, hvtx⟩
  obtain ⟨x, rfl, hxB, hvK, hx'⟩ := key u p hp
  obtain ⟨x', rfl, hxB', -, hx''⟩ := key u q hq
  rw [hx', hx''] at h
  exact congrArg f (hcinj _ hvK hxB hxB' h)

/-- A contraction towards a point carries a compact set into a given neighbourhood of the point. -/
theorem exists_contraction_mem {B O : Set E} {v : E} (hB : IsCompact B) (hO : O ∈ 𝓝 v) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ a ∈ B, v + l • (a - v) ∈ O := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨C, hC⟩ := (hB.image (by fun_prop : Continuous fun a => ‖a - v‖)).bddAbove
  set C' := max C 0 + 1
  have hC' : 0 < C' := by positivity
  refine ⟨min 1 (δ / (2 * C')), lt_min one_pos (by positivity), min_le_left _ _,
    fun a ha => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (lt_min one_pos (by positivity)).le]
  calc min 1 (δ / (2 * C')) * ‖a - v‖ ≤ δ / (2 * C') * C' := by
        gcongr
        · exact min_le_right _ _
        · exact (hC (mem_image_of_mem _ ha)).trans ((le_max_left C 0).trans (by simp [C']))
    _ = δ / 2 := by field_simp
    _ < δ := half_lt_self hδ

/-- An affine function which is of one sign on a face is nonnegative or nonpositive on its hull. -/
theorem convexHull_oneSided {η : E →ᴬ[ℝ] ℝ} {s : Finset E}
    (hs : (∀ v ∈ s, 0 ≤ η v) ∨ ∀ v ∈ s, η v ≤ 0) :
    (∀ x ∈ convexHull ℝ (s : Set E), 0 ≤ η x) ∨ ∀ x ∈ convexHull ℝ (s : Set E), η x ≤ 0 := by
  refine hs.imp (fun h x hx => ?_) fun h x hx => ?_
  · exact convexHull_min (t := η ⁻¹' Ici 0) h ((convex_Ici 0).affine_preimage η.toAffineMap) hx
  · exact convexHull_min (t := η ⁻¹' Iic 0) h ((convex_Iic 0).affine_preimage η.toAffineMap) hx

/-- An affine function which is of one sign on a face vanishes at an interior point only when it
vanishes on the whole face. -/
theorem eq_zero_of_openFace {η : E →ᴬ[ℝ] ℝ} {s : Finset E}
    (hs : (∀ v ∈ s, 0 ≤ η v) ∨ ∀ v ∈ s, η v ≤ 0) {x : E} (hx : x ∈ openFace s) (h0 : η x = 0)
    {v : E} (hv : v ∈ s) : η v = 0 := by
  obtain ⟨w, hw, hw1, rfl⟩ := hx
  rw [affine_sum_smul η hw1] at h0
  rcases hs with h | h
  · exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
      mul_nonneg (hw u hu).le (h u hu)).1 h0 v hv)).resolve_left (hw v hv).ne'
  · exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun u hu =>
      mul_nonpos_of_nonneg_of_nonpos (hw u hu).le (h u hu)).1 h0 v hv)).resolve_left (hw v hv).ne'

/-- The part of the space where a function of one sign on each face is not negative is the space
of a finite complex. -/
theorem exists_sideComplex (hK : K.faces.Finite) (η : E →ᴬ[ℝ] ℝ)
    (hη : ∀ s ∈ K.faces, (∀ v ∈ s, 0 ≤ η v) ∨ ∀ v ∈ s, η v ≤ 0) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∩ {x | 0 ≤ η x} := by
  refine ⟨{
    faces := {s ∈ K.faces | ∀ v ∈ s, 0 ≤ η v}
    isRelLowerSet_faces := fun s hs => ⟨K.nonempty_of_mem_faces hs.1,
      fun t ht hne => ⟨K.down_closed hs.1 ht hne, fun v hv => hs.2 v (ht hv)⟩⟩
    indep := fun hs => K.indep hs.1
    inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 },
    hK.subset fun s hs => hs.1, ?_⟩
  refine subset_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact ⟨K.convexHull_subset_space hs.1 hxs, convexHull_min (t := η ⁻¹' Ici 0) hs.2
      ((convex_Ici 0).affine_preimage η.toAffineMap) hxs⟩
  · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
    refine SimplicialComplex.mem_space_iff.2
      ⟨s, ⟨hs, fun v hv => ?_⟩, openFace_subset_convexHull s hxs⟩
    rcases hη s hs with h | h
    · exact h v hv
    · exact (eq_zero_of_openFace (.inr h) hxs (le_antisymm ((convexHull_oneSided (.inr h)).elim
        (fun h' => convexHull_min (t := η ⁻¹' Iic 0) h
          ((convex_Iic 0).affine_preimage η.toAffineMap) (openFace_subset_convexHull s hxs))
        fun h' => h' x (openFace_subset_convexHull s hxs)) hx.2) hv).ge

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- In a chart of a polyhedral manifold the boundary points are those of height zero. -/
theorem chart_eq_zero_iff {X U : Set E} {g : E → Fin 3 → ℝ} (hX : IsPLManifoldSet 3 X)
    (hg : IsPLChartOn 3 X U g) {η : E → ℝ}
    (hbd : ∀ x : X, x ∈ manifoldBoundary 3 X ↔ η x = 0) {x : E} (hx : x ∈ X ∩ U) :
    g x 0 = 0 ↔ η x = 0 := by
  rw [← hg.mem_plBoundary_iff hx, mem_plBoundary_iff_mem_manifoldBoundary hX ⟨x, hx.1⟩, hbd]

/-- **Coordinates straight at the wall.**  At a point of the wall the charts of the two parts,
the second corrected on the plane, give piecewise affine coordinates on the closed star whose
first has the sign of the function. -/
theorem exists_wallCoordinates (hK : K.faces.Finite) (η : E →ᴬ[ℝ] ℝ)
    (hη : ∀ s ∈ K.faces, (∀ v ∈ s, 0 ≤ η v) ∨ ∀ v ∈ s, η v ≤ 0)
    (hpos : IsPLManifoldSet 3 (K.space ∩ {x | 0 ≤ η x}))
    (hneg : IsPLManifoldSet 3 (K.space ∩ {x | η x ≤ 0}))
    (hbpos : ∀ x : (K.space ∩ {x | 0 ≤ η x} : Set E),
      x ∈ manifoldBoundary 3 (K.space ∩ {x | 0 ≤ η x} : Set E) ↔ η x = 0)
    (hbneg : ∀ x : (K.space ∩ {x | η x ≤ 0} : Set E),
      x ∈ manifoldBoundary 3 (K.space ∩ {x | η x ≤ 0} : Set E) ↔ η x = 0)
    {v : E} (hv : {v} ∈ K.faces) :
    ∃ c : E → EuclideanSpace ℝ (Fin 3),
      (∀ s ∈ K.faces, v ∈ s → IsPiecewiseAffineOn c (convexHull ℝ (s : Set E))) ∧
        InjOn c (⋃ s ∈ {s ∈ K.faces | v ∈ s}, convexHull ℝ (s : Set E)) ∧
        (η v = 0 → ∀ s ∈ K.faces, v ∈ s → ∀ x ∈ convexHull ℝ (s : Set E),
          SignType.sign (c x 0) = SignType.sign (η x)) := by
  classical
  have : Nonempty E := ⟨v⟩
  set Xp := K.space ∩ {x | 0 ≤ η x}
  set Xn := K.space ∩ {x | η x ≤ 0}
  set B := ⋃ s ∈ {s ∈ K.faces | v ∈ s}, convexHull ℝ (s : Set E)
  have hB : IsCompact B := (hK.subset fun s hs => hs.1).isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hvK : v ∈ K.space :=
    K.convexHull_subset_space hv (subset_convexHull ℝ _ (Finset.mem_singleton_self v))
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm
  have he : ∀ {S : Set E} {g : E → Fin 3 → ℝ}, IsPiecewiseAffineOn g S →
      IsPiecewiseAffineOn (fun x => e (g x)) S := fun hg =>
    (isPiecewiseAffineOn_continuousAffineMap e.toContinuousLinearMap.toContinuousAffineMap
      univ).comp hg fun _ _ => trivial
  -- on the star the contraction stays in the face
  have hin : ∀ {l : ℝ}, 0 < l → l ≤ 1 → ∀ {s}, s ∈ K.faces → v ∈ s →
      ∀ a ∈ convexHull ℝ (s : Set E), v + l • (a - v) ∈ convexHull ℝ (s : Set E) :=
    fun h0 h1 s _ hvs a ha => (convex_convexHull ℝ _).add_smul_sub_mem
      (subset_convexHull ℝ _ hvs) ha ⟨h0.le, h1⟩
  have hηc : ∀ (l : ℝ) (a : E), η (v + l • (a - v)) = η v + l * (η a - η v) := fun l a => by
    have := η.toAffineMap.apply_lineMap v a l
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', add_comm] at this
    simpa [smul_eq_mul, add_comm] using this
  -- the coordinates of a part to which the whole star belongs
  have hone : ∀ (X : Set E), IsPLManifoldSet 3 X → η v ≠ 0 →
      (∀ s ∈ K.faces, v ∈ s → convexHull ℝ (s : Set E) ⊆ X) →
      ∃ c : E → EuclideanSpace ℝ (Fin 3),
        (∀ s ∈ K.faces, v ∈ s → IsPiecewiseAffineOn c (convexHull ℝ (s : Set E))) ∧
          InjOn c B ∧ (η v = 0 → ∀ s ∈ K.faces, v ∈ s → ∀ x ∈ convexHull ℝ (s : Set E),
            SignType.sign (c x 0) = SignType.sign (η x)) := by
    intro X hX hv0 hsub
    obtain ⟨U, g, hg, hvU⟩ := hX v (hsub _ hv (Finset.mem_singleton_self v)
      (subset_convexHull ℝ _ (Finset.mem_singleton_self v)))
    obtain ⟨l, hl, hl1, hlU⟩ := exists_contraction_mem hB (hg.isOpen.mem_nhds hvU)
    let h : E →ᴬ[ℝ] E := ContinuousAffineMap.const ℝ E v +
      l • (ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E v)
    have hh : ∀ a, h a = v + l • (a - v) := fun a => by simp [h]
    have hmaps : ∀ s ∈ K.faces, v ∈ s → MapsTo h (convexHull ℝ (s : Set E)) (X ∩ U) :=
      fun s hs hvs a ha => by
        rw [hh]
        exact ⟨hsub s hs hvs (hin hl hl1 hs hvs a ha), hlU a (mem_biUnion ⟨hs, hvs⟩ ha)⟩
    refine ⟨fun a => e (g (h a)), fun s hs hvs => he (hg.isPiecewiseAffineOn.comp
      (isPiecewiseAffineOn_continuousAffineMap h _) (hmaps s hs hvs)), ?_,
      fun h0 => absurd h0 hv0⟩
    intro a ha b hb hab
    obtain ⟨s, hs, has⟩ := mem_iUnion₂.1 ha
    obtain ⟨t, ht, hbt⟩ := mem_iUnion₂.1 hb
    have := hg.injOn (hmaps s hs.1 hs.2 has) (hmaps t ht.1 ht.2 hbt) (e.injective hab)
    rw [hh, hh, add_right_inj] at this
    exact sub_left_injective (smul_right_injective E hl.ne' this)
  rcases lt_trichotomy (η v) 0 with hv0 | hv0 | hv0
  · refine hone Xn hneg hv0.ne fun s hs hvs x hx => ⟨K.convexHull_subset_space hs hx, ?_⟩
    rcases hη s hs with h | h
    · exact absurd hv0 (h v hvs).not_gt
    · exact (convexHull_oneSided (.inr h)).elim (fun h' => absurd hv0
        (h' v (subset_convexHull ℝ _ hvs)).not_gt) fun h' => h' x hx
  swap
  · refine hone Xp hpos hv0.ne' fun s hs hvs x hx => ⟨K.convexHull_subset_space hs hx, ?_⟩
    rcases convexHull_oneSided (hη s hs) with h | h
    · exact h x hx
    · exact absurd hv0 (h v (subset_convexHull ℝ _ hvs)).not_gt
  -- the two charts, and the plane correction
  obtain ⟨Up, gp, hgp, hvp⟩ := hpos v ⟨hvK, hv0.ge⟩
  obtain ⟨Un, gn, hgn, hvn⟩ := hneg v ⟨hvK, hv0.le⟩
  obtain ⟨Ln, hLn, hLnX⟩ := exists_sideComplex hK (-η) fun s hs =>
    (hη s hs).symm.imp (fun h u hu => by simpa using h u hu) fun h u hu => by simpa using h u hu
  have hLn' : Ln.space = Xn := hLnX.trans (congrArg (K.space ∩ ·) (Set.ext fun x => by simp))
  set inv := invFunOn gn (Xn ∩ Un) with hinvdef
  have hinvPA : IsPiecewiseAffineOn inv (gn '' (Xn ∩ Un)) := by
    have := (hLn' ▸ hgn : IsPLChartOn 3 Ln.space Un gn).isPiecewiseAffineOn_invFunOn hLn
    rwa [hLn'] at this
  let L0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i =>
    if i = 0 then 0 else ContinuousLinearMap.proj i
  have hL0 : ∀ (y : Fin 3 → ℝ) i, L0 y i = if i = 0 then 0 else y i := fun y i => by
    by_cases hi : i = 0 <;> simp [L0, hi]
  obtain ⟨W, hW, hWeq⟩ := hgn.exists_isOpen
  have himg : ∀ x, L0 (gn x) ∈ W → L0 (gn x) ∈ gn '' (Xn ∩ Un) := fun x hx =>
    hWeq.superset ⟨hx, (hL0 (gn x) 0).ge.trans' (by simp)⟩
  -- the set where the correction is defined
  have hgv : L0 (gn v) = gn v := funext fun i => by
    rw [hL0]
    split_ifs with hi
    · exact hi ▸ ((chart_eq_zero_iff hneg hgn hbneg ⟨⟨hvK, hv0.le⟩, hvn⟩).2 hv0).symm
    · rfl
  have hinvv : inv (gn v) = v := hgn.injOn.leftInvOn_invFunOn ⟨⟨hvK, hv0.le⟩, hvn⟩
  have hcgn : ContinuousWithinAt (fun x => L0 (gn x)) (Xn ∩ Un) v :=
    L0.continuous.continuousAt.comp_continuousWithinAt
      (hgn.continuousOn v ⟨⟨hvK, hv0.le⟩, hvn⟩)
  set D := {x ∈ Xn ∩ Un | L0 (gn x) ∈ W}
  have hD : ∀ᶠ x in 𝓝[Xn] v, x ∈ D ∧ inv (L0 (gn x)) ∈ Up := by
    rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hgn.isOpen.mem_nhds hvn)), inter_comm]
    have hvW : L0 (gn v) ∈ W := by
      rw [hgv]
      exact (hWeq.subset (mem_image_of_mem gn ⟨⟨hvK, hv0.le⟩, hvn⟩)).1
    have h1 : ∀ᶠ x in 𝓝[Xn ∩ Un] v, L0 (gn x) ∈ gn '' (Xn ∩ Un) :=
      (hcgn.eventually_mem (hW.mem_nhds hvW)).mono himg
    have h2 : Tendsto (fun x => inv (L0 (gn x))) (𝓝[Xn ∩ Un] v) (𝓝 v) := by
      have h3 := (hinvPA.1 _ (mem_image_of_mem gn ⟨⟨hvK, hv0.le⟩, hvn⟩)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hgv ▸ hcgn.tendsto, h1⟩)
      rw [hinvv] at h3
      exact h3
    filter_upwards [hcgn.eventually_mem (hW.mem_nhds hvW), self_mem_nhdsWithin,
      h2.eventually_mem (hgp.isOpen.mem_nhds hvp)] with x hx hxX hxp
    exact ⟨⟨hxX, hx⟩, hxp⟩
  obtain ⟨O, hO, hOD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hD
  obtain ⟨l, hl, hl1, hlO⟩ :=
    exists_contraction_mem hB (Filter.inter_mem hO (hgp.isOpen.mem_nhds hvp))
  let h : E →ᴬ[ℝ] E := ContinuousAffineMap.const ℝ E v +
    l • (ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E v)
  have hh : ∀ a, h a = v + l • (a - v) := fun a => by simp [h]
  have hηh : ∀ a, η (h a) = l * η a := fun a => by rw [hh, hηc, hv0]; ring
  -- the corrected chart of the negative part
  set Γ := fun x => gp (inv (L0 (gn x)))
  set Φn := fun x => Γ x - gn x 0 • (Pi.single 0 1 : Fin 3 → ℝ)
  have hwall : ∀ x ∈ D, inv (L0 (gn x)) ∈ Xp ∧ η (inv (L0 (gn x))) = 0 ∧
      gn (inv (L0 (gn x))) = L0 (gn x) ∧ inv (L0 (gn x)) ∈ Xn ∩ Un := fun x hx => by
    have hm := himg x hx.2
    have hmem := invFunOn_mem hm
    have heq : gn (inv (L0 (gn x))) = L0 (gn x) := invFunOn_eq hm
    have h0 : η (inv (L0 (gn x))) = 0 := (chart_eq_zero_iff hneg hgn hbneg hmem).1
      (by rw [heq, hL0, if_pos rfl])
    exact ⟨⟨hmem.1.1, h0.ge⟩, h0, heq, hmem⟩
  have hΓ0 : ∀ x ∈ D, inv (L0 (gn x)) ∈ Up → Γ x 0 = 0 := fun x hx hxp =>
    (chart_eq_zero_iff hpos hgp hbpos ⟨(hwall x hx).1, hxp⟩).2 (hwall x hx).2.1
  have hΦn0 : ∀ x ∈ D, inv (L0 (gn x)) ∈ Up → Φn x 0 = -gn x 0 := fun x hx hxp => by
    simp [Φn, hΓ0 x hx hxp]
  -- the two agree on the wall
  have hagree : ∀ x ∈ D, inv (L0 (gn x)) ∈ Up → η x = 0 → Φn x = gp x := fun x hx hxp h0 => by
    have hg0 := (chart_eq_zero_iff hneg hgn hbneg hx.1).2 h0
    have : L0 (gn x) = gn x := funext fun i => by
      rw [hL0]
      split_ifs with hi
      · exact hi ▸ hg0.symm
      · rfl
    simp only [Φn, Γ, this, hg0, zero_smul, sub_zero]
    rw [show inv (gn x) = x from hgn.injOn.leftInvOn_invFunOn hx.1]
  let c : E → EuclideanSpace ℝ (Fin 3) := fun a =>
    e (if 0 ≤ η (h a) then gp (h a) else Φn (h a))
  -- where the contracted star lies
  have hp : ∀ s ∈ K.faces, v ∈ s → ∀ a ∈ convexHull ℝ (s : Set E), 0 ≤ η (h a) →
      h a ∈ Xp ∩ Up := fun s hs hvs a ha h0 =>
    ⟨⟨K.convexHull_subset_space hs (hh a ▸ hin hl hl1 hs hvs a ha), h0⟩,
      hh a ▸ (hlO a (mem_biUnion ⟨hs, hvs⟩ ha)).2⟩
  have hn : ∀ s ∈ K.faces, v ∈ s → ∀ a ∈ convexHull ℝ (s : Set E), η (h a) ≤ 0 →
      h a ∈ D ∧ inv (L0 (gn (h a))) ∈ Up := fun s hs hvs a ha h0 =>
    hOD ⟨hh a ▸ (hlO a (mem_biUnion ⟨hs, hvs⟩ ha)).1,
      K.convexHull_subset_space hs (hh a ▸ hin hl hl1 hs hvs a ha), h0⟩
  have hc : ∀ s ∈ K.faces, v ∈ s → ∀ a ∈ convexHull ℝ (s : Set E), η (h a) ≤ 0 →
      c a = e (Φn (h a)) := fun s hs hvs a ha h0 => by
    simp only [c]
    split_ifs with h1
    · obtain ⟨hD', hp'⟩ := hn s hs hvs a ha h0
      rw [hagree _ hD' hp' (le_antisymm h0 h1)]
    · rfl
  have hsign : ∀ s ∈ K.faces, v ∈ s → ∀ a ∈ convexHull ℝ (s : Set E),
      SignType.sign (c a 0) = SignType.sign (η a) := by
    intro s hs hvs a ha
    have hla : SignType.sign (η (h a)) = SignType.sign (η a) := by
      rw [hηh, sign_mul, sign_pos hl, one_mul]
    rw [← hla]
    rcases le_total (η (h a)) 0 with h0 | h0
    · rw [hc s hs hvs a ha h0]
      obtain ⟨hD', hp'⟩ := hn s hs hvs a ha h0
      show SignType.sign (Φn (h a) 0) = _
      rw [hΦn0 _ hD' hp']
      rcases h0.lt_or_eq with h0 | h0
      · rw [sign_neg h0, sign_neg (neg_lt_zero.2 ((hgn.nonneg hD'.1).lt_of_ne' fun hg =>
          h0.ne ((chart_eq_zero_iff hneg hgn hbneg hD'.1).1 hg)))]
      · rw [h0, (chart_eq_zero_iff hneg hgn hbneg hD'.1).2 h0, neg_zero]
    · simp only [c, if_pos h0]
      show SignType.sign (gp (h a) 0) = _
      have hm := hp s hs hvs a ha h0
      rcases h0.lt_or_eq with h0 | h0
      · rw [sign_pos h0, sign_pos ((hgp.nonneg hm).lt_of_ne' fun hg =>
          h0.ne' ((chart_eq_zero_iff hpos hgp hbpos hm).1 hg))]
      · rw [← h0, (chart_eq_zero_iff hpos hgp hbpos hm).2 h0.symm]
  refine ⟨c, fun s hs hvs => ?_, ?_, fun _ => hsign⟩
  · have hhPA := isPiecewiseAffineOn_continuousAffineMap h (convexHull ℝ (s : Set E))
    rcases convexHull_oneSided (hη s hs) with hside | hside
    · exact (he (hgp.isPiecewiseAffineOn.comp hhPA fun a ha => hp s hs hvs a ha
        (hηh a ▸ mul_nonneg hl.le (hside a ha)))).congr fun a ha => by
          simp [c, hηh, mul_nonneg hl.le (hside a ha)]
    · have hle : ∀ a ∈ convexHull ℝ (s : Set E), η (h a) ≤ 0 := fun a ha =>
        hηh a ▸ mul_nonpos_of_nonneg_of_nonpos hl.le (hside a ha)
      have hgnh : IsPiecewiseAffineOn (fun a => gn (h a)) (convexHull ℝ (s : Set E)) :=
        hgn.isPiecewiseAffineOn.comp hhPA fun a ha => (hn s hs hvs a ha (hle a ha)).1.1
      have hinvh : IsPiecewiseAffineOn (fun a => inv (L0 (gn (h a))))
          (convexHull ℝ (s : Set E)) :=
        hinvPA.comp ((isPiecewiseAffineOn_continuousAffineMap L0.toContinuousAffineMap
            univ).comp hgnh fun _ _ => trivial) fun a ha =>
          himg _ (hn s hs hvs a ha (hle a ha)).1.2
      have hΓh : IsPiecewiseAffineOn (fun a => Γ (h a)) (convexHull ℝ (s : Set E)) :=
        hgp.isPiecewiseAffineOn.comp hinvh fun a ha =>
          ⟨(hwall _ (hn s hs hvs a ha (hle a ha)).1).1, (hn s hs hvs a ha (hle a ha)).2⟩
      let A : (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.fst ℝ _ _ -
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ _ _)).smulRight (Pi.single 0 1)
      have hΦh : IsPiecewiseAffineOn (fun a => Φn (h a)) (convexHull ℝ (s : Set E)) :=
        ((isPiecewiseAffineOn_continuousAffineMap A.toContinuousAffineMap univ).comp
          (hΓh.prodMk hgnh) fun _ _ => trivial).congr fun a _ => by simp [A, Φn]
      exact (he hΦh).congr fun a ha => hc s hs hvs a ha (hle a ha)
  · intro a ha b hb hab
    obtain ⟨s, ⟨hs, hvs⟩, has⟩ := mem_iUnion₂.1 ha
    obtain ⟨t, ⟨ht, hvt⟩, hbt⟩ := mem_iUnion₂.1 hb
    suffices h a = h b by
      rw [hh, hh, add_right_inj] at this
      exact sub_left_injective (smul_right_injective E hl.ne' this)
    have hsg : SignType.sign (η (h a)) = SignType.sign (η (h b)) := by
      rw [hηh, hηh, sign_mul, sign_mul, ← hsign s hs hvs a has, ← hsign t ht hvt b hbt, hab]
    rcases le_or_gt 0 (η (h a)) with h0 | h0
    · have h0' : 0 ≤ η (h b) := sign_nonneg_iff.1 (hsg ▸ sign_nonneg_iff.2 h0)
      simp only [c, if_pos h0, if_pos h0'] at hab
      exact hgp.injOn (hp s hs hvs a has h0) (hp t ht hvt b hbt h0') (e.injective hab)
    · have h0' : η (h b) < 0 := sign_eq_neg_one_iff.1 (hsg.symm.trans (sign_neg h0))
      obtain ⟨hDa, hpa⟩ := hn s hs hvs a has h0.le
      obtain ⟨hDb, hpb⟩ := hn t ht hvt b hbt h0'.le
      rw [hc s hs hvs a has h0.le, hc t ht hvt b hbt h0'.le] at hab
      have hΦ : Φn (h a) = Φn (h b) := e.injective hab
      have hg0 : gn (h a) 0 = gn (h b) 0 := by
        have := congrFun hΦ 0
        rw [hΦn0 _ hDa hpa, hΦn0 _ hDb hpb, neg_inj] at this
        exact this
      have hΓeq : Γ (h a) = Γ (h b) := by
        simpa [Φn, hg0] using hΦ
      have hinveq := hgp.injOn ⟨(hwall _ hDa).1, hpa⟩ ⟨(hwall _ hDb).1, hpb⟩ hΓeq
      have hL : L0 (gn (h a)) = L0 (gn (h b)) := by
        rw [← (hwall _ hDa).2.2.1, ← (hwall _ hDb).2.2.1, hinveq]
      refine hgn.injOn hDa.1 hDb.1 (funext fun i => ?_)
      by_cases hi : i = 0
      · exact hi ▸ hg0
      · simpa [hL0, hi] using congrFun hL i

/-- **Vertex maps sided for a wall.**  When an affine function is of one sign on each face and the
two parts it cuts from the space are 3-manifolds bounded by its zeros, a subdivision has vertex
maps sided for its signs. -/
theorem exists_vertexMaps_wall [T2Space M] [CompactSpace M]
    (hK : K.faces.Finite) (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E))) (η : E →ᴬ[ℝ] ℝ)
    (hη : ∀ s ∈ K.faces, (∀ v ∈ s, 0 ≤ η v) ∨ ∀ v ∈ s, η v ≤ 0)
    (hpos : IsTopologicalManifoldWithBoundary 3 (K.space ∩ {x | 0 ≤ η x} : Set E))
    (hneg : IsTopologicalManifoldWithBoundary 3 (K.space ∩ {x | η x ≤ 0} : Set E))
    (hbpos : ∀ x : (K.space ∩ {x | 0 ≤ η x} : Set E),
      x ∈ manifoldBoundary 3 (K.space ∩ {x | 0 ≤ η x} : Set E) ↔ η x = 0)
    (hbneg : ∀ x : (K.space ∩ {x | η x ≤ 0} : Set E),
      x ∈ manifoldBoundary 3 (K.space ∩ {x | η x ≤ 0} : Set E) ↔ η x = 0) :
    ∃ (R : SimplicialComplex ℝ E) (W : Weights M E) (P : VertexMaps W),
      R.IsSubdivisionOf K ∧ W.faces = R.faces ∧
      (∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x) ∧
      P.IsSided (fun u => SignType.sign (η u)) ∧
      ∀ x ∈ K.space, SignType.sign (W.height (fun u => SignType.sign (η u)) (f x)) =
        SignType.sign (η x) := by
  classical
  obtain ⟨Lp, hLp, hLpX⟩ := exists_sideComplex hK η hη
  obtain ⟨Ln, hLn, hLnX⟩ := exists_sideComplex hK (-η) fun s hs =>
    (hη s hs).symm.imp (fun h u hu => by simpa using h u hu) fun h u hu => by simpa using h u hu
  have hLn' : Ln.space = K.space ∩ {x | η x ≤ 0} :=
    hLnX.trans (congrArg (K.space ∩ ·) (Set.ext fun x => by simp))
  have hPp : IsPLManifoldSet 3 (K.space ∩ {x | 0 ≤ η x}) :=
    hLpX ▸ isPLManifoldSet_of_isTopologicalManifoldWithBoundary hLp (hLpX.symm ▸ hpos)
  have hPn : IsPLManifoldSet 3 (K.space ∩ {x | η x ≤ 0}) :=
    hLn' ▸ isPLManifoldSet_of_isTopologicalManifoldWithBoundary hLn (hLn'.symm ▸ hneg)
  choose! c hc hcinj hcsign using fun v (hv : {v} ∈ K.faces) =>
    exists_wallCoordinates hK η hη hPp hPn hbpos hbneg hv
  have hvs : ∀ s ∈ K.faces, ∀ v ∈ s, {v} ∈ K.faces := fun s hs v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨R, W, P, vtx, hR, hWf, hWw, hPpos, hvtx⟩ := exists_vertexMaps_of_coordinates hK hbij
    hcont c (fun v s hs hv => hc v (hvs s hs v hv) s hs hv) hcinj
  have hone : ∀ σ ∈ R.faces, (∀ u ∈ σ, 0 ≤ η u) ∨ ∀ u ∈ σ, η u ≤ 0 := fun σ hσ => by
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    exact (convexHull_oneSided (hη s hs)).imp (fun h u hu => h u (hσs (subset_convexHull ℝ _ hu)))
      fun h u hu => h u (hσs (subset_convexHull ℝ _ hu))
  refine ⟨R, W, P, hR, hWf, hWw, ⟨fun σ hσ => ?_, fun σ hσ u hu hu0 y hy => ?_⟩, fun x hx => ?_⟩
  · exact (hone σ (hWf ▸ hσ)).imp (fun h u hu => sign_nonneg_iff.2 (h u hu))
      fun h u hu => sign_nonpos_iff.2 (h u hu)
  · rw [hWf] at hσ
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    have hus := hσs (subset_convexHull ℝ _ hu)
    obtain ⟨r, hr, hur, hvr⟩ := hvtx u (K.convexHull_subset_space hs hus)
    have hv0 : η (vtx u) = 0 := eq_zero_of_openFace (hη r hr) hur (sign_eq_zero_iff.1 hu0) hvr
    rw [hPpos u]
    exact hcsign (vtx u) (hvs r hr _ hvr) hv0 s hs (face_subset_of_mem hr hs hur hus hvr) y
      (hσs (subset_convexHull ℝ _ hy))
  · rw [← hR.1] at hx
    obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R hx
    have hcar : W.carrier (f x) = σ := by
      ext y
      rw [W.mem_carrier, hWw y x hx, bary_pos_iff hσ hxσ]
    obtain ⟨-, -, h2, h3⟩ := bary_spec hσ (openFace_subset_convexHull σ hxσ)
    conv_rhs => rw [← h3, affine_sum_smul η h2]
    rw [Weights.height, hcar]
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl fun u hu => by rw [hWw u x hx]]
    refine sign_sum_eq (fun u hu => (bary_spec hσ (openFace_subset_convexHull σ hxσ)).1 u)
      (fun u hu => ?_) (hone σ hσ)
    rcases lt_trichotomy (η u) 0 with h | h | h <;> simp [h]

end Manifold3
