/-
A subdivision of a shadowed manifold with charts at the points of the shadow.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.ModelScale
import Canon.Lemmas.HandleCalculus.LineField.Proofs.PositiveCube
import Canon.Lemmas.HandleCalculus.LineField.Transition
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchWindow
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SimpleTriangulation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Interior

/-!
# The setting of the boundary of a shadowed manifold

Let `X` be a flat simple subpolyhedron of an oriented 4-manifold `W`.  Finitely many positive flat
charts contain every point of `X` inside, and one subdivision of `W` refines a given triangulation
of `X`, makes `X` and the two halves of every chart full subcomplexes and has small stars at the
vertices in `X`.

## Main definitions

* `Canon.ShadowRow.chartHalf`: a half of the chart at a point.
* `Canon.ShadowRow.starRadius`: the size of the stars in their charts.
* `Canon.ShadowRow.IsSetting`: the subdivision with its charts.

## Main results

* `Canon.ShadowRow.exists_isSetting`: settings exist.
* `Canon.ShadowRow.chartHalf_inter`, `Canon.ShadowRow.chartHalf_union`: the halves and their meet.
-/

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open Canon.CraneYetter (sideSign)

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*}

/-- The half of the chart at `v` where the last coordinate has the sign of the side. -/
def chartHalf (g : E → (Fin 4 → ℝ) → E) (v : E) (b : Bool) : Set E :=
  g v '' {p | p ∈ Icc (-1) 1 ∧ 0 ≤ sideSign b * p 3}

/-- The two halves make up the chart. -/
theorem chartHalf_union (g : E → (Fin 4 → ℝ) → E) (v : E) :
    chartHalf g v true ∪ chartHalf g v false = g v '' Icc (-1) 1 := by
  refine Subset.antisymm (union_subset (image_mono fun _ h => h.1) (image_mono fun _ h => h.1)) ?_
  rintro _ ⟨p, hp, rfl⟩
  rcases le_total 0 (p 3) with h | h
  · exact .inl ⟨p, ⟨hp, by simpa [sideSign] using h⟩, rfl⟩
  · exact .inr ⟨p, ⟨hp, by simpa [sideSign] using h⟩, rfl⟩

/-- The two halves meet in the middle of the chart. -/
theorem chartHalf_inter {g : E → (Fin 4 → ℝ) → E} {v : E} (hg : InjOn (g v) (Icc (-1) 1)) :
    chartHalf g v true ∩ chartHalf g v false = g v '' {p | p ∈ Icc (-1) 1 ∧ p 3 = 0} := by
  ext x
  constructor
  · rintro ⟨⟨p, ⟨hp, hpos⟩, rfl⟩, q, ⟨hq, hneg⟩, he⟩
    obtain rfl := hg hq hp he
    simp [sideSign] at hpos hneg
    exact ⟨q, ⟨hq, le_antisymm hneg hpos⟩, rfl⟩
  · rintro ⟨p, ⟨hp, h0⟩, rfl⟩
    exact ⟨⟨p, ⟨hp, by simp [h0]⟩, rfl⟩, p, ⟨hp, by simp [h0]⟩, rfl⟩

/-- The size of the stars of vertices in their charts, small enough for the coordinates of all
sheets of the models. -/
def starRadius : ℝ :=
  (4 * HandleCalculus.LineField.modelScale ^ 2)⁻¹

/-- The stars have some size. -/
theorem starRadius_pos : 0 < starRadius :=
  inv_pos.2 (by nlinarith [HandleCalculus.LineField.one_le_modelScale])

/-- The stars are well inside the charts. -/
theorem starRadius_le : starRadius ≤ 1 / 4 := by
  rw [starRadius, one_div]
  exact inv_anti₀ (by norm_num) (by nlinarith [HandleCalculus.LineField.one_le_modelScale])

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A subdivision `K` of `W` and, at each point of `X`, a positive chart `g` in whose middle `X`
lies, with `X` and the halves of the charts full and `X` subdividing `T`. -/
structure IsSetting {W : SimplicialComplex ℝ E} (oW : W.Orientation 4) (X : Set E)
    (T K : SimplicialComplex ℝ E) (g : E → (Fin 4 → ℝ) → E) : Prop where
  /-- The subdivision is a manifold. -/
  isManifold : K.IsCombinatorialManifoldWithBoundary 4
  /-- It subdivides the manifold. -/
  isSubdivision : IsSubdivision K W
  /-- The shadow is full. -/
  fullSet_eq : fullSet K X = X
  /-- The shadow is off the boundary. -/
  disjoint : Disjoint X (K.boundary 4).space
  /-- On the shadow the triangulation is refined. -/
  isSubdivision_restrict : IsSubdivision (restrict K X) T
  /-- The shadow has no tetrahedra. -/
  card_le : ∀ s ∈ (restrict K X).faces, s.card ≤ 3
  /-- The charts are positive. -/
  isPositiveCube : ∀ v ∈ X, oW.IsPositiveCube (g v)
  /-- The charts are in the manifold. -/
  image_subset : ∀ v ∈ X, g v '' Icc (-1) 1 ⊆ W.space
  /-- A point is inside its chart. -/
  exists_preimage : ∀ v ∈ X, ∃ p ∈ ball (0 : Fin 4 → ℝ) 1, g v p = v
  /-- A chart is a neighbourhood of its point. -/
  image_mem_nhdsWithin : ∀ v ∈ X, g v '' Icc (-1) 1 ∈ 𝓝[W.space] v
  /-- The shadow is in the middle of the charts. -/
  eq_zero : ∀ v ∈ X, ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g v p ∈ X → p 3 = 0
  /-- The halves are full. -/
  fullSet_chartHalf : ∀ v ∈ X, ∀ b, fullSet K (chartHalf g v b) = chartHalf g v b
  /-- In a chart the shadow is one of the models on some scale. -/
  exists_model : ∀ v ∈ X, ∃ m ∈ ({SpineModel.disc, SpineModel.tripleLine, SpineModel.vertexCone} :
    Set (Set (Fin 3 → ℝ))), ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1,
      (g v p ∈ X ↔ δ • ![p 0, p 1, p 2] ∈ m ∧ p 3 = 0)
  /-- The coordinates of a chart are affine on the faces inside it. -/
  exists_affine : ∀ v ∈ X, ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ g v '' Icc (-1) 1 →
    ∃ a : E →ᵃ[ℝ] Fin 4 → ℝ,
      EqOn (Function.invFunOn (g v) (Icc (-1) 1)) a (convexHull ℝ (s : Set E))
  /-- A face at a point is in a half of its chart. -/
  exists_half : ∀ v ∈ X, ∀ s ∈ K.faces, v ∈ convexHull ℝ (s : Set E) →
    ∃ b, convexHull ℝ (s : Set E) ⊆ chartHalf g v b
  /-- The faces at a point are near the middle of its chart. -/
  small : ∀ v ∈ X, ∀ s ∈ K.faces, v ∈ convexHull ℝ (s : Set E) →
    convexHull ℝ (s : Set E) ⊆ g v '' closedBall 0 starRadius

omit [DecidableEq E] in
/-- The meet of two full subcomplexes is full. -/
theorem fullSet_inter {K : SimplicialComplex ℝ E} {A B : Set E} (hA : fullSet K A = A)
    (hB : fullSet K B = B) : fullSet K (A ∩ B) = A ∩ B := by
  refine Subset.antisymm (iUnion₂_subset fun s hs => subset_inter ?_ ?_) fun z hz => ?_
  · exact fun z hz => hA.subset (mem_biUnion (x := s) ⟨hs.1, hs.2.trans inter_subset_left⟩ hz)
  · exact fun z hz => hB.subset (mem_biUnion (x := s) ⟨hs.1, hs.2.trans inter_subset_right⟩ hz)
  · obtain ⟨s, ⟨hs, -⟩, hzs⟩ := mem_iUnion₂.1 (hA.symm.subset hz.1)
    obtain ⟨t, ht, hzt⟩ := exists_face_mem_openFace K (K.convexHull_subset_space hs hzs)
    exact mem_biUnion (x := t) ⟨ht, subset_inter (coe_subset_of_mem_openFace hA ht hzt hz.1)
      (coe_subset_of_mem_openFace hB ht hzt hz.2)⟩ (openFace_subset_convexHull t hzt)

omit [DecidableEq E] in
/-- An injective map that is affine on a convex set has an affine inverse on its image. -/
theorem exists_affine_inverse {n : ℕ} {G : (Fin n → ℝ) → E} {D C : Set (Fin n → ℝ)}
    (hG : InjOn G D) (hCD : C ⊆ D) (hC : Convex ℝ C) {a : (Fin n → ℝ) →ᵃ[ℝ] E} (ha : EqOn G a C) :
    ∃ b : E →ᵃ[ℝ] Fin n → ℝ, EqOn (Function.invFunOn G D) b (G '' C) := by
  have hdec : ∀ q, a q = a.linear q + a 0 := fun q => congrFun a.decomp q
  have hinj : InjOn a.linear C := fun p hp q hq e => (hG.mono hCD) hp hq (by
    rw [ha hp, ha hq, hdec p, hdec q, e])
  obtain ⟨b, hb⟩ := hC.exists_affineMap_leftInverse_of_injOn a.linear hinj
  refine ⟨b.comp (AffineMap.id ℝ E - AffineMap.const ℝ E (a 0)), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [hG.leftInvOn_invFunOn (hCD hq), AffineMap.comp_apply, AffineMap.coe_sub, Pi.sub_apply,
    AffineMap.id_apply, AffineMap.const_apply, ha hq, hdec q, add_sub_cancel_right, hb q hq]

/-- In a setting the meet of the halves of a chart is full. -/
theorem IsSetting.fullSet_meet {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
    {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E} (h : IsSetting oW X T K g) {v : E}
    (hv : v ∈ X) :
    fullSet K (g v '' {p | p ∈ Icc (-1) 1 ∧ p 3 = 0}) = g v '' {p | p ∈ Icc (-1) 1 ∧ p 3 = 0} :=
  chartHalf_inter (h.isPositiveCube v hv).1.1 ▸
    fullSet_inter (h.fullSet_chartHalf v hv true) (h.fullSet_chartHalf v hv false)

variable [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {X : Set E}

/-- At a point of a flat simple subpolyhedron there is a positive chart with the polyhedron in its
middle, every small part of which about its centre is a neighbourhood. -/
theorem exists_positiveChart (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (oW : W.Orientation 4) {x : E} (hx : x ∈ X) {r : ℝ}
    (hr : 0 < r) :
    ∃ G : (Fin 4 → ℝ) → E, oW.IsPositiveCube G ∧ G '' Icc (-1) 1 ⊆ W.space ∧
      G '' closedBall 0 r ∈ 𝓝[W.space] x ∧
      ∃ m ∈ ({SpineModel.disc, SpineModel.tripleLine, SpineModel.vertexCone} :
        Set (Set (Fin 3 → ℝ))), ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1,
          (G p ∈ X ↔ δ • ![p 0, p 1, p 2] ∈ m ∧ p 3 = 0) := by
  obtain ⟨g, m, hm, hg, h0, hgW, hgn, hgX⟩ := hX.2 x hx
  obtain ⟨ε, hε, δ₀, hδ₀, hpos⟩ :=
    HandleCalculus.LineField.exists_sign_isPositiveCube (ω := oW) hW hg hgW
  set δ : ℝ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set c : Fin 4 → ℝ := ![δ, δ, δ, ε * δ]
  have hc : ∀ i, |c i| = δ := fun i => by
    rcases hε with rfl | rfl <;> fin_cases i <;> simp [c, abs_of_pos hδ]
  set A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ := Matrix.toLin' (Matrix.diagonal c)
  have hA : ∀ p i, A p i = c i * p i := fun p i => by simp [A, Matrix.mulVec_diagonal]
  have hcube : ∀ p : Fin 4 → ℝ, p ∈ Icc (-1) 1 ↔ p ∈ closedBall (0 : Fin 4 → ℝ) 1 := fun p => by
    simp [pi_norm_le_iff_of_nonneg, abs_le, Pi.le_def, forall_and]
  have hball : ∀ r, 0 ≤ r → ∀ p ∈ closedBall (0 : Fin 4 → ℝ) r, A p ∈ closedBall 0 (δ * r) :=
    fun r hr p hp => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)] at *
      intro i
      rw [hA, Real.norm_eq_abs, abs_mul, hc]
      exact mul_le_mul_of_nonneg_left (hp i) hδ.le
  have hmaps : MapsTo A (Icc (-1) 1) (closedBall 0 δ) := fun p hp => by
    simpa using hball 1 zero_le_one p ((hcube p).1 hp)
  have hin : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, A p ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun p hp =>
    (hcube _).2 (closedBall_subset_closedBall hδ1.le (hmaps hp))
  have hdet : 0 < ε * LinearMap.det A := by
    rcases hε with rfl | rfl <;>
      simp [A, c, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_four] <;> positivity
  refine ⟨g ∘ A, hpos A (hmaps.mono_right (closedBall_subset_closedBall (min_le_left _ _))) hdet,
    ?_, ?_, m, hm, δ, hδ, hδ1, fun p hp => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hgW (mem_image_of_mem g (hin p hp))
  · set C := g '' (Icc (-1) 1 ∩ {p | δ * r ≤ ‖p‖})
    have hC : IsClosed C := ((isCompact_Icc.inter_right
      (isClosed_le continuous_const continuous_norm)).image_of_continuousOn
      ((HandleCalculus.Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg).1.mono
        inter_subset_left)).isClosed
    have hxC : x ∉ C := fun ⟨p, ⟨hp, hpn⟩, he⟩ => by
      rw [← h0] at he
      obtain rfl := hg.1 hp ((hcube 0).2 (by simp)) he
      simp at hpn
      nlinarith
    refine Filter.mem_of_superset
      (Filter.inter_mem hgn (mem_nhdsWithin_of_mem_nhds (hC.compl_mem_nhds hxC))) ?_
    rintro _ ⟨⟨q, hq, rfl⟩, hqC⟩
    have hq2 : ‖q‖ ≤ δ * r := (not_le.1 fun h => hqC ⟨q, ⟨hq, h⟩, rfl⟩).le
    refine ⟨fun i => q i / c i, ?_, congrArg g (funext fun i => ?_)⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
      intro i
      rw [Real.norm_eq_abs, abs_div, hc, div_le_iff₀ hδ]
      linarith [(pi_norm_le_iff_of_nonneg (by positivity)).1 hq2 i, Real.norm_eq_abs (q i)]
    · rw [hA, mul_div_cancel₀]
      exact fun h => hδ.ne' (by rw [← hc i, h, abs_zero])
  · rw [Function.comp_apply, hgX (A p) (hin p hp), hA p 3, mul_eq_zero_iff_left
      fun h => hδ.ne' (by rw [← hc 3, h, abs_zero]),
      show ![A p 0, A p 1, A p 2] = δ • ![p 0, p 1, p 2] from funext fun i => by
        fin_cases i <;> simp [hA, c]]

/-- **The setting.**  A flat simple subpolyhedron of an oriented manifold has charts and a
subdivision in which the polyhedron and their halves are full. -/
theorem exists_isSetting (hW : W.IsCombinatorialManifoldWithBoundary 4) (oW : W.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) {T : SimplicialComplex ℝ E} (hT : T.faces.Finite)
    (hTX : T.space = X) : ∃ K g, IsSetting oW X T K g := by
  classical
  obtain ⟨hXc, hXW⟩ := HandleCalculus.isCompact_and_subset hX
  choose G hGpos hGW hGn m hm δ hδ hδ1 hGX using fun x : X =>
    exists_positiveChart hW hX oW x.2 (half_pos starRadius_pos)
  choose O hO hxO hOG using fun x : X => mem_nhdsWithin.1 (hGn x)
  obtain ⟨F, hF⟩ := hXc.elim_finite_subcover O hO
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩
  -- the chart at a point
  have hpick : ∀ v, ∃ G' : (Fin 4 → ℝ) → E, v ∈ X → ∃ x ∈ F, v ∈ O x ∧ G' = G x := fun v => by
    by_cases hv : v ∈ X
    · obtain ⟨x, hxF, hvx⟩ := mem_iUnion₂.1 (hF hv)
      exact ⟨G x, fun _ => ⟨x, hxF, hvx, rfl⟩⟩
    · exact ⟨fun _ => v, fun h => absurd h hv⟩
  choose g hg using hpick
  -- the halves as polyhedra
  let half : Bool → Set (Fin 4 → ℝ) := fun b => {p | p ∈ Icc (-1) 1 ∧ 0 ≤ sideSign b * p 3}
  have hpoly : ∀ (x : X) b, IsCompactPolyhedron (G x '' half b) := fun x b => by
    refine GluingSpines.isCompactPolyhedron_image ?_
      ((HandleCalculus.Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn (hGpos x).1).mono
        fun p hp => hp.1)
    rw [show half b = Icc (Function.update (-1) 3 (if b then 0 else -1))
      (Function.update 1 3 (if b then 1 else 0)) from ?_]
    · exact isCompactPolyhedron_Icc _ _
    ext p
    cases b <;> simp [half, sideSign, Pi.le_def, Fin.forall_fin_succ] <;> grind
  choose P hP hPs using hpoly
  -- the middles as polyhedra
  choose B hB hBs using fun x : X => GluingSpines.isCompactPolyhedron_image
    (isCompactPolyhedron_Icc (fun _ : Fin 4 => -starRadius) fun _ => starRadius)
    ((HandleCalculus.Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn (hGpos x).1).mono
      (Icc_subset_Icc (fun _ => by simp; linarith [starRadius_le])
        (fun _ => by simp; linarith [starRadius_le])))
  have hbox : Icc (fun _ : Fin 4 => -starRadius) (fun _ => starRadius) =
      closedBall 0 starRadius := by
    ext p
    simp [pi_norm_le_iff_of_nonneg starRadius_pos.le, abs_le, Pi.le_def, forall_and]
  -- the images of the simplices on which the charts are affine
  choose Q hQ hQs aQ haQ using fun x : X =>
    HandleCalculus.LineField.exists_affine_faces (hGpos x).1
  set S : Set (Finset E) := T.faces ∪ ((⋃ x ∈ F, ⋃ b, (P x b).faces) ∪
    ((⋃ x ∈ F, (fun r => r.image (G x)) '' (Q x).faces) ∪ ⋃ x ∈ F, (B x).faces))
  have hS : S.Finite := hT.union ((F.finite_toSet.biUnion fun x _ =>
    finite_iUnion fun b => hP x b).union ((F.finite_toSet.biUnion fun x _ => (hQ x).image _).union
      (F.finite_toSet.biUnion fun x _ => hB x)))
  obtain ⟨K, hK, hKW, -, hfull⟩ := exists_subdivision hW.1 ∅ hS
  -- unions of the given simplices are full
  have hfullS : ∀ U ⊆ S, ∀ A, (⋃ t ∈ U, convexHull ℝ (t : Set E)) = A → A ⊆ W.space →
      fullSet K A = A := by
    rintro U hU A rfl hAW
    refine Subset.antisymm (iUnion₂_subset fun s hs => hfull U hU s hs.1 (.inl hs.2)) fun z hz => ?_
    obtain ⟨s, hs, hzs⟩ := exists_face_mem_openFace K (hKW.space_eq.symm ▸ hAW hz)
    exact mem_biUnion (x := s)
      ⟨hs, (subset_convexHull ℝ _).trans (hfull U hU s hs (.inr ⟨z, hzs, hz⟩))⟩
      (openFace_subset_convexHull s hzs)
  have hXfull : fullSet K X = X := hfullS T.faces subset_union_left X hTX hXW
  have hres : IsSubdivision (restrict K X) T := ⟨space_restrict.trans (hXfull.trans hTX.symm),
    fun s hs => by
      obtain ⟨z, hz⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs.1)
      have hzX : z ∈ T.space := hTX.symm ▸ hXfull.subset
        (mem_biUnion (x := s) hs (openFace_subset_convexHull s hz))
      obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.1 hzX
      have := hfull {t} (singleton_subset_iff.2 (.inl ht)) s hs.1
        (.inr ⟨z, hz, mem_biUnion (mem_singleton t) hzt⟩)
      rw [biUnion_singleton] at this
      exact ⟨t, ht, (subset_convexHull ℝ _).trans this⟩⟩
  have hKm : K.IsCombinatorialManifoldWithBoundary 4 :=
    HandleCalculus.isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hK (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hKW.space_eq ▸ bijOn_id _⟩
  have hhalf : ∀ v ∈ X, ∀ b, fullSet K (chartHalf g v b) = chartHalf g v b := fun v hv b => by
    obtain ⟨x, hxF, -, hgx⟩ := hg v hv
    refine hfullS (P x b).faces
      (fun t ht => .inr (.inl (mem_iUnion₂.2 ⟨x, hxF, mem_iUnion.2 ⟨b, ht⟩⟩))) _ ?_ ?_
    · exact (hPs x b).trans (by rw [chartHalf, hgx])
    · rw [chartHalf, hgx]
      exact (image_mono fun p hp => hp.1).trans (hGW x)
  have hnear : ∀ v ∈ X, g v '' closedBall 0 (starRadius / 2) ∈ 𝓝[W.space] v := fun v hv => by
    obtain ⟨x, -, hvx, hgx⟩ := hg v hv
    exact hgx ▸ mem_nhdsWithin.2 ⟨O x, hO x, hvx, hOG x⟩
  have hnhds : ∀ v ∈ X, g v '' closedBall 0 (1 / 2) ∈ 𝓝[W.space] v := fun v hv =>
    Filter.mem_of_superset (hnear v hv)
      (image_mono (closedBall_subset_closedBall (by linarith [starRadius_le, starRadius_pos])))
  have hsmall : closedBall (0 : Fin 4 → ℝ) (1 / 2) ⊆ Icc (-1) 1 := fun p hp => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)] at hp
    exact ⟨fun i => by have := abs_le.1 (hp i); simp; linarith,
      fun i => by have := abs_le.1 (hp i); simp; linarith⟩
  have hmid : ∀ v ∈ X, fullSet K (g v '' closedBall 0 starRadius) =
      g v '' closedBall 0 starRadius := fun v hv => by
    obtain ⟨x, hxF, -, hgx⟩ := hg v hv
    refine hfullS (B x).faces
      (fun t ht => .inr (.inr (.inr (mem_iUnion₂.2 ⟨x, hxF, ht⟩)))) _ ?_ ?_
    · exact (hBs x).trans (by rw [hgx, hbox])
    · rw [hgx]
      exact (image_mono ((closedBall_subset_closedBall (by linarith [starRadius_le])).trans
        hsmall)).trans (hGW x)
  refine ⟨K, g, hKm, hKW, hXfull,
    HandleCalculus.space_boundary_of_subdivision hW hKm hKW ▸
      HandleCalculus.disjoint_boundary_of_flat hW hX,
    hres, fun s hs => HandleCalculus.Shadow.card_le_three
      (K := restrict K X) (by rw [space_restrict, hXfull]; exact hX.1) hs,
    fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun v hv => Filter.mem_of_superset (hnhds v hv) (image_mono hsmall), fun v hv => ?_, hhalf,
    fun v hv => ?_, fun v hv s hs hsg => ?_, fun v hv s hs hvs => ?_, fun v hv s hs hvs => ?_⟩
  · obtain ⟨x, -, -, hgx⟩ := hg v hv
    exact hgx ▸ hGpos x
  · obtain ⟨x, -, -, hgx⟩ := hg v hv
    exact hgx ▸ hGW x
  · obtain ⟨p, hp, he⟩ := mem_of_mem_nhdsWithin (hXW hv) (hnhds v hv)
    exact ⟨p, closedBall_subset_ball (by norm_num) hp, he⟩
  · obtain ⟨x, -, -, hgx⟩ := hg v hv
    exact fun p hp hpX => ((hGX x p hp).1 (hgx ▸ hpX)).2
  · obtain ⟨x, -, -, hgx⟩ := hg v hv
    exact ⟨m x, hm x, δ x, hδ x, hδ1 x, hgx ▸ hGX x⟩
  · -- a face in the chart is in the image of a simplex on which the chart is affine
    obtain ⟨x, hxF, -, hgx⟩ := hg v hv
    rw [hgx] at hsg ⊢
    have himg : ∀ r (hr : r ∈ (Q x).faces), G x '' convexHull ℝ (r : Set (Fin 4 → ℝ)) =
        convexHull ℝ ((r.image (G x) : Finset E) : Set E) := fun r hr => by
      rw [image_congr (haQ x r hr), AffineMap.image_convexHull, Finset.coe_image,
        image_congr fun y hy => haQ x r hr y (subset_convexHull ℝ _ hy)]
    obtain ⟨z, hz⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨p, hp, hpz⟩ := hsg (openFace_subset_convexHull s hz)
    obtain ⟨r, hr, hpr⟩ := SimplicialComplex.mem_space_iff.1 ((hQs x).symm.subset hp)
    have hsr := hfull {r.image (G x)}
      (singleton_subset_iff.2 (.inr (.inr (.inl (mem_iUnion₂.2 ⟨x, hxF, r, hr, rfl⟩))))) s hs
      (.inr ⟨z, hz, mem_biUnion (mem_singleton _) (himg r hr ▸ ⟨p, hpr, hpz⟩)⟩)
    rw [biUnion_singleton] at hsr
    have hsr' : convexHull ℝ (s : Set E) ⊆ G x '' convexHull ℝ (r : Set (Fin 4 → ℝ)) :=
      (himg r hr).symm ▸ hsr
    obtain ⟨b, hb⟩ := exists_affine_inverse (hGpos x).1.1
      (((Q x).convexHull_subset_space hr).trans (hQs x).subset) (convex_convexHull ℝ _)
      (a := aQ x r hr) fun y hy => haQ x r hr y hy
    exact ⟨b, hb.mono hsr'⟩
  · -- the open part of the face comes near the point, so meets the chart
    obtain ⟨N, hN, hvN, hNg⟩ := mem_nhdsWithin.1
      (Filter.mem_of_superset (hnhds v hv) (image_mono hsmall))
    obtain ⟨z, hzs, hzN⟩ := exists_mem_openFace_inter hvs hN hvN
    have hz := hNg ⟨hzN,
      hKW.space_eq.subset (K.convexHull_subset_space hs (openFace_subset_convexHull s hzs))⟩
    rw [← chartHalf_union g v] at hz
    obtain ⟨b, hb⟩ : ∃ b, z ∈ chartHalf g v b := hz.elim (⟨_, ·⟩) (⟨_, ·⟩)
    exact ⟨b, fun y hy => (hhalf v hv b).subset
      (mem_biUnion (x := s) ⟨hs, coe_subset_of_mem_openFace (hhalf v hv b) hs hzs hb⟩ hy)⟩
  · -- the open part of the face comes near the point, so meets the middle of the chart
    obtain ⟨N, hN, hvN, hNg⟩ := mem_nhdsWithin.1 (hnear v hv)
    obtain ⟨z, hzs, hzN⟩ := exists_mem_openFace_inter hvs hN hvN
    have hz : z ∈ g v '' closedBall 0 starRadius :=
      image_mono (closedBall_subset_closedBall (half_le_self starRadius_pos.le)) (hNg ⟨hzN,
        hKW.space_eq.subset (K.convexHull_subset_space hs (openFace_subset_convexHull s hzs))⟩)
    exact fun y hy => (hmid v hv).subset
      (mem_biUnion (x := s) ⟨hs, coe_subset_of_mem_openFace (hmid v hv) hs hzs hz⟩ hy)

end Canon.ShadowRow

end
