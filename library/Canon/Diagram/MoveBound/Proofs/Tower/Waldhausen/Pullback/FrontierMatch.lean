/-
The match of the boundaries of the triangulated surfaces of a pulled cut and of its target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Linear
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetStars
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FrontierTrace
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.TwinSigns

/-!
# The match on the frontier

Triangulations of the surface of a pulled cut and of that of the target have as boundary vertices
the points of their rims with at most two labels.  The map of the frontier is linear in the weights
and keeps labels, so it matches these vertices and their edges, and its linear extension is the
map itself.

## Main results

* `LowDimensionalTopology.Tower.mem_vertices_boundary_iff_mem_rim`: vertices on the rim.
* `LowDimensionalTopology.Tower.IsPulledCut.exists_frontierMatch`: **the match.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy
open Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The vertices of placed triangles on their rim are the boundary vertices. -/
theorem mem_vertices_boundary_iff_mem_rim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {T : Finset (Finset E)} (hT : HasUniqueWeights T) {z : E} :
    z ∈ TriangleSurface.vertices (TriangleSurface.boundary T) ↔ z ∈ TriangleSurface.vertices T ∧
      z ∈ ⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set E) := by
  refine ⟨fun h => ⟨vertices_boundary_subset h, ?_⟩, fun ⟨hz, hrim⟩ => ?_⟩
  · obtain ⟨e, he, hze⟩ := TriangleSurface.mem_vertices.1 h
    exact mem_biUnion he (subset_convexHull ℝ _ (Finset.mem_coe.2 hze))
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hrim
    obtain ⟨t, ht, hzt⟩ := TriangleSurface.mem_vertices.1 hz
    obtain ⟨-, t', ht', het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    have h := hT.mem_inter ht' ht het (Finset.singleton_subset_iff.2 hzt) hze
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self z)))
    obtain ⟨p, hp⟩ := convexHull_nonempty_iff.1 ⟨z, h⟩
    obtain ⟨hpe, hpz⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hp)
    exact TriangleSurface.mem_vertices.2 ⟨e, he, Finset.mem_singleton.1 hpz ▸ hpe⟩

/-- A map of labels that is one to one on a support keeps two labels. -/
theorem exists_two_labels_iff {N M : ℕ} {f : Fin (N + 1) → Fin (M + 1)} {u : Fin (N + 1) → ℝ}
    {v : Fin (M + 1) → ℝ} (hf : InjOn f {i | u i ≠ 0}) (hval : ∀ i, u i ≠ 0 → v (f i) = u i)
    (hsupp : ∀ i', v i' ≠ 0 → ∃ i, u i ≠ 0 ∧ f i = i') :
    (∃ a b, ∀ i, u i ≠ 0 → i = a ∨ i = b) ↔ ∃ a b, ∀ i, v i ≠ 0 → i = a ∨ i = b := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨f a, f b, fun i' hi' => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hsupp i' hi'
    rcases h i hi with rfl | rfl <;> simp
  · rintro ⟨a', b', h⟩
    have hpick : ∀ a', ∃ a, ∀ i, u i ≠ 0 → f i = a' → i = a := fun a' => by
      by_cases hex : ∃ a, u a ≠ 0 ∧ f a = a'
      · obtain ⟨a, ha, rfl⟩ := hex
        exact ⟨a, fun i hi e => hf hi ha e⟩
      · exact ⟨0, fun i hi e => absurd ⟨i, hi, e⟩ hex⟩
    obtain ⟨a, ha⟩ := hpick a'
    obtain ⟨b, hb⟩ := hpick b'
    refine ⟨a, b, fun i hi => ?_⟩
    rcases h (f i) (by rw [hval i hi]; exact hi) with e | e
    exacts [.inl (ha i hi e), .inr (hb i hi e)]

/-- A middle has the labels of both ends. -/
theorem mid_ne_zero {N : ℕ} {u v : Fin N → ℝ} (hu : u ∈ stdSimplex ℝ (Fin N))
    (hv : v ∈ stdSimplex ℝ (Fin N)) {i : Fin N} (h : u i ≠ 0 ∨ v i ≠ 0) :
    ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) i ≠ 0 := by
  have hu0 := hu.1 i
  have hv0 := hv.1 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases h with h | h <;> intro e <;> exact h (by linarith)

/-- A point of a segment has the labels of its ends only. -/
theorem ne_zero_of_mem_segment {N : ℕ} {u v p : Fin N → ℝ} (hp : p ∈ segment ℝ u v) {i : Fin N}
    (hi : p i ≠ 0) : u i ≠ 0 ∨ v i ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨s, r, -, -, -, rfl⟩ := hp
  simp [h.1, h.2] at hi

/-- The segment of an edge lies in the union of the edges. -/
theorem segment_subset_iUnion_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {Z : Finset (Finset E)} {a b : E} (h : ({a, b} : Finset E) ∈ Z) :
    segment ℝ a b ⊆ ⋃ e ∈ Z, convexHull ℝ (e : Set E) := by
  rw [← convexHull_pair, ← Finset.coe_pair]
  exact subset_biUnion_of_mem (u := fun e : Finset E => convexHull ℝ (e : Set E)) h

/-- **A middle of a crossed edge.**  A point of the surface of a target with two labels has one
half on each when they cross. -/
theorem IsTargetCut.eq_middle_of_mem {s j : ℕ} {dY : ℕ × List (List ℕ)}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ} (hy : IsTargetCut s j dY V y)
    {p : Fin (dY.1 + 1) → ℝ} (hp : p ∈ placedBand V y {0}) {a b : Fin (dY.1 + 1)} (hab : a ≠ b)
    (ha : p a ≠ 0) (hb : p b ≠ 0) (honly : ∀ k, p k ≠ 0 → k = a ∨ k = b)
    (hcr : IsCrossed V y a b) :
    p = (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 := by
  classical
  obtain ⟨t, m, hm, v, hv, hhalf, rfl⟩ := hy.mem_placedBand_zero.1 hp
  have hVi := hy.numbers.label_injective t
  have hat : ∀ k, placeMap V t v k ≠ 0 → ∃ c, V t c = k := fun k hk => by
    by_contra hno
    push Not at hno
    exact hk (placeMap_apply_of_notMem t v hno)
  obtain ⟨i, rfl⟩ := hat a ha
  obtain ⟨i', rfl⟩ := hat b hb
  have hii : i ≠ i' := fun h => hab (congrArg (V t) h)
  have hsep := (hy.isCrossed_disc_iff hm).1 hcr
  have hoff : ∀ c, c ≠ i → c ≠ i' → v c = 0 := fun c hc hc' => by
    by_contra h
    rcases honly (V t c)
        (by rwa [placeMap_apply_label hy.numbers.label_injective t v c]) with h' | h'
    exacts [hc (hVi h'), hc' (hVi h')]
  have hone : v i + v i' = 1 := by
    rw [← Finset.sum_pair hii, ← hv.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact hoff c hc.1 hc.2
  have hsum : ∑ c ∈ separatedCorners m, v c =
      (if i ∈ separatedCorners m then v i else 0) +
        if i' ∈ separatedCorners m then v i' else 0 := by
    rw [← Finset.sum_pair (f := fun c => if c ∈ separatedCorners m then v c else 0) hii,
      Finset.sum_subset (Finset.subset_univ ({i, i'} : Finset (Fin 4))) (fun c _ hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [hoff c hc.1 hc.2]), Finset.sum_ite_mem, Finset.univ_inter]
  have hvi : v i = 1 / 2 ∧ v i' = 1 / 2 := by
    by_cases hS : i ∈ separatedCorners m
    · rw [if_pos hS, if_neg (hsep.1 hS), add_zero, hhalf] at hsum
      exact ⟨hsum.symm, by linarith⟩
    · rw [if_neg hS, if_pos (by tauto), zero_add, hhalf] at hsum
      exact ⟨by linarith, hsum.symm⟩
  refine funext fun k => ?_
  by_cases hk : k = V t i
  · subst hk
    simp [placeMap_apply_label hy.numbers.label_injective t v i, hvi.1, hab]
  by_cases hk' : k = V t i'
  · subst hk'
    simp [placeMap_apply_label hy.numbers.label_injective t v i', hvi.2, hab.symm]
  · have : placeMap V t v k = 0 := by_contra fun h => (honly k h).elim hk hk'
    simp [this, hk, hk']

/-- **The match on the frontier.**  The map of the frontier carries the boundary of a triangulated
preimage to that of the triangulated surface of the target. -/
theorem IsPulledCut.exists_frontierMatch {s w j : ℕ} {dY d : ℕ × List (List ℕ)}
    {X : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ}
    {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ} {d₁ : ℕ × List (List ℕ)}
    {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
    {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
    {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
    (hY : IsTetrahedronList dY)
    (hp : IsMatchedPiece s dY X g d P f π) (hy : IsTargetCut s j dY V y)
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    {T : Finset (Finset (Fin (d.1 + 1) → ℝ))} {R : Finset (Finset (Fin (dY.1 + 1) → ℝ))}
    (hTP : HasUniqueWeights T) (hRP : HasUniqueWeights R)
    (hTv : ∀ z : Fin (d.1 + 1) → ℝ, z ∈ TriangleSurface.vertices T ↔
      z ∈ placedBand Vd x {0} ∧ ∃ a b, ∀ i, z i ≠ 0 → i = a ∨ i = b)
    (hTe : ∀ z ∈ TriangleSurface.vertices T, ∀ z' ∈ TriangleSurface.vertices T, z ≠ z' →
      segment ℝ z z' ⊆ placedBand Vd x {0} →
      (∃ a b c, ∀ i, z i ≠ 0 ∨ z' i ≠ 0 → i = a ∨ i = b ∨ i = c) →
        ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ∈ edges T)
    (hTb : ∀ e ∈ edges T, e ∈ TriangleSurface.boundary T ↔
      convexHull ℝ (e : Set (Fin (d.1 + 1) → ℝ)) ⊆ edgeSet (tetrahedraSpace d))
    (hTu : (⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set (Fin (d.1 + 1) → ℝ))) =
      placedBand Vd x {0} ∩ edgeSet (tetrahedraSpace d))
    (hRv : ∀ z : Fin (dY.1 + 1) → ℝ, z ∈ TriangleSurface.vertices R ↔
      z ∈ placedBand V y {0} ∧ ∃ a b, ∀ i, z i ≠ 0 → i = a ∨ i = b)
    (hRe : ∀ z ∈ TriangleSurface.vertices R, ∀ z' ∈ TriangleSurface.vertices R, z ≠ z' →
      segment ℝ z z' ⊆ placedBand V y {0} →
      (∃ a b c, ∀ i, z i ≠ 0 ∨ z' i ≠ 0 → i = a ∨ i = b ∨ i = c) →
        ({z, z'} : Finset (Fin (dY.1 + 1) → ℝ)) ∈ edges R)
    (hRb : ∀ e ∈ edges R, e ∈ TriangleSurface.boundary R ↔
      convexHull ℝ (e : Set (Fin (dY.1 + 1) → ℝ)) ⊆ edgeSet (tetrahedraSpace dY))
    (hRu : (⋃ e ∈ TriangleSurface.boundary R, convexHull ℝ (e : Set (Fin (dY.1 + 1) → ℝ))) =
      placedBand V y {0} ∩ edgeSet (tetrahedraSpace dY)) :
    BijOn (fun z => g (P z)) (TriangleSurface.vertices (TriangleSurface.boundary T))
      (TriangleSurface.vertices (TriangleSurface.boundary R)) ∧
    (∀ z ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
      ∀ z' ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
        ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ∈ TriangleSurface.boundary T ↔
          ({g (P z), g (P z')} : Finset (Fin (dY.1 + 1) → ℝ)) ∈ TriangleSurface.boundary R) ∧
    (∀ z ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
      ∀ a a' : Fin (d₁.1 + 1), (a : ℕ) ∈ d₁.2.flatten → (a' : ℕ) ∈ d₁.2.flatten → a ≠ a' →
        IsTwin q a a' → (∀ i, q (Pi.single a 1) i ≠ 0 → z i ≠ 0) →
        g (P z) = (1 / 2 : ℝ) • Pi.single (f₁ a) 1 + (1 / 2 : ℝ) • Pi.single (f₁ a') 1) ∧
    (∀ z ∈ placedBand Vd x {0}, P z ∈ frontier X →
      linearExtend (TriangleSurface.boundary T) (fun u => g (P u)) z = g (P z)) ∧
    (fun z => g (P z)) '' (placedBand Vd x {0} ∩ P ⁻¹' frontier X) =
      placedBand V y {0} ∩ edgeSet (tetrahedraSpace dY) := by
  classical
  obtain ⟨hmand, hfr, htr, hlift⟩ := hU.exists_frontierTrace hY hp hy
  have hband : placedBand Vd x {0} ⊆ tetrahedraSpace d := fun z hz => by
    obtain ⟨t, v, -, rfl⟩ := mem_iUnion.1 hz
    exact (iUnion_placeMap_eq_space hp.isList hU.label).subset (mem_iUnion.2 ⟨t, _, v.2, rfl⟩)
  have hstd : ∀ {c : ℕ × List (List ℕ)} {u : Fin (c.1 + 1) → ℝ}, u ∈ tetrahedraSpace c →
      u ∈ stdSimplex ℝ (Fin (c.1 + 1)) := fun hu => (mem_space_iff_support.1 hu).1
  -- the map of the frontier is linear in the weights
  set A : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ :=
    Fintype.linearCombination ℝ fun i => g (P (Pi.single i 1))
  have hA : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X → g (P u) = A u := fun u hu hf => by
    rw [hp.linear_frontier u hu hf, Fintype.linearCombination_apply]
  have hface : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
      ∀ v ∈ stdSimplex ℝ (Fin (d.1 + 1)), (∀ i, v i ≠ 0 → u i ≠ 0) →
        v ∈ tetrahedraSpace d ∧ P v ∈ frontier X := fun u hu hf v hv hsub => by
    obtain ⟨-, l, hl, hul⟩ := mem_space_iff_support.1 hu
    have hv' : v ∈ tetrahedraSpace d :=
      mem_space_iff_support.2 ⟨hv, l, hl, fun i hi => hul i (hsub i hi)⟩
    exact ⟨hv', hp.frontier_faces u hu v hv' (fun i hi => by_contra fun h => hsub i h hi) hf⟩
  have hinj : ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d, P u ∈ frontier X →
      P v ∈ frontier X → g (P u) = g (P v) → u = v := fun u hu v hv hfu hfv e =>
    hp.injOn hu hv (hp.bijOn.injOn hfu hfv e)
  have hsurj : ∀ p ∈ edgeSet (tetrahedraSpace dY), ∃ u ∈ tetrahedraSpace d,
      P u ∈ frontier X ∧ g (P u) = p := fun p hpY => by
    obtain ⟨v, hv, rfl⟩ := hp.bijOn.surjOn hpY
    obtain ⟨u, hu, rfl⟩ := hp.image_eq.superset (hp.isPolyhedronWith.isClosed.frontier_subset hv)
    exact ⟨u, hu, hv, rfl⟩
  have htwo : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
      ((∃ a b, ∀ i, u i ≠ 0 → i = a ∨ i = b) ↔ ∃ a b, ∀ i, g (P u) i ≠ 0 → i = a ∨ i = b) :=
    fun u hu hf =>
      exists_two_labels_iff (htr u hu hf).2.1 (htr u hu hf).2.2.1 (htr u hu hf).2.2.2
  have hTvb : ∀ z, z ∈ TriangleSurface.vertices (TriangleSurface.boundary T) ↔
      z ∈ placedBand Vd x {0} ∧ P z ∈ frontier X ∧ ∃ a b, ∀ i, z i ≠ 0 → i = a ∨ i = b :=
    fun z => by
    rw [mem_vertices_boundary_iff_mem_rim hTP, hTu, hTv]
    exact ⟨fun ⟨⟨h, h'⟩, _, he⟩ => ⟨h, (hfr z (hband h)).1 he, h'⟩,
      fun ⟨h, he, h'⟩ => ⟨⟨h, h'⟩, h, (hfr z (hband h)).2 he⟩⟩
  have hRvb : ∀ z, z ∈ TriangleSurface.vertices (TriangleSurface.boundary R) ↔
      z ∈ placedBand V y {0} ∧ z ∈ edgeSet (tetrahedraSpace dY) ∧
        ∃ a b, ∀ i, z i ≠ 0 → i = a ∨ i = b := fun z => by
    rw [mem_vertices_boundary_iff_mem_rim hRP, hRu, hRv]
    exact ⟨fun ⟨⟨h, h'⟩, _, he⟩ => ⟨h, he, h'⟩, fun ⟨h, he, h'⟩ => ⟨⟨h, h'⟩, h, he⟩⟩
  have hmaps : ∀ z ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
      g (P z) ∈ TriangleSurface.vertices (TriangleSurface.boundary R) := fun z hz => by
    obtain ⟨h, hf, h2⟩ := (hTvb z).1 hz
    exact (hRvb _).2 ⟨(htr z (hband h) hf).1.1 h, hp.bijOn.mapsTo hf,
      (htwo z (hband h) hf).1 h2⟩
  -- three labels at a segment of the boundary
  have hthree : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
      ∃ a b c, ∀ i, u i ≠ 0 → i = a ∨ i = b ∨ i = c := fun u hu hf => by
    obtain ⟨l, h3, -, hl⟩ := exists_boundary_face hp.isList hU.label
      hU.numbers.label_injective hU.numbers.eq_of_range_eq hmand ((hfr u hu).2 hf)
    obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 h3
    exact ⟨a, b, c, fun i hi => by simpa using hl i hi⟩
  refine ⟨⟨hmaps, fun z hz z' hz' e => ?_, fun p hpR => ?_⟩, fun z hz z' hz' => ?_,
    fun z hz a a' ha ha' hne htw hsub => ?_, fun z hz hf => ?_, ?_⟩
  · obtain ⟨h, hf, -⟩ := (hTvb z).1 hz
    obtain ⟨h', hf', -⟩ := (hTvb z').1 hz'
    exact hinj z (hband h) z' (hband h') hf hf' e
  · obtain ⟨hb, he, h2⟩ := (hRvb p).1 hpR
    obtain ⟨u, hu, hf, rfl⟩ := hsurj p he
    exact ⟨u, (hTvb u).2 ⟨(htr u hu hf).1.2 hb, hf, (htwo u hu hf).2 h2⟩, rfl⟩
  · obtain ⟨hzB, hzf, -⟩ := (hTvb z).1 hz
    obtain ⟨hzB', hzf', -⟩ := (hTvb z').1 hz'
    have hzY := hmaps z hz
    have hzY' := hmaps z' hz'
    have hseg : segment ℝ (g (P z)) (g (P z')) = A '' segment ℝ z z' := by
      rw [hA z (hband hzB) hzf, hA z' (hband hzB') hzf']
      exact (image_segment ℝ A.toAffineMap z z').symm
    constructor
    · intro he
      have hne : z ≠ z' := fun e => by
        simpa [e] using (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1
      have hon : segment ℝ z z' ⊆ placedBand Vd x {0} ∩ edgeSet (tetrahedraSpace d) := by
        rw [← hTu]
        exact segment_subset_iUnion_of_mem he
      have hon' : segment ℝ (g (P z)) (g (P z')) ⊆
          placedBand V y {0} ∩ edgeSet (tetrahedraSpace dY) := by
        rw [hseg]
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨huB, hue⟩ := hon hu
        have huf := (hfr u (hband huB)).1 hue
        rw [← hA u (hband huB) huf]
        exact ⟨(htr u (hband huB) huf).1.1 huB, hp.bijOn.mapsTo huf⟩
      have hm : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z' ∈ segment ℝ z z' :=
        ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
      obtain ⟨a, b, c, habc⟩ :=
        hthree _ (hband (hon hm).1) ((hfr _ (hband (hon hm).1)).1 (hon hm).2)
      have hedge := hRe _ (vertices_boundary_subset hzY) _ (vertices_boundary_subset hzY')
        (fun e => hne (hinj z (hband hzB) z' (hband hzB') hzf hzf' e))
        (hon'.trans inter_subset_left) ⟨f a, f b, f c, fun i hi => by
          obtain ⟨i, hi', rfl⟩ : ∃ k, (z k ≠ 0 ∨ z' k ≠ 0) ∧ f k = i := by
            rcases hi with hi | hi
            · obtain ⟨k, hk, e⟩ := (htr z (hband hzB) hzf).2.2.2 i hi
              exact ⟨k, .inl hk, e⟩
            · obtain ⟨k, hk, e⟩ := (htr z' (hband hzB') hzf').2.2.2 i hi
              exact ⟨k, .inr hk, e⟩
          rcases habc i (mid_ne_zero (hstd (hband hzB)) (hstd (hband hzB')) hi') with
            rfl | rfl | rfl <;> simp⟩
      refine (hRb _ hedge).2 ?_
      rw [Finset.coe_pair, convexHull_pair]
      exact hon'.trans inter_subset_right
    · intro he
      have hne : z ≠ z' := fun e => by
        simpa [e] using (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1
      have hon' : segment ℝ (g (P z)) (g (P z')) ⊆
          placedBand V y {0} ∩ edgeSet (tetrahedraSpace dY) := by
        rw [← hRu]
        exact segment_subset_iUnion_of_mem he
      have hm : (1 / 2 : ℝ) • g (P z) + (1 / 2 : ℝ) • g (P z') ∈ segment ℝ (g (P z)) (g (P z')) :=
        ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
      obtain ⟨u, hu, huf, hue⟩ := hsurj _ (hon' hm).2
      have hspY : ∀ {v}, v ∈ tetrahedraSpace d → P v ∈ frontier X →
          g (P v) ∈ tetrahedraSpace dY := fun _ hv => edgeSet_subset _ (hp.bijOn.mapsTo hv)
      have hY₁ := hspY (hband hzB) hzf
      have hY₂ := hspY (hband hzB') hzf'
      have hsub : ∀ i, z i ≠ 0 ∨ z' i ≠ 0 → u i ≠ 0 := by
        have key : ∀ v ∈ tetrahedraSpace d, P v ∈ frontier X →
            (∀ i, g (P v) i ≠ 0 → g (P u) i ≠ 0) → ∀ i, v i ≠ 0 → u i ≠ 0 := fun v hv hvf h => by
          obtain ⟨v', hv', hvf', e, hle⟩ := hlift u hu huf _ (hstd (hspY hv hvf)) h
          rw [hinj v hv v' hv' hvf hvf' e.symm]
          exact hle
        rintro i (hi | hi)
        · exact key z (hband hzB) hzf
            (fun k hk => hue ▸ mid_ne_zero (hstd hY₁) (hstd hY₂) (.inl hk)) i hi
        · exact key z' (hband hzB') hzf'
            (fun k hk => hue ▸ mid_ne_zero (hstd hY₁) (hstd hY₂) (.inr hk)) i hi
      have hon : segment ℝ z z' ⊆ placedBand Vd x {0} ∩ edgeSet (tetrahedraSpace d) := by
        intro v hv
        have hvs : v ∈ stdSimplex ℝ (Fin (d.1 + 1)) :=
          (convex_stdSimplex ℝ _).segment_subset (hstd (hband hzB)) (hstd (hband hzB')) hv
        obtain ⟨hvS, hvf⟩ := hface u hu huf v hvs fun i hi => hsub i (ne_zero_of_mem_segment hv hi)
        refine ⟨(htr v hvS hvf).1.2 ?_, (hfr v hvS).2 hvf⟩
        rw [hA v hvS hvf]
        exact (hon' (hseg.superset (mem_image_of_mem A hv))).1
      obtain ⟨a, b, c, habc⟩ := hthree u hu huf
      have hedge := hTe z (vertices_boundary_subset hz) z' (vertices_boundary_subset hz') hne
        (hon.trans inter_subset_left) ⟨a, b, c, fun i hi => habc i (hsub i hi)⟩
      refine (hTb _ hedge).2 ?_
      rw [Finset.coe_pair, convexHull_pair]
      exact hon.trans inter_subset_right
  · obtain ⟨hzB, hzf, a₀, b₀, hab⟩ := (hTvb z).1 hz
    obtain ⟨-, hfi, hval, hsupp⟩ := htr z (hband hzB) hzf
    have happ : ∀ c : Fin (d₁.1 + 1), (c : ℕ) ∈ d₁.2.flatten →
        (∀ i, q (Pi.single c 1) i ≠ 0 → z i ≠ 0) → ∃ i, z i ≠ 0 ∧ f₁ c = f i := fun c hc hcz => by
      have hc₁ : (Pi.single c 1 : Fin (d₁.1 + 1) → ℝ) ∈ tetrahedraSpace d₁ :=
        single_mem_tetrahedraSpace hc
      have hLz : ∀ i, L (Pi.single c 1) i ≠ 0 → z i ≠ 0 := fun i hi =>
        hcz i fun e => hi ((hU.supp_collapse _ hc₁ i).1 e)
      have hLS : L (Pi.single c 1) ∈ tetrahedraSpace d := cutComplement_subset_space hp.isList
        hU.label x (hU.image_place.subset (mem_image_of_mem L hc₁))
      obtain ⟨i, hi, e⟩ := hU.approximates c hc
        (hface z (hband hzB) hzf _ (hstd hLS) hLz).2
      exact ⟨i, hLz i hi, e⟩
    obtain ⟨i, hi, e⟩ := happ a ha hsub
    obtain ⟨i', hi', e'⟩ := happ a' ha' fun k hk => hsub k (by rwa [show q (Pi.single a 1) = _
      from htw])
    have hcr := (hU.twin a a' ha ha' hne htw).1
    rw [e, e'] at hcr ⊢
    have hii : i ≠ i' := fun h => (hy.isMarking hY).irrefl _ (h ▸ hcr)
    refine hy.eq_middle_of_mem ((htr z (hband hzB) hzf).1.1 hzB)
      (fun h => hii (hfi hi hi' h)) (by rwa [hval i hi]) (by rwa [hval i' hi']) (fun k hk => ?_) hcr
    obtain ⟨k, hk', rfl⟩ := hsupp k hk
    refine Or.imp (congrArg f) (congrArg f) ?_
    rcases hab i hi with rfl | rfl <;> rcases hab i' hi' with rfl | rfl <;>
      rcases hab k hk' with rfl | rfl <;>
        first | exact .inl rfl | exact .inr rfl | exact absurd rfl hii
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (hTu.superset ⟨hz, (hfr z (hband hz)).2 hf⟩)
    obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 hze
    rw [linearExtend_sum (hasUniqueWeights_boundary hTP) he hu, hA _ (hband hz) hf, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hvB, hvf, -⟩ := (hTvb v).1 (TriangleSurface.mem_vertices.2 ⟨e, he, hv⟩)
    rw [map_smul, hA v (hband hvB) hvf]
  · refine Subset.antisymm ?_ fun p hpR => ?_
    · rintro _ ⟨u, ⟨huB, huf⟩, rfl⟩
      exact ⟨(htr u (hband huB) huf).1.1 huB, hp.bijOn.mapsTo huf⟩
    · obtain ⟨u, hu, huf, rfl⟩ := hsurj p hpR.2
      exact ⟨u, ⟨(htr u hu huf).1.2 hpR.1, huf⟩, rfl⟩

end LowDimensionalTopology.Tower
