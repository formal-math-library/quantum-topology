/-
Collars of polyhedral manifolds in space with boundedly many affine pieces.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.Collar.Absorb
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex

/-!
# Bounded collars

A polyhedron of space of size `t` that is a three-manifold is a complex of boundedly many
simplices, with the frontier as union of the boundary triangles.  The absorption of an external
collar is then a collar of the frontier in the polyhedron with at most `iteratedExp 30 (t + 30)`
pieces both ways.

## Main results

* `LowDimensionalTopology.Tower.exists_collar`: **the collar**.
-/

open Set Topology Diagram
open Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

local instance : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}

/-- A polyhedron of size `t` is the space of a complex with boundedly many faces. -/
theorem IsPolyhedronWith.exists_simplicialComplex (hX : IsPolyhedronWith t X) :
    ∃ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hK : K.faces.Finite),
      hK.toFinset.card ≤ (128 * t + 4) ^ 12 ∧ K.space = X := by
  obtain ⟨T, hcard, hT, hglue, rfl, -⟩ := hX.exists_complex_affine (W := ℝ) (f := fun _ => 0)
    (hasPiecesOn_affine (AffineMap.const ℝ _ (0 : ℝ)) X) continuousOn_const
  let K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { faces := (T : Set (Finset (EuclideanSpace ℝ (Fin 3))))
      isRelLowerSet_faces := fun s hs =>
        ⟨(hT s hs).1, fun u hu hne => (hT s hs).2.2.2.1 u hu hne⟩
      indep := fun hs => (hT _ hs).2.2.1
      inter_subset_convexHull := fun hs hu => hglue _ hs _ hu }
  refine ⟨K, T.finite_toSet, ?_, rfl⟩
  rw [show T.finite_toSet.toFinset = T from T.finite_toSet_toFinset]
  simpa [Nat.add_assoc] using hcard

/-- The boundary triangles of a manifold in space fill its frontier. -/
theorem boundarySet_eq_frontier {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
    (hK : K.faces.Finite) (hman : TopManifold.IsTopologicalManifold 3 K.space) :
    boundarySet hK = frontier K.space := by
  have hclosed : IsClosed K.space :=
    hK.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have hPL := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hman.toOther
  have hiff : ∀ x (hx : x ∈ K.space), x ∈ plBoundary 3 K.space ↔ x ∈ frontier K.space := by
    intro x hx
    rw [show x ∈ plBoundary 3 K.space ↔ _ from mem_plBoundary_iff_mem_manifoldBoundary hPL ⟨x, hx⟩,
      ← hman.boundary_eq_other, boundary_eq_preimage_frontier hman]
    exact Iff.rfl
  refine Subset.antisymm (iUnion₂_subset fun s hs => fun x hx => ?_) fun x hx => ?_
  · exact (hiff x (K.convexHull_subset_space (mem_faces_of_mem_boundaryTriangles hK hs) hx)).1
      (convexHull_subset_plBoundary hK hPL hs hx)
  · have hxX := hclosed.frontier_subset hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hxX
    obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset hK hPL hs hxs ((hiff x hxX).2 hx)
    exact mem_iUnion₂.2
      ⟨u, hu, convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull s hxs)⟩

/-- The pieces of the absorption and of its inverse lie below a tower of height thirty. -/
theorem collar_pieces_le (t : ℕ) {n : ℕ} (hn : n ≤ (128 * t + 4) ^ 12) :
    pushPieces 3 n ^ n ≤ iteratedExp 30 (t + 30) ∧
      n * 3 ^ (3 * (pushPieces 3 n ^ n) ^ 2) ≤ iteratedExp 30 (t + 30) := by
  set x := t + 30
  have hx : 0 < x := by omega
  have hlift : ∀ {a j k : ℕ}, a ≤ iteratedExp j x → j ≤ k → a ≤ iteratedExp k x :=
    fun h hjk => h.trans (iteratedExp_le_iteratedExp hjk le_rfl)
  have hconst : ∀ {a k : ℕ}, a ≤ 30 → a ≤ iteratedExp k x :=
    fun h => (h.trans (by omega)).trans (self_le_iteratedExp _ _)
  have h1 : 128 * t + 4 ≤ iteratedExp 1 x := by
    rw [iteratedExp_succ, iteratedExp_zero]
    calc 128 * t + 4 ≤ 2 ^ 8 * (t + 30) := by omega
      _ ≤ 2 ^ 8 * 2 ^ t * 2 ^ 22 := by
          rw [mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          have := (Nat.lt_two_pow_self : t < 2 ^ t)
          omega
      _ = 2 ^ x := by simp only [x, pow_add]; ring
  have hn4 : n ≤ iteratedExp 4 x := hn.trans (iteratedExp_pow_le hx h1 (hconst (by norm_num)))
  have hn7 : n + 1 ≤ iteratedExp 7 x := by
    simpa using iteratedExp_linear_le hx (hconst (a := 1) (by norm_num)) hn4
      (hconst (a := 1) (by norm_num))
  have h16 : 16 ^ n ≤ iteratedExp 7 x := iteratedExp_pow_le hx (hconst (by norm_num)) hn4
  have h23 : (3 + 20) * 16 ^ n ≤ iteratedExp 9 x :=
    iteratedExp_mul_le hx (hconst (by norm_num)) h16
  have h3 : 3 ^ ((3 + 20) * 16 ^ n) ≤ iteratedExp 12 x :=
    iteratedExp_pow_le hx (hconst (by norm_num)) h23
  set N := (n + 1) * 3 ^ ((3 + 20) * 16 ^ n)
  have hN : N ≤ iteratedExp 14 x := iteratedExp_mul_le hx (hlift hn7 (by norm_num)) h3
  have hbig : 26 ≤ N := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ n.succ_pos)
    exact le_trans (by norm_num : 26 ≤ 3 ^ 3) (Nat.pow_le_pow_right three_pos
      ((by norm_num : 3 ≤ (3 + 20) * 1).trans
        (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num)))))
  have hnN : n + 1 ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
  have hstep : pushPieces 3 n ≤ N ^ 7 := by
    have e1 : 1 + 4 * N * n ≤ N ^ 3 := by
      have h : 4 * N * n ≤ 4 * N * N := Nat.mul_le_mul_left _ (by omega)
      have h' : 26 * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right _ hbig
      have h'' : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
      linarith [show N ^ 3 = N * (N * N) by ring]
    have e2 : 25 * N * (1 + 4 * N * n) * N ≤ N * N * N ^ 3 * N :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) e1)
    have e3 : 1 ≤ N ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc pushPieces 3 n = 25 * N * (1 + 4 * N * n) * N + 1 := rfl
      _ ≤ N ^ 6 + 1 := by linarith [show N * N * N ^ 3 * N = N ^ 6 by ring]
      _ ≤ N ^ 6 * 2 := by omega
      _ ≤ N ^ 7 := by rw [pow_succ N 6]; exact Nat.mul_le_mul_left _ (by omega)
  have htot : pushPieces 3 n ^ n ≤ iteratedExp 17 x := by
    refine (Nat.pow_le_pow_left hstep n).trans ?_
    rw [← pow_mul]
    exact iteratedExp_pow_le hx hN
      (hlift (iteratedExp_mul_le hx (hconst (a := 7) (by norm_num)) hn4) (by norm_num))
  refine ⟨hlift htot (by norm_num), ?_⟩
  have h2 : (pushPieces 3 n ^ n) ^ 2 ≤ iteratedExp 20 x :=
    iteratedExp_pow_le hx htot (hconst (by norm_num))
  have h4 : 3 ^ (3 * (pushPieces 3 n ^ n) ^ 2) ≤ iteratedExp 25 x :=
    iteratedExp_pow_le hx (hconst (by norm_num))
      (iteratedExp_mul_le hx (hconst (a := 3) (by norm_num)) h2)
  exact hlift (iteratedExp_mul_le hx (hlift hn4 (by norm_num)) h4) (by norm_num)

/-- **The bounded collar.**  The frontier of a polyhedron of size `t` that is a three-manifold has
a collar in it with at most `iteratedExp 30 (t + 30)` pieces both ways. -/
theorem exists_collar (hX : IsPolyhedronWith t X)
    (hman : TopManifold.IsTopologicalManifold 3 X) :
    ∃ (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
      (ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ),
      ContinuousOn c (frontier X ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo c (frontier X ×ˢ Icc (0 : ℝ) 1) X ∧
      InvOn ci c (frontier X ×ˢ Icc (0 : ℝ) 1) (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) ∧
      ContinuousOn ci (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ x ∈ frontier X, c (x, 0) = x) ∧
      (∀ x ∈ frontier X, c '' (frontier X ×ˢ Ico (0 : ℝ) 1) ∈ 𝓝[X] x) ∧
      frontier (X \ c '' (frontier X ×ˢ Ico (0 : ℝ) 1)) = c '' (frontier X ×ˢ {(1 : ℝ)}) ∧
      HasPiecesOn (iteratedExp 30 (t + 30)) c (frontier X ×ˢ Icc (0 : ℝ) 1) ∧
      HasPiecesOn (iteratedExp 30 (t + 30)) ci (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨K, hK, hn, rfl⟩ := hX.exists_simplicialComplex
  set B := boundarySet hK
  have hfr : frontier K.space = B := (boundarySet_eq_frontier hK hman).symm
  rw [hfr]
  set n := hK.toFinset.card
  have hBf : ∀ {s}, s ∈ boundaryTriangles (topFaces hK 3) → s ∈ hK.toFinset :=
    fun hs => hK.mem_toFinset.2 (mem_faces_of_mem_boundaryTriangles hK hs)
  have hVn : (vertices (boundaryTriangles (topFaces hK 3))).card ≤ n := by
    refine Finset.card_le_card_of_injOn (fun u => ({u} : Finset _)) (fun u hu => ?_)
      (fun u _ w _ h => Finset.singleton_injective h)
    obtain ⟨s, hs, hus⟩ := mem_vertices.1 (Finset.mem_coe.1 hu)
    exact hK.mem_toFinset.2 (K.down_closed (mem_faces_of_mem_boundaryTriangles hK hs)
      (Finset.singleton_subset_iff.2 hus) (Finset.singleton_nonempty u))
  obtain ⟨Ψ, hΨK, hΨc, hΨ, hΨ0⟩ :=
    exists_absorption hK hman.toOther (le_refl n) _ Finset.Subset.rfl
  rw [collared_congr (G' := fun _ => (1 : ℝ)) fun x hx => weightOn_vertices hK hx]
    at hΨK hΨc hΨ
  set P := collared K.space B fun _ => (1 : ℝ)
  have hPK : HasPiecesOn (pushPieces 3 n ^ n) Ψ P := by
    refine hΨK.mono ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by simp [pushPieces]) hVn
  set src := B ×ˢ Icc (0 : ℝ) 1
  let shift : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun p => (p.1, p.2 - 1)
  let c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => (Ψ (shift p)).1
  have hshift : MapsTo shift src P :=
    fun p hp => Or.inr ⟨hp.1, by simp only [shift]; linarith [hp.2.1],
      by simp only [shift]; linarith [hp.2.2]⟩
  have hzero : ∀ {p}, p ∈ P → Ψ p = ((Ψ p).1, 0) ∧ (Ψ p).1 ∈ K.space := fun {p} hp => by
    have hs : (Ψ p).2 = 0 ∧ (Ψ p).1 ∈ K.space := by
      rcases hΨ.mapsTo hp with ⟨h, h'⟩ | ⟨h, h', h''⟩
      · exact ⟨h', h⟩
      · exact ⟨le_antisymm h'' (by linarith), boundarySet_subset hK h⟩
    exact ⟨Prod.ext rfl hs.1, hs.2⟩
  have hinj : ∀ {p q}, p ∈ P → q ∈ P → (Ψ p).1 = (Ψ q).1 → p = q := fun hp hq h =>
    hΨ.injOn hp hq (by rw [(hzero hp).1, (hzero hq).1, h])
  have hc : ContinuousOn c src :=
    continuous_fst.comp_continuousOn (hΨc.comp (by fun_prop) hshift)
  have hcinj : InjOn c src := fun p hp q hq h => by
    have := hinj (hshift hp) (hshift hq) h
    exact Prod.ext (congrArg Prod.fst this :) (sub_left_injective (congrArg Prod.snd this :))
  have hBc : IsCompact B :=
    (boundaryTriangles (topFaces hK 3)).finite_toSet.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull ℝ
  have hsrc : IsCompact src := hBc.prod isCompact_Icc
  have hinv : InvOn (Function.invFunOn c src) c src (c '' src) :=
    hcinj.bijOn_image.invOn_invFunOn
  have hc0 : ∀ x ∈ B, c (x, 0) = x := fun x hx => by
    have := hΨ0 x hx
    rw [weightOn_vertices hK hx] at this
    simp only [c, shift, zero_sub, this]
  -- the rest is the image of the space
  set K₀ := (fun x => (Ψ (x, 0)).1) '' K.space
  have hP0 : ∀ {x}, x ∈ K.space → ((x, 0) : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ P :=
    fun hx => Or.inl ⟨hx, rfl⟩
  have hK₀ : IsCompact K₀ := by
    refine IsCompact.image_of_continuousOn ?_ (continuous_fst.comp_continuousOn
      (hΨc.comp (by fun_prop) fun x hx => hP0 hx))
    exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have hK₀X : K₀ ⊆ K.space := image_subset_iff.2 fun x hx => (hzero (hP0 hx)).2
  have hsub : MapsTo c src K.space := fun p hp => (hzero (hshift hp)).2
  have hdiff : K.space \ c '' (B ×ˢ Ico (0 : ℝ) 1) = K₀ := by
    refine Subset.antisymm (fun y ⟨hy, hy'⟩ => ?_) fun y hy => ⟨hK₀X hy, ?_⟩
    · obtain ⟨p, hp, hpy⟩ := hΨ.surjOn (show ((y, 0) : _ × ℝ) ∈ collared K.space B fun _ => 0 from
        Or.inl ⟨hy, rfl⟩)
      rcases hp with ⟨hx, h0⟩ | ⟨hx, h1, h2⟩
      · exact ⟨p.1, hx, show (Ψ (p.1, 0)).1 = y by
          rw [show ((p.1, 0) : _ × ℝ) = p from Prod.ext rfl h0.symm, hpy]⟩
      · rcases h2.eq_or_lt with h0 | h0
        · exact ⟨p.1, boundarySet_subset hK hx, show (Ψ (p.1, 0)).1 = y by
            rw [show ((p.1, 0) : _ × ℝ) = p from Prod.ext rfl h0.symm, hpy]⟩
        · exact absurd ⟨(p.1, p.2 + 1), ⟨hx, by linarith, by linarith⟩,
            by simp only [c, shift, add_sub_cancel_right, hpy]⟩ hy'
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, hxp⟩ := hy
      have := congrArg Prod.snd (hinj (hshift (prod_mono le_rfl Ico_subset_Icc_self hp)) (hP0 hx)
        hxp.symm)
      simp only [shift] at this
      linarith [hp.2.2]
  have hone : ∀ {x}, x ∈ B → c (x, 1) = (Ψ (x, 0)).1 := fun _ => by simp [c, shift]
  have hK₀B : ∀ {y}, y ∈ K₀ → y ∉ B := fun {y} hy hyB => by
    rw [← hdiff] at hy
    exact hy.2 ⟨(y, 0), ⟨hyB, le_rfl, one_pos⟩, hc0 y hyB⟩
  have hpieces : HasPiecesOn (pushPieces 3 n ^ n) c src := by
    have h1 := (hPK.comp (hasPiecesOn_affine ((AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) +
      AffineMap.const ℝ _ ((0 : EuclideanSpace ℝ (Fin 3)), (-1 : ℝ))) src) (fun p hp => by
        simpa [shift, sub_eq_add_neg, Prod.add_def] using hshift hp)).affine_comp
          (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).toAffineMap
    exact (h1.congr fun p _ => by simp [c, shift, Prod.add_def, sub_eq_add_neg]).mono (mul_one _).le
  refine ⟨c, Function.invFunOn c src, hc, hsub, hinv,
    continuousOn_image_of_comp hsrc hc (continuousOn_id.congr fun p hp => hinv.left hp),
    hc0, fun x hx => ?_, ?_, hpieces.mono (collar_pieces_le t hn).1, ?_⟩
  · refine mem_nhdsWithin.2 ⟨K₀ᶜ, hK₀.isClosed.isOpen_compl, fun h => hK₀B h hx,
      fun y ⟨hy, hyX⟩ => ?_⟩
    by_contra h
    exact hy (hdiff ▸ ⟨hyX, h⟩)
  · rw [hdiff, hK₀.isClosed.frontier_eq]
    have hX' : IsClosed K.space := hK.isClosed_biUnion fun s _ =>
      s.finite_toSet.isClosed_convexHull ℝ
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hint⟩
      by_cases hxB : x ∈ B
      · exact ⟨(x, 1), ⟨hxB, rfl⟩, hone hxB⟩
      · refine absurd ?_ hint
        have hnot : (Ψ (x, 0)).1 ∈ (c '' src)ᶜ ∩ interior K.space := by
          refine ⟨fun ⟨p, hp, he⟩ => ?_, ?_⟩
          · have := congrArg Prod.fst (hinj (hshift hp) (hP0 hx) he)
            exact hxB ((show p.1 = x from this) ▸ hp.1)
          · have hX₀ := (hzero (hP0 hx)).2
            by_contra h
            exact hK₀B (mem_image_of_mem _ hx) (hfr ▸ hX'.frontier_eq ▸ ⟨hX₀, h⟩)
        refine interior_maximal (fun z hz => ?_)
          (((hsrc.image_of_continuousOn hc).isClosed.isOpen_compl).inter isOpen_interior) hnot
        exact hdiff ▸ ⟨interior_subset hz.2, fun h => hz.1
          (image_mono (prod_mono le_rfl Ico_subset_Icc_self) h)⟩
    · rintro ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
      obtain rfl : r = 1 := hr
      refine ⟨⟨x, boundarySet_subset hK hx, (hone hx).symm⟩, fun hint => ?_⟩
      have hcw : ContinuousWithinAt (fun s : ℝ => c (x, s)) (Ico 0 1) 1 :=
        ((hc.comp (by fun_prop : Continuous fun s : ℝ => (x, s)).continuousOn
          fun s hs => ⟨hx, hs⟩).continuousWithinAt
          ⟨zero_le_one, le_rfl⟩).mono Ico_subset_Icc_self
      have hne : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]
        exact ⟨zero_le_one, le_rfl⟩
      obtain ⟨s, hs, hs'⟩ := Filter.nonempty_of_mem (Filter.inter_mem
        (hcw.preimage_mem_nhdsWithin (mem_interior_iff_mem_nhds.1 hint)) self_mem_nhdsWithin)
      exact (hdiff.symm.subset hs).2 ⟨(x, s), ⟨hx, hs'⟩, rfl⟩
  · let T := boundaryTriangles (topFaces hK 3)
    let Q : Fin T.card → Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      fun i =>
        convexHull ℝ ((T.equivFin.symm i).1 : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Icc (0 : ℝ) 1
    have hQ : ⋃ i, Q i = src := by
      simp only [Q, src, B, boundarySet, iUnion_prod_const]
      refine Subset.antisymm (iUnion_subset fun i => subset_biUnion_of_mem
        (u := fun s : Finset _ =>
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Icc (0 : ℝ) 1)
        (T.equivFin.symm i).2) (iUnion₂_subset fun s hs => ?_)
      refine subset_iUnion_of_subset (T.equivFin ⟨s, hs⟩) ?_
      simp
    have hinvK := HasPiecesOn.invFunOn (P := Q)
      (fun i => (convex_convexHull ℝ _).prod (convex_Icc 0 1)) (hQ.symm ▸ hpieces)
      (fun i => hc.mono (hQ ▸ subset_iUnion Q i)) (hQ.symm ▸ hcinj)
    rw [hQ, finrank_euclideanSpace, Fintype.card_fin] at hinvK
    refine hinvK.mono ((Nat.mul_le_mul_right _ (Finset.card_le_card fun s hs => hBf hs)).trans
      (collar_pieces_le t hn).2)

end LowDimensionalTopology.Tower
