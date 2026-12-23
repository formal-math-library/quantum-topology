/-
Axis points of invariant discs and surfaces in a periodic polyhedron.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CellCount
import Canon.Bridge.Proofs.SmithConjecture.Core.Symmetry
import Canon.Other.Proofs.Lemmas.Manifold.PL.CrossedFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage
import Canon.Other.Proofs.Lemmas.Manifold.PL.StarConnected
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCircleMap

/-!
# Counting axis points

The orbits of the cells of an invariant surface form a surface again, so the Euler characteristic
`χ` of a connected invariant surface and the number `k` of its axis points satisfy
`χ + (p - 1) k ≤ 2 p` and `p ∣ χ - k`. An invariant piecewise-linear disc with finitely many axis
points has exactly one.

## Main definitions

* `SmithConjecture.IsLevelPiece`: a surface without symmetry.

## Main results

* `SmithConjecture.IsPeriodicPolyhedron.ncard_axis_disc`: one axis point on an invariant disc.
* `SmithConjecture.IsInvariantSurface.finite_axis`: finitely many axis points on a surface.
* `SmithConjecture.IsInvariantSurface.euler_bound`, `ncard_axis_le_two`.
* `SmithConjecture.IsLevelPiece.euler_le_two`, `euler_eq_two`: without symmetry, connected pieces
  of a level have `χ ≤ 2` and simply connected ones `χ = 2`.
-/

open Set Function Topology Geometry Canon
open SmithConjecture.CellCount (cells sides euler IsCellSurface IsSymmetry mem_cells mem_sides)

namespace SmithConjecture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The axis points of a part of a set are its points on the axis of the set. -/
theorem axis_eq_inter {X D : Set E} {f : E → E} (hD : D ⊆ X) : axis D f = D ∩ axis X f :=
  Set.ext fun _ ↦ ⟨fun hx ↦ ⟨hx.1, hD hx.1, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩

namespace IsPeriodicPolyhedron

variable (h : IsPeriodicPolyhedron K g p)

include h

/-- A set of faces kept by the symmetry, with no fixed face of the middle size, has the symmetry
of prime order. -/
theorem isSymmetry [DecidableEq E] {F : Finset (Finset E)} {m : ℕ} (hF : ∀ s ∈ F, s ∈ K.faces)
    (himage : ∀ s ∈ F, s.image g ∈ F)
    (hfix : ∀ s ∈ cells F (m + 1), ∃ x ∈ s, g x ≠ x) : IsSymmetry g p F m := by
  refine ⟨h.prime, himage, fun s _ x _ ↦ h.iterate_eq x, fun s hs x hx i hi ↦ ?_, hfix⟩
  obtain ⟨r, hr, hinj⟩ := h.exists_rank
  have key : ∀ j, {g^[j] x} ∈ K.faces ∧ r (g^[j] x) = r x := by
    intro j
    induction j with
    | zero => exact ⟨K.down_closed (hF s hs) (Finset.singleton_subset_iff.2 hx) (by simp), rfl⟩
    | succ j ih =>
      rw [iterate_succ_apply']
      refine ⟨?_, (hr _ ih.1).trans ih.2⟩
      classical
      simpa using h.image_mem _ ih.1
  exact hinj s (hF s hs) hi hx (key i).2

variable [FiniteDimensional ℝ E] {j : (Fin 2 → ℝ) → E}

/-- **An invariant disc with finitely many axis points has exactly one.** -/
theorem ncard_axis_disc (hj : IsPiecewiseAffineOn j (plBall 2)) (hinj : InjOn j (plBall 2))
    (hDK : j '' plBall 2 ⊆ K.space) (hDg : g '' (j '' plBall 2) = j '' plBall 2)
    (hfin : (axis (j '' plBall 2) g).Finite) : (axis (j '' plBall 2) g).ncard = 1 := by
  classical
  set D := j '' plBall 2 with hD
  obtain ⟨K₁, -, hK₁, hK₁s, -, -⟩ := exists_complex_image_plBall hj hinj
  obtain ⟨K', hK', hsub, -, hfull⟩ := h.exists_invariant_subdivision ∅ hK₁
  have hU : ⋃ t ∈ K₁.faces, convexHull ℝ (t : Set E) = D := by
    rw [← hD] at hK₁s
    exact hK₁s
  obtain ⟨L, hL, hLs, hLf⟩ := exists_subcomplex_space hK'.finite (A := D)
    (hsub.space_eq.symm ▸ hDK) fun s hs hne ↦ by
      have := hfull K₁.faces subset_rfl s hs (.inr (hU.symm ▸ hne))
      rwa [hU] at this
  obtain ⟨hdisc, -, hsimp⟩ := isDisc_topFaces_of_image_eq hL hj hinj hLs.symm
  set T := topFaces hL 2
  set F := hL.toFinset
  have hmemF : ∀ {s}, s ∈ F ↔ s ∈ L.faces := hL.mem_toFinset
  have hTF : ∀ {s}, s ∈ F ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t := fun {s} ↦ by
    rw [← hsimp, TriangleSurface.mem_simplices]
  have h3 : cells F 3 = T := by
    ext t
    rw [mem_cells, hTF]
    refine ⟨fun ⟨⟨_, u, hu, htu⟩, hc⟩ ↦ ?_, fun ht ↦ ?_⟩
    · rwa [Finset.eq_of_subset_of_card_le htu (by rw [hdisc.card_eq u hu, hc])]
    · have hc := hdisc.card_eq t ht
      exact ⟨⟨Finset.card_pos.1 (by omega), t, ht, subset_rfl⟩, hc⟩
  have h2 : cells F 2 = TriangleSurface.edges T := by
    ext e
    rw [mem_cells, hTF, TriangleSurface.mem_edges]
    exact ⟨fun ⟨⟨_, ht⟩, hc⟩ ↦ ⟨hc, ht⟩,
      fun ⟨hc, ht⟩ ↦ ⟨⟨Finset.card_pos.1 (by omega), ht⟩, hc⟩⟩
  have h1 : cells F 1 = (TriangleSurface.vertices T).map ⟨_, Finset.singleton_injective⟩ := by
    ext s
    simp only [mem_cells, hTF, Finset.mem_map, Embedding.coeFn_mk, TriangleSurface.mem_vertices]
    constructor
    · rintro ⟨⟨-, t, ht, hst⟩, hc⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
      exact ⟨v, ⟨t, ht, Finset.singleton_subset_iff.1 hst⟩, rfl⟩
    · rintro ⟨v, ⟨t, ht, hv⟩, rfl⟩
      exact ⟨⟨Finset.singleton_nonempty v, t, ht, Finset.singleton_subset_iff.2 hv⟩, rfl⟩
  have hχ : euler F 1 = 1 := by
    have := hdisc.eulerChar_eq
    rw [TriangleSurface.eulerChar] at this
    rw [euler, show (1 + 1) = 2 from rfl, show (1 + 2) = 3 from rfl, h1, h2, h3, Finset.card_map]
    exact this
  have hsides : ∀ e ∈ cells F 2, ∀ v ∈ e, ({v} : Finset E) ∈ sides F 1 e := fun e he v hv ↦
    mem_sides.2 ⟨⟨hmemF.2 (L.down_closed (hmemF.1 (mem_cells.1 he).1)
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)), rfl⟩,
      Finset.singleton_subset_iff.2 hv⟩
  have hF : IsCellSurface F 1 := by
    refine ⟨?_, fun v hv u hu e _ heu hc ↦ ?_, fun u hu ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_,
      fun v hv w hw ↦ ?_, fun u hu w hw ↦ ?_⟩
    · rw [h3]
      exact hdisc.connected.1
    · exact hmemF.2 (L.down_closed (hmemF.1 (mem_cells.1 hu).1) heu
        (Finset.card_pos.1 (by omega)))
    · rw [h3] at hu
      obtain ⟨e, heu, hec⟩ := Finset.exists_subset_card_eq (s := u) (n := 2)
        (by rw [hdisc.card_eq u hu]; omega)
      refine ⟨e, ?_, heu⟩
      show e ∈ cells F 2
      rw [h2]
      exact TriangleSurface.mem_edges.2 ⟨hec, u, hu, heu⟩
    · have hec := (mem_cells.1 he).2
      rw [show sides F 1 e = e.map ⟨_, Finset.singleton_injective⟩ from ?_, Finset.card_map, hec]
      ext s
      simp only [Finset.mem_map, Embedding.coeFn_mk]
      refine ⟨fun hs ↦ ?_, fun ⟨v, hv, hvs⟩ ↦ hvs ▸ hsides e he v hv⟩
      obtain ⟨⟨-, hc⟩, hse⟩ := mem_sides.1 hs
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
      exact ⟨v, Finset.singleton_subset_iff.1 hse, rfl⟩
    · rw [h3]
      rw [show (1 + 1) = 2 from rfl, h2] at he
      exact hdisc.degree_le e he
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (mem_cells.1 hv).2
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (mem_cells.1 hw).2
      have hab : ∀ {x : E}, ({x} : Finset E) ∈ cells F 1 → x ∈ TriangleSurface.vertices T :=
        fun {x} hx ↦ by simpa [h1] using hx
      refine TriangleSurface.vertex_induction hdisc.connected
        (P := fun x ↦ Relation.ReflTransGen _ {a} ({x} : Finset E)) (fun e he x hx y hy hax ↦ ?_)
        (hab hv) .refl (hab hw)
      rw [← h2] at he
      exact hax.tail ⟨e, he, hsides e he x hx, hsides e he y hy⟩
    · rw [h3] at hu hw ⊢
      refine (hdisc.connected.2 u hu w hw).lift id ?_
      rintro a c ⟨ha, hc, e, he, -, hea, hec⟩
      rw [← h2] at he
      exact ⟨e, he, ⟨ha, hea⟩, hc, hec⟩
  have hLK : ∀ s ∈ F, s ∈ K'.faces := fun s hs ↦ ((hLf s).1 (hmemF.1 hs)).1
  have hnofix : ∀ s ∈ cells F (1 + 1), ∃ x ∈ s, g x ≠ x := by
    intro s hs
    by_contra! hall
    obtain ⟨hsF, hsc⟩ := mem_cells.1 hs
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.1 hsc
    have hseg : segment ℝ a b ⊆ axis D g := by
      intro x hx
      refine ⟨((hLf _).1 (hmemF.1 hsF)).2 (by rwa [Finset.coe_pair, convexHull_pair]), ?_⟩
      obtain ⟨u, v, -, -, -, rfl⟩ := hx
      rw [map_add, map_smul, map_smul, hall a (by simp), hall b (by simp)]
    refine Set.Infinite.mono hseg ?_ hfin
    rw [segment_eq_image_lineMap]
    exact (Icc_infinite zero_lt_one).image (AffineMap.lineMap_injective ℝ hne).injOn
  have hsym : IsSymmetry g p F 1 := hK'.isSymmetry hLK (fun s hs ↦ hmemF.2 ((hLf _).2
    ⟨hK'.image_mem s (hLK s hs), ?_⟩)) hnofix
  swap
  · rw [Finset.coe_image, ← hDg]
    exact ((g.toLinearEquiv : E →ₗ[ℝ] E).image_convexHull (s : Set E)).superset.trans
      (image_mono ((hLf s).1 (hmemF.1 hs)).2)
  -- the axis points are the fixed vertices
  obtain ⟨k, hk'⟩ : ∃ k, ((cells F 1).filter fun v ↦ v.image g = v).card = k := ⟨_, rfl⟩
  have hk : (axis D g).ncard = k := by
    rw [← hk', ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun x _ ↦ {x}) (fun x ⟨hxD, hgx⟩ ↦ ?_)
      (fun x y _ _ hxy ↦ Finset.singleton_injective hxy) fun s hs ↦ ?_
    · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L (hLs.symm ▸ hxD)
      have hfix := (hK'.apply_eq_iff ((hLf s).1 hs).1 hxs).1 hgx
      have hc : s.card = 1 := by
        by_contra hne
        have hpos := (L.nonempty_of_mem_faces hs).card_pos
        obtain ⟨e, hes, hec⟩ := Finset.exists_subset_card_eq (s := s) (n := 2) (by omega)
        obtain ⟨v, hv, hgv⟩ := hnofix e (mem_cells.2 ⟨hmemF.2 (L.down_closed hs hes
          (Finset.card_pos.1 (by omega))), hec⟩)
        exact hgv (hfix v (hes hv))
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
      rw [openFace_singleton] at hxs
      obtain rfl := hxs
      simp [mem_cells, hmemF, hs, hgx]
    · obtain ⟨hs, hfix⟩ := Finset.mem_filter.1 hs
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (mem_cells.1 hs).2
      refine ⟨v, ⟨((hLf _).1 (hmemF.1 (mem_cells.1 hs).1)).2 (by simp), by simpa using hfix⟩, rfl⟩
  rw [hk]
  obtain ⟨e, he⟩ := hdisc.boundary_nonempty
  obtain ⟨-, hle, hdvd⟩ := hsym.euler_bound hF
  have hbd := hle ⟨e, by
    rw [show (1 + 1) = 2 from rfl, h2]
    exact TriangleSurface.boundary_subset_edges he, by
    rw [h3]
    exact (TriangleSurface.mem_boundary.1 he).2⟩
  rw [hχ, hk'] at hbd hdvd
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast h.prime.two_le
  have hk1 : (k : ℤ) ≤ 1 := by
    by_contra! hk2
    nlinarith
  rcases (show k = 0 ∨ k = 1 by omega) with h0 | h0
  · rw [h0, Nat.cast_zero, sub_zero] at hdvd
    have := Int.le_of_dvd one_pos hdvd
    omega
  · exact h0

end IsPeriodicPolyhedron

/-- A compact open piece of a level of vertex values, none zero at a vertex, in a closed
polyhedral 3-manifold. No symmetry is asked. -/
structure IsLevelPiece (K : SimplicialComplex ℝ E) (P : E → ℝ) (S : Set E) : Prop where
  finite : K.faces.Finite
  manifold : IsPLManifoldSet 3 K.space
  boundary_eq : plBoundary 3 K.space = ∅
  ne_zero : ∀ s ∈ K.faces, ∀ v ∈ s, P v ≠ 0
  exists_isOpen : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ vertexMap K P y = 0}
  isCompact : IsCompact S

namespace IsLevelPiece

variable [FiniteDimensional ℝ E] {P : E → ℝ} {S : Set E} {χ : ℤ} (h : IsLevelPiece K P S)

include h

omit [FiniteDimensional ℝ E] in
/-- The crossed faces over the surface, with values off the vertices made non-zero. -/
theorem exists_piece : ∃ (P' : E → ℝ) (_ : IsZeroPiece K P' S),
    (∀ s ∈ K.faces, ∀ v ∈ s, P' v = P v) ∧ ∀ y ∈ K.space, vertexMap K P' y = vertexMap K P y := by
  classical
  let P' : E → ℝ := fun v ↦ if {v} ∈ K.faces then P v else 1
  have hP : ∀ s ∈ K.faces, ∀ v ∈ s, P' v = P v := fun s hs v hv ↦
    if_pos (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
  have hmap : ∀ y ∈ K.space, vertexMap K P' y = vertexMap K P y := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    rw [vertexMap_eq_sum hs hys, vertexMap_eq_sum hs hys]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [hP s hs v hv]
  refine ⟨P', ⟨h.finite, fun v ↦ ?_, h.isCompact, ?_⟩, hP, hmap⟩
  · simp only [P']
    split_ifs with hv
    · exact h.ne_zero _ hv v (Finset.mem_singleton_self v)
    · exact one_ne_zero
  · obtain ⟨U, hU, hS⟩ := h.exists_isOpen
    refine ⟨U, hU, hS.trans (Set.ext fun y ↦ ?_)⟩
    exact and_congr_right fun _ ↦ and_congr_right fun hy ↦ by rw [hmap y hy]

omit [FiniteDimensional ℝ E] in
/-- A point of the surface lies in the space and is a zero. -/
theorem mem_space {y : E} (hy : y ∈ S) : y ∈ K.space ∧ vertexMap K P y = 0 := by
  obtain ⟨U, -, rfl⟩ := h.exists_isOpen
  exact hy.2

open Classical in
/-- **The cells of the surface**: the faces it crosses compute the Euler characteristic, form a
cell surface when it is connected, and each triangle among them lies under two tetrahedra. -/
theorem exists_cells : ∃ (P' : E → ℝ) (Z : IsZeroPiece K P' S),
    HasPLEulerChar S (euler Z.faces 2) ∧
    (_root_.IsConnected S → IsCellSurface Z.faces 2) ∧
    (∀ e ∈ cells Z.faces 3, ((cells Z.faces 4).filter (e ⊆ ·)).card = 2) := by
  classical
  obtain ⟨P', Z, hP, hmap⟩ := h.exists_piece
  have hK := h.finite
  have hX := h.manifold
  have hbd := h.boundary_eq
  have hF : ∀ {s}, s ∈ Z.faces → s ∈ K.faces := fun hs ↦ (Z.mem_faces.1 hs).1
  have hzero : ∀ {s}, s ∈ Z.faces → ∃ x ∈ openFace s, x ∈ S := fun {s} hs ↦ by
    obtain ⟨hsK, hsc, hsS⟩ := Z.mem_faces.1 hs
    obtain ⟨x, hx, hx₀⟩ := hsc.exists_mem_openFace hsK
    exact ⟨x, hx, hsS ⟨openFace_subset_convexHull s hx, hx₀⟩⟩
  have hmem : ∀ {s}, s ∈ K.faces → ∀ {x}, x ∈ openFace s → x ∈ S → s ∈ Z.faces :=
    fun {s} hs {x} hxs hxS ↦ Z.mem_faces.2 ⟨hs,
      isCrossed_of_mem_openFace Z.ne_zero hs hxs (Z.mem_space hxS).2,
      Z.zeroCell_subset hs ⟨openFace_subset_convexHull s hxs, (Z.mem_space hxS).2⟩ hxS⟩
  have hcard : ∀ {s}, s ∈ Z.faces → 2 ≤ s.card ∧ s.card ≤ 4 := fun {s} hs ↦ by
    obtain ⟨x, hxs, hxS⟩ := hzero hs
    obtain ⟨U, f, hf, hxU⟩ := hX x (Z.mem_space hxS).1
    exact ⟨(Z.mem_faces.1 hs).2.1.two_le_card, card_le hK hf hxs hxU (hF hs) subset_rfl⟩
  have hone : ∀ {n}, ∀ s ∈ cells Z.faces n, s ∈ Z.faces ∧ s.card = n :=
    fun s hs ↦ mem_cells.1 hs
  refine ⟨P', Z, ?_, ?_, ?_⟩
  · -- the Euler characteristic
    obtain ⟨η, hη, hPη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v| := by
      have hV : (⋃ s ∈ K.faces, (fun v ↦ |P v|) '' ↑s).Finite :=
        hK.biUnion fun s _ ↦ s.finite_toSet.image _
      obtain ⟨η, hη, hle⟩ := hV.isCompact.exists_forall_le' continuousOn_id (a := (0 : ℝ))
        fun a ha ↦ by
          obtain ⟨s, hs, v, hv, rfl⟩ := mem_iUnion₂.1 ha
          exact abs_pos.2 (h.ne_zero s hs v hv)
      exact ⟨η, hη, fun s hs v hv ↦ hle _ (mem_iUnion₂.2 ⟨s, hs, v, hv, rfl⟩)⟩
    have hlev := (hasPLEulerChar_level hK hPη (fun y hy ↦ h.mem_space hy) h.isCompact h.exists_isOpen
      (t := 0) (by rwa [abs_zero])).1
    convert hlev using 1
    · ext y
      refine ⟨fun hy ↦ ⟨⟨(h.mem_space hy).1, by rwa [(h.mem_space hy).2, abs_zero], ?_⟩,
        (h.mem_space hy).2⟩, fun ⟨⟨_, _, hy⟩, hy0⟩ ↦ by rwa [← hy0, levelFlow_self] at hy⟩
      rwa [← (h.mem_space hy).2, levelFlow_self]
    · have hcross : hK.toFinset.filter (fun s ↦ (openFace s ∩ S).Nonempty) = Z.faces := by
        ext s
        rw [Finset.mem_filter, hK.mem_toFinset]
        exact ⟨fun ⟨hs, x, hxs, hxS⟩ ↦ hmem hs hxs hxS, fun hs ↦ ⟨hF hs, hzero hs⟩⟩
      rw [crossingSum, hcross, euler, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (t := ({2, 3, 4} : Finset ℕ)) (fun s hs ↦ by
          have := hcard hs
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega)]
      simp only [Finset.sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
        Finset.sum_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide), Finset.sum_singleton]
      have hc : ∀ n : ℕ, (∑ s ∈ Z.faces.filter (fun s ↦ s.card = n), (-1 : ℤ) ^ s.card) =
          (cells Z.faces n).card * (-1) ^ n := fun n ↦ by
        rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.1 hs).2], Finset.sum_const,
          nsmul_eq_mul, CellCount.cells]
      rw [hc, hc, hc]
      ring
  swap
  · -- each one-cell lies under two two-cells
    intro e he
    obtain ⟨heF, hec⟩ := hone e he
    obtain ⟨x, hxe, hxS⟩ := hzero heF
    obtain ⟨U, f, hf, hxU⟩ := hX x (Z.mem_space hxS).1
    have hup : ∀ v ∉ e, insert v e ∈ K.faces → insert v e ∈ Z.faces := fun v _ hv ↦
      (Z.mem_faces_iff_of_subset (hF heF) (Z.mem_faces.1 heF).2.1 hv
        (Finset.subset_insert v e)).1 heF
    rcases exists_one_or_two_cofaces hK hf hxe hxU (hF heF) subset_rfl hec with
      ⟨w, hw, hwf, huniq⟩ | ⟨w₁, w₂, hw₁, hw₂, hne, hf₁, hf₂, huniq⟩
    · exact absurd ((mem_plBoundary_iff_exists_face hK hf (hF heF) hxe hxU).2
        ⟨e, hF heF, subset_rfl, hec, w, hw, hwf, huniq⟩) (by rw [hbd]; exact id)
    · rw [show (cells Z.faces 4).filter (e ⊆ ·) = {insert w₁ e, insert w₂ e} from ?_,
        Finset.card_pair fun hins ↦ ?_]
      · have : w₁ ∈ insert w₂ e := hins ▸ Finset.mem_insert_self w₁ e
        exact hne ((Finset.mem_insert.1 this).resolve_right hw₁)
      · ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_cells]
        constructor
        · rintro ⟨⟨hu, huc⟩, heu⟩
          obtain ⟨v, hv⟩ := Finset.exists_eq_insert_iff.2 ⟨heu, by omega⟩
          obtain ⟨hve, rfl⟩ := hv
          exact (huniq v hve (hF hu)).imp (congrArg (insert · e)) (congrArg (insert · e))
        · rintro (rfl | rfl)
          · exact ⟨⟨hup w₁ hw₁ hf₁, by rw [Finset.card_insert_of_notMem hw₁, hec]⟩,
              Finset.subset_insert _ _⟩
          · exact ⟨⟨hup w₂ hw₂ hf₂, by rw [Finset.card_insert_of_notMem hw₂, hec]⟩,
              Finset.subset_insert _ _⟩
  · -- a connected surface
    intro hconn
    have hpure : ∀ s ∈ Z.faces, ∃ u ∈ cells Z.faces 4, s ⊆ u := by
      intro s hs
      obtain ⟨x, hxs, hxS⟩ := hzero hs
      obtain ⟨U, f, hf, hxU⟩ := hX x (Z.mem_space hxS).1
      obtain ⟨u, hu, hsu⟩ := exists_facet_superset hK (hF hs)
      exact ⟨u, mem_cells.2 ⟨(Z.mem_faces_iff_of_subset (hF hs) (Z.mem_faces.1 hs).2.1 hu.1
        hsu).1 hs, card_facet hK hf hxs hxU hu hsu⟩, hsu⟩
    have htwo : ∀ u ∈ cells Z.faces 4, ∀ w ∈ cells Z.faces 4, Relation.ReflTransGen
        (fun a c ↦ ∃ e ∈ cells Z.faces 3,
          (a ∈ cells Z.faces 4 ∧ e ⊆ a) ∧ c ∈ cells Z.faces 4 ∧ e ⊆ c) u w := by
      intro u hu w hw
      by_contra hno
      set R := Relation.ReflTransGen (fun a c ↦ ∃ e ∈ cells Z.faces 3,
          (a ∈ cells Z.faces 4 ∧ e ⊆ a) ∧ c ∈ cells Z.faces 4 ∧ e ⊆ c) u
      let A := (cells Z.faces 4).filter fun t ↦ R t
      let B := (cells Z.faces 4).filter fun t ↦ ¬R t
      have hcl : ∀ M ⊆ cells Z.faces 4, IsClosed (⋃ t ∈ M, zeroCell K P' t) := fun M hM ↦
        isClosed_biUnion_finset fun t ht ↦ isClosed_zeroCell hK (hF (hone t (hM ht)).1)
      obtain ⟨x, hxS, hxA, hxB⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected _ _
        (hcl A (Finset.filter_subset _ _)) (hcl B (Finset.filter_subset _ _))
        (fun x hx ↦ by
          obtain ⟨s, hs, hxs⟩ := Z.exists_mem_faces hx
          obtain ⟨t, ht, hst⟩ := hpure s hs
          have hxt : x ∈ zeroCell K P' t :=
            zeroCell_mono hst ⟨openFace_subset_convexHull s hxs, (Z.mem_space hx).2⟩
          by_cases hR : R t
          · exact .inl (mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, hR⟩, hxt⟩)
          · exact .inr (mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, hR⟩, hxt⟩))
        (by
          obtain ⟨x, hxu, hxS⟩ := hzero (hone u hu).1
          exact ⟨x, hxS, mem_iUnion₂.2 ⟨u, Finset.mem_filter.2 ⟨hu, .refl⟩,
            openFace_subset_convexHull u hxu, (Z.mem_space hxS).2⟩⟩)
        (by
          obtain ⟨x, hxw, hxS⟩ := hzero (hone w hw).1
          exact ⟨x, hxS, mem_iUnion₂.2 ⟨w, Finset.mem_filter.2 ⟨hw, hno⟩,
            openFace_subset_convexHull w hxw, (Z.mem_space hxS).2⟩⟩)
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxA
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxB
      obtain ⟨ha, hRa⟩ := Finset.mem_filter.1 ha
      obtain ⟨hc, hRc⟩ := Finset.mem_filter.1 hc
      obtain ⟨s, hs, hxs⟩ := Z.exists_mem_faces hxS
      obtain ⟨U, f, hf, hxU⟩ := hX x (Z.mem_space hxS).1
      have hchain := reflTransGen_adjAround hK hf (hF hs) hxs hxU (hF (hone a ha).1)
        (face_subset_of_mem (hF hs) (hF (hone a ha).1) hxs hxa.1) (hone a ha).2
        (hF (hone c hc).1) (face_subset_of_mem (hF hs) (hF (hone c hc).1) hxs hxc.1) (hone c hc).2
      have hup : ∀ {t}, t ∈ K.faces → s ⊆ t → t ∈ Z.faces := fun ht hst ↦
        (Z.mem_faces_iff_of_subset (hF hs) (Z.mem_faces.1 hs).2.1 ht hst).1 hs
      refine hRc (hRa.trans (hchain.lift id ?_))
      rintro t t' ⟨⟨ht, hst, htc⟩, ⟨ht', hst', htc'⟩, hint⟩
      refine ⟨t ∩ t', mem_cells.2 ⟨hup (K.down_closed ht Finset.inter_subset_left
        (Finset.card_pos.1 (by omega))) (Finset.subset_inter hst hst'), hint⟩,
        ⟨mem_cells.2 ⟨hup ht hst, htc⟩, Finset.inter_subset_left⟩,
        mem_cells.2 ⟨hup ht' hst', htc'⟩, Finset.inter_subset_right⟩
    have hdown : ∀ {t s}, t ∈ Z.faces → s ⊆ t → IsCrossed P' s → s ∈ Z.faces :=
      fun ht hst hs ↦ Z.mem_faces_of_subset ht hst hs
    -- two crossed edges in one tetrahedron are joined
    have hin : ∀ u ∈ cells Z.faces 4, ∀ a ∈ sides Z.faces 2 u, ∀ b ∈ sides Z.faces 2 u,
        Relation.ReflTransGen (fun a c ↦ ∃ e ∈ cells Z.faces 3,
          a ∈ sides Z.faces 2 e ∧ c ∈ sides Z.faces 2 e) a b := by
      intro u hu
      have step : ∀ {a b : Finset E}, a ⊆ u → b ⊆ u → a.card = 2 → b.card = 2 → IsCrossed P' a →
          IsCrossed P' b → (a ∩ b).Nonempty → Relation.ReflTransGen (fun a c ↦
            ∃ e ∈ cells Z.faces 3, a ∈ sides Z.faces 2 e ∧ c ∈ sides Z.faces 2 e) a b := by
        intro a b hau hbu ha hb hac hbc hab
        rcases eq_or_ne a b with rfl | hne
        · exact .refl
        have hlt : (a ∩ b).card < 2 := by
          by_contra! hge
          exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
        have hadd := Finset.card_union_add_card_inter a b
        have := hab.card_pos
        refine .single ⟨a ∪ b, mem_cells.2 ⟨hdown (hone u hu).1 (Finset.union_subset hau hbu)
          (hac.mono Finset.subset_union_left), by omega⟩, ?_, ?_⟩
        · exact mem_sides.2 ⟨⟨hdown (hone u hu).1 hau hac, ha⟩, Finset.subset_union_left⟩
        · exact mem_sides.2 ⟨⟨hdown (hone u hu).1 hbu hbc, hb⟩, Finset.subset_union_right⟩
      intro a ha b hb
      obtain ⟨⟨haF, ha₂⟩, hau⟩ := mem_sides.1 ha
      obtain ⟨⟨hbF, hb₂⟩, hbu⟩ := mem_sides.1 hb
      obtain ⟨⟨x, hx, hx'⟩, -⟩ := (Z.mem_faces.1 haF).2.1
      obtain ⟨-, w, hw, hw'⟩ := (Z.mem_faces.1 hbF).2.1
      have hxw : x ≠ w := fun e ↦ (hw'.trans (e ▸ hx')).false
      have hc : IsCrossed P' ({x, w} : Finset E) := ⟨⟨x, by simp, hx'⟩, w, by simp, hw'⟩
      have hcu : ({x, w} : Finset E) ⊆ u := by simp [Finset.insert_subset_iff, hau hx, hbu hw]
      exact (step hau hcu ha₂ (Finset.card_pair hxw) (Z.mem_faces.1 haF).2.1 hc
        ⟨x, Finset.mem_inter.2 ⟨hx, by simp⟩⟩).trans
        (step hcu hbu (Finset.card_pair hxw) hb₂ hc (Z.mem_faces.1 hbF).2.1
          ⟨w, Finset.mem_inter.2 ⟨by simp, hw⟩⟩)
    have hedge : ∀ e ∈ cells Z.faces 3, ∃ a ∈ sides Z.faces 2 e, True := fun e he ↦ by
      obtain ⟨a, hae, ha₂, hac⟩ := (Z.mem_faces.1 (hone e he).1).2.1.exists_edge
      exact ⟨a, mem_sides.2 ⟨⟨hdown (hone e he).1 hae hac, ha₂⟩, hae⟩, trivial⟩
    refine ⟨?_, fun v hv u hu e hve heu _ ↦ ?_, fun u hu ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_,
      fun v hv w hw ↦ ?_, htwo⟩
    · obtain ⟨x, hx⟩ := hconn.nonempty
      obtain ⟨s, hs, -⟩ := Z.exists_mem_faces hx
      exact (hpure s hs).imp fun u hu ↦ hu.1
    · exact hdown (hone u hu).1 heu ((Z.mem_faces.1 (hone v hv).1).2.1.mono hve)
    · obtain ⟨a, hau, ha₂, hac⟩ := (Z.mem_faces.1 (hone u hu).1).2.1.exists_edge
      obtain ⟨e, hae, heu, hec⟩ := Finset.exists_subsuperset_card_eq (n := 3) hau (by omega)
        (by rw [(hone u hu).2]; omega)
      exact ⟨e, mem_cells.2 ⟨hdown (hone u hu).1 heu (hac.mono hae), hec⟩, heu⟩
    · obtain ⟨a, b, hab, hae, hbe, ha₂, hb₂, hac, hbc, hall⟩ :=
        (Z.mem_faces.1 (hone e he).1).2.1.exists_pair Z.ne_zero (hone e he).2
      rw [show sides Z.faces 2 e = {a, b} from ?_, Finset.card_pair hab]
      ext s
      simp only [mem_sides, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hs, hsc⟩, hse⟩ ↦ hall s hse hsc (Z.mem_faces.1 hs).2.1, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨⟨hdown (hone e he).1 hae hac, ha₂⟩, hae⟩
      · exact ⟨⟨hdown (hone e he).1 hbe hbc, hb₂⟩, hbe⟩
    · obtain ⟨x, hxe, hxS⟩ := hzero (hone e he).1
      obtain ⟨U, f, hf, hxU⟩ := hX x (Z.mem_space hxS).1
      have hex := exists_one_or_two_cofaces hK hf hxe hxU (hF (hone e he).1) subset_rfl (hone e he).2
      rcases hex with ⟨w, -, -, huniq⟩ | ⟨w₁, w₂, -, -, -, -, -, huniq⟩
      · refine le_trans (Finset.card_le_card (t := {insert w e}) fun u hu ↦ ?_) (by simp)
        obtain ⟨hu, heu⟩ := Finset.mem_filter.1 hu
        obtain ⟨v, hv, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨heu, by
          rw [(hone e he).2, (hone u hu).2]⟩
        simp [huniq v hv (hF (hone _ hu).1)]
      · refine le_trans (Finset.card_le_card (t := {insert w₁ e, insert w₂ e}) fun u hu ↦ ?_)
          Finset.card_le_two
        obtain ⟨hu, heu⟩ := Finset.mem_filter.1 hu
        obtain ⟨v, hv, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨heu, by
          rw [(hone e he).2, (hone u hu).2]⟩
        rcases huniq v hv (hF (hone _ hu).1) with rfl | rfl <;> simp
    · obtain ⟨u, hu, hvu⟩ := hpure v (hone v hv).1
      obtain ⟨u', hu', hwu⟩ := hpure w (hone w hw).1
      suffices ∀ u', Relation.ReflTransGen (fun a c ↦ ∃ e ∈ cells Z.faces 3,
          (a ∈ cells Z.faces 4 ∧ e ⊆ a) ∧ c ∈ cells Z.faces 4 ∧ e ⊆ c) u u' →
          ∀ b ∈ sides Z.faces 2 u', Relation.ReflTransGen (fun a c ↦ ∃ e ∈ cells Z.faces 3,
            a ∈ sides Z.faces 2 e ∧ c ∈ sides Z.faces 2 e) v b from
        this u' (htwo u hu u' hu') w (mem_sides.2 ⟨hone w hw, hwu⟩)
      intro u' huu
      induction huu with
      | refl => exact hin u hu v (mem_sides.2 ⟨hone v hv, hvu⟩)
      | @tail a c _ hac ih =>
        obtain ⟨e, he, ⟨ha, hea⟩, hc, hec⟩ := hac
        obtain ⟨d, hd, -⟩ := hedge e he
        obtain ⟨hd', hde⟩ := mem_sides.1 hd
        exact fun b hb ↦ (ih d (mem_sides.2 ⟨hd', hde.trans hea⟩)).trans
          (hin c hc d (mem_sides.2 ⟨hd', hde.trans hec⟩) b hb)

/-- **A connected piece of a level has Euler characteristic at most two.** -/
theorem euler_le_two (hS : _root_.IsConnected S) (hχ : HasPLEulerChar S χ) : χ ≤ 2 := by
  classical
  obtain ⟨P', Z, hchar, hsurf, -⟩ := h.exists_cells
  exact hχ.unique hchar ▸ (hsurf hS).euler_le

/-- **A simply connected piece of a level has Euler characteristic two.** -/
theorem euler_eq_two [SimplyConnectedSpace S] (hχ : HasPLEulerChar S χ) : χ = 2 := by
  classical
  have hS : _root_.IsConnected S := isConnected_iff_connectedSpace.2 inferInstance
  obtain ⟨P', Z, hchar, hsurf, hclosed⟩ := h.exists_cells
  have hle := h.euler_le_two hS hχ
  obtain ⟨L, hL, hLs, -⟩ := id hchar
  have : LocallyPathConnectedSpace S := by
    have hunion : S = ⋃ t ∈ hL.toFinset, convexHull ℝ (t : Set E) := by
      rw [← hLs]
      ext y
      simp [SimplicialComplex.mem_space_iff]
    rw [hunion]
    exact locallyPathConnectedSpace_biUnion_convexHull _
  have hsides : ∀ {n : ℕ} {u : Finset E}, u ∈ Z.faces → sides Z.faces n u =
      (u.powersetCard n).filter (IsCrossed P') := fun {n u} hu ↦ by
    ext s
    simp only [mem_sides, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hs, hsc⟩, hsu⟩ ↦ ⟨⟨hsu, hsc⟩, (Z.mem_faces.1 hs).2.1⟩,
      fun ⟨⟨hsu, hsc⟩, hs⟩ ↦ ⟨⟨Z.mem_faces_of_subset hu hsu hs, hsc⟩, hsu⟩⟩
  have hge := (hsurf hS).euler_ge ?_ hclosed fun φ hφ ↦ ?_
  · rw [hχ.unique hchar] at hle ⊢
    omega
  · obtain ⟨x, hx⟩ := hS.nonempty
    obtain ⟨s, hs, -⟩ := Z.exists_mem_faces hx
    obtain ⟨a, has, ha₂, hac⟩ := (Z.mem_faces.1 hs).2.1.exists_edge
    exact ⟨a, mem_cells.2 ⟨Z.mem_faces_of_subset hs has hac, ha₂⟩⟩
  · obtain ⟨f, hf⟩ := Z.exists_potential φ fun t ht htc ↦ by
      refine Eq.trans ?_ (hφ t (mem_cells.2 ⟨ht, htc⟩))
      rw [hsides ht, Finset.sum_filter,
        show t.powersetCard 3 = t.image (t.erase ·) from ?_,
        Finset.sum_image fun a ha b hb hab ↦ (Finset.erase_inj t ha).1 hab]
      refine (Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_).symm
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
        exact Finset.mem_powersetCard.2
          ⟨Finset.erase_subset v t, by rw [Finset.card_erase_of_mem hv, htc]⟩
      · rw [Finset.card_powersetCard, Finset.card_image_of_injOn fun a ha b hb hab ↦
          (Finset.erase_inj t ha).1 hab, htc]
        decide
    refine ⟨f, fun e he ↦ ?_⟩
    obtain ⟨he, hec⟩ := mem_cells.1 he
    rw [hsides he]
    exact hf e he hec

end IsLevelPiece

namespace IsInvariantSurface

variable {P : E → ℝ} {S : Set E} {χ : ℤ} (h : IsInvariantSurface K g p P S)

include h

/-- An invariant surface is a piece of a level. -/
theorem isLevelPiece : IsLevelPiece K P S :=
  ⟨h.polyhedron.finite, h.polyhedron.manifold, h.polyhedron.boundary_eq, h.ne_zero,
    h.exists_isOpen, h.isCompact⟩

variable [FiniteDimensional ℝ E]

open Classical in
/-- The symmetry permutes the cells, and the fixed zero-cells hold the axis points. -/
theorem symmetry_cells {P' : E → ℝ} (Z : IsZeroPiece K P' S) :
    IsSymmetry g p Z.faces 2 ∧
    BijOn (zeroPoint K P') ((cells Z.faces 2).filter fun v ↦ v.image g = v) (axis S g) := by
  classical
  have hF : ∀ {s}, s ∈ Z.faces → s ∈ K.faces := fun hs ↦ (Z.mem_faces.1 hs).1
  have hzero : ∀ {s}, s ∈ Z.faces → ∃ x ∈ openFace s, x ∈ S := fun {s} hs ↦ by
    obtain ⟨hsK, hsc, hsS⟩ := Z.mem_faces.1 hs
    obtain ⟨x, hx, hx₀⟩ := hsc.exists_mem_openFace hsK
    exact ⟨x, hx, hsS ⟨openFace_subset_convexHull s hx, hx₀⟩⟩
  have hmem : ∀ {s}, s ∈ K.faces → ∀ {x}, x ∈ openFace s → x ∈ S → s ∈ Z.faces :=
    fun {s} hs {x} hxs hxS ↦ Z.mem_faces.2 ⟨hs,
      isCrossed_of_mem_openFace Z.ne_zero hs hxs (Z.mem_space hxS).2,
      Z.zeroCell_subset hs ⟨openFace_subset_convexHull s hxs, (Z.mem_space hxS).2⟩ hxS⟩
  have hcard : ∀ {s}, s ∈ Z.faces → 2 ≤ s.card := fun hs ↦ (Z.mem_faces.1 hs).2.1.two_le_card
  have hone : ∀ {n}, ∀ s ∈ cells Z.faces n, s ∈ Z.faces ∧ s.card = n :=
    fun s hs ↦ mem_cells.1 hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the symmetry
    refine h.polyhedron.isSymmetry (fun s hs ↦ hF hs) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · obtain ⟨x, hxs, hxS⟩ := hzero hs
      exact hmem (h.polyhedron.image_mem s (hF hs)) (apply_mem_openFace hxs)
        (h.image_eq.subset (mem_image_of_mem g hxS))
    · by_contra! hall
      have := h.polyhedron.card_fixed s (hF (hone s hs).1) hall
      have := (hone s hs).2
      omega
  · -- fixed zero-cells give axis points
    intro s hs
    obtain ⟨hs, hfix⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
    obtain ⟨hsK, hsc, hsS⟩ := Z.mem_faces.1 (hone s hs).1
    obtain ⟨ho, hz⟩ := hsc.zeroPoint_mem hsK
    refine ⟨hsS hz, (h.polyhedron.apply_eq_iff hsK ho).2 fun v hv ↦ h.polyhedron.apply_eq_of_mem hsK hv ?_⟩
    exact hfix ▸ Finset.mem_image_of_mem g hv
  · intro s hs t ht hst
    obtain ⟨hsK, hsc, -⟩ := Z.mem_faces.1 (hone s (Finset.mem_filter.1 hs).1).1
    obtain ⟨htK, htc, -⟩ := Z.mem_faces.1 (hone t (Finset.mem_filter.1 ht).1).1
    exact face_eq_of_mem_openFace hsK htK (hsc.zeroPoint_mem hsK).1
      (hst ▸ (htc.zeroPoint_mem htK).1)
  · rintro x ⟨hxS, hgx⟩
    obtain ⟨s, hs, hxs⟩ := Z.exists_mem_faces hxS
    have hfix := (h.polyhedron.apply_eq_iff (hF hs) hxs).1 hgx
    have hc : s.card = 2 :=
      le_antisymm (h.polyhedron.card_fixed s (hF hs) hfix) (hcard hs)
    refine ⟨s, Finset.mem_filter.2 ⟨mem_cells.2 ⟨hs, hc⟩, ?_⟩, ?_⟩
    · rw [Finset.image_congr (g := id) fun v hv ↦ hfix v hv, Finset.image_id]
    · exact eq_of_mem_zeroCell (hF hs) hc (Z.mem_faces.1 hs).2.1
        ((Z.mem_faces.1 hs).2.1.zeroPoint_mem (hF hs)).2
        ⟨openFace_subset_convexHull s hxs, (Z.mem_space hxS).2⟩
/-- An invariant surface has finitely many axis points. -/
theorem finite_axis : (axis S g).Finite := by
  classical
  obtain ⟨P', Z, -⟩ := h.isLevelPiece.exists_piece
  have hbij := (h.symmetry_cells Z).2
  exact ((Finset.finite_toSet _).image _).subset hbij.image_eq.superset

/-- **The axis points of a connected invariant surface**: with `k` of them and Euler
characteristic `χ`, `χ + (p - 1) k ≤ 2 p` and `p ∣ χ - k`. -/
theorem euler_bound (hS : _root_.IsConnected S) (hχ : HasPLEulerChar S χ) :
    χ + (p - 1 : ℤ) * (axis S g).ncard ≤ 2 * p ∧ (p : ℤ) ∣ χ - (axis S g).ncard := by
  classical
  obtain ⟨P', Z, hchar, hsurf, -⟩ := h.isLevelPiece.exists_cells
  obtain ⟨hsym, hbij⟩ := h.symmetry_cells Z
  rw [hχ.unique hchar, ← hbij.image_eq, hbij.injOn.ncard_image, Set.ncard_coe_finset]
  obtain ⟨h1, -, h2⟩ := hsym.euler_bound (hsurf hS)
  exact ⟨h1, h2⟩

/-- **A connected invariant surface of Euler characteristic two has at most two axis points.** -/
theorem ncard_axis_le_two (hS : _root_.IsConnected S) (hχ : HasPLEulerChar S 2) :
    (axis S g).ncard ≤ 2 := by
  have h1 := (h.euler_bound hS hχ).1
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast h.polyhedron.prime.two_le
  by_contra! hlt
  have : (3 : ℤ) ≤ (axis S g).ncard := by exact_mod_cast hlt
  nlinarith

end IsInvariantSurface

end SmithConjecture
