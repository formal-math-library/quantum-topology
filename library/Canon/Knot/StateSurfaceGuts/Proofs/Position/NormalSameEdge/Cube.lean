/-
The cube between a square and the face beside it.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSameEdge.Halves
import Canon.Lemmas.SkeinStructure.Guts.BallCharts

/-!
# Cubes beside the squares

When the chords return to their edges, the two lines of a square between the strips and the two
arcs of the edges bound a disc in their face.  With the square and the two half discs it makes a
sphere, and so the square, a cube lies on one of its sides in the ball.

## Main results

* `SkeinStructure.Guts.SpanningBand.Halves.exists_faceSquare`: the disc in the face.
* `SkeinStructure.Guts.SpanningBand.Halves.exists_cube`: the cube.
-/

open Set Topology Metric TopManifold BallCut
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The six sides of the cube. -/
def cubeRim : Set (I × (I × I)) :=
  {q | q.1 = 0 ∨ q.1 = 1 ∨ q.2.1 = 0 ∨ q.2.1 = 1 ∨ q.2.2 = 0 ∨ q.2.2 = 1}

/-- The cylinder is the cube, its sphere going to the six sides. -/
theorem exists_cubeChart :
    ∃ h : closedBall (0 : ℂ × ℝ) 1 ≃ₜ I × (I × I),
      ∀ p : closedBall (0 : ℂ × ℝ) 1, ‖(p : ℂ × ℝ)‖ = 1 ↔ h p ∈ cubeRim := by
  have hint : interior (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) =
      Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1) := by
    rw [interior_prod_eq, interior_prod_eq, interior_Icc]
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ × ℝ) (F := ℝ × (ℝ × ℝ))
    (by simp [Complex.finrank_real_complex]) (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero])
    ((convex_Icc (0 : ℝ) 1).prod ((convex_Icc 0 1).prod (convex_Icc 0 1)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (by rw [hint]; exact ⟨(1 / 2, 1 / 2, 1 / 2), by norm_num⟩)
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at he
  refine ⟨e.trans ((Homeomorph.Set.prod _ _).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.Set.prod _ _))), fun p => ?_⟩
  rw [he, frontier_prod_eq, frontier_prod_eq, frontier_Icc zero_le_one, closure_prod_eq,
    isClosed_Icc.closure_eq]
  have h1 := (e p).2.1
  have h2 := (e p).2.2.1
  have h3 := (e p).2.2.2
  simp only [cubeRim, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
    Subtype.ext_iff, Icc.coe_zero, Icc.coe_one, Homeomorph.trans_apply]
  change _ ↔ ((e p : ℝ × ℝ × ℝ).1 = 0 ∨ (e p : ℝ × ℝ × ℝ).1 = 1 ∨
    (e p : ℝ × ℝ × ℝ).2.1 = 0 ∨ (e p : ℝ × ℝ × ℝ).2.1 = 1 ∨
    (e p : ℝ × ℝ × ℝ).2.2 = 0 ∨ (e p : ℝ × ℝ × ℝ).2.2 = 1)
  tauto

/-- The positive parameters are preconnected. -/
theorem isPreconnected_ne_zero : IsPreconnected {s : I | s ≠ 0} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert (isPreconnected_Ioc : IsPreconnected (Ioc (0 : ℝ) 1)) using 1
  ext t
  exact ⟨fun ⟨s, hs, e⟩ => e ▸ ⟨unitInterval.pos_iff_ne_zero.2 hs, s.2.2⟩,
    fun ht => ⟨⟨t, ht.1.le, ht.2⟩, fun e => ht.1.ne' (congrArg Subtype.val e), rfl⟩⟩

/-- The five sides of the cube off the bottom, less their lower edges, are preconnected. -/
theorem isPreconnected_cubeRim_diff :
    IsPreconnected (cubeRim \ {q | q.2.2 = 0}) := by
  have hI : IsPreconnected (univ : Set I) := isPreconnected_univ
  have h1 : ∀ a : I, IsPreconnected (({a} : Set I) ×ˢ ((univ : Set I) ×ˢ {s : I | s ≠ 0})) :=
    fun a => isPreconnected_singleton.prod (hI.prod isPreconnected_ne_zero)
  have h2 : ∀ a : I, IsPreconnected ((univ : Set I) ×ˢ (({a} : Set I) ×ˢ {s : I | s ≠ 0})) :=
    fun a => hI.prod (isPreconnected_singleton.prod isPreconnected_ne_zero)
  have h3 : IsPreconnected ((univ : Set I) ×ˢ ((univ : Set I) ×ˢ ({1} : Set I))) :=
    hI.prod (hI.prod isPreconnected_singleton)
  have h := (((h3.union (0, 0, 1) (by simp) (by simp) (h1 0)).union (1, 0, 1) (by simp) (by simp)
    (h1 1)).union (0, 0, 1) (by simp) (by simp) (h2 0)).union (0, 1, 1) (by simp) (by simp) (h2 1)
  convert h using 1
  ext q
  have h01 : (1 : I) ≠ 0 := one_ne_zero
  simp only [cubeRim, mem_sdiff, mem_union, mem_prod, mem_univ, mem_singleton_iff,
    mem_ofPred_eq, true_and]
  constructor
  · tauto
  · rintro ((((h | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact ⟨by tauto, fun e => h01 (h.symm.trans e)⟩
    all_goals tauto

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

namespace SpanningBand.Halves

variable {D : DiscSystem P m} {c : C(Circle × I, X)} {K : SpanningBand D c} (H : K.Halves)

/-- The arc of the edge starts and ends at the ends of the chord. -/
theorem rim_end (w : K.times) {u : I} (hu : u = 0 ∨ u = 1) : H.rim w u = K.chord w u := by
  rw [← H.half_bottom w u, H.half_roof w (u, 0) (hu.imp id Or.inl)]
  congr 1
  ext
  simp [roofPlace]

/-- A point of the half disc on the rim of the disc is in an edge. -/
theorem half_mem_edges (w : K.times) {y : I × I} (hy : y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) :
    H.half w y ∈ D.edges (K.disc w) := by
  rw [H.half_roof w y hy]
  exact connectedComponentIn_subset _ _ (H.rim_mem w _)

/-- **The lines of a square and the arcs at its ends bound a disc in their face.** -/
theorem exists_faceSquare (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (w : K.times) :
    ∃ F : C(I × I, X), Function.Injective F ∧
      (∀ p, F p ∈ P ∧ F p ∈ connectedComponentIn D.cut (K.piece w (0, 0))) ∧
      (∀ p, F (0, p) = D.side (K.disc w) (K.post w) (H.rim w p)) ∧
      (∀ p, F (1, p) = D.side (K.disc (K.next w)) (!K.post (K.next w)) (H.rim (K.next w) p)) ∧
      (∀ x u, (u = 0 ∨ u = 1) → F (x, u) = K.piece w (x, u)) ∧
      ∀ p i b z, F p = D.side i b z → p.1 = 0 ∨ p.1 = 1 := by
  have := hX.t2Space
  classical
  set x₀ := K.piece w (0, 0)
  have hx₀ : x₀ ∈ P ∩ D.cut := ⟨(K.mem_iff _).2 (Or.inl rfl), K.piece_mem_cut w _⟩
  have hk : ∀ i, D.sides i ≠ 0 := fun i => (lt_of_lt_of_le two_pos (hD.two_le_sides i)).ne'
  obtain ⟨e, he, her, heb⟩ :=
    DiscSystem.exists_disc_face hX hP (K.disc w).pos (fun i _ _ _ => hk i) hx₀
  let L : I → X := fun p => D.side (K.disc w) (K.post w) (H.rim w p)
  let R : I → X := fun p => D.side (K.disc (K.next w)) (!K.post (K.next w)) (H.rim (K.next w) p)
  let f : I × I → X := fun q =>
    if q.1 = 0 then L q.2 else if q.1 = 1 then R q.2 else K.piece w q
  have hLc : Continuous L := (DiscSystem.continuous_side _ _).comp (H.rim w).continuous
  have hRc : Continuous R := (DiscSystem.continuous_side _ _).comp (H.rim _).continuous
  have hLp : ∀ u, u = 0 ∨ u = 1 → L u = K.piece w (0, u) := fun u hu => by
    rw [K.piece_zero, ← H.rim_end w hu]
  have hRp : ∀ u, u = 0 ∨ u = 1 → R u = K.piece w (1, u) := fun u hu => by
    rw [K.piece_one, ← H.rim_end (K.next w) hu]
  set S : Set (I × I) := {q | q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1}
  have hf0 : ∀ p, f (0, p) = L p := fun p => if_pos rfl
  have hf1 : ∀ p, f (1, p) = R p := fun p => by simp [f]
  have hfp : ∀ q : I × I, (q.2 = 0 ∨ q.2 = 1) → f q = K.piece w q := by
    rintro ⟨x, u⟩ hu
    rcases eq_or_ne x 0 with rfl | h0
    · exact (hf0 u).trans (hLp u hu)
    rcases eq_or_ne x 1 with rfl | h1
    · exact (hf1 u).trans (hRp u hu)
    simp [f, h0, h1]
  -- the curve lies in the face
  have hLF : ∀ p, L p ∈ D.face x₀ := fun p => by
    have h0 : D.face (L p) = D.face x₀ := by
      rw [show x₀ = L 0 from (hLp 0 (Or.inl rfl)).symm]
      show D.face (D.side _ _ _) = D.face (D.side _ _ (H.rim w 0))
      rw [H.rim_end w (Or.inl rfl)]
      exact DiscSystem.face_side_eq _ (K.chord_mem_edges w (Or.inl rfl)) (H.rim_mem w p)
    exact h0 ▸ mem_connectedComponentIn
      (DiscSystem.side_mem _ (connectedComponentIn_subset _ _ (H.rim_mem w p)))
  have hPF : ∀ x u, (u = 0 ∨ u = 1) → K.piece w (x, u) ∈ D.face x₀ := fun x u hu => by
    have h1 : D.face (K.piece w (0, u)) = D.face x₀ := by
      rw [← hLp u hu]
      exact (connectedComponentIn_eq (hLF u)).symm
    rw [← h1, ← K.face_piece w x hu]
    exact mem_connectedComponentIn ⟨(K.mem_iff _).2 hu, K.piece_mem_cut w _⟩
  have hRF : ∀ p, R p ∈ D.face x₀ := fun p => by
    have h0 : D.face (R p) = D.face x₀ := by
      rw [show D.face x₀ = D.face (K.piece w (1, 0)) from
        connectedComponentIn_eq (hPF 1 0 (Or.inl rfl)), K.piece_one]
      exact DiscSystem.face_side_eq _ (K.chord_mem_edges _ (Or.inl rfl)) (H.rim_mem _ p)
    exact h0 ▸ mem_connectedComponentIn
      (DiscSystem.side_mem _ (connectedComponentIn_subset _ _ (H.rim_mem _ p)))
  have hfF : ∀ q ∈ S, f q ∈ D.face x₀ := by
    rintro ⟨x, u⟩ (h | h | h) <;> try dsimp only at h
    · subst h
      rw [hf0]
      exact hLF u
    · subst h
      rw [hf1]
      exact hRF u
    · rw [hfp _ h]
      exact hPF x u h
  have hS : S = ({q | q.1 = 0} ∪ {q | q.1 = 1}) ∪ {q | q.2 = 0 ∨ q.2 = 1} := by
    ext q
    simp only [S, mem_union, mem_ofPred_eq]
    tauto
  have hfc : ContinuousOn f S := by
    rw [hS]
    have h0 : IsClosed {q : I × I | q.1 = 0} := isClosed_eq continuous_fst continuous_const
    have h1 : IsClosed {q : I × I | q.1 = 1} := isClosed_eq continuous_fst continuous_const
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ h0 h1) ?_
      (h0.union h1) ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const))
    · exact (hLc.comp continuous_snd).continuousOn.congr
        fun q (hq : q.1 = 0) => (congrArg f (Prod.ext hq rfl : q = (0, q.2))).trans (hf0 q.2)
    · exact (hRc.comp continuous_snd).continuousOn.congr
        fun q (hq : q.1 = 1) => (congrArg f (Prod.ext hq rfl : q = (1, q.2))).trans (hf1 q.2)
    · exact (K.piece w).continuous.continuousOn.congr fun q hq => hfp q hq
  have hLR : ∀ p p', L p ≠ R p' := fun p p' h => K.side_ne w (DiscSystem.side_inj h).1
  have hLi : ∀ p x u, (u = 0 ∨ u = 1) → L p = K.piece w (x, u) → x = 0 ∧ p = u := by
    intro p x u hu h
    rcases K.eq_of_piece_eq_side h.symm with ⟨rfl, -, -, h'⟩ | ⟨-, h1, h2, -⟩
    · exact ⟨rfl, H.injective_rim w (h'.trans (H.rim_end w hu).symm)⟩
    · exact absurd (Prod.ext h1 h2) (K.side_ne w)
  have hRi : ∀ p x u, (u = 0 ∨ u = 1) → R p = K.piece w (x, u) → x = 1 ∧ p = u := by
    intro p x u hu h
    rcases K.eq_of_piece_eq_side h.symm with ⟨-, h1, h2, -⟩ | ⟨rfl, -, -, h'⟩
    · exact absurd (Prod.ext h1.symm h2.symm) (K.side_ne w)
    · exact ⟨rfl, H.injective_rim _ (h'.trans (H.rim_end _ hu).symm)⟩
  have hfi : InjOn f S := by
    rw [hS]
    rintro ⟨x, u⟩ ((h | h) | h) ⟨x', u'⟩ ((h' | h') | h') e
    all_goals simp only [mem_ofPred_eq] at h h'
    · subst h h'
      rw [hf0, hf0] at e
      rw [H.injective_rim w (DiscSystem.side_inj e).2]
    · subst h h'
      rw [hf0, hf1] at e
      exact absurd e (hLR _ _)
    · subst h
      rw [hf0, hfp _ h'] at e
      obtain ⟨rfl, rfl⟩ := hLi _ _ _ h' e
      rfl
    · subst h h'
      rw [hf1, hf0] at e
      exact absurd e.symm (hLR _ _)
    · subst h h'
      rw [hf1, hf1] at e
      rw [H.injective_rim _ (DiscSystem.side_inj e).2]
    · subst h
      rw [hf1, hfp _ h'] at e
      obtain ⟨rfl, rfl⟩ := hRi _ _ _ h' e
      rfl
    · subst h'
      rw [hfp _ h, hf0] at e
      obtain ⟨rfl, rfl⟩ := hLi _ _ _ h e.symm
      rfl
    · subst h'
      rw [hfp _ h, hf1] at e
      obtain ⟨rfl, rfl⟩ := hRi _ _ _ h e.symm
      rfl
    · rw [hfp _ h, hfp _ h'] at e
      exact K.injective_piece w e
  -- the filling in the coordinates of the face
  let φ := he.toHomeomorph
  let γ : I × I → closedBall (0 : ℂ) 1 := fun q =>
    if hq : f q ∈ range e then φ.symm ⟨f q, hq⟩ else ⟨0, by simp⟩
  have heγ : ∀ q ∈ S, e (γ q) = f q := fun q hq => by
    have hq' : f q ∈ range e := her ▸ hfF q hq
    simp only [γ, dif_pos hq']
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨f q, hq'⟩)
  have hγc : ContinuousOn γ S := he.isInducing.continuousOn_iff.2 (hfc.congr heγ)
  have hγi : InjOn γ S := fun q hq q' hq' h => hfi hq hq' (by rw [← heγ q hq, h, heγ q' hq'])
  obtain ⟨G, hGi, hGγ, hGin, -, -⟩ := exists_square_fill hγc hγi
  have hGS : ∀ q ∈ S, e (G q) = f q := fun q hq => by rw [hGγ hq, heγ q hq]
  have hFF : ∀ q, e (G q) ∈ D.face x₀ := fun q => her ▸ mem_range_self _
  refine ⟨⟨fun q => e (G q), he.continuous.comp G.continuous⟩, he.injective.comp hGi,
    fun q => ⟨(DiscSystem.face_subset x₀ (hFF q)).1, ?_⟩,
    fun p => (hGS (0, p) (Or.inl rfl)).trans (hf0 p),
    fun p => (hGS (1, p) (Or.inr (Or.inl rfl))).trans (hf1 p),
    fun x u hu => (hGS (x, u) (Or.inr (Or.inr hu))).trans (hfp _ hu), ?_⟩
  · exact connectedComponentIn_mono x₀ inter_subset_right (hFF q)
  intro q i b z h
  change e (G q) = D.side i b z at h
  by_cases hq : q ∈ S
  · by_contra hne
    push Not at hne
    have hu : q.2 = 0 ∨ q.2 = 1 := by
      rcases hq with h' | h' | h'
      exacts [absurd h' hne.1, absurd h' hne.2, h']
    rw [hGS q hq, hfp q hu] at h
    rcases K.eq_of_piece_eq_side h with ⟨h', -⟩ | ⟨h', -⟩
    exacts [hne.1 h', hne.2 h']
  · have hz : z ∈ D.edges i := (D.slab_mem_iff i (z, DiscSystem.height b)).1
      (show D.side i b z ∈ P from h ▸ (DiscSystem.face_subset x₀ (hFF q)).1)
    obtain ⟨j, hj⟩ := DiscSystem.exists_mem_edgeArc hz (hk i)
    have hmem : D.side i b z ∈ D.face x₀ := h ▸ hFF q
    have hbd := DiscSystem.mem_boundary_face_of_side x₀ hj hmem
    have := (heb (G q) (hFF q)).1 (by simpa only [h] using hbd)
    exact absurd this (hGin q hq).ne

/-- **Beside a square lies a cube**, on whose other sides are the two half discs and the disc in
the face.  A connected set off the square that meets the cube lies in it. -/
theorem exists_cube (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hD : D.IsPrime)
    (hA : Manifold3.IsEssentialAnnulus P (range c)) (w : K.times) :
    ∃ G : C(I × (I × I), X), Function.Injective G ∧
      (∀ x u, G (x, u, 0) = K.piece w (x, u)) ∧
      (∀ y, G (0, y) = D.side (K.disc w) (K.post w) (H.half w y)) ∧
      (∀ y, G (1, y) = D.side (K.disc (K.next w)) (!K.post (K.next w)) (H.half (K.next w) y)) ∧
      (∀ q i b z, G q = D.side i b z → q.1 = 0 ∨ q.1 = 1) ∧
      (∀ x y, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) → G (x, y) ∈ P) ∧ range G ⊆ D.cut ∧
      ∀ S : Set X, IsPreconnected S → S ⊆ D.cut → Disjoint S (range (K.piece w)) →
        (S ∩ range G).Nonempty → S ⊆ range G := by
  have := hX.t2Space
  classical
  obtain ⟨F, hFi, hFm, hF0, hF1, hFp, hFs⟩ := H.exists_faceSquare hX hP hD w
  obtain ⟨e, he, her, -⟩ := hA
  obtain ⟨A₁, A₂, hA₁, hA₂, hunion, hinter⟩ := K.exists_sides_piece hX.isManifold he her w
  let L : I × I → X := fun y => D.side (K.disc w) (K.post w) (H.half w y)
  let R : I × I → X := fun y =>
    D.side (K.disc (K.next w)) (!K.post (K.next w)) (H.half (K.next w) y)
  let ρ : I × I → I := fun y => ⟨roofPlace y, roofPlace_mem y⟩
  have hρ : Continuous ρ := continuous_roofPlace.subtype_mk _
  have hρ0 : ∀ u, ρ (u, 0) = u := fun u => Subtype.ext (by simp [ρ, roofPlace])
  let g : I × (I × I) → X := fun q =>
    if q.2.2 = 0 then K.piece w (q.1, q.2.1) else if q.1 = 0 then L q.2
    else if q.1 = 1 then R q.2 else F (q.1, ρ q.2)
  have hLc : Continuous L := (DiscSystem.continuous_side _ _).comp (H.half w).continuous
  have hRc : Continuous R := (DiscSystem.continuous_side _ _).comp (H.half _).continuous
  have hg_bot : ∀ x u, g (x, u, 0) = K.piece w (x, u) := fun x u => if_pos rfl
  have hLb : ∀ u, L (u, 0) = K.piece w (0, u) := fun u => by
    rw [K.piece_zero, ← H.half_bottom]
  have hRb : ∀ u, R (u, 0) = K.piece w (1, u) := fun u => by
    rw [K.piece_one, ← H.half_bottom]
  have hg0 : ∀ y, g (0, y) = L y := fun y => by
    rcases eq_or_ne y.2 0 with h | h
    · rw [show y = (y.1, 0) from Prod.ext rfl h, hg_bot, hLb]
    · simp [g, h]
  have hg1 : ∀ y, g (1, y) = R y := fun y => by
    rcases eq_or_ne y.2 0 with h | h
    · rw [show y = (y.1, 0) from Prod.ext rfl h, hg_bot, hRb]
    · simp [g, h]
  have hg_roof : ∀ x y, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) → g (x, y) = F (x, ρ y) := fun x y hy => by
    rcases eq_or_ne x 0 with rfl | h0
    · rw [hg0, hF0, ← H.half_roof w y hy]
    rcases eq_or_ne x 1 with rfl | h1
    · rw [hg1, hF1, ← H.half_roof _ y hy]
    rcases eq_or_ne y.2 0 with h | h
    · have hu : y.1 = 0 ∨ y.1 = 1 := by
        rcases hy with h' | h' | h'
        exacts [Or.inl h', Or.inr h', absurd (h.symm.trans h') zero_ne_one]
      rw [show y = (y.1, 0) from Prod.ext rfl h, hg_bot, hρ0, hFp x _ hu]
    · simp [g, h, h0, h1]
  set T : Set X := (boundary 3 X ∪ ⋃ l, ⋃ b, range (D.side l b)) ∪ range (K.piece w)
  have hrim : cubeRim = {q : I × (I × I) | q.2.2 = 0} ∪ {q | q.1 = 0} ∪ {q | q.1 = 1} ∪
      {q | q.2.1 = 0 ∨ q.2.1 = 1 ∨ q.2.2 = 1} := by
    ext q
    simp only [cubeRim, mem_union, mem_ofPred_eq]
    tauto
  have hgc : ContinuousOn g cubeRim := by
    rw [hrim]
    have c0 : IsClosed {q : I × (I × I) | q.2.2 = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have c1 : IsClosed {q : I × (I × I) | q.1 = 0} := isClosed_eq (by fun_prop) continuous_const
    have c2 : IsClosed {q : I × (I × I) | q.1 = 1} := isClosed_eq (by fun_prop) continuous_const
    have c3 : IsClosed {q : I × (I × I) | q.2.1 = 0 ∨ q.2.1 = 1 ∨ q.2.2 = 1} :=
      (isClosed_eq (by fun_prop) continuous_const).union
        ((isClosed_eq (by fun_prop) continuous_const).union
          (isClosed_eq (by fun_prop) continuous_const))
    refine ((ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ c0 c1) ?_
      (c0.union c1) c2).union_of_isClosed ?_ ((c0.union c1).union c2) c3)
    · exact ((K.piece w).continuous.comp (by fun_prop : Continuous fun q : I × (I × I) =>
        (q.1, q.2.1))).continuousOn.congr fun q (hq : q.2.2 = 0) =>
          (congrArg g (Prod.ext rfl (Prod.ext rfl hq) : q = (q.1, q.2.1, 0))).trans
            (hg_bot q.1 q.2.1)
    · exact (hLc.comp continuous_snd).continuousOn.congr
        fun q (hq : q.1 = 0) => (congrArg g (Prod.ext hq rfl : q = (0, q.2))).trans (hg0 q.2)
    · exact (hRc.comp continuous_snd).continuousOn.congr
        fun q (hq : q.1 = 1) => (congrArg g (Prod.ext hq rfl : q = (1, q.2))).trans (hg1 q.2)
    · exact (F.continuous.comp (continuous_fst.prodMk (hρ.comp continuous_snd))).continuousOn.congr
        fun q hq => hg_roof q.1 q.2 hq
  -- the map is injective
  have hLR : ∀ y y', L y ≠ R y' := fun y y' h => K.side_ne w (DiscSystem.side_inj h).1
  have kBL : ∀ x u y, K.piece w (x, u) = L y → (x, u, 0) = ((0 : I), y) := by
    intro x u y h
    rcases K.eq_of_piece_eq_side h with ⟨rfl, -, -, h'⟩ | ⟨-, h1, h2, -⟩
    · rw [H.injective_half w (h'.trans (H.half_bottom w u).symm)]
    · exact absurd (Prod.ext h1 h2) (K.side_ne w)
  have kBR : ∀ x u y, K.piece w (x, u) = R y → (x, u, 0) = ((1 : I), y) := by
    intro x u y h
    rcases K.eq_of_piece_eq_side h with ⟨-, h1, h2, -⟩ | ⟨rfl, -, -, h'⟩
    · exact absurd (Prod.ext h1.symm h2.symm) (K.side_ne w)
    · rw [H.injective_half _ (h'.trans (H.half_bottom _ u).symm)]
  have kBF : ∀ x u x' y, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) → K.piece w (x, u) = F (x', ρ y) →
      (x, u, 0) = (x', y) := by
    intro x u x' y hy h
    have hu : u = 0 ∨ u = 1 := (K.mem_iff _).1 (h ▸ (hFm _).1 : K.piece w (x, u) ∈ P)
    rw [← hFp x u hu] at h
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (hFi h)
    have h'' : roofPlace (u, (0 : I)) = roofPlace y :=
      congrArg Subtype.val ((hρ0 u).trans h' : ρ (u, 0) = ρ y)
    rw [eq_of_roofPlace_eq (hu.imp id Or.inl) hy h'']
  have kLF : ∀ y x' y', (y'.1 = 0 ∨ y'.1 = 1 ∨ y'.2 = 1) → L y = F (x', ρ y') →
      ((0 : I), y) = (x', y') := by
    intro y x' y' hy' h
    rcases hFs _ _ _ _ h.symm with h0 | h1
    · dsimp only at h0
      subst h0
      rw [← hg_roof 0 y' hy', hg0] at h
      rw [H.injective_half w (DiscSystem.side_inj h).2]
    · dsimp only at h1
      subst h1
      rw [← hg_roof 1 y' hy', hg1] at h
      exact absurd h (hLR _ _)
  have kRF : ∀ y x' y', (y'.1 = 0 ∨ y'.1 = 1 ∨ y'.2 = 1) → R y = F (x', ρ y') →
      ((1 : I), y) = (x', y') := by
    intro y x' y' hy' h
    rcases hFs _ _ _ _ h.symm with h0 | h1
    · dsimp only at h0
      subst h0
      rw [← hg_roof 0 y' hy', hg0] at h
      exact absurd h.symm (hLR _ _)
    · dsimp only at h1
      subst h1
      rw [← hg_roof 1 y' hy', hg1] at h
      rw [H.injective_half _ (DiscSystem.side_inj h).2]
  have hgi : InjOn g cubeRim := by
    rw [hrim]
    rintro ⟨x, u, s⟩ (((h | h) | h) | h) ⟨x', u', s'⟩ (((h' | h') | h') | h') e
    all_goals simp only [mem_ofPred_eq] at h h'
    · subst h h'
      rw [hg_bot, hg_bot] at e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (K.injective_piece w e)
      rfl
    · subst h h'
      rw [hg_bot, hg0] at e
      exact kBL _ _ _ e
    · subst h h'
      rw [hg_bot, hg1] at e
      exact kBR _ _ _ e
    · subst h
      rw [hg_bot, hg_roof _ _ h'] at e
      exact kBF _ _ _ _ h' e
    · subst h h'
      rw [hg0, hg_bot] at e
      exact (kBL _ _ _ e.symm).symm
    · subst h h'
      rw [hg0, hg0] at e
      rw [H.injective_half w (DiscSystem.side_inj e).2]
    · subst h h'
      rw [hg0, hg1] at e
      exact absurd e (hLR _ _)
    · subst h
      rw [hg0, hg_roof _ _ h'] at e
      exact kLF _ _ _ h' e
    · subst h h'
      rw [hg1, hg_bot] at e
      exact (kBR _ _ _ e.symm).symm
    · subst h h'
      rw [hg1, hg0] at e
      exact absurd e.symm (hLR _ _)
    · subst h h'
      rw [hg1, hg1] at e
      rw [H.injective_half _ (DiscSystem.side_inj e).2]
    · subst h
      rw [hg1, hg_roof _ _ h'] at e
      exact kRF _ _ _ h' e
    · subst h'
      rw [hg_bot, hg_roof _ _ h] at e
      exact (kBF _ _ _ _ h e.symm).symm
    · subst h'
      rw [hg0, hg_roof _ _ h] at e
      exact (kLF _ _ _ h e.symm).symm
    · subst h'
      rw [hg1, hg_roof _ _ h] at e
      exact (kRF _ _ _ h e.symm).symm
    · rw [hg_roof _ _ h, hg_roof _ _ h'] at e
      obtain ⟨rfl, h''⟩ := Prod.ext_iff.1 (hFi e)
      rw [eq_of_roofPlace_eq h h' (congrArg Subtype.val h'')]
  -- it lies in the sphere of the ball
  have hside : ∀ i b z, D.side i b z ∈ T := fun i b z =>
    Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, b, mem_range_self z⟩))
  have hgB : ∀ q ∈ cubeRim, g q ∈ connectedComponentIn D.cut (K.piece w (0, 0)) ∧ g q ∈ T := by
    have hpc : ∀ p, K.piece w p ∈ connectedComponentIn D.cut (K.piece w (0, 0)) := fun p =>
      hunion ▸ Or.inl (hinter.ge (mem_range_self p)).1
    rw [hrim]
    rintro ⟨x, u, s⟩ (((h | h) | h) | h) <;> simp only [mem_ofPred_eq] at h
    · subst h
      rw [hg_bot]
      exact ⟨hpc _, Or.inr (mem_range_self _)⟩
    · subst h
      rw [hg0]
      refine ⟨?_, hside _ _ _⟩
      rw [connectedComponentIn_eq (hpc (0, 0)), K.piece_zero,
        DiscSystem.connectedComponentIn_side_eq _ _ _ (H.half w (u, s))]
      exact mem_connectedComponentIn (DiscSystem.range_side_subset_cut _ _ (mem_range_self _))
    · subst h
      rw [hg1]
      refine ⟨?_, hside _ _ _⟩
      rw [connectedComponentIn_eq (hpc (1, 0)), K.piece_one,
        DiscSystem.connectedComponentIn_side_eq _ _ _ (H.half (K.next w) (u, s))]
      exact mem_connectedComponentIn (DiscSystem.range_side_subset_cut _ _ (mem_range_self _))
    · rw [hg_roof _ _ h]
      exact ⟨(hFm _).2, Or.inl (Or.inl (hX.subset_boundary (hFm _).1))⟩
  have hclosed : ∀ {A : Set X}, IsBallPair (ℂ × ℝ) A T → IsClosed A := fun {A} ⟨a, _⟩ =>
    (isCompact_iff_compactSpace.2 a.symm.compactSpace).isClosed
  have hsep : ∀ S : Set X, IsPreconnected S → S ⊆ connectedComponentIn D.cut (K.piece w (0, 0)) →
      Disjoint S (range (K.piece w)) → S ⊆ A₁ ∨ S ⊆ A₂ := fun S hS hsub hd =>
    isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ (hclosed hA₁) (hclosed hA₂)
      (hunion ▸ hsub) (by rw [hinter, ← disjoint_iff_inter_eq_empty]; exact hd)
  obtain ⟨A, hA, hAc, hAu, hgA⟩ : ∃ A : Set X, IsBallPair (ℂ × ℝ) A T ∧ A ⊆ D.cut ∧
      (∀ S : Set X, IsPreconnected S → S ⊆ D.cut → Disjoint S (range (K.piece w)) →
        (S ∩ A).Nonempty → S ⊆ A) ∧ MapsTo g cubeRim A := by
    have hoff : ∀ q ∈ cubeRim \ {q | q.2.2 = 0}, g q ∉ range (K.piece w) := by
      rintro q ⟨hq, hq0⟩ ⟨p, hp⟩
      have hp' : g (p.1, p.2, 0) = g q := (hg_bot p.1 p.2).trans hp
      have h0 : ((p.1, p.2, 0) : I × I × I) ∈ cubeRim :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      exact hq0 (by rw [← hgi h0 hq hp']; rfl)
    have hcases := hsep (g '' (cubeRim \ {q | q.2.2 = 0}))
      (isPreconnected_cubeRim_diff.image _ (hgc.mono sdiff_subset))
      (by rintro _ ⟨q, hq, rfl⟩; exact (hgB q hq.1).1)
      (disjoint_left.2 (by rintro _ ⟨q, hq, rfl⟩; exact hoff q hq))
    have key : ∀ A A', IsBallPair (ℂ × ℝ) A T → IsBallPair (ℂ × ℝ) A' T →
        A ∪ A' = connectedComponentIn D.cut (K.piece w (0, 0)) →
        A ∩ A' = range (K.piece w) → g '' (cubeRim \ {q | q.2.2 = 0}) ⊆ A →
        ∃ A : Set X, IsBallPair (ℂ × ℝ) A T ∧ A ⊆ D.cut ∧
          (∀ S : Set X, IsPreconnected S → S ⊆ D.cut → Disjoint S (range (K.piece w)) →
            (S ∩ A).Nonempty → S ⊆ A) ∧ MapsTo g cubeRim A := by
      intro A A' hA hA' hu hi hsub
      refine ⟨A, hA, (hu ▸ subset_union_left).trans (connectedComponentIn_subset _ _),
        fun S hS hScut hd ⟨x, hxS, hxA⟩ => ?_, fun q hq => ?_⟩
      · have hxB : x ∈ connectedComponentIn D.cut (K.piece w (0, 0)) := hu ▸ Or.inl hxA
        have hSB : S ⊆ A ∪ A' := hu ▸ connectedComponentIn_eq hxB ▸
          hS.subset_connectedComponentIn hxS hScut
        refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ (hclosed hA) (hclosed hA')
          hSB (by rw [hi, ← disjoint_iff_inter_eq_empty]; exact hd)).resolve_right fun h => ?_
        exact disjoint_left.1 hd hxS (hi.le ⟨hxA, h hxS⟩)
      · by_cases h0 : q.2.2 = 0
        · rw [show q = (q.1, q.2.1, 0) from Prod.ext rfl (Prod.ext rfl h0), hg_bot]
          exact (hi.ge (mem_range_self _)).1
        · exact hsub ⟨q, ⟨hq, h0⟩, rfl⟩
    exact hcases.elim (key A₁ A₂ hA₁ hA₂ hunion hinter)
      (key A₂ A₁ hA₂ hA₁ ((union_comm _ _).trans hunion) ((inter_comm _ _).trans hinter))
  -- the chart
  obtain ⟨h, hh⟩ := exists_cubeChart
  let g' : ℂ × ℝ → X := fun p => if hp : p ∈ closedBall 0 1 then g (h ⟨p, hp⟩) else K.piece w (0, 0)
  have hg' : ∀ p : closedBall (0 : ℂ × ℝ) 1, g' p = g (h p) := fun p => dif_pos p.2
  have hhr : ∀ p (hp : p ∈ sphere (0 : ℂ × ℝ) 1), h ⟨p, sphere_subset_closedBall hp⟩ ∈ cubeRim :=
    fun p hp => (hh _).1 (mem_sphere_zero_iff_norm.1 hp)
  obtain ⟨χ, hχT, hχg⟩ := exists_ballChart hA (g := g')
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((hgc.comp_continuous (h.continuous.comp (continuous_inclusion
        sphere_subset_closedBall)) fun p => hhr p.1 p.2)).congr fun p => ?_
      exact (hg' ⟨p.1, sphere_subset_closedBall p.2⟩).symm)
    (fun p hp p' hp' e => congrArg Subtype.val (h.injective (hgi (hhr p hp) (hhr p' hp')
      (by rwa [← hg', ← hg']))))
    (fun p hp => by
      rw [show g' p = _ from hg' ⟨p, sphere_subset_closedBall hp⟩]
      exact ⟨hgA (hhr p hp), (hgB _ (hhr p hp)).2⟩)
  let G : C(I × (I × I), X) := ⟨fun q => χ (h.symm q),
    continuous_subtype_val.comp (χ.continuous.comp h.symm.continuous)⟩
  have hGg : ∀ q ∈ cubeRim, G q = g q := fun q hq => by
    have hn : ‖((h.symm q : closedBall (0 : ℂ × ℝ) 1) : ℂ × ℝ)‖ = 1 :=
      (hh _).2 (by rwa [h.apply_symm_apply])
    show (χ (h.symm q) : X) = g q
    rw [hχg _ hn, hg', h.apply_symm_apply]
  have hGA : range G = A := by
    show range (Subtype.val ∘ χ ∘ h.symm) = A
    rw [range_comp, (χ.surjective.comp h.symm.surjective).range_eq, image_univ, Subtype.range_coe]
  have hGs : ∀ q i b z, G q = D.side i b z → q ∈ cubeRim := fun q i b z hq => by
    have := (hχT (h.symm q)).1 (show (χ (h.symm q) : X) ∈ T from
      (show (χ (h.symm q) : X) = D.side i b z from hq) ▸ hside i b z)
    have := (hh _).1 this
    rwa [h.apply_symm_apply] at this
  have hr0 : ∀ x u, ((x, u, 0) : I × I × I) ∈ cubeRim := fun x u =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  refine ⟨G, fun q q' e => h.symm.injective (χ.injective (Subtype.ext e)),
    fun x u => (hGg _ (hr0 x u)).trans (hg_bot x u),
    fun y => (hGg _ (Or.inl rfl)).trans (hg0 y),
    fun y => (hGg _ (Or.inr (Or.inl rfl))).trans (hg1 y),
    fun q i b z hq => ?_, fun x y hy => ?_, ?_, fun S hS hScut hd hne => hGA ▸ hAu S hS hScut hd
      (hGA ▸ hne)⟩
  · have hqr := hGs q i b z hq
    rw [hGg q hqr] at hq
    obtain ⟨x, u, s⟩ := q
    rcases hrim.le hqr with ((h' | h') | h') | h' <;> simp only [mem_ofPred_eq] at h'
    · subst h'
      rw [hg_bot] at hq
      rcases K.eq_of_piece_eq_side hq with ⟨e, -⟩ | ⟨e, -⟩
      exacts [Or.inl e, Or.inr e]
    · exact Or.inl h'
    · exact Or.inr h'
    · rw [hg_roof _ _ h'] at hq
      exact hFs _ _ _ _ hq
  · rw [hGg _ (by rcases hy with e | e | e <;> simp [cubeRim, e]), hg_roof x y hy]
    exact (hFm _).1
  · exact hGA ▸ hAc

end SpanningBand.Halves

end SkeinStructure.Guts

end
