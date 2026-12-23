import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerGerms
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualFace
import Mathlib.Topology.Algebra.Order.Floor

/-!
# A small loop round a vertex

The rim of a small square at a vertex crosses every dart there once, near its start. Between two
consecutive crossings it runs inside one polygon, near one of its corners, from the side of a dart
to the side before it; the crossings follow each other in the order of the rotation at the vertex.

## Main results

* `BordismPresentation.StringNets.IsCornerLoop`: a loop of this kind, cut into its arcs.
* `BordismPresentation.StringNets.exists_nhds_isCornerLoop`: the rim of a small square is one.
* `BordismPresentation.StringNets.exists_isCornerLoop`: every neighbourhood of a vertex holds one.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- A point of the rim given by a side and a time on it is on the cone over the side of its
dart. -/
theorem rim_eq_sideCone {f : F} {d : D} (j : Fin (_root_.StringNet.walk M (base.1 f)).length)
    (hj : (_root_.StringNet.walk M (base.1 f)).get j = d) (u : ℝ) :
    rim ((j + u) / (_root_.StringNet.walk M (base.1 f)).length) = sideCone base d (u : ℂ) := by
  have hf : M.face d = f := hj ▸ face_side f j
  have hidx : (sideIndex base d : ℕ) = j := sideIdx_eq hf (List.getElem?_eq_some_iff.2 ⟨j.2, hj⟩)
  subst hf
  rw [sideCone_ofReal, sideStart, sideDuration, hidx, add_div]
  ring_nf

/-- The time forwards round the rim from `a` to `b`. -/
theorem fract_add_one_sub_fract (a b : ℝ) : Int.fract (a + (1 - Int.fract (a - b))) =
    Int.fract b := by
  rw [show a + (1 - Int.fract (a - b)) = b + ((1 + ⌊a - b⌋ : ℤ) : ℝ) by
    rw [Int.fract]; push_cast; ring, Int.fract_add_intCast]

/-- A square at a vertex with the crossings of its rim in their order and, between two of them,
the arc of the rim in the square of its polygon, which joins the side of a dart to the side
before it. -/
structure IsCornerLoop (Δ : CellDecomposition σ M base) (p : V) (h : ℂ → S)
    (time place span : D → ℝ) (arc : D → ℝ → ℂ) : Prop
    extends IsVertexSquare Δ p h time place where
  span_mem : ∀ x, M.vert x = p → span x ∈ Ioc (0 : ℝ) 1
  time_rot : ∀ x, M.vert x = p → Int.fract (time x + span x) = time (M.rot x)
  between : ∀ x y, M.vert x = p → M.vert y = p → ∀ t ∈ Ioo (0 : ℝ) (span x),
    Int.fract (time x + t) ≠ time y
  arc_mem : ∀ x, M.vert x = p → ∀ t ∈ Ioo (0 : ℝ) 1, arc x t ∈ openUnitSquare
  continuousOn_arc : ∀ x, M.vert x = p → ContinuousOn (arc x) (Icc 0 1)
  cell_arc : ∀ x, M.vert x = p → ∀ t ∈ Icc (0 : ℝ) 1,
    Δ.cell (M.face x) (arc x t) = h (rim (Int.fract (time x + t * span x)))
  arc_start : ∀ x, M.vert x = p → ∃ δ > 0, ∃ v : ℂ, 0 < v.im ∧ ∀ s ∈ Icc (0 : ℝ) δ,
    (place x : ℂ) + s • v ∈ coneTriangle ∧
      arc x s = sideCone base x ((place x : ℂ) + s • v)
  arc_end : ∀ x, M.vert x = p → ∃ δ > 0, ∃ v : ℂ, 0 < v.im ∧ ∀ s ∈ Icc (0 : ℝ) δ,
    ((1 - place (M.rot x) : ℝ) : ℂ) + s • v ∈ coneTriangle ∧
      arc x (1 - s) =
        sideCone base (M.flip (M.rot x)) (((1 - place (M.rot x) : ℝ) : ℂ) + s • v)
  cover : ∀ f, ∀ z ∈ unitSquare, Δ.cell f z ∈ h '' (rim '' Icc (0 : ℝ) 1) →
    ∃ x, M.vert x = p ∧ M.face x = f ∧ z ∈ arc x '' Icc (0 : ℝ) 1

/-- The cone over a side is inside the polygon above the side, and continuous. -/
theorem sideCone_line (d : D) {a δ : ℝ} {v : ℂ} (hv : 0 < v.im)
    (h : ∀ s ∈ Icc (0 : ℝ) δ, (a : ℂ) + s • v ∈ coneTriangle) :
    ContinuousOn (fun s : ℝ => sideCone base d ((a : ℂ) + s • v)) (Icc 0 δ) ∧
      ∀ s ∈ Ioc (0 : ℝ) δ, sideCone base d ((a : ℂ) + s • v) ∈ openUnitSquare := by
  obtain ⟨h0, h1, h2⟩ := sideStart_mem (base := base) d
  refine ⟨(continuousOn_rimCone _ _ _).comp (by fun_prop) h, fun s hs => ?_⟩
  exact (rimCone_mem squareCentre_mem h0 h1 h2 (h s (Ioc_subset_Icc_self hs))).2
    (by simpa using mul_pos hs.1 hv)

/-- The rim of a square at a vertex crosses the darts at times inside the unit interval. -/
theorem IsVertexSquare.time_mem_Ioo {Δ : CellDecomposition σ M base} {p : V} {h : ℂ → S}
    {time place : D → ℝ} (H : IsVertexSquare Δ p h time place) {x : D} (hx : M.vert x = p) :
    time x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨m, hm⟩ := H.time_mem x hx
  have hm4 : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
  have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- **The rim of a small square at a vertex is a loop of this kind**, with arcs near the corners. -/
theorem exists_nhds_isCornerLoop [T2Space S] (Δ : CellDecomposition σ M base) (p : V) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ O ∈ 𝓝 (Δ.point p), ∀ {h : ℂ → S} {time place : D → ℝ}, IsVertexSquare Δ p h time place →
      MapsTo h unitSquare O → ∃ span arc, IsCornerLoop Δ p h time place span arc ∧
        ∀ x, M.vert x = p → arc x '' Icc 0 1 ⊆ Metric.ball (rim (sideStart base x)) ε := by
  classical
  obtain ⟨B, O', hO', hB, hBdisj, hBO⟩ := exists_corner_nhds Δ p hε
  refine ⟨O', hO', fun {h time place} H hmaps => ?_⟩
  have hrim : ∀ T ∈ Icc (0 : ℝ) 1, h (rim T) ∈ O' := fun T hT =>
    hmaps (rim_mem hT).1
  have htime : ∀ x, M.vert x = p → time x ∈ Ioo (0 : ℝ) 1 := fun x hx => H.time_mem_Ioo hx
  have hfract : ∀ x, M.vert x = p → Int.fract (time x) = time x := fun x hx =>
    Int.fract_eq_self.2 ⟨(htime x hx).1.le, (htime x hx).2⟩
  -- the next crossing forwards
  have hnext : ∀ x, ∃ y, M.vert x = p → M.vert y = p ∧ ∀ z, M.vert z = p →
      1 - Int.fract (time x - time y) ≤ 1 - Int.fract (time x - time z) := fun x => by
    by_cases hx : M.vert x = p
    · obtain ⟨y, hy, hy'⟩ := exists_min_image {y | M.vert y = p}
        (fun y => 1 - Int.fract (time x - time y)) (toFinite _) ⟨x, hx⟩
      exact ⟨y, fun _ => ⟨hy, hy'⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose nx hnx using hnext
  obtain ⟨span, hspan⟩ : ∃ span : D → ℝ, span = fun x => 1 - Int.fract (time x - time (nx x)) :=
    ⟨_, rfl⟩
  have hs : ∀ x, span x ∈ Ioc (0 : ℝ) 1 := fun x => by
    have h1 := Int.fract_lt_one (time x - time (nx x))
    have h2 := Int.fract_nonneg (time x - time (nx x))
    rw [hspan]; exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hsnext : ∀ x, M.vert x = p → Int.fract (time x + span x) = time (nx x) := fun x hx => by
    rw [hspan]; dsimp only
    rw [fract_add_one_sub_fract, hfract _ (hnx x hx).1]
  have hbetween : ∀ x y, M.vert x = p → M.vert y = p → ∀ t ∈ Ioo (0 : ℝ) (span x),
      Int.fract (time x + t) ≠ time y := fun x y hx hy t ht he => by
    have hle : span x ≤ 1 - Int.fract (time x - time y) := by
      rw [hspan]; exact (hnx x hx).2 y hy
    obtain ⟨k, hk⟩ : ∃ k : ℤ, time x - time y = -t + k :=
      ⟨⌊time x + t⌋, by rw [Int.fract] at he; linarith⟩
    have : Int.fract (time x - time y) = 1 - t := by
      refine Int.fract_eq_iff.2 ⟨by linarith [ht.2, (hs x).2], by linarith [ht.1], k - 1, ?_⟩
      push_cast; linarith
    linarith [ht.2]
  -- the rim between them
  obtain ⟨γ, hγ⟩ : ∃ γ : D → ℝ → S,
      ∀ x t, γ x t = h (rim (Int.fract (time x + t * span x))) := ⟨_, fun _ _ => rfl⟩
  have hγc : ∀ x, Continuous (γ x) := fun x => by
    have h01 : h (rim 0) = h (rim 1) := by
      congr 1; norm_num [rim, Complex.ext_iff]
    have hr := ContinuousOn.comp_fract'' (f := h ∘ rim) ((continuousOn_disc H.disc).comp
      continuous_rim.continuousOn fun T (hT : T ∈ Icc (0 : ℝ) 1) => (rim_mem hT).1) h01
    exact ((hr.comp (by fun_prop : Continuous fun t : ℝ => time x + t * span x)).congr
      fun t => (hγ x t).symm)
  have hfI : ∀ T : ℝ, Int.fract T ∈ Icc (0 : ℝ) 1 := fun T =>
    ⟨Int.fract_nonneg T, (Int.fract_lt_one T).le⟩
  have hoff : ∀ x, M.vert x = p → ∀ t ∈ Ioo (0 : ℝ) 1, γ x t ∉ Δ.skeleton := fun x hx t ht hsk => by
    rw [hγ] at hsk
    obtain ⟨y, hy, hz⟩ := H.mem_skeleton _ (rim_mem (hfI _)).1 hsk
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u, hu, hu'⟩ := hz
    have hy' : time y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (htime y hy)
    rcases hu.2.lt_or_eq with h1 | rfl
    · exact (rim_mem (hfI _)).2 (hu' ▸ lineMap_rim_mem hy' ⟨hu.1, h1⟩)
    rw [AffineMap.lineMap_apply_one] at hu'
    refine hbetween x y hx hy (t * span x) ⟨mul_pos ht.1 (hs x).1, ?_⟩
      (rim_injOn ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (Ioo_subset_Ico_self (htime y hy))
        hu'.symm)
    exact mul_lt_of_lt_one_left (hs x).1 ht.2
  have hnp : ∀ x, M.vert x = p → M.vert (nx x) = p := fun x hx => (hnx x hx).1
  -- next to a crossing
  have hfirst : ∀ x, M.vert x = p → ∃ δ ∈ Ioc (0 : ℝ) (1 / 4), ∃ v : ℂ, 0 < v.im ∧
      ∀ s ∈ Icc (0 : ℝ) δ, (place x : ℂ) + s • v ∈ coneTriangle ∧
        γ x s = Δ.cell (M.face x) (sideCone base x ((place x : ℂ) + s • v)) := fun x hx => by
    have hp := H.place_mem x hx
    obtain ⟨δ, hδ, v, hv, hg⟩ := H.exists_rim_germ (d := x) (a := place x) hx (.inl rfl)
      ⟨hp.1, by linarith [hp.2]⟩ (by linarith [hp.1]) (by linarith [hp.1, hp.2])
      fun r _ => by congr 1; ring
    refine ⟨min (δ / span x) (1 / 4), ⟨lt_min (div_pos hδ (hs x).1) (by norm_num),
      min_le_right _ _⟩, span x • v, by simpa using mul_pos (hs x).1 hv, fun s hs' => ?_⟩
    obtain ⟨hr, hg1, hg2⟩ := hg (s * span x) ⟨mul_nonneg hs'.1 (hs x).1.le,
      (le_div_iff₀ (hs x).1).1 (hs'.2.trans (min_le_left _ _))⟩
    rw [smul_smul]
    rw [one_mul] at hr hg2
    refine ⟨hg1, ?_⟩
    rw [← hg2, hγ, Int.fract_eq_self.2 ⟨hr.1.le, hr.2⟩]
  have hlast : ∀ x, M.vert x = p → ∃ δ ∈ Ioc (0 : ℝ) (1 / 4), ∃ v : ℂ, 0 < v.im ∧
      ∀ s ∈ Icc (0 : ℝ) δ, ((1 - place (nx x) : ℝ) : ℂ) + s • v ∈ coneTriangle ∧
        γ x (1 - s) = Δ.cell (M.face (M.flip (nx x)))
          (sideCone base (M.flip (nx x)) (((1 - place (nx x) : ℝ) : ℂ) + s • v)) := fun x hx => by
    have hn := hnp x hx
    have hp := H.place_mem _ hn
    obtain ⟨δ, hδ, v, hv, hg⟩ := H.exists_rim_germ (d := M.flip (nx x)) (a := 1 - place (nx x))
      hn (.inr rfl) ⟨by linarith [hp.2], by linarith [hp.1]⟩ (by linarith [hp.1, hp.2])
      (by linarith [hp.1]) fun r hr => by
        rw [Δ.arc_flip _ _ ⟨by nlinarith [hr.2, hp.1, hp.2], by nlinarith [hr.1, hp.1]⟩]
        congr 1; ring
    refine ⟨min (δ / span x) (1 / 4), ⟨lt_min (div_pos hδ (hs x).1) (by norm_num),
      min_le_right _ _⟩, span x • v, by simpa using mul_pos (hs x).1 hv, fun s hs' => ?_⟩
    obtain ⟨hr, hg1, hg2⟩ := hg (s * span x) ⟨mul_nonneg hs'.1 (hs x).1.le,
      (le_div_iff₀ (hs x).1).1 (hs'.2.trans (min_le_left _ _))⟩
    rw [smul_smul]
    refine ⟨hg1, ?_⟩
    rw [← hg2, hγ]
    congr 2
    refine Int.fract_eq_iff.2 ⟨hr.1.le, hr.2, ⌊time x + span x⌋, ?_⟩
    linarith [hsnext x hx, Int.self_sub_floor (time x + span x)]
  choose! δ₀ hδ₀ v₀ hv₀ hg₀ using hfirst
  choose! δ₁ hδ₁ v₁ hv₁ hg₁ using hlast
  -- the polygon it runs in
  have hopen : ∀ g, IsOpen (Δ.cell g '' openUnitSquare) := fun g =>
    isOpen_image_of_isPlaneChart (isPlaneChart_cell Δ g) isOpen_openUnitSquare Subset.rfl
  have hin : ∀ x, M.vert x = p → M.face (M.flip (nx x)) = M.face x ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, γ x t ∈ Δ.cell (M.face x) '' openUnitSquare := fun x hx => by
    have hsub : γ x '' Ioo 0 1 ⊆ Δ.cell (M.face x) '' openUnitSquare := by
      refine (isPreconnected_Ioo.image _ (hγc x).continuousOn).subset_left_of_subset_union
        (hopen _) (isOpen_iUnion fun g : {g // g ≠ M.face x} => hopen g)
        (disjoint_left.2 ?_) ?_ ⟨γ x (δ₀ x), mem_image_of_mem _
          ⟨(hδ₀ x hx).1, by linarith [(hδ₀ x hx).2]⟩, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩ h2
        obtain ⟨g, z', hz', he⟩ := mem_iUnion.1 h2
        exact Δ.cell_disjoint _ _ g.2 z' hz' z hz he
      · rintro _ ⟨t, ht, rfl⟩
        rcases Δ.cover (γ x t) with h' | h'
        · exact absurd h' (hoff x hx t ht)
        obtain ⟨g, hg⟩ := mem_iUnion.1 h'
        by_cases hgx : g = M.face x
        · exact .inl (hgx ▸ hg)
        · exact .inr (mem_iUnion.2 ⟨⟨g, hgx⟩, hg⟩)
      · exact ⟨_, (sideCone_line x (hv₀ x hx) fun s hs => (hg₀ x hx s hs).1).2 _
          ⟨(hδ₀ x hx).1, le_rfl⟩, ((hg₀ x hx _ (right_mem_Icc.2 (hδ₀ x hx).1.le)).2).symm⟩
    have ht : 1 - δ₁ x ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(hδ₁ x hx).2], by linarith [(hδ₁ x hx).1]⟩
    obtain ⟨z, hz, he⟩ := hsub (mem_image_of_mem _ ht)
    rw [(hg₁ x hx _ (right_mem_Icc.2 (hδ₁ x hx).1.le)).2] at he
    refine ⟨by_contra fun hne => Δ.cell_disjoint _ _ (Ne.symm hne) z hz _
      ((sideCone_line _ (hv₁ x hx) fun s hs => (hg₁ x hx s hs).1).2 _ ⟨(hδ₁ x hx).1, le_rfl⟩) he,
      fun t ht => hsub (mem_image_of_mem _ ht)⟩
  -- the arcs
  obtain ⟨arc, harc⟩ : ∃ arc : D → ℝ → ℂ, arc = fun x t =>
      if t ≤ 0 then sideCone base x (place x : ℂ)
      else if 1 ≤ t then sideCone base (M.flip (nx x)) ((1 - place (nx x) : ℝ) : ℂ)
      else invFunOn (Δ.cell (M.face x)) openUnitSquare (γ x t) := ⟨_, rfl⟩
  have hmid : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1,
      arc x t = invFunOn (Δ.cell (M.face x)) openUnitSquare (γ x t) := fun x t ht => by
    simp [harc, ht.1.not_ge, ht.2.not_ge]
  have hA0 : ∀ x, M.vert x = p → ∀ s ∈ Icc (0 : ℝ) (δ₀ x),
      arc x s = sideCone base x ((place x : ℂ) + s • v₀ x) := fun x hx s hs' => by
    rcases hs'.1.eq_or_lt with rfl | h0
    · simp [harc]
    obtain ⟨hc, he⟩ := hg₀ x hx s hs'
    rw [hmid x s ⟨h0, by linarith [hs'.2, (hδ₀ x hx).2]⟩, he,
      (Δ.cell_injOn _).leftInvOn_invFunOn ((sideCone_line x (hv₀ x hx) fun s hs =>
        (hg₀ x hx s hs).1).2 s ⟨h0, hs'.2⟩)]
  have hA1 : ∀ x, M.vert x = p → ∀ s ∈ Icc (0 : ℝ) (δ₁ x), arc x (1 - s) =
      sideCone base (M.flip (nx x)) (((1 - place (nx x) : ℝ) : ℂ) + s • v₁ x) :=
    fun x hx s hs' => by
    rcases hs'.1.eq_or_lt with rfl | h0
    · simp [harc]
    obtain ⟨hc, he⟩ := hg₁ x hx s hs'
    rw [hmid x _ ⟨by linarith [hs'.2, (hδ₁ x hx).2], by linarith⟩, he, (hin x hx).1,
      (Δ.cell_injOn _).leftInvOn_invFunOn ((sideCone_line _ (hv₁ x hx) fun s hs =>
        (hg₁ x hx s hs).1).2 s ⟨h0, hs'.2⟩)]
  have hAc : ∀ x, M.vert x = p → ContinuousOn (arc x) (Icc 0 1) := fun x hx => by
    obtain ⟨a1, a2⟩ := hδ₀ x hx
    obtain ⟨b1, b2⟩ := hδ₁ x hx
    have hsplit : Icc (0 : ℝ) 1 =
        Icc 0 (δ₀ x) ∪ Icc (δ₀ x) (1 - δ₁ x) ∪ Icc (1 - δ₁ x) 1 := by
      rw [Icc_union_Icc_eq_Icc a1.le (by linarith),
        Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    rw [hsplit]
    refine ((ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc).union_of_isClosed ?_
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc)
    · exact (sideCone_line x (hv₀ x hx) fun s hs => (hg₀ x hx s hs).1).1.congr (hA0 x hx)
    · have hI : Icc (δ₀ x) (1 - δ₁ x) ⊆ Ioo 0 1 := fun t ht =>
        ⟨a1.trans_le ht.1, by linarith [ht.2]⟩
      exact ((continuousOn_invFunOn_isPlaneChart (isPlaneChart_cell Δ _)).comp
        (hγc x).continuousOn fun t ht => (hin x hx).2 t (hI ht)).congr fun t ht => hmid x t (hI ht)
    · refine ((sideCone_line (base := base) (M.flip (nx x)) (hv₁ x hx)
        fun s hs => (hg₁ x hx s hs).1).1.comp
        (f := fun t : ℝ => 1 - t) (by fun_prop) fun t ht =>
          ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr fun t ht => ?_
      simpa using hA1 x hx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hAe : ∀ x, M.vert x = p → ∀ t ∈ Icc (0 : ℝ) 1,
      arc x t ∈ unitSquare ∧ Δ.cell (M.face x) (arc x t) = γ x t := fun x hx t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · have hz := (hg₀ x hx 0 (left_mem_Icc.2 (hδ₀ x hx).1.le))
      have hm := (rimCone_mem squareCentre_mem (sideStart_mem (base := base) x).1
        (sideStart_mem (base := base) x).2.1 (sideStart_mem (base := base) x).2.2 hz.1).1
      rw [hA0 x hx 0 (left_mem_Icc.2 (hδ₀ x hx).1.le)]
      exact ⟨hm, hz.2.symm⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · have hz := (hg₁ x hx 0 (left_mem_Icc.2 (hδ₁ x hx).1.le))
      have hm := (rimCone_mem squareCentre_mem (sideStart_mem (base := base) (M.flip (nx x))).1
        (sideStart_mem (base := base) _).2.1 (sideStart_mem (base := base) _).2.2 hz.1).1
      have ha := hA1 x hx 0 (left_mem_Icc.2 (hδ₁ x hx).1.le)
      rw [sub_zero] at ha hz
      rw [ha, ← (hin x hx).1]
      exact ⟨hm, hz.2.symm⟩
    rw [hmid x t ⟨h0, h1⟩]
    exact ⟨openUnitSquare_subset (invFunOn_mem ((hin x hx).2 t ⟨h0, h1⟩)),
      invFunOn_eq ((hin x hx).2 t ⟨h0, h1⟩)⟩
  -- the order of the crossings
  have hball : ∀ (z₀ : D) (K : Set ℂ), IsPreconnected K → K ⊆ unitSquare →
      (∀ z ∈ K, Δ.cell (M.face z₀) z ∈ O') → (K ∩ B z₀).Nonempty → K ⊆ B z₀ :=
    fun z₀ K hK hKu hKO hne => by
      refine hK.subset_left_of_subset_union (hB z₀).1
        (isOpen_iUnion fun z : {z // M.face z = M.face z₀ ∧ z ≠ z₀} => (hB z).1)
        (disjoint_iUnion_right.2 fun z => hBdisj _ _ z.2.1.symm z.2.2.symm) (fun w hw => ?_) hne
      obtain ⟨z, -, hzf, hwz⟩ := hBO _ w (hKu hw) (hKO w hw)
      by_cases hz : z = z₀
      · exact .inl (hz ▸ hwz)
      · exact .inr (mem_iUnion.2 ⟨⟨z, hzf, hz⟩, hwz⟩)
  have hside : ∀ x, M.vert x = p → ∀ u ∈ Icc (0 : ℝ) (place x), Δ.arc x u ∈ O' :=
    fun x hx u hu => by
    have hp := H.place_mem x hx
    have hr : u / place x ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 hp.1.le, (div_le_one hp.1).2 hu.2⟩
    rw [show u = place x * (u / place x) by field_simp [hp.1.ne'],
      H.ray x hx _ ⟨hr.1, by linarith [hr.2]⟩]
    refine hmaps ?_
    rcases hr.2.lt_or_eq with h1 | h1
    · exact openUnitSquare_subset
        (lineMap_rim_mem (Ioo_subset_Icc_self (htime x hx)) ⟨hr.1, h1⟩)
    · rw [h1, AffineMap.lineMap_apply_one]
      exact (rim_mem (Ioo_subset_Icc_self (htime x hx))).1
  have hrot' : ∀ x, M.vert x = p → arc x '' Icc 0 1 ⊆ B x ∧ nx x = M.rot x := fun x hx => by
    set d := M.flip (nx x)
    have hfd : M.face d = M.face x := (hin x hx).1
    have hn := hnp x hx
    have hp := H.place_mem x hx
    have hq := H.place_mem _ hn
    have hpath : ∀ (e : D) (a b : ℝ), 0 ≤ a → b ≤ 1 → (∀ u ∈ Icc a b, Δ.arc e u ∈ O') →
        IsPreconnected ((fun u : ℝ => sideCone base e (u : ℂ)) '' Icc a b) ∧
        (fun u : ℝ => sideCone base e (u : ℂ)) '' Icc a b ⊆ unitSquare ∧
        ∀ z ∈ (fun u : ℝ => sideCone base e (u : ℂ)) '' Icc a b,
          Δ.cell (M.face e) z ∈ O' := fun e a b ha hb he => by
      obtain ⟨s0, s1, s2⟩ := sideStart_mem (base := base) e
      refine ⟨isPreconnected_Icc.image _ ?_, ?_, ?_⟩
      · simp only [sideCone_ofReal]
        exact (continuous_rim.comp (by fun_prop)).continuousOn
      · rintro _ ⟨u, hu, rfl⟩
        show sideCone base e (u : ℂ) ∈ unitSquare
        rw [sideCone_ofReal]
        exact (rim_mem ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩).1
      · rintro _ ⟨u, hu, rfl⟩
        show Δ.cell (M.face e) (sideCone base e (u : ℂ)) ∈ O'
        rw [cell_sideCone_real Δ e ⟨ha.trans hu.1, hu.2.trans hb⟩]
        exact he u hu
    obtain ⟨k1, k2, k3⟩ := hpath x 0 (place x) le_rfl (by linarith [hp.2]) (hside x hx)
    have hK1 : sideCone base x (place x : ℂ) ∈ B x :=
      hball x _ k1 k2 k3 ⟨_, mem_image_of_mem _ (left_mem_Icc.2 hp.1.le), by
        show sideCone base x ((0 : ℝ) : ℂ) ∈ B x
        rw [sideCone_ofReal, mul_zero, add_zero]; exact (hB x).2.1⟩
        (mem_image_of_mem _ (right_mem_Icc.2 hp.1.le))
    have hK2 : arc x '' Icc 0 1 ⊆ B x := by
      refine hball x _ (isPreconnected_Icc.image _ (hAc x hx))
        (image_subset_iff.2 fun t ht => (hAe x hx t ht).1) ?_
        ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), by simpa [harc] using hK1⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [(hAe x hx t ht).2, hγ]
      exact hrim _ (hfI _)
    obtain ⟨m1, m2, m3⟩ := hpath d (1 - place (nx x)) 1 (by linarith [hq.2]) le_rfl fun u hu => by
      rw [Δ.arc_flip _ _ ⟨by linarith [hu.1, hq.2], hu.2⟩]
      exact hside _ hn _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hK3 := hball x _ m1 m2 (fun z hz => hfd ▸ m3 z hz)
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 (by linarith [hq.1])), hK2 ⟨1,
        right_mem_Icc.2 zero_le_one, by simp [harc, d]⟩⟩
      (mem_image_of_mem _ (right_mem_Icc.2 (by linarith [hq.1])))
    have hK3' : rim (sideStart base (nextDart M d)) ∈ B x := by
      rw [sideCone_ofReal, mul_one, rim_sideEnd] at hK3
      exact hK3
    have e : nextDart M d = x := by_contra fun hne =>
      disjoint_left.1 (hBdisj _ _ (by rw [face_nextDart, hfd]) hne) (hB _).2.1 hK3'
    exact ⟨hK2, by
      simpa [nextDart, d, M.flip_flip, Equiv.Perm.inv_eq_iff_eq, Equiv.symm_apply_eq] using e⟩
  have hrot := fun x hx => (hrot' x hx).2
  -- nothing else of the rim
  refine ⟨span, arc, ⟨H, fun x _ => hs x,
    fun x hx => hrot x hx ▸ hsnext x hx, hbetween, fun x hx t ht => ?_, hAc,
    fun x hx t ht => (hAe x hx t ht).2.trans (hγ x t),
    fun x hx => ⟨δ₀ x, (hδ₀ x hx).1, v₀ x, hv₀ x hx, fun s hs =>
      ⟨(hg₀ x hx s hs).1, hA0 x hx s hs⟩⟩,
    fun x hx => hrot x hx ▸ ⟨δ₁ x, (hδ₁ x hx).1, v₁ x, hv₁ x hx, fun s hs =>
      ⟨(hg₁ x hx s hs).1, hA1 x hx s hs⟩⟩, ?_⟩, fun x hx => (hrot' x hx).1.trans (hB x).2.2⟩
  · rw [hmid x t ht]
    exact invFunOn_mem ((hin x hx).2 t ht)
  rintro f z hz ⟨_, ⟨T, hT, rfl⟩, he⟩
  obtain ⟨T, hT', he⟩ : ∃ T' ∈ Ico (0 : ℝ) 1, h (rim T') = Δ.cell f z := by
    rcases hT.2.lt_or_eq with h1 | rfl
    · exact ⟨T, ⟨hT.1, h1⟩, he⟩
    · refine ⟨0, ⟨le_rfl, one_pos⟩, ?_⟩
      rw [← he]; congr 1; norm_num [rim, Complex.ext_iff]
  by_cases hc : ∃ y, M.vert y = p ∧ time y = T
  · obtain ⟨y, hy, rfl⟩ := hc
    have hp := H.place_mem y hy
    have harcy : Δ.cell f z = Δ.arc y (place y) := by
      rw [← he, show h (rim (time y)) = h (AffineMap.lineMap squareCentre (rim (time y)) (1 : ℝ)) by
        rw [AffineMap.lineMap_apply_one], ← H.ray y hy 1 ⟨zero_le_one, one_le_two⟩, mul_one]
    obtain ⟨j, u, hzu, hj | hj⟩ :=
      eq_side_of_cell_eq_arc Δ hz ⟨hp.1, by linarith [hp.2]⟩ harcy
    · refine ⟨y, hy, hj.1 ▸ face_side f j, 0, left_mem_Icc.2 zero_le_one, ?_⟩
      rw [hzu, hj.2, rim_eq_sideCone j hj.1]
      simp [harc]
    · have hx : M.vert (M.rot⁻¹ y) = p := by
        rw [← hy, M.vert_eq_iff]
        exact ⟨1, by simp⟩
      have hn : nx (M.rot⁻¹ y) = y := by rw [hrot _ hx]; simp
      refine ⟨M.rot⁻¹ y, hx, ?_, 1, right_mem_Icc.2 zero_le_one, ?_⟩
      · rw [← (hin _ hx).1, hn, ← hj.1]
        exact face_side f j
      · rw [hzu, hj.2, rim_eq_sideCone j hj.1]
        simp only [harc, hn]
        norm_num
  · obtain ⟨d₀, hd₀⟩ := M.vert_surjective p
    obtain ⟨x, hx, hmin⟩ := exists_min_image {y | M.vert y = p}
      (fun y => Int.fract (T - time y)) (toFinite _) ⟨d₀, hd₀⟩
    set t₀ := Int.fract (T - time x) with ht₀
    have hfT : Int.fract (time x + t₀) = T := by
      rw [show time x + t₀ = T + ((-⌊T - time x⌋ : ℤ) : ℝ) by
        rw [ht₀, Int.fract]; push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.2 hT']
    have h0 : 0 < t₀ := (Int.fract_nonneg _).lt_of_ne fun e =>
      hc ⟨x, hx, by rw [← hfT, ht₀, ← e, add_zero, hfract x hx]⟩
    have h1 : t₀ < span x := by
      by_contra hle
      rw [not_lt] at hle
      have hlt : t₀ < 1 := Int.fract_lt_one _
      have := hmin (nx x) (hnp x hx)
      have e : Int.fract (T - time (nx x)) = t₀ - span x :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith [(hs x).1],
          ⌊time x + span x⌋ + ⌊T - time x⌋, by
            rw [← hsnext x hx, Int.fract, ht₀, Int.fract]; push_cast; ring⟩
      linarith [(hs x).1]
    have ht : t₀ / span x ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos h0 (hs x).1, (div_lt_one (hs x).1).2 h1⟩
    have hγT : γ x (t₀ / span x) = Δ.cell f z := by
      rw [hγ, div_mul_cancel₀ _ (hs x).1.ne', hfT, he]
    have hzo : z ∈ openUnitSquare := by
      by_contra hno
      obtain ⟨r, hr, rfl⟩ := exists_rim_eq ⟨hz, hno⟩
      obtain ⟨j, u, hu, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) hr
      refine hoff x hx _ ht ?_
      rw [hγT, Δ.cell_rim f j u (Ico_subset_Icc_self hu)]
      exact .inr (mem_iUnion.2 ⟨_, u, Ico_subset_Icc_self hu, rfl⟩)
    obtain ⟨w, hw, hwe⟩ := (hin x hx).2 _ ht
    have hf : M.face x = f := by_contra fun hne =>
      Δ.cell_disjoint _ _ hne w hw z hzo (hwe.trans hγT)
    refine ⟨x, hx, hf, t₀ / span x, Ioo_subset_Icc_self ht, ?_⟩
    rw [hmid x _ ht, hγT, hf, (Δ.cell_injOn f).leftInvOn_invFunOn hzo]

/-- **Every neighbourhood of a vertex holds a loop round it of this kind.** -/
theorem exists_isCornerLoop [T2Space S] (Δ : CellDecomposition σ M base) (p : V) {O : Set S}
    (hO : O ∈ 𝓝 (Δ.point p)) :
    ∃ h time place span arc, IsCornerLoop Δ p h time place span arc ∧ MapsTo h unitSquare O := by
  obtain ⟨O', hO', key⟩ := exists_nhds_isCornerLoop Δ p one_pos
  obtain ⟨h, time, place, H, hmaps⟩ := exists_isVertexSquare Δ p (inter_mem hO hO')
  have hsq := unitSquare_subset_ball.trans Metric.ball_subset_closedBall
  obtain ⟨span, arc, Hc, -⟩ := key H fun z hz => (hmaps (hsq hz)).2
  exact ⟨h, time, place, span, arc, Hc, fun z hz => (hmaps (hsq hz)).1⟩

end BordismPresentation.StringNets
