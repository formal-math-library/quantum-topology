/-
The kinds of the points of the open triangles and edges of a triangulated simple polyhedron.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ModelStrata
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Vocabulary

/-!
# Triangles and edges of a triangulated simple polyhedron

A finite complex whose space is a simple polyhedron has no tetrahedron and each face is in a
triangle.  The points of an open triangle are surface points.  An edge is in two triangles, and
then its inner points are surface points, or in three, and then they are triple points.

## Main results

* `Canon.GluingSpines.card_le_three`, `exists_triangle_superset`: the faces.
* `Canon.GluingSpines.disc_of_mem_triangle`: triangles.
* `Canon.GluingSpines.edge_kinds`: edges.
-/

noncomputable section

open Set Filter Topology Metric Geometry SpineModel SpinePointKinds
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : SimplicialComplex ℝ E}
  {x y : E}

/-- Coordinates are affine on a face. -/
theorem bary_combination {t : Finset E} (ht : t ∈ L.faces) (hx : x ∈ convexHull ℝ (t : Set E))
    (hy : y ∈ convexHull ℝ (t : Set E)) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (v : E) : bary L v (p • x + q • y) = p * bary L v x + q * bary L v y := by
  classical
  obtain ⟨hx0, hxv, hx1, hxs⟩ := bary_spec ht hx
  obtain ⟨hy0, hyv, hy1, hys⟩ := bary_spec ht hy
  have key := bary_eq ht (w := fun z ↦ p * bary L z x + q * bary L z y)
    (fun z _ ↦ add_nonneg (mul_nonneg hp (hx0 z)) (mul_nonneg hq (hy0 z)))
    (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx1, hy1, hpq]) v
  have hs : ∑ z ∈ t, (p * bary L z x + q * bary L z y) • z = p • x + q • y := by
    simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hxs, hys]
  rw [hs] at key
  rw [key]
  split_ifs with hv
  · rfl
  · simp [hxv v hv, hyv v hv]

variable [DecidableEq E]

/-- In a face within three points a point is the mean of the three by its coordinates. -/
theorem bary_spec_triple {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {t : Finset E}
    (ht : t ∈ L.faces) (hts : t ⊆ {a, b, c}) (hx : x ∈ convexHull ℝ (t : Set E)) :
    bary L a x + bary L b x + bary L c x = 1 ∧
      bary L a x • a + bary L b x • b + bary L c x • c = x := by
  obtain ⟨-, hv, h1, hs⟩ := bary_spec ht hx
  constructor
  · rw [← h1, Finset.sum_subset hts fun z _ hz ↦ hv z hz]
    simp [hab, hac, hbc, add_assoc]
  · conv_rhs => rw [← hs, Finset.sum_subset hts fun z _ hz ↦ by rw [hv z hz, zero_smul]]
    simp [hab, hac, hbc, add_assoc]

/-- In an edge a point is the mean of the ends by its coordinates. -/
theorem bary_spec_pair {a b : E} (hab : a ≠ b) (he : ({a, b} : Finset E) ∈ L.faces)
    (hx : x ∈ convexHull ℝ (({a, b} : Finset E) : Set E)) :
    bary L a x + bary L b x = 1 ∧ bary L a x • a + bary L b x • b = x := by
  obtain ⟨-, -, h1, hs⟩ := bary_spec he hx
  rw [Finset.sum_pair hab] at h1 hs
  exact ⟨h1, hs⟩

/-- The coordinates of a mean of the vertices of a triangle are the weights. -/
theorem bary_mean_triple {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : ({a, b, c} : Finset E) ∈ L.faces) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h1 : p + q + r = 1) :
    p • a + q • b + r • c ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) ∧
      bary L a (p • a + q • b + r • c) = p ∧ bary L b (p • a + q • b + r • c) = q ∧
      bary L c (p • a + q • b + r • c) = r ∧
      ∀ v, v ≠ a → v ≠ b → v ≠ c → bary L v (p • a + q • b + r • c) = 0 := by
  let w : E → ℝ := fun z ↦ if z = a then p else if z = b then q else r
  have hw : ∀ z ∈ ({a, b, c} : Finset E), 0 ≤ w z := fun z _ ↦ by
    simp only [w]
    split_ifs <;> assumption
  have hs1 : ∑ z ∈ ({a, b, c} : Finset E), w z = 1 := by
    simp [w, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, ← add_assoc, h1]
  have hs : ∑ z ∈ ({a, b, c} : Finset E), w z • z = p • a + q • b + r • c := by
    simp [w, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]
  have key := bary_eq ht hw hs1
  rw [hs] at key
  refine ⟨Finset.mem_convexHull'.2 ⟨w, hw, hs1, hs⟩, ?_, ?_, ?_, fun v h h' h'' ↦ ?_⟩
  · simp [key, w]
  · simp [key, w, hab.symm]
  · simp [key, w, hac.symm, hbc.symm]
  · simp [key, h, h', h'']

variable (hL : L.faces.Finite)

/-- Membership among the triangles on a face. -/
theorem mem_trianglesAt {e t : Finset E} :
    t ∈ trianglesAt hL e ↔ (t ∈ L.faces ∧ t.card = 3) ∧ e ⊆ t := by
  simp [trianglesAt, mem_topFaces]

/-- A triangle on an edge adds one point. -/
theorem exists_eq_triple {a b : E} (hab : a ≠ b) {t : Finset E}
    (ht : t ∈ trianglesAt hL {a, b}) : ∃ c, a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  obtain ⟨ht', hsub⟩ := Finset.mem_filter.1 ht
  obtain ⟨c, hc, rfl⟩ := topFaces_eq_insert hL ht' hsub (Finset.card_pair hab)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, Ne.symm hc.1, Ne.symm hc.2, by rw [Finset.insert_comm, Finset.pair_comm c b]⟩

variable [FiniteDimensional ℝ E] (h : IsSimpleSpine L.space)
include h

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- No face has four vertices. -/
theorem card_le_three {s : Finset E} (hs : s ∈ L.faces) : s.card ≤ 3 := by
  by_contra! hlt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (n := 4) hlt
  have htf : t ∈ L.faces := L.down_closed hs hts (Finset.card_pos.1 (by omega))
  obtain ⟨π, hπ, Ω, hΩ, hΩt⟩ := exists_openFace_param (L.indep htf) (m := 3) ht
  obtain ⟨z, hz⟩ : Ω.Nonempty := by
    rw [← image_nonempty (f := π), hΩt]
    exact openFace_nonempty (Finset.card_pos.1 (by omega))
  have hsub : ∀ u ∈ Ω, π u ∈ L.space := fun u hu ↦
    openFace_subset_space htf (hΩt.subset ⟨u, hu, rfl⟩)
  obtain ⟨m, C, hm, hmC, hk, hint, -⟩ := exists_cone_of_kind (h.2.2.2 ⟨π z, hsub z hz⟩)
  obtain ⟨U, U', φ, ψ, hg⟩ := exists_isGerm_of_kind hm hmC hk
  have hin : MapsTo π (Ω ∩ π ⁻¹' U) (L.space ∩ U) := fun u hu ↦ ⟨hsub u hu.1, hu.2⟩
  have hopen : IsOpen (φ ∘ π '' (Ω ∩ π ⁻¹' U)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hΩ.inter (hg.isOpen.preimage π.continuous))
      (hg.continuousOn.comp π.continuous.continuousOn hin)
      fun u hu v hv e ↦ hπ (by
        rw [← hg.left_inv _ (hin hu), ← hg.left_inv _ (hin hv)]
        exact congrArg ψ e)
  have hsubC : φ ∘ π '' (Ω ∩ π ⁻¹' U) ⊆ C := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hg.mapsTo (hin hu)).1
  have := interior_maximal hsubC hopen ⟨z, ⟨hz, hg.mem.2⟩, rfl⟩
  rw [hint] at this
  exact this

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- No neighbourhood of a point embeds in a half plane with the point on the border. -/
theorem false_of_halfPlane (hy : y ∈ L.space) {U : Set E} (hU : IsOpen U) (hyU : y ∈ U)
    {g : E → Fin 2 → ℝ} (hg : ContinuousOn g (L.space ∩ U)) (hi : InjOn g (L.space ∩ U))
    (hpos : ∀ z ∈ L.space ∩ U, 0 ≤ g z 1) (h0 : g y 1 = 0) : False := by
  obtain ⟨Ω, p, hΩ, h0Ω, hpc, hpi, hp0, hpQ⟩ := exists_plane_of_kind (h.2.2.2 ⟨y, hy⟩)
  replace hp0 : p 0 = y := hp0
  have hin : MapsTo p (Ω ∩ p ⁻¹' U) (L.space ∩ U) := fun u hu ↦ ⟨hpQ u hu.1, hu.2⟩
  have hopen : IsOpen (g ∘ p '' (Ω ∩ p ⁻¹' U)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hpc.isOpen_inter_preimage hΩ hU)
      (hg.comp (hpc.mono inter_subset_left) hin)
      fun u hu v hv e ↦ hpi hu.1 hv.1 (hi (hin hu) (hin hv) e)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (g y)
    ⟨0, ⟨h0Ω, show p 0 ∈ U by rw [hp0]; exact hyU⟩, congrArg g hp0⟩
  have hmem : g y - (ε / 2) • ![0, 1] ∈ ball (g y) ε := by
    rw [mem_ball, dist_pi_lt_iff hε]
    intro i
    fin_cases i <;> simp [hε, abs_of_pos hε, half_lt_self hε]
  obtain ⟨u, hu, hgu⟩ := hball hmem
  have := hpos (p u) (hin hu)
  rw [show g (p u) = _ from hgu] at this
  simp [h0] at this
  linarith

/-- An edge lies in at least two triangles. -/
theorem two_le_card_trianglesAt {e : Finset E} (he : e ∈ L.faces) (hc : e.card = 2) :
    2 ≤ (trianglesAt hL e).card := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  by_contra! hd
  obtain ⟨c, hac, hbc, hstar⟩ : ∃ c, a ≠ c ∧ b ≠ c ∧
      ∀ u ∈ L.faces, ({a, b} : Finset E) ⊆ u → u ⊆ {a, b, c} := by
    have hcase : ∀ u ∈ L.faces, ({a, b} : Finset E) ⊆ u →
        u = {a, b} ∨ u ∈ trianglesAt hL {a, b} := fun u hu hsub ↦ by
      rcases eq_or_ne u {a, b} with hu' | hu'
      · exact Or.inl hu'
      · have := Finset.card_lt_card (hsub.ssubset_of_ne hu'.symm)
        exact Or.inr ((mem_trianglesAt hL).2 ⟨⟨hu, by have := card_le_three h hu; omega⟩, hsub⟩)
    rcases (trianglesAt hL {a, b}).eq_empty_or_nonempty with hemp | ⟨t, ht⟩
    · have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
      refine ⟨a + (2 : ℝ) • (b - a), fun e ↦ hne ?_, fun e ↦ hne ?_, fun u hu hsub ↦ ?_⟩
      · simpa using e
      · linear_combination (norm := module) e.symm
      · rcases hcase u hu hsub with rfl | hu'
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp
        · simp [hemp] at hu'
    · obtain ⟨c, hac, hbc, rfl⟩ := exists_eq_triple hL hab ht
      refine ⟨c, hac, hbc, fun u hu hsub ↦ ?_⟩
      rcases hcase u hu hsub with rfl | hu'
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp
      · exact (Finset.card_le_one.1 (by omega) u hu' _ ht).subset
  obtain ⟨y, hy⟩ := openFace_nonempty (E := E) (s := {a, b}) (by simp)
  obtain ⟨U, hU, hyU, hstarU⟩ := exists_star_nhds hL he hy
  have hval : ∀ z ∈ L.space ∩ U, bary L a z + bary L b z + bary L c z = 1 ∧
      bary L a z • a + bary L b z • b + bary L c z • c = z := fun z hz ↦ by
    obtain ⟨u, hu, hsub, hzu⟩ := hstarU z hz
    exact bary_spec_triple hab hac hbc hu (hstar u hu hsub) (openFace_subset_convexHull u hzu)
  refine false_of_halfPlane h (openFace_subset_space he hy) hU hyU
    (g := fun z ↦ ![bary L a z, bary L c z]) ?_ ?_ (fun z hz ↦ ?_) ?_
  · refine continuousOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact (continuousOn_bary hL a).mono inter_subset_left
    · exact (continuousOn_bary hL c).mono inter_subset_left
  · intro z hz z' hz' e
    have ea : bary L a z = bary L a z' := congrFun e 0
    have ec : bary L c z = bary L c z' := congrFun e 1
    have eb : bary L b z = bary L b z' := by linarith [(hval z hz).1, (hval z' hz').1]
    rw [← (hval z hz).2, ← (hval z' hz').2, ea, eb, ec]
  · obtain ⟨u, hu, -, hzu⟩ := hstarU z hz
    exact (bary_spec hu (openFace_subset_convexHull u hzu)).1 c
  · exact (bary_spec he (openFace_subset_convexHull _ hy)).2.1 c
      (by simp [Ne.symm hac, Ne.symm hbc])

include hL in
/-- Every face lies in a triangle. -/
theorem exists_triangle_superset {s : Finset E} (hs : s ∈ L.faces) :
    ∃ t ∈ L.faces, s ⊆ t ∧ t.card = 3 := by
  obtain ⟨t, ht, hst⟩ := exists_facet_superset hL hs
  have hle := card_le_three h ht.1
  have hpos := (L.nonempty_of_mem_faces ht.1).card_pos
  obtain h3 | h2 | h1 : t.card = 3 ∨ t.card = 2 ∨ t.card = 1 := by omega
  · exact ⟨t, ht.1, hst, h3⟩
  · obtain ⟨u, hu⟩ := Finset.card_pos.1 (two_pos.trans_le (two_le_card_trianglesAt hL h ht.1 h2))
    obtain ⟨⟨hu', hu3⟩, htu⟩ := (mem_trianglesAt hL).1 hu
    exact ⟨u, hu', hst.trans htu, hu3⟩
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
    have hq : q ∈ openFace ({q} : Finset E) := by rw [openFace_singleton]; rfl
    obtain ⟨U, hU, hqU, hstar⟩ := exists_star_nhds hL ht.1 hq
    refine (false_of_halfPlane h (openFace_subset_space ht.1 hq) hU hqU (g := fun _ ↦ 0)
      continuousOn_const (fun z hz z' hz' _ ↦ ?_) (fun _ _ ↦ le_rfl) rfl).elim
    have : ∀ w ∈ L.space ∩ U, w = q := fun w hw ↦ by
      obtain ⟨u, hu, hsub, hwu⟩ := hstar w hw
      obtain rfl := ht.2 hu hsub
      rwa [openFace_singleton] at hwu
    rw [this z hz, this z' hz']

omit [DecidableEq E] in
include hL in
/-- The points of an open triangle are surface points. -/
theorem disc_of_mem_triangle {t : Finset E} (ht : t ∈ L.faces) (htc : t.card = 3)
    (hy : y ∈ openFace t) :
    IsSpinePointOfKind L.space disc ⟨y, openFace_subset_space ht hy⟩ := by
  have : T2Space L.space := h.2.2.1
  obtain ⟨π, hπ, Ω, hΩ, hΩt⟩ := exists_openFace_param (L.indep ht) (m := 2) htc
  obtain ⟨z₀, hz₀, rfl⟩ := hΩt.superset hy
  obtain ⟨r, hr⟩ := exists_affine_leftInverse π hπ
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz₀)
  obtain ⟨U, hU, hyU, hstar⟩ := exists_star_nhds hL ht hy
  have hΩ' : ∀ v : disc, z₀ + ε • planeCoords v.1 ∈ Ω := fun v ↦ hball (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    refine mul_le_of_le_one_right hε.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
    fin_cases i
    · exact v.2.2.1
    · exact v.2.2.2)
  let f : disc → L.space := fun v ↦ ⟨π (z₀ + ε • planeCoords v.1),
    openFace_subset_space ht (hΩt.subset ⟨_, hΩ' v, rfl⟩)⟩
  refine kind_of_map isConeModel_disc f ?_ (fun v w e ↦ ?_) ?_ ?_
  · refine Continuous.subtype_mk (π.continuous.comp (continuous_const.add
      (Continuous.const_smul (continuous_pi fun i ↦ ?_) ε))) _
    fin_cases i
    · exact (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
    · exact (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val
  · have := smul_right_injective _ hε.ne' (add_left_cancel (hπ (congrArg Subtype.val e)))
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · exact congrFun this 0
    · exact congrFun this 1
    · exact v.2.1.trans w.2.1.symm
  · refine Subtype.ext ?_
    have : planeCoords 0 = 0 := funext fun i ↦ by fin_cases i <;> rfl
    simp [f, this]
  · have hW : IsOpen (Subtype.val ⁻¹' (U ∩ r ⁻¹' ball z₀ ε) : Set L.space) :=
      ((hU.inter (isOpen_ball.preimage r.continuous))).preimage continuous_subtype_val
    refine mem_of_superset (hW.mem_nhds ⟨hyU, by simp [hr, hε]⟩) ?_
    rintro ⟨x, hx⟩ ⟨hxU, hxr⟩
    obtain ⟨u, hu, htu, hxu⟩ := hstar x ⟨hx, hxU⟩
    obtain rfl : t = u := Finset.eq_of_subset_of_card_le htu (htc ▸ card_le_three h hu)
    obtain ⟨z, hz, rfl⟩ := hΩt.superset hxu
    have hzr : z ∈ ball z₀ ε := by simpa [hr] using hxr
    have hd : (![(z 0 - z₀ 0) / ε, (z 1 - z₀ 1) / ε, 0] : Fin 3 → ℝ) ∈ disc := by
      have h1 := fun i ↦ (norm_le_pi_norm (z - z₀) i).trans
        (mem_ball_iff_norm.1 hzr).le
      refine ⟨rfl, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        rw [abs_div, abs_of_pos hε, div_le_one hε]
      exacts [h1 0, h1 1]
    refine ⟨⟨_, hd⟩, Subtype.ext (congrArg π ?_)⟩
    refine funext fun i ↦ ?_
    fin_cases i <;> simp [planeCoords, mul_div_cancel₀ _ hε.ne']

omit h in
include hL in
/-- Two triangles on an edge make a plane through each point between its ends. -/
theorem exists_wings {a b c c' : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hac' : a ≠ c')
    (hbc' : b ≠ c') (hcc' : c ≠ c') (ht : ({a, b, c} : Finset E) ∈ L.faces)
    (ht' : ({a, b, c'} : Finset E) ∈ L.faces) (hy : y ∈ openFace ({a, b} : Finset E)) :
    ∃ (Ω : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → E), IsOpen Ω ∧ 0 ∈ Ω ∧ Continuous f ∧
      InjOn f Ω ∧ f 0 = y ∧
      (∀ u ∈ Ω, f u ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) ∪
        convexHull ℝ (({a, b, c'} : Finset E) : Set E)) ∧
      ∀ W ∈ 𝓝 (0 : Fin 2 → ℝ), ∀ᶠ x in 𝓝[convexHull ℝ (({a, b, c} : Finset E) : Set E) ∪
        convexHull ℝ (({a, b, c'} : Finset E) : Set E)] y, x ∈ f '' W := by
  have he : ({a, b} : Finset E) ∈ L.faces := L.down_closed ht
    (Finset.insert_subset_insert a (by simp)) ⟨a, by simp⟩
  have hyh := openFace_subset_convexHull _ hy
  obtain ⟨hy1, hys⟩ := bary_spec_pair hab he hyh
  have hya := (bary_pos_iff he hy a).2 (by simp)
  have hyb := (bary_pos_iff he hy b).2 (by simp)
  let g : E → Fin 2 → ℝ := fun x ↦ ![bary L a x - bary L a y, bary L c x - bary L c' x]
  let f : (Fin 2 → ℝ) → E := fun u ↦ (bary L a y + u 0) • a + (bary L b y - u 0 - |u 1|) • b +
    max (u 1) 0 • c + max (-u 1) 0 • c'
  let Ω : Set (Fin 2 → ℝ) := {u | |u 0| + |u 1| < min (bary L a y) (bary L b y)}
  have hf : ∀ u ∈ Ω, (f u ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) ∪
      convexHull ℝ (({a, b, c'} : Finset E) : Set E)) ∧ g (f u) = u := by
    intro u (hu : |u 0| + |u 1| < min (bary L a y) (bary L b y))
    have h1 := min_le_left (bary L a y) (bary L b y)
    have h2 := min_le_right (bary L a y) (bary L b y)
    have h3 := abs_le.1 (le_refl |u 0|)
    have h4 := abs_nonneg (u 1)
    rcases le_total 0 (u 1) with hs | hs
    · obtain ⟨hm, ka, -, kc, k0⟩ := bary_mean_triple hab hac hbc ht
        (p := bary L a y + u 0) (q := bary L b y - u 0 - u 1) (r := u 1)
        (by linarith) (by rw [abs_of_nonneg hs] at hu; linarith) hs (by linarith)
      have e : f u = (bary L a y + u 0) • a + (bary L b y - u 0 - u 1) • b + u 1 • c := by
        simp [f, abs_of_nonneg hs, hs]
      refine ⟨Or.inl (e ▸ hm), funext fun i ↦ ?_⟩
      fin_cases i
      · simp [g, e, ka]
      · simp [g, e, kc, k0 c' hac'.symm hbc'.symm hcc'.symm]
    · obtain ⟨hm, ka, -, kc, k0⟩ := bary_mean_triple hab hac' hbc' ht'
        (p := bary L a y + u 0) (q := bary L b y - u 0 - -u 1) (r := -u 1)
        (by linarith) (by rw [abs_of_nonpos hs] at hu; linarith) (by linarith) (by linarith)
      have e : f u = (bary L a y + u 0) • a + (bary L b y - u 0 - -u 1) • b + -u 1 • c' := by
        simp [f, abs_of_nonpos hs, hs]
      refine ⟨Or.inr (e ▸ hm), funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
      · simp only [g, e, Matrix.cons_val_zero, ka]
        ring
      · simp only [g, e, Matrix.cons_val_one, Matrix.cons_val_zero, kc,
          k0 c hac.symm hbc.symm hcc']
        ring
  have hinv : ∀ x ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) ∪
      convexHull ℝ (({a, b, c'} : Finset E) : Set E), f (g x) = x := by
    rintro x (hx | hx)
    · obtain ⟨h1, hs⟩ := bary_spec_triple hab hac hbc ht subset_rfl hx
      obtain ⟨h0, hv, -, -⟩ := bary_spec ht hx
      have e : bary L c' x = 0 := hv c' (by simp [hac'.symm, hbc'.symm, hcc'.symm])
      conv_rhs => rw [← hs]
      simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, e, sub_zero,
        abs_of_nonneg (h0 c), max_eq_left (h0 c), max_eq_right (neg_nonpos.2 (h0 c)), zero_smul,
        add_zero]
      match_scalars <;> linarith
    · obtain ⟨h1, hs⟩ := bary_spec_triple hab hac' hbc' ht' subset_rfl hx
      obtain ⟨h0, hv, -, -⟩ := bary_spec ht' hx
      have e : bary L c x = 0 := hv c (by simp [hac.symm, hbc.symm, hcc'])
      conv_rhs => rw [← hs]
      simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, e, zero_sub, abs_neg, neg_neg,
        abs_of_nonneg (h0 c'), max_eq_left (h0 c'), max_eq_right (neg_nonpos.2 (h0 c')),
        zero_smul, add_zero]
      match_scalars <;> linarith
  have hsub : convexHull ℝ (({a, b, c} : Finset E) : Set E) ∪
      convexHull ℝ (({a, b, c'} : Finset E) : Set E) ⊆ L.space :=
    union_subset (L.convexHull_subset_space ht) (L.convexHull_subset_space ht')
  have hyv : ∀ v, v ≠ a → v ≠ b → bary L v y = 0 := fun v h h' ↦
    (bary_spec he hyh).2.1 v (by simp [h, h'])
  have hgy : g y = 0 := by
    funext i
    fin_cases i <;> simp [g, hyv c hac.symm hbc.symm, hyv c' hac'.symm hbc'.symm]
  refine ⟨Ω, f, isOpen_lt (by fun_prop) continuous_const, by simp [Ω, hya, hyb], by fun_prop,
    fun u hu v hv e ↦ by rw [← (hf u hu).2, e, (hf v hv).2], by simp [f, hys],
    fun u hu ↦ (hf u hu).1, fun W hW ↦ ?_⟩
  have hcont : ContinuousOn g (convexHull ℝ (({a, b, c} : Finset E) : Set E) ∪
      convexHull ℝ (({a, b, c'} : Finset E) : Set E)) := by
    refine continuousOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact ((continuousOn_bary hL a).mono hsub).sub continuousOn_const
    · exact ((continuousOn_bary hL c).mono hsub).sub ((continuousOn_bary hL c').mono hsub)
  have hmem : y ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) ∪
      convexHull ℝ (({a, b, c'} : Finset E) : Set E) :=
    Or.inl (convexHull_mono (Finset.coe_subset.2
      (Finset.insert_subset_insert a (by simp))) hyh)
  filter_upwards [self_mem_nhdsWithin, hcont y hmem (hgy.symm ▸ hW)] with x hx hxW
  exact ⟨g x, hxW, hinv x hx⟩

/-- The points between the ends of an edge in three or more triangles are not surface points. -/
theorem not_disc_of_mem_edge {e : Finset E} (he : e ∈ L.faces) (hc : e.card = 2)
    (hd : 2 < (trianglesAt hL e).card) (hy : y ∈ openFace e) :
    ¬ IsSpinePointOfKind L.space disc ⟨y, openFace_subset_space he hy⟩ := by
  have : T2Space L.space := h.2.2.1
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨t, t', t'', ht, ht', ht'', h12, h13, h23⟩ := Finset.two_lt_card_iff.1 hd
  obtain ⟨c, hac, hbc, rfl⟩ := exists_eq_triple hL hab ht
  obtain ⟨c', hac', hbc', rfl⟩ := exists_eq_triple hL hab ht'
  have hcc' : c ≠ c' := fun e ↦ h12 (by rw [e])
  obtain ⟨⟨htf, htc⟩, -⟩ := (mem_trianglesAt hL).1 ht
  obtain ⟨⟨htf', htc'⟩, -⟩ := (mem_trianglesAt hL).1 ht'
  obtain ⟨⟨hu, huc⟩, heu⟩ := (mem_trianglesAt hL).1 ht''
  obtain ⟨Ω, f, hΩ, h0, hfc, hfi, hf0, hfm, -⟩ :=
    exists_wings hL hab hac hbc hac' hbc' hcc' htf htf' hy
  have hsub : ∀ u ∈ Ω, f u ∈ L.space := fun u hu ↦
    union_subset (L.convexHull_subset_space htf) (L.convexHull_subset_space htf') (hfm u hu)
  classical
  let p : (Fin 2 → ℝ) → L.space := fun u ↦
    if hu : f u ∈ L.space then ⟨f u, hu⟩ else ⟨y, openFace_subset_space he hy⟩
  have hp : ∀ u ∈ Ω, (p u : E) = f u := fun u hu ↦ by simp [p, hsub u hu]
  have hpy : p 0 = ⟨y, openFace_subset_space he hy⟩ := Subtype.ext ((hp 0 h0).trans hf0)
  rw [← hpy]
  refine not_disc_of_plane hΩ ?_ (fun u hu v hv e ↦ hfi hu hv ?_) h0 fun hn ↦ ?_
  · exact IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 (hfc.continuousOn.congr hp)
  · rw [← hp u hu, ← hp v hv, e]
  · rw [hpy, mem_nhds_induced] at hn
    obtain ⟨V, hV, hVp⟩ := hn
    obtain ⟨V', hV', hVo, hyV⟩ := _root_.mem_nhds_iff.1 hV
    obtain ⟨z, hz, hzV⟩ := exists_mem_openFace_inter
      (convexHull_mono (Finset.coe_subset.2 heu) (openFace_subset_convexHull _ hy)) hVo hyV
    obtain ⟨u', hu', e'⟩ := hVp (show (⟨z, openFace_subset_space hu hz⟩ : L.space) ∈
      Subtype.val ⁻¹' V from hV' hzV)
    have hzf : f u' = z := (hp u' hu').symm.trans (congrArg Subtype.val e')
    rcases hzf ▸ hfm u' hu' with h' | h'
    · exact h13 (Finset.eq_of_subset_of_card_le (face_subset_of_mem hu htf hz h')
        (htc.le.trans huc.ge)).symm
    · exact h23 (Finset.eq_of_subset_of_card_le (face_subset_of_mem hu htf' hz h')
        (htc'.le.trans huc.ge)).symm

/-- The points between the ends of an edge in two triangles are surface points. -/
theorem disc_of_mem_edge {e : Finset E} (he : e ∈ L.faces) (hc : e.card = 2)
    (hd : (trianglesAt hL e).card = 2) (hy : y ∈ openFace e) :
    IsSpinePointOfKind L.space disc ⟨y, openFace_subset_space he hy⟩ := by
  have : T2Space L.space := h.2.2.1
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨t, t', h12, htt'⟩ := Finset.card_eq_two.1 hd
  have ht : t ∈ trianglesAt hL {a, b} := by simp [htt']
  have ht' : t' ∈ trianglesAt hL {a, b} := by simp [htt']
  obtain ⟨c, hac, hbc, rfl⟩ := exists_eq_triple hL hab ht
  obtain ⟨c', hac', hbc', rfl⟩ := exists_eq_triple hL hab ht'
  have hcc' : c ≠ c' := fun e ↦ h12 (by rw [e])
  obtain ⟨⟨htf, -⟩, hsub⟩ := (mem_trianglesAt hL).1 ht
  obtain ⟨⟨htf', -⟩, -⟩ := (mem_trianglesAt hL).1 ht'
  obtain ⟨Ω, f, hΩ, h0, hfc, hfi, hf0, hfm, hfn⟩ :=
    exists_wings hL hab hac hbc hac' hbc' hcc' htf htf' hy
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds h0)
  have hεΩ : ∀ v : disc, ε • planeCoords v.1 ∈ Ω := fun v ↦ hball (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
    refine mul_le_of_le_one_right hε.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
    fin_cases i
    · exact v.2.2.1
    · exact v.2.2.2)
  let F : disc → L.space := fun v ↦ ⟨f (ε • planeCoords v.1),
    union_subset (L.convexHull_subset_space htf) (L.convexHull_subset_space htf')
      (hfm _ (hεΩ v))⟩
  refine kind_of_map isConeModel_disc F ?_ (fun v w e ↦ ?_) ?_ ?_
  · refine Continuous.subtype_mk (hfc.comp
      (Continuous.const_smul (continuous_pi fun i ↦ ?_) ε)) _
    fin_cases i
    · exact (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
    · exact (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val
  · have := smul_right_injective _ hε.ne' (hfi (hεΩ v) (hεΩ w) (congrArg Subtype.val e))
    refine Subtype.ext (funext fun i ↦ ?_)
    fin_cases i
    · exact congrFun this 0
    · exact congrFun this 1
    · exact v.2.1.trans w.2.1.symm
  · refine Subtype.ext ?_
    have : planeCoords 0 = 0 := funext fun i ↦ by fin_cases i <;> rfl
    simp [F, this, hf0]
  · obtain ⟨U, hU, hyU, hstar⟩ := exists_star_nhds hL he hy
    have hev : ∀ᶠ x in 𝓝[L.space] y, x ∈ f '' closedBall 0 ε := by
      have hnear := eventually_nhdsWithin_iff.1 (hfn _ (closedBall_mem_nhds 0 hε))
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hnear, hU.mem_nhds hyU] with x hx hxU hxQ
      obtain ⟨u, hu, hsu, hxu⟩ := hstar x ⟨hxQ, hxU⟩
      refine hx ?_
      rcases eq_or_ne u {a, b} with rfl | hne
      · exact Or.inl (convexHull_mono (Finset.coe_subset.2 hsub)
          (openFace_subset_convexHull _ hxu))
      · have hlt := Finset.card_lt_card (hsu.ssubset_of_ne hne.symm)
        have hu' : u ∈ trianglesAt hL {a, b} :=
          (mem_trianglesAt hL).2 ⟨⟨hu, by have := card_le_three h hu; omega⟩, hsu⟩
        simp only [htt', Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with rfl | rfl
        · exact Or.inl (openFace_subset_convexHull _ hxu)
        · exact Or.inr (openFace_subset_convexHull _ hxu)
    have : ∀ᶠ x : L.space in 𝓝 ⟨y, openFace_subset_space he hy⟩,
        (x : E) ∈ f '' closedBall 0 ε := by
      rw [nhdsWithin_eq_map_subtype_coe (openFace_subset_space he hy), eventually_map] at hev
      exact hev
    refine mem_of_superset this fun x ⟨w, hw, hwx⟩ ↦ ?_
    have h1 : ∀ i, |w i| ≤ ε := fun i ↦ (norm_le_pi_norm w i).trans (mem_closedBall_zero_iff.1 hw)
    have hd : (![w 0 / ε, w 1 / ε, 0] : Fin 3 → ℝ) ∈ disc := by
      refine ⟨rfl, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        rw [abs_div, abs_of_pos hε, div_le_one hε]
      exacts [h1 0, h1 1]
    refine ⟨⟨_, hd⟩, Subtype.ext ((congrArg f ?_).trans hwx)⟩
    refine funext fun i ↦ ?_
    fin_cases i <;> simp [planeCoords, mul_div_cancel₀ _ hε.ne']

omit h [FiniteDimensional ℝ E] in
/-- Beyond a point of an edge towards one end. -/
theorem mem_openSegment_of_lt {a b : E} (hab : a ≠ b) (he : ({a, b} : Finset E) ∈ L.faces)
    (hy : y ∈ openFace ({a, b} : Finset E)) (hx : x ∈ openFace ({a, b} : Finset E))
    (hlt : bary L a y < bary L a x) : x ∈ openSegment ℝ y a := by
  obtain ⟨hy1, hys⟩ := bary_spec_pair hab he (openFace_subset_convexHull _ hy)
  obtain ⟨hx1, hxs⟩ := bary_spec_pair hab he (openFace_subset_convexHull _ hx)
  have hxb := (bary_pos_iff he hx b).2 (by simp)
  have hya : bary L a y < 1 := by linarith
  set q := (bary L a x - bary L a y) / (1 - bary L a y) with hq
  have hmul : q * (1 - bary L a y) = bary L a x - bary L a y :=
    div_mul_cancel₀ _ (sub_ne_zero.2 hya.ne')
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨1 - q, q, by linarith, hq0, by ring, ?_⟩
  calc (1 - q) • y + q • a
      = (1 - q) • (bary L a y • a + bary L b y • b) + q • a := by rw [hys]
    _ = bary L a x • a + bary L b x • b := by
      rw [show bary L b x = (1 - q) * bary L b y by
        rw [show bary L b y = 1 - bary L a y by linarith,
          show bary L b x = 1 - bary L a x by linarith]
        linear_combination hmul,
        show bary L a x = (1 - q) * bary L a y + q by linear_combination -hmul]
      module
    _ = x := hxs

/-- An edge lies in two triangles and carries surface points, or in three and carries triple
points. -/
theorem edge_kinds {e : Finset E} (he : e ∈ L.faces) (hc : e.card = 2) (hy : y ∈ openFace e) :
    ((trianglesAt hL e).card = 2 ∧
        IsSpinePointOfKind L.space disc ⟨y, openFace_subset_space he hy⟩) ∨
      ((trianglesAt hL e).card = 3 ∧
        IsSpinePointOfKind L.space tripleLine ⟨y, openFace_subset_space he hy⟩) := by
  rcases (two_le_card_trianglesAt hL h he hc).eq_or_lt with hd | hd
  · exact Or.inl ⟨hd.symm, disc_of_mem_edge hL h he hc hd.symm hy⟩
  refine Or.inr ?_
  have hnd := fun z hz ↦ not_disc_of_mem_edge (y := z) hL h he hc hd hz
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨U, hU, hyU, hstar⟩ := exists_star_nhds hL he hy
  have hyh := openFace_subset_convexHull _ hy
  have ha : a ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  let P : Bool → Set E := fun i ↦ openSegment ℝ y (if i then a else b)
  have hP : ∀ i x, x ∈ P i → x ∈ openFace ({a, b} : Finset E) ∧
      (if i then bary L a y < bary L a x else bary L a x < bary L a y) := by
    rintro i x ⟨p, q, hp, hq, hpq, rfl⟩
    have hend : (if i then a else b) ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := by
      split_ifs <;> assumption
    refine ⟨?_, ?_⟩
    · rw [show q = 1 - p by linarith, add_comm]
      exact combo_mem_openFace hend hy hp (by linarith)
    · have hy1 := (bary_spec_pair hab he hyh).1
      have hyb := (bary_pos_iff he hy b).2 (by simp)
      have hya := (bary_pos_iff he hy a).2 (by simp)
      have hval := bary_combination he hyh hend hp.le hq.le hpq a
      rw [hval]
      have hself : bary L a a = 1 ∧ bary L a b = 0 := by
        constructor
        · have := bary_eq he (w := fun z ↦ if z = a then 1 else 0)
            (fun z _ ↦ by split_ifs <;> norm_num) (by simp) a
          simpa [Finset.sum_pair hab, hab.symm] using this
        · have := bary_eq he (w := fun z ↦ if z = b then 1 else 0)
            (fun z _ ↦ by split_ifs <;> norm_num) (by simp) a
          simpa [Finset.sum_pair hab, hab] using this
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte, hself.2]
        nlinarith
      · simp only [↓reduceIte, hself.1]
        nlinarith
  have hcases : ∀ x ∈ openFace ({a, b} : Finset E), x ≠ y →
      (bary L a y < bary L a x ∧ x ∈ P true) ∨ (bary L a x < bary L a y ∧ x ∈ P false) := by
    intro x hx hne
    obtain ⟨hy1, hys⟩ := bary_spec_pair hab he hyh
    obtain ⟨hx1, hxs⟩ := bary_spec_pair hab he (openFace_subset_convexHull _ hx)
    rcases lt_trichotomy (bary L a y) (bary L a x) with hlt | heq | hlt
    · exact Or.inl ⟨hlt, by simpa [P] using mem_openSegment_of_lt hab he hy hx hlt⟩
    · refine absurd ?_ hne
      rw [← hxs, ← hys, heq, show bary L b x = bary L b y by linarith]
    · refine Or.inr ⟨hlt, ?_⟩
      have hswap := mem_openSegment_of_lt hab.symm (Finset.pair_comm a b ▸ he)
        (Finset.pair_comm a b ▸ hy) (Finset.pair_comm a b ▸ hx) (by linarith)
      simpa [P] using hswap
  have hT : ∀ t : trianglesAt hL {a, b}, t.1 ∈ L.faces ∧ t.1.card = 3 ∧ {a, b} ⊆ t.1 := fun t ↦
    ⟨((mem_trianglesAt hL).1 t.2).1.1, ((mem_trianglesAt hL).1 t.2).1.2,
      ((mem_trianglesAt hL).1 t.2).2⟩
  have hmiss : ∀ (t : trianglesAt hL {a, b}) x, x ∈ openFace t.1 →
      x ∉ openFace ({a, b} : Finset E) := fun t x hx hx' ↦ by
    have := congrArg Finset.card (face_eq_of_mem_openFace (hT t).1 he hx hx')
    rw [(hT t).2.1, hc] at this
    omega
  have hstrata : IsStrata L.space y U P (fun t : trianglesAt hL {a, b} ↦ openFace t.1)
      (fun _ _ ↦ True) (fun _ ↦ True) (notDiscIn L.space) :=
    { isOpen := hU
      mem := ⟨openFace_subset_space he hy, hyU⟩
      cover := fun x hx hne ↦ by
        obtain ⟨u, hu, hsu, hxu⟩ := hstar x hx
        rcases eq_or_ne u {a, b} with rfl | hne'
        · exact Or.inl ((hcases x hxu hne).elim (fun h ↦ ⟨true, h.2⟩) fun h ↦ ⟨false, h.2⟩)
        · have hlt := Finset.card_lt_card (hsu.ssubset_of_ne hne'.symm)
          exact Or.inr ⟨⟨u, (mem_trianglesAt hL).2
            ⟨⟨hu, by have := card_le_three h hu; omega⟩, hsu⟩⟩, hxu⟩
      line_subset := fun i x hx ↦ ⟨openFace_subset_space he (hP i x hx).1, fun e ↦ by
        have := (hP i x hx).2
        rw [mem_singleton_iff.1 e] at this
        cases i <;> simp at this⟩
      sheet_subset := fun t x hx ↦ ⟨openFace_subset_space (hT t).1 hx,
        fun e ↦ hmiss t x hx (mem_singleton_iff.1 e ▸ hy)⟩
      line_inj := fun i i' x hx hx' ↦ by
        have h1 := (hP i x hx).2
        have h2 := (hP i' x hx').2
        cases i <;> cases i' <;> simp at h1 h2 ⊢ <;> linarith
      sheet_inj := fun t t' x hx hx' ↦
        Subtype.ext (face_eq_of_mem_openFace (hT t).1 (hT t').1 hx hx')
      line_notMem_sheet := fun i t x hx hx' ↦ hmiss t x hx' (hP i x hx).1
      isConnected_line := fun i r hr ↦ isConnected_inter_ball (convex_openSegment _ _)
        (segment_subset_closure_openSegment (left_mem_segment ℝ _ _)) hr
      isConnected_sheet := fun t r hr ↦ isConnected_inter_ball (convex_openFace _)
        (mem_closure_iff.2 fun V hV hyV ↦ by
          obtain ⟨z, hz, hzV⟩ := exists_mem_openFace_inter
            (convexHull_mono (Finset.coe_subset.2 (hT t).2.2) hyh) hV hyV
          exact ⟨z, hzV, hz⟩) hr
      sheet_nhds := fun t x hx ↦ by
        obtain ⟨V, hV, hxV, hVstar⟩ := exists_star_nhds hL (hT t).1 hx
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)]
          with z hz hzV
        obtain ⟨u, hu, htu, hzu⟩ := hVstar z ⟨hz, hzV⟩
        rwa [← Finset.eq_of_subset_of_card_le htu ((card_le_three h hu).trans (hT t).2.1.ge)]
          at hzu
      line_nhds := fun i x hx ↦ by
        obtain ⟨hxe, hxi⟩ := hP i x hx
        obtain ⟨V, hV, hxV, hVstar⟩ := exists_star_nhds hL he hxe
        have hcont := (continuousOn_bary hL a) x (openFace_subset_space he hxe)
        have hside : ∀ᶠ z in 𝓝[L.space] x,
            if i then bary L a y < bary L a z else bary L a z < bary L a y := by
          cases i
          · exact hcont (Iio_mem_nhds (by simpa using hxi))
          · exact hcont (Ioi_mem_nhds (by simpa using hxi))
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), hside]
          with z hz hzV hzi
        obtain ⟨u, hu, hsu, hzu⟩ := hVstar z ⟨hz, hzV⟩
        rcases eq_or_ne u {a, b} with rfl | hne'
        · refine Or.inl ?_
          have hzy : z ≠ y := fun e ↦ by rw [e] at hzi; cases i <;> simp at hzi
          rcases hcases z hzu hzy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases i <;> simp at hzi
          · linarith
          · exact h2
          · exact h2
          · linarith
        · have hlt := Finset.card_lt_card (hsu.ssubset_of_ne hne'.symm)
          exact Or.inr ⟨⟨u, (mem_trianglesAt hL).2
            ⟨⟨hu, by have := card_le_three h hu; omega⟩, hsu⟩⟩, trivial, hzu⟩
      line_closure := fun i t _ x hx ↦ mem_closure_iff.2 fun V hV hxV ↦ by
        obtain ⟨z, hz, hzV⟩ := exists_mem_openFace_inter (convexHull_mono
          (Finset.coe_subset.2 (hT t).2.2) (openFace_subset_convexHull _ (hP i x hx).1)) hV hxV
        exact ⟨z, hzV, hz⟩
      marked_line := fun i x hx ↦ iff_of_true ⟨_, hnd x (hP i x hx).1⟩ trivial
      not_marked_sheet := fun t x hx hm ↦
        hm.2 (disc_of_mem_triangle hL h (hT t).1 (hT t).2.1 hx) }
  rcases h.2.2.2 ⟨y, openFace_subset_space he hy⟩ with hk | hk | hk
  · exact absurd hk (hnd y hy)
  · obtain ⟨V, V', φ, ψ, hg⟩ := exists_isGerm_of_kind TetrahedralCone.isConeModel_tripleLine
      TetrahedralCone.tripleLine_eq hk
    obtain ⟨g, f, hf, hker, -⟩ := hstrata.exists_correspondence
      (fun i hi ↦ absurd trivial hi) isStrata_tripleSpace hg
    refine ⟨?_, hk⟩
    have hinj : Function.Injective f := fun t t' e ↦ by
      induction (hker t t').1 e with
      | refl => rfl
      | tail _ hab' _ =>
        obtain ⟨i, hi, -⟩ := hab'
        exact absurd trivial hi
    have := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hf⟩)
    simpa using this
  · obtain ⟨V, V', φ, ψ, hg⟩ := exists_isGerm_of_kind TetrahedralCone.isConeModel_vertexCone
      TetrahedralCone.vertexCone_eq hk
    obtain ⟨g, -⟩ := hstrata.exists_correspondence (fun i hi ↦ absurd trivial hi) isStrata_cone hg
    have := Nat.card_congr g
    simp [Nat.card_eq_fintype_card] at this

end Canon.GluingSpines
