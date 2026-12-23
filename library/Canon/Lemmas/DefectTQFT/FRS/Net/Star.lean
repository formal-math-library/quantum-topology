/-
Stars of smooth rays in the discs of a surface.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc
import Canon.Lemmas.DefectTQFT.FRS.Net.Ray

/-!
# Stars and nets

A subset of a surface is a star in a disc when its part in the disc is the apex with finitely many
smooth rays, the angles being distinct modulo `2π` at every radius. A net is a closed set that
contains the boundary and is a star in some disc around each of its points: a finite graph with
smooth edges and pairwise distinct directions at every vertex.

## Main definitions

* `DefectTQFT.Net.IsStar G D θ`, `DefectTQFT.Net.HasStar G x`, `DefectTQFT.Net.IsNet G`.

## Main results

* `DefectTQFT.Net.IsStar.exists_sector`: the sectors of a star.
* `DefectTQFT.Net.exists_star_of_curves`: curves leaving a point in distinct directions form a
  star.
* `DefectTQFT.Net.IsStar.exists_star_in`: a star is one in the small discs of any chart.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

/-- Rays of radius `R`, cut at a smaller radius. -/
theorem rays_inter_closedBall {n : ℕ} (c : Plane) (θ : Fin n → ℝ → ℝ) {r R : ℝ} (hr : 0 ≤ r)
    (hR : r ≤ R) : rays c θ R ∩ closedBall c r = rays c θ r := by
  ext z
  simp only [rays, mem_inter_iff, mem_insert_iff, mem_iUnion, mem_image, mem_closedBall]
  constructor
  · rintro ⟨rfl | ⟨j, ρ, hρ, rfl⟩, hd⟩
    · exact Or.inl rfl
    · rw [dist_polar, abs_of_nonneg hρ.1] at hd
      exact Or.inr ⟨j, ρ, ⟨hρ.1, hd⟩, rfl⟩
  · rintro (rfl | ⟨j, ρ, hρ, rfl⟩)
    · exact ⟨Or.inl rfl, by simpa using hr⟩
    · exact ⟨Or.inr ⟨j, ρ, ⟨hρ.1, hρ.2.trans hR⟩, rfl⟩,
        by rw [dist_polar, abs_of_nonneg hρ.1]; exact hρ.2⟩

/-- Rays lie in the closed disc of their length. -/
theorem rays_subset_closedBall {n : ℕ} (c : Plane) (θ : Fin n → ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    rays c θ R ⊆ closedBall c R := by
  rw [← rays_inter_closedBall c θ hR le_rfl]
  exact inter_subset_right

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The part of `G` in the disc is a star of smooth rays with apex at the centre. -/
structure IsStar {n : ℕ} (G : Set X) (D : Disc X) (θ : Fin n → ℝ → ℝ) : Prop where
  pos : 0 < n
  continuous : ∀ j, Continuous (θ j)
  smooth : ∀ j, ContDiffOn ℝ ∞ (θ j) (Icc 0 D.radius)
  separated : Separated θ D.radius
  image_eq : D.coord '' (G ∩ D.carrier) = rays D.centre θ D.radius

/-- `G` is a star in some disc around the point. -/
def HasStar (G : Set X) (x : X) : Prop :=
  ∃ (D : Disc X) (n : ℕ) (θ : Fin n → ℝ → ℝ), D.centrePt = x ∧ IsStar G D θ

/-- A net: closed, containing the boundary, a star around each of its points. -/
structure IsNet (G : Set X) : Prop where
  isClosed : IsClosed G
  boundary_subset : (𝓡∂ 2).boundary X ⊆ G
  hasStar : ∀ x ∈ G, HasStar G x

namespace IsStar

variable {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ} (h : IsStar G D θ)
include h

/-- Points of the disc lie in `G` exactly when their coordinates are on the rays. -/
theorem mem_iff {x : X} (hx : x ∈ D.carrier) :
    x ∈ G ↔ D.coord x ∈ rays D.centre θ D.radius := by
  rw [← h.image_eq]
  refine ⟨fun hG => mem_image_of_mem _ ⟨hG, hx⟩, ?_⟩
  rintro ⟨y, hy, he⟩
  have : y = x := D.coord.injOn (by rw [D.coord_source]; exact hy.2.1)
    (by rw [D.coord_source]; exact hx.1) he
  exact this ▸ hy.1

/-- The rays lie in the half plane. -/
theorem rays_subset_upper : rays D.centre θ D.radius ⊆ upper := by
  rw [← h.image_eq]
  rintro _ ⟨x, hx, rfl⟩
  exact D.coord_nonneg hx.2.1

/-- The centre is in `G`. -/
theorem centrePt_mem : D.centrePt ∈ G := by
  rw [h.mem_iff (D.openPart_subset_carrier D.centrePt_mem_openPart), D.coord_centrePt]
  exact mem_insert _ _

/-- A star is a star in every smaller concentric disc. -/
theorem shrink {r : ℝ} (hr : 0 < r) (hle : r ≤ D.radius) : IsStar G (D.shrink r hr hle) θ where
  pos := h.pos
  continuous := h.continuous
  smooth j := (h.smooth j).mono (Icc_subset_Icc_right hle)
  separated := h.separated.mono hle
  image_eq := by
    show D.coord '' (G ∩ (D.shrink r hr hle).carrier) = rays D.centre θ r
    rw [← rays_inter_closedBall _ _ hr.le hle, ← h.image_eq]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ ⟨hx.1, D.carrier_shrink_subset hr hle hx.2⟩, hx.2.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx.1, hx.2.1, hz⟩, rfl⟩

/-- The part of `G` in the disc, as the image of the rays. -/
theorem inter_carrier_eq :
    G ∩ D.carrier = D.coord.symm '' rays D.centre θ D.radius := by
  rw [← h.image_eq, image_image]
  refine ((image_congr fun x hx => ?_).trans (image_id' _)).symm
  exact D.coord.left_inv (by rw [D.coord_source]; exact hx.2.1)

/-- The part of `G` in the disc is connected. -/
theorem isConnected_inter_carrier : IsConnected (G ∩ D.carrier) := by
  rw [h.inter_carrier_eq]
  exact (isConnected_rays h.continuous D.radius_pos.le).image _ (D.continuousOn_coord_symm.mono
    (subset_inter (rays_subset_closedBall _ _ D.radius_pos.le) h.rays_subset_upper))

/-- On the circle of the disc `G` has finitely many points. -/
theorem finite_inter_rim : (G ∩ D.rim).Finite := by
  refine ((finite_range fun j => polar D.centre D.radius (θ j D.radius)).image
    D.coord.symm).subset ?_
  rintro x ⟨hG, hx⟩
  have hc := (h.mem_iff (D.rim_subset_carrier hx)).1 hG
  refine ⟨D.coord x, ?_, D.coord.left_inv (by rw [D.coord_source]; exact hx.1)⟩
  simp only [rays, mem_insert_iff, mem_iUnion, mem_image] at hc
  rcases hc with hc | ⟨j, ρ, hρ, hc⟩
  · have := mem_sphere.1 hx.2
    rw [hc, dist_self] at this
    exact absurd this D.radius_pos.ne
  · have := mem_sphere.1 hx.2
    rw [← hc, dist_polar, abs_of_nonneg hρ.1] at this
    exact ⟨j, by simp only [← hc, this]⟩

/-- The component of a point of the open disc off the star is the part over the component of its
coordinates, which lies in the half plane. -/
theorem connectedComponentIn_eq [T2Space X] (hG : (𝓡∂ 2).boundary X ⊆ G) {y : X}
    (hy : y ∈ D.openPart \ G) :
    D.coord y ∈ ball D.centre D.radius \ rays D.centre θ D.radius ∧
    connectedComponentIn (ball D.centre D.radius \ rays D.centre θ D.radius) (D.coord y) ⊆ upper ∧
    connectedComponentIn (D.openPart \ G) y = D.openPart ∩ D.coord ⁻¹'
      connectedComponentIn (ball D.centre D.radius \ rays D.centre θ D.radius) (D.coord y) := by
  set S := connectedComponentIn (D.openPart \ G) y with hS
  have hy' : D.coord y ∈ ball D.centre D.radius \ rays D.centre θ D.radius :=
    ⟨hy.1.2, fun hc => hy.2 ((h.mem_iff (D.openPart_subset_carrier hy.1)).2 hc)⟩
  set S' := connectedComponentIn (ball D.centre D.radius \ rays D.centre θ D.radius) (D.coord y)
    with hS'
  have hS'sub : S' ⊆ ball D.centre D.radius \ rays D.centre θ D.radius :=
    connectedComponentIn_subset _ _
  -- the component of the plane stays in the half plane
  have hline : ∀ z ∈ ball D.centre D.radius, z 0 = 0 → z ∈ rays D.centre θ D.radius := by
    intro z hz hz0
    have hzu : z ∈ upper := hz0.ge
    have ht := D.mem_target (ball_subset_closedBall hz) hzu
    have hsrc : D.coord.symm z ∈ D.chart.source := D.coord_source ▸ D.coord.map_target ht
    have hcar : D.coord.symm z ∈ D.carrier :=
      ⟨hsrc, by rw [mem_preimage, D.coord.right_inv ht]; exact ball_subset_closedBall hz⟩
    have hb : D.coord.symm z ∈ G := hG ((isBoundaryPoint_iff_zero D.chart hsrc).2 (by
      rw [show D.chart.extend (𝓡∂ 2) (D.coord.symm z) = z from D.coord.right_inv ht]
      exact hz0))
    have := (h.mem_iff hcar).1 hb
    rwa [D.coord.right_inv ht] at this
  have hupper : S' ⊆ {z | 0 < z 0} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_const (by fun_prop)) (isOpen_lt (f := fun z : Plane => z 0)
        (by fun_prop) continuous_const)
      (disjoint_left.2 fun z (hz : 0 < z 0) (hz' : z 0 < 0) => lt_asymm hz hz')
      (fun z hz => ?_) ⟨D.coord y, mem_connectedComponentIn hy', ?_⟩
    · rcases lt_trichotomy (z 0) 0 with hlt | heq | hgt
      · exact Or.inr hlt
      · exact absurd (hline z (hS'sub hz).1 heq) (hS'sub hz).2
      · exact Or.inl hgt
    · exact lt_of_le_of_ne (D.coord_nonneg hy.1.1) fun he => hy'.2 (hline _ hy'.1 he.symm)
  have hS'up : S' ⊆ upper := fun z hz => show 0 ≤ z 0 from le_of_lt (hupper hz)
  have hcl' : closure S' ⊆ closedBall D.centre D.radius ∩ upper :=
    closure_minimal (subset_inter (fun z hz => ball_subset_closedBall (hS'sub hz).1) hS'up)
      (isClosed_closedBall.inter isClosed_upper)
  -- the component in the surface is the part over the component of the plane
  refine ⟨hy', hS'up, ?_⟩
  refine Subset.antisymm (subset_inter ((connectedComponentIn_subset _ _).trans sdiff_subset)
    (image_subset_iff.1 ?_)) ?_
  · refine (isPreconnected_connectedComponentIn.image _ (D.continuousOn_coord.mono
      (((connectedComponentIn_subset _ _).trans sdiff_subset).trans
        D.openPart_subset_carrier))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hy)) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' := connectedComponentIn_subset _ _ hx
    exact ⟨hx'.1.2, fun hc => hx'.2 ((h.mem_iff (D.openPart_subset_carrier hx'.1)).2 hc)⟩
  · have hconn : IsPreconnected (D.coord.symm '' S') :=
      isPreconnected_connectedComponentIn.image _
        (D.continuousOn_coord_symm.mono (subset_closure.trans hcl'))
    have hsub : D.coord.symm '' S' ⊆ D.openPart \ G := by
      rintro _ ⟨z, hz, rfl⟩
      have ht := D.mem_target (ball_subset_closedBall (hS'sub hz).1) (hS'up hz)
      have hop : D.coord.symm z ∈ D.openPart :=
        ⟨D.coord_source ▸ D.coord.map_target ht,
          by rw [mem_preimage, D.coord.right_inv ht]; exact (hS'sub hz).1⟩
      refine ⟨hop, fun hGz => (hS'sub hz).2 ?_⟩
      have := (h.mem_iff (D.openPart_subset_carrier hop)).1 hGz
      rwa [D.coord.right_inv ht] at this
    rintro x ⟨hxo, hxS⟩
    refine hconn.subset_connectedComponentIn ⟨D.coord y, mem_connectedComponentIn hy',
      D.coord.left_inv (by rw [D.coord_source]; exact hy.1.1)⟩ hsub ⟨D.coord x, hxS, ?_⟩
    exact D.coord.left_inv (by rw [D.coord_source]; exact hxo.1)

/-- **Sectors.** The component `S` of a point of the open disc off `G` is open, the centre is
adherent to it, and there is a connected part `k` of the circle, off `G` and adherent to `S`,
with `closure S ⊆ S ∪ G ∪ k`. -/
theorem exists_sector [T2Space X] (hG : (𝓡∂ 2).boundary X ⊆ G) {y : X}
    (hy : y ∈ D.openPart \ G) :
    IsOpen (connectedComponentIn (D.openPart \ G) y) ∧
    D.centrePt ∈ closure (connectedComponentIn (D.openPart \ G) y) ∧
    ∃ k : Set X, IsConnected k ∧ k ⊆ D.rim \ G ∧
      k ⊆ closure (connectedComponentIn (D.openPart \ G) y) ∧
      closure (connectedComponentIn (D.openPart \ G) y) ⊆
        connectedComponentIn (D.openPart \ G) y ∪ G ∪ k := by
  obtain ⟨hy', hS'up, hSeq⟩ := h.connectedComponentIn_eq hG hy
  set S := connectedComponentIn (D.openPart \ G) y with hS
  set S' := connectedComponentIn (ball D.centre D.radius \ rays D.centre θ D.radius) (D.coord y)
    with hS'
  have hS'sub : S' ⊆ ball D.centre D.radius \ rays D.centre θ D.radius :=
    connectedComponentIn_subset _ _
  have hcl' : closure S' ⊆ closedBall D.centre D.radius ∩ upper :=
    closure_minimal (subset_inter (fun z hz => ball_subset_closedBall (hS'sub hz).1) hS'up)
      (isClosed_closedBall.inter isClosed_upper)
  have hopen' : IsOpen S' :=
    (isOpen_ball.sdiff (isClosed_rays h.continuous)).connectedComponentIn
  have hopen : IsOpen S := by
    rw [hSeq]
    exact (D.continuousOn_coord.mono D.openPart_subset_carrier).isOpen_inter_preimage
      D.isOpen_openPart hopen'
  -- closures correspond
  have hclS : ∀ z ∈ closure S', D.coord.symm z ∈ closure S := by
    intro z hz
    refine (((D.continuousOn_coord_symm.mono hcl') z hz).mono subset_closure).mem_closure hz ?_
    intro w hw
    have ht := D.mem_target (ball_subset_closedBall (hS'sub hw).1) (hS'up hw)
    rw [hSeq]
    refine ⟨⟨D.coord_source ▸ D.coord.map_target ht, ?_⟩, ?_⟩ <;>
      simp only [mem_preimage, D.coord.right_inv ht]
    exacts [(hS'sub hw).1, hw]
  obtain ⟨k', hk'c, hk'sub, hk'cl, hcen, hfr⟩ :=
    exists_sectorArc h.continuous h.separated h.pos hy'
  refine ⟨hopen, hclS _ hcen, D.coord.symm '' k', hk'c.image _
    (D.continuousOn_coord_symm.mono fun z hz => hcl' (hk'cl hz)), ?_, ?_, fun x hx => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hzu := hcl' (hk'cl hz)
    have ht := D.mem_target hzu.1 hzu.2
    have hrim : D.coord.symm z ∈ D.rim :=
      ⟨D.coord_source ▸ D.coord.map_target ht,
        by rw [mem_preimage, D.coord.right_inv ht]; exact (hk'sub hz).1⟩
    refine ⟨hrim, fun hGz => (hk'sub hz).2 ?_⟩
    have := (h.mem_iff (D.rim_subset_carrier hrim)).1 hGz
    rwa [D.coord.right_inv ht] at this
  · rintro _ ⟨z, hz, rfl⟩
    exact hclS z (hk'cl hz)
  · have hSsub : S ⊆ D.carrier := hSeq ▸ inter_subset_left.trans D.openPart_subset_carrier
    have hxc : x ∈ D.carrier := closure_minimal hSsub D.isClosed_carrier hx
    have hcx : D.coord x ∈ closure S' :=
      ((D.continuousOn_coord x hxc).mono hSsub).mem_closure hx fun w hw =>
        (hSeq ▸ hw : w ∈ D.openPart ∩ D.coord ⁻¹' S').2
    have hxs : D.coord.symm (D.coord x) = x :=
      D.coord.left_inv (by rw [D.coord_source]; exact hxc.1)
    by_cases hin : D.coord x ∈ S'
    · exact Or.inl (Or.inl (hSeq ▸ ⟨⟨hxc.1, (hS'sub hin).1⟩, hin⟩))
    · rcases hfr (by rw [hopen'.frontier_eq]; exact ⟨hcx, hin⟩) with hr | hk
      · exact Or.inl (Or.inr ((h.mem_iff hxc).2 hr))
      · exact Or.inr ⟨D.coord x, hk, hxs⟩

end IsStar

/-- **Curves leaving a point in distinct directions form a star.** If near the centre of `D` the
set `G` consists of finitely many curves, smooth up to their starting point at the centre, with
nonzero velocities there in distinct directions and not returning to it, then `G` is a star in
every small disc with this centre and chart, its rays starting along the velocities. -/
theorem exists_star_of_curves (D : Disc X) {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w)
    {γ : Fin n → ℝ → Plane} (h0 : ∀ j, γ j 0 = D.centre)
    (hs : ∀ j, ContDiffOn ℝ ∞ (γ j) (Icc 0 w))
    (hv : ∀ j, derivWithin (γ j) (Icc 0 w) 0 ≠ 0)
    (hdir : ∀ j i, ∀ c > (0 : ℝ),
      derivWithin (γ j) (Icc 0 w) 0 = c • derivWithin (γ i) (Icc 0 w) 0 → j = i)
    (hne : ∀ j, ∀ t ∈ Ioc 0 w, γ j t ≠ D.centre)
    (hupper : ∀ j, ∀ t ∈ Icc 0 w, γ j t ∈ upper)
    {G U : Set X} (hU : U ∈ 𝓝 D.centrePt)
    (hG : ∀ y ∈ U ∩ D.carrier, y ∈ G ↔ ∃ j, ∃ t ∈ Icc 0 w, D.coord y = γ j t) :
    ∃ (θ : Fin n → ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ r₀ ≤ D.radius ∧
      (∀ j, ‖derivWithin (γ j) (Icc 0 w) 0‖ • dir (θ j 0) = derivWithin (γ j) (Icc 0 w) 0) ∧
      ∀ r (hr : 0 < r) (hle : r ≤ D.radius), r ≤ r₀ → IsStar G (D.shrink r hr hle) θ := by
  classical
  choose θ τ δ R hR hδ hδw hθc hθs hτc hτ0 hθ0 hmono hδR hτ hτinv using
    fun j => exists_ray_of_curve hw (hs j) (hv j)
  -- the directions stay distinct near the apex
  have hsep : ∀ᶠ ρ in 𝓝 (0 : ℝ), Function.Injective fun j => dir (θ j ρ) := by
    have : ∀ p : Fin n × Fin n, p.1 ≠ p.2 →
        ∀ᶠ ρ in 𝓝 (0 : ℝ), dir (θ p.1 ρ) ≠ dir (θ p.2 ρ) := by
      rintro ⟨j, i⟩ hji
      refine (((continuous_dir.comp (hθc j)).sub (continuous_dir.comp (hθc i))).continuousAt
        |>.eventually_ne (y := 0) ?_).mono fun ρ hρ => sub_ne_zero.1 hρ
      intro he
      replace he := sub_eq_zero.1 he
      refine hji (hdir j i (‖derivWithin (γ j) (Icc 0 w) 0‖ / ‖derivWithin (γ i) (Icc 0 w) 0‖)
        (div_pos (norm_pos_iff.2 (hv j)) (norm_pos_iff.2 (hv i))) ?_)
      calc derivWithin (γ j) (Icc 0 w) 0
          = ‖derivWithin (γ j) (Icc 0 w) 0‖ • dir (θ i 0) := by
            rw [← show dir (θ j 0) = dir (θ i 0) from he, hθ0 j]
        _ = (‖derivWithin (γ j) (Icc 0 w) 0‖ / ‖derivWithin (γ i) (Icc 0 w) 0‖) •
              (‖derivWithin (γ i) (Icc 0 w) 0‖ • dir (θ i 0)) := by
            rw [smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hv i))]
        _ = _ := by rw [hθ0 i]
    filter_upwards [eventually_all.2 fun p => eventually_all.2 (this p)] with ρ hρ j i he
    by_contra hji
    exact hρ (j, i) hji he
  obtain ⟨ε, hε, hεsub⟩ := Metric.eventually_nhds_iff.1 hsep
  -- later parts of the curves stay away from the centre
  have hfar : ∀ j, ∃ η > 0, ∀ t ∈ Icc (δ j) w, η ≤ dist (γ j t) D.centre := by
    intro j
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨δ j, left_mem_Icc.2 (hδw j)⟩
      ((continuous_id.dist continuous_const).comp_continuousOn
        ((hs j).continuousOn.mono (Icc_subset_Icc_left (hδ j).le)) (f := γ j))
    exact ⟨_, dist_pos.2 (hne j t₀ ⟨(hδ j).trans_le ht₀.1, ht₀.2⟩), fun t ht => hmin ht⟩
  choose η hη hηle using hfar
  obtain ⟨r₁, hr₁, hr₁D, hr₁U⟩ := D.exists_shrink_subset hU
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j₁, hj₁⟩ := Finite.exists_min fun j => min (R j) (η j / 2)
  set r₀ := min (min r₁ (ε / 2)) (min (R j₁) (η j₁ / 2)) with hr₀
  have hm : 0 < min (R j₁) (η j₁ / 2) := lt_min (hR j₁) (by linarith [hη j₁])
  have hr₀pos : 0 < r₀ := lt_min (lt_min hr₁ (by linarith)) hm
  refine ⟨θ, r₀, hr₀pos, ((min_le_left _ _).trans (min_le_left _ _)).trans hr₁D, hθ0,
    fun r hr hle hrr₀ => ⟨hn, hθc, fun j => (hθs j).mono (Icc_subset_Icc_right ?_), ?_, ?_⟩⟩
  · exact hrr₀.trans ((min_le_right _ _).trans ((hj₁ j).trans (min_le_left _ _)))
  · intro ρ hρ
    refine hεsub ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
    have : r₀ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have : ρ ≤ r := hρ.2
    linarith
  · have hrU : (D.shrink r hr hle).carrier ⊆ U :=
      hr₁U r hr hle (hrr₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hrη : ∀ j, r < η j ∧ r ≤ R j := fun j => by
      have h1 : r ≤ min (R j) (η j / 2) := hrr₀.trans ((min_le_right _ _).trans (hj₁ j))
      exact ⟨by linarith [h1.trans (min_le_right _ _), hη j], h1.trans (min_le_left _ _)⟩
    show D.coord '' (G ∩ (D.shrink r hr hle).carrier) = rays D.centre θ r
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, ⟨hyG, hy⟩, rfl⟩
      obtain ⟨j, t, ht, hyt⟩ := (hG y ⟨hrU hy, D.carrier_shrink_subset hr hle hy⟩).1 hyG
      have hd : dist (γ j t) D.centre ≤ r := hyt ▸ mem_closedBall.1 hy.2
      have htδ : t ∈ Icc 0 (δ j) := ⟨ht.1, by
        by_contra hlt
        push Not at hlt
        linarith [hηle j t ⟨hlt.le, ht.2⟩, (hrη j).1]⟩
      have hρ : dist (γ j t) D.centre ∈ Icc 0 (R j) := ⟨dist_nonneg, hd.trans (hrη j).2⟩
      refine mem_insert_of_mem _ (mem_iUnion.2 ⟨j, dist (γ j t) D.centre, ⟨dist_nonneg, hd⟩, ?_⟩)
      have h1 := (hτ j _ hρ).2
      rw [show τ j (dist (γ j t) D.centre) = t by
        have := hτinv j t htδ
        rwa [h0 j] at this, h0 j] at h1
      exact (hyt.trans h1).symm
    · intro z hz
      have hzball : z ∈ closedBall D.centre r := rays_subset_closedBall _ _ hr.le hz
      obtain ⟨j, t, ht, hzt⟩ : ∃ j, ∃ t ∈ Icc 0 w, z = γ j t := by
        rcases mem_insert_iff.1 hz with rfl | hz
        · exact ⟨⟨0, hn⟩, 0, left_mem_Icc.2 hw.le, (h0 _).symm⟩
        · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
          obtain ⟨hτm, hτe⟩ := hτ j ρ ⟨hρ.1, hρ.2.trans (hrη j).2⟩
          exact ⟨j, τ j ρ, ⟨hτm.1, hτm.2.trans (hδw j)⟩, by rw [hτe, h0 j]⟩
      have hzup : z ∈ upper := hzt ▸ hupper j t ht
      have ht' := D.mem_target (closedBall_subset_closedBall hle hzball) hzup
      have hmem : D.coord.symm z ∈ (D.shrink r hr hle).carrier :=
        ⟨D.coord_source ▸ D.coord.map_target ht',
          show D.coord (D.coord.symm z) ∈ closedBall D.centre r by
            rw [D.coord.right_inv ht']; exact hzball⟩
      refine ⟨D.coord.symm z, ⟨?_, hmem⟩, D.coord.right_inv ht'⟩
      exact (hG _ ⟨hrU hmem, D.carrier_shrink_subset hr hle hmem⟩).2
        ⟨j, t, ht, (D.coord.right_inv ht').trans hzt⟩

/-- **A star in the discs of any chart.** A star is a star, with as many rays, in the small discs
of every chart around its centre. -/
theorem IsStar.exists_star_in [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] {n : ℕ} {G : Set X}
    {D : Disc X} {θ : Fin n → ℝ → ℝ} (h : IsStar G D θ) (D' : Disc X)
    (hc : D'.centrePt = D.centrePt) :
    ∃ (θ' : Fin n → ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ r₀ ≤ D'.radius ∧
      ∀ r (hr : 0 < r) (hle : r ≤ D'.radius), r ≤ r₀ → IsStar G (D'.shrink r hr hle) θ' := by
  set φ := (𝓡∂ 2).extendCoordChange D.chart D'.chart with hφ
  have hcsrc : D.centrePt ∈ D'.chart.source := hc ▸ D'.centrePt_mem_source
  obtain ⟨w, hw, hwD, hwsub⟩ :=
    D.exists_shrink_subset (D'.chart.open_source.mem_nhds hcsrc)
  have h' := h.shrink hw hwD
  have hwsub' : (D.shrink w hw hwD).carrier ⊆ D'.chart.source := hwsub w hw hwD le_rfl
  -- the rays, read in the second chart
  set γ : Fin n → ℝ → Plane := fun j ρ => φ (polar D.centre ρ (θ j ρ)) with hγ
  have hray : ∀ j, ∀ ρ ∈ Icc 0 w, polar D.centre ρ (θ j ρ) ∈ φ.source ∧
      D.coord.symm (polar D.centre ρ (θ j ρ)) ∈ G ∩ (D.shrink w hw hwD).carrier ∧
      γ j ρ = D'.coord (D.coord.symm (polar D.centre ρ (θ j ρ))) := by
    intro j ρ hρ
    have hm : polar D.centre ρ (θ j ρ) ∈ rays D.centre θ w :=
      mem_insert_of_mem _ (mem_iUnion.2 ⟨j, ρ, hρ, rfl⟩)
    have him : D.coord.symm (polar D.centre ρ (θ j ρ)) ∈ G ∩ (D.shrink w hw hwD).carrier := by
      rw [h'.inter_carrier_eq]
      exact mem_image_of_mem _ hm
    have ht : polar D.centre ρ (θ j ρ) ∈ D.coord.target :=
      D.mem_target (closedBall_subset_closedBall hwD (rays_subset_closedBall _ _ hw.le hm))
        (h'.rays_subset_upper hm)
    exact ⟨⟨ht, by
      show D.coord.symm (polar D.centre ρ (θ j ρ)) ∈ (D'.chart.extend (𝓡∂ 2)).source
      rw [D'.chart.extend_source]; exact hwsub' him.2⟩, him, rfl⟩
  have hψ : ContDiffOn ℝ ∞ φ φ.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange D.chart_mem D'.chart_mem
  have hcφ : D.centre ∈ φ.source := by simpa using (hray ⟨0, h.pos⟩ 0 (left_mem_Icc.2 hw.le)).1
  obtain ⟨L, hL⟩ := (𝓡∂ 2).isInvertible_fderivWithin_extendCoordChange (n := ∞) (by simp)
    D.chart_mem D'.chart_mem hcφ
  have hLd : HasFDerivWithinAt φ (L : Plane →L[ℝ] Plane) φ.source D.centre := by
    rw [hL]
    exact (hψ.differentiableOn (by simp) _ hcφ).hasFDerivWithinAt
  have hder : ∀ j, derivWithin (γ j) (Icc 0 w) 0 = L (dir (θ j 0)) := by
    intro j
    have h1 : HasDerivWithinAt (fun σ => polar D.centre σ (θ j σ)) (dir (θ j 0)) (Icc 0 w) 0 := by
      have h2 : HasDerivWithinAt (fun σ => dir (θ j σ))
          (derivWithin (θ j) (Icc 0 w) 0 • dir (θ j 0 + Real.pi / 2)) (Icc 0 w) 0 := by
        have hsm : ContDiffOn ℝ ∞ (θ j) (Icc 0 w) := h'.smooth j
        have h3 := (hasDerivAt_dir_comp (hasDerivAt_id (θ j 0))).scomp_hasDerivWithinAt 0
          ((hsm.differentiableOn (by simp) 0 (left_mem_Icc.2 hw.le)).hasDerivWithinAt)
        simpa [Function.comp_def] using h3
      have h4 := ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 w)).smul h2).const_add D.centre
      simpa [polar] using h4
    refine (HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun σ => polar D.centre σ (θ j σ))
      (l := φ) (t := φ.source) 0 (by simpa using hLd) h1 fun ρ hρ => (hray j ρ hρ).1).derivWithin
      (uniqueDiffOn_Icc hw 0 (left_mem_Icc.2 hw.le))
  have h0 : ∀ j, γ j 0 = D'.centre := fun j => by
    rw [(hray j 0 (left_mem_Icc.2 hw.le)).2.2, polar_zero,
      show D.coord.symm D.centre = D.centrePt from rfl, ← hc, D'.coord_centrePt]
  obtain ⟨θ', r₀, hr₀, hr₀D, -, hstar⟩ := exists_star_of_curves D' h.pos hw h0
    (fun j => hψ.comp (contDiffOn_polar (h'.smooth j) _) fun ρ hρ => (hray j ρ hρ).1)
    (fun j hd => by
      rw [hder j] at hd
      have := L.injective (hd.trans L.map_zero.symm)
      simpa [this] using norm_dir (θ j 0))
    (fun j i c hcpos hd => by
      rw [hder, hder, ← L.map_smul] at hd
      have hcd := L.injective hd
      have hc1 : c = 1 := by
        have hn1 := congrArg norm hcd
        simpa [norm_smul, abs_of_pos hcpos, eq_comm] using hn1
      rw [hc1, one_smul] at hcd
      exact h.separated 0 (left_mem_Icc.2 D.radius_pos.le) hcd)
    (fun j t ht hd => by
      obtain ⟨hts, htG, hte⟩ := hray j t ⟨ht.1.le, ht.2⟩
      rw [hte, ← D'.coord_centrePt] at hd
      have h1 := D'.coord.injOn (by rw [D'.coord_source]; exact hwsub' htG.2)
        (by rw [D'.coord_source]; exact D'.centrePt_mem_source) hd
      have h2 := congrArg D.coord h1
      rw [D.coord.right_inv hts.1, hc, D.coord_centrePt] at h2
      have h3 := dist_polar D.centre t (θ j t)
      rw [h2, dist_self, abs_of_pos ht.1] at h3
      linarith [ht.1])
    (fun j t ht => by
      obtain ⟨-, htG, hte⟩ := hray j t ht
      rw [hte]
      exact D'.coord_nonneg (hwsub' htG.2))
    (U := (D.shrink w hw hwD).openPart) (G := G)
    (hc ▸ (D.shrink w hw hwD).isOpen_openPart.mem_nhds
      (D.shrink w hw hwD).centrePt_mem_openPart)
    (fun y hy => by
      have hyc := (D.shrink w hw hwD).openPart_subset_carrier hy.1
      constructor
      · intro hyG
        have hm := (h'.mem_iff hyc).1 hyG
        have hys : D.coord.symm (D.coord y) = y :=
          D.coord.left_inv (by rw [D.coord_source]; exact hy.1.1)
        rcases mem_insert_iff.1 hm with hm | hm
        · refine ⟨⟨0, h.pos⟩, 0, left_mem_Icc.2 hw.le, ?_⟩
          rw [(hray _ 0 (left_mem_Icc.2 hw.le)).2.2, polar_zero,
            show D.centre = D.coord y from hm.symm, hys]
        · obtain ⟨j, ρ, hρ, he⟩ := mem_iUnion.1 hm
          refine ⟨j, ρ, hρ, ?_⟩
          rw [(hray j ρ hρ).2.2, show polar D.centre ρ (θ j ρ) = D.coord y from he, hys]
      · rintro ⟨j, t, ht, he⟩
        obtain ⟨-, htG, hte⟩ := hray j t ht
        rw [hte] at he
        have := D'.coord.injOn (by rw [D'.coord_source]; exact hy.2.1)
          (by rw [D'.coord_source]; exact hwsub' htG.2) he
        exact this ▸ htG.1)
  exact ⟨θ', r₀, hr₀, hr₀D, hstar⟩

end

end DefectTQFT.Net
