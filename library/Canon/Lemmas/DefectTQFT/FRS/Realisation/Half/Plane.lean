/-
The figure of a network in a half ball of coordinates at the boundary line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Rim
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Ball

/-!
# The figure in a half ball

In the coordinates of a half disc, pushed by the embedding of a model, a network which is nice in
the half disc has a closed figure which contains the line, is the line alone near its ends on the
circle, and crosses a slightly larger circle along finitely many arcs.  Two networks which agree
outside the half disc have one figure outside it.

## Main definitions

* `DefectTQFT.FRS.halfFigure P W R N`: the figure.

## Main results

* `DefectTQFT.FRS.halfFigure_sdiff_eq`: agreement outside the half disc.
* `DefectTQFT.FRS.exists_halfRing`: the larger circle.
-/

open CategoryTheory MonoidalCategory Set Filter Metric RibbonGraphB
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc upper polar rays)

/-- A star of two rays of a set which holds a segment of the line through its apex is this
segment. -/
theorem eq_zero_of_star_on_line {G : Set Plane} {p z : Plane} {θ : Fin 2 → ℝ → ℝ} {Rd : ℝ}
    (hp : p 0 = 0) (hG : G ∩ closedBall p Rd = rays p θ Rd)
    (hline : ∀ y ∈ closedBall p Rd, y 0 = 0 → y ∈ G) (hz : z ∈ G ∩ closedBall p Rd) : z 0 = 0 := by
  set e : Plane := EuclideanSpace.single 1 1 with he
  have hmem : ∀ {y}, y ∈ rays p θ Rd → y = p ∨ ∃ j, y = polar p (dist y p) (θ j (dist y p)) := by
    intro y hy
    simp only [rays, mem_insert_iff, mem_iUnion, mem_image] at hy
    rcases hy with hy | ⟨j, ρ, hρ, rfl⟩
    · exact Or.inl hy
    · exact Or.inr ⟨j, by rw [Net.dist_polar, abs_of_nonneg hρ.1]⟩
  rcases hmem (hG ▸ hz) with rfl | ⟨j, hj⟩
  · exact hp
  rcases eq_or_ne z p with rfl | hne
  · exact hp
  set ρ := dist z p with hρ
  have hρ0 : 0 < ρ := dist_pos.2 hne
  -- the two points of the line at this radius take both rays
  have hd : ∀ a : ℝ, dist (p + a • e) p = |a| := fun a => by
    simp [dist_eq_norm, norm_smul, he]
  have hon : ∀ a : ℝ, |a| = ρ → ∃ i, p + a • e = polar p ρ (θ i ρ) := fun a ha => by
    have hy : p + a • e ∈ closedBall p Rd :=
      mem_closedBall.2 ((hd a).trans_le (ha.trans_le (mem_closedBall.1 hz.2)))
    rcases hmem (hG.subset ⟨hline _ hy (by simp [he, hp]), hy⟩) with h | ⟨i, hi⟩
    · exact absurd ((hd a).symm.trans (by rw [h, dist_self])) (ha ▸ hρ0.ne')
    · exact ⟨i, by rwa [hd, ha] at hi⟩
  obtain ⟨i₁, h₁⟩ := hon ρ (abs_of_pos hρ0)
  obtain ⟨i₂, h₂⟩ := hon (-ρ) (by rw [abs_neg, abs_of_pos hρ0])
  have hne' : i₁ ≠ i₂ := fun e' => by
    have := congrArg (fun v : Plane => v 1) (h₁.trans (e' ▸ h₂.symm))
    simp [he] at this
    linarith
  have hsum : j = i₁ ∨ j = i₂ := by omega
  rcases hsum with rfl | rfl
  · rw [hj, ← h₁]; simp [he, hp]
  · rw [hj, ← h₂]; simp [he, hp]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {W : Disc X.carrier} {R : ℝ} {N N' : Network X}

/-- The points of the closed half ball of coordinates which are pushed into the trace. -/
def halfFigure (P : Model D) (W : Disc X.carrier) (R : ℝ) (N : Network X) : Set Plane :=
  closedBall W.centre R ∩ upper ∩ W.coord.symm ⁻¹' (P.push ⁻¹' N.trace)

theorem isClosed_halfFigure (ht : closedBall W.centre R ∩ upper ⊆ W.coord.target) :
    IsClosed (halfFigure P W R N) :=
  (W.chart.continuousOn_extend_symm.mono ht).preimage_isClosed_of_isClosed
    (isClosed_closedBall.inter Net.isClosed_upper)
    (N.isClosed_trace.preimage P.continuous_push)

namespace IsHalfBall

variable (h : IsHalfBall P W R N)
include h

/-- Coordinates of the points of the line are boundary points. -/
theorem mem_boundary {z : Plane} (hz : z ∈ closedBall W.centre R) (h0 : z 0 = 0) :
    W.coord.symm z ∈ (𝓡∂ 2).boundary X.carrier := by
  have hzt := h.target ⟨hz, h0.ge⟩
  refine (Net.isBoundaryPoint_iff_zero W.chart (W.coord_source ▸ W.coord.map_target hzt)).2 ?_
  show W.coord (W.coord.symm z) 0 = 0
  rwa [W.coord.right_inv hzt]

/-- The figure holds the line. -/
theorem line_mem {z : Plane} (hz : z ∈ closedBall W.centre R) (h0 : z 0 = 0) :
    z ∈ halfFigure P W R N := by
  obtain ⟨h1, h2⟩ := P.push_boundary _ (h.mem_boundary hz h0)
  exact ⟨⟨hz, h0.ge⟩, h.line _ h1 (by rw [h2]; exact mem_image_of_mem _ ⟨hz, h0.ge⟩)⟩

/-- Pushed points are in the slice. -/
theorem slice_push {x : X.carrier} (hx : x ∈ halfBall W R) (r : Fin N.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (e : (N.strand r s).1 = P.push x) : (N.strand r s).2 = 0 :=
  h.planar.slice r s hs (e.symm ▸ P.push_mem_reach_iff.2 hx)

end IsHalfBall

/-- Pushed points have positive height. -/
theorem Model.height_push_pos (P : Model D) (x : X.carrier) : 0 < D.height (P.push x) := by
  refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e => ?_
  have h0 := (P.isCollar.1.eq_zero_iff _).2 ((D.isBoundaryDefining.eq_zero_iff _).1 e.symm)
  linarith [P.one_le_depth_push x]

/-- **Outside the half disc the figures are one.** -/
theorem halfFigure_sdiff_eq (h : IsHalfBall P W R N) (h' : IsHalfBall P W R N')
    (hagree : Network.AgreeOn D.height N N' (P.reach W.openPart)ᶜ) :
    halfFigure P W R N' \ ball W.centre W.radius = halfFigure P W R N \ ball W.centre W.radius := by
  have key : ∀ {z : Plane}, z ∈ closedBall W.centre R ∩ upper → z ∉ ball W.centre W.radius →
      P.push (W.coord.symm z) ∈ (P.reach W.openPart)ᶜ := fun {z} hz hzb hmem => hzb (by
    have := (P.push_mem_reach_iff.1 hmem).2
    rwa [mem_preimage, W.coord.right_inv (h.target hz)] at this)
  ext z
  constructor
  · rintro ⟨⟨hz, hT⟩, hzb⟩
    exact ⟨⟨hz, hagree.symm.mem_trace (fun r s hs e => h'.slice_push (mem_image_of_mem _ hz) r hs e)
      hT (key hz hzb) (P.height_push_pos _)⟩, hzb⟩
  · rintro ⟨⟨hz, hT⟩, hzb⟩
    exact ⟨⟨hz, hagree.mem_trace (fun r s hs e => h.slice_push (mem_image_of_mem _ hz) r hs e)
      hT (key hz hzb) (P.height_push_pos _)⟩, hzb⟩

/-- **The larger circle.**  A slightly larger circle is crossed along finitely many arcs, near
its points on the line there is only the line, and the ring between retracts onto the circle. -/
theorem exists_halfRing (hW : W.centre 0 = 0) (h : IsHalfDiscPart P N W)
    (hB : IsHalfBall P W R N) :
    ∃ r₁ ∈ Ioo W.radius R, ∃ ρ : Plane → Plane,
      IsRingRetraction (halfFigure P W R N) W.centre W.radius r₁ ρ ∧
      (halfFigure P W R N ∩ sphere W.centre r₁).Finite ∧
      (∀ p ∈ halfFigure P W R N ∩ sphere W.centre r₁, ∃ γ : ℝ → Plane, γ 0 = p ∧
        (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ γ s) ∧ 0 < ⟪deriv γ 0, p - W.centre⟫ ∧
        ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ z in 𝓝 p,
          z ∈ halfFigure P W R N ↔ ∃ s, |s| < η ∧ γ s = z) ∧
      ∀ e ∈ sphere W.centre r₁, e 0 = 0 →
        ∀ᶠ z in 𝓝 e, z ∈ halfFigure P W R N → z 0 = 0 := by
  set c := W.centre with hc
  set r := W.radius with hr
  set G := halfFigure P W R N with hG
  have hrR : r < R := hB.radius_lt
  obtain ⟨hfin, hstar⟩ := exists_star_coord (S := upper) Subset.rfl hrR hB.target h.cuts
  -- the ends of the line on the circle
  set e : Plane := EuclideanSpace.single 1 1 with he
  have hline : ∀ a : ℝ, |a| ≤ R → c + a • e ∈ G := fun a ha =>
    hB.line_mem (mem_closedBall.2 (by simpa [dist_eq_norm, norm_smul, he, ← hc] using ha))
      (by simp [he, hW])
  have hend : ∀ a : ℝ, |a| = r → ∃ δ ∈ Ioc 0 (R - r), ∀ z ∈ G,
      dist z (c + a • e) ≤ δ → z 0 = 0 := fun a ha => by
    have hp : c + a • e ∈ G ∩ sphere c r := ⟨hline a (ha.trans_le hrR.le),
      mem_sphere.2 (by simpa [dist_eq_norm, norm_smul, he] using ha)⟩
    obtain ⟨θ, Rd, hRd, -, -, hθG, -, -⟩ := hstar _ hp
    have hd0 : 0 < min Rd (R - r) := lt_min hRd (sub_pos.2 hrR)
    refine ⟨_, ⟨hd0, min_le_right _ _⟩, fun z hz hd => eq_zero_of_star_on_line (G := G)
      (p := c + a • e) (by simp [he, hW]) (θ := θ) ?_ (fun y hy hy0 => ?_)
      ⟨hz, mem_closedBall.2 hd⟩⟩
    · rw [← Net.rays_inter_closedBall _ θ hd0.le (min_le_left _ _), ← hθG, inter_assoc,
        inter_eq_self_of_subset_right (closedBall_subset_closedBall (min_le_left _ _))]
      rfl
    · refine hB.line_mem (mem_closedBall.2 ((dist_triangle y (c + a • e) c).trans ?_)) hy0
      have h1 := mem_closedBall.1 hy
      have h2 := mem_sphere.1 hp.2
      linarith [min_le_right Rd (R - r)]
  have hr0 : 0 < r := W.radius_pos
  obtain ⟨δ₁, hδ₁, hz₁⟩ := hend r (abs_of_pos hr0)
  obtain ⟨δ₂, hδ₂, hz₂⟩ := hend (-r) (by rw [abs_neg, abs_of_pos hr0])
  set R₀ := r + min δ₁ δ₂ with hR₀
  obtain ⟨r₁, ⟨hr₁, hr₁R⟩, ρ, hfin₁, hcross, hρc, hρmem, hρrim, -⟩ :=
    exists_ring (isClosed_halfFigure hB.target) hfin hstar
      (show r < R₀ by linarith [lt_min hδ₁.1 hδ₂.1])
  refine ⟨r₁, ⟨hr₁, hr₁R.trans_le (by linarith [min_le_left δ₁ δ₂, hδ₁.2])⟩, ρ,
    ⟨hr₁.le, hρc, hρmem, hρrim⟩, hfin₁, hcross, fun q hq hq0 => ?_⟩
  -- the end on the larger circle
  have hqc : q = c + (q 1 - c 1) • e := by
    ext i
    fin_cases i <;> simp [he, hq0, hW]
  have habs : |q 1 - c 1| = r₁ := by
    have hd := mem_sphere.1 hq
    rw [hqc] at hd
    simpa [dist_eq_norm, norm_smul, he] using hd
  obtain ⟨a, δ, hzδ, hqa⟩ : ∃ a δ, (∀ z ∈ G, dist z (c + a • e) ≤ δ → z 0 = 0) ∧
      dist q (c + a • e) < δ := by
    rcases (abs_eq (hr0.trans hr₁).le).1 habs with h1 | h1
    · refine ⟨r, δ₁, hz₁, ?_⟩
      rw [hqc, h1, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
      simp [he, abs_of_pos (show 0 < r₁ - r by linarith)]
      linarith [min_le_left δ₁ δ₂]
    · refine ⟨-r, δ₂, hz₂, ?_⟩
      rw [hqc, h1, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
      simp [he, abs_of_neg (show -r₁ + r < 0 by linarith)]
      linarith [min_le_right δ₁ δ₂]
  filter_upwards [(isOpen_ball (x := c + a • e) (ε := δ)).mem_nhds (mem_ball.2 hqa)] with z hz hzG
  exact hzδ z hzG (mem_ball.1 hz).le

end DefectTQFT.FRS

end
