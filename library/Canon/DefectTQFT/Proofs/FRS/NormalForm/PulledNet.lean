/-
The net read off a normal network.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Normal
import Canon.Lemmas.DefectTQFT.FRS.Net.Pullback
import Canon.Lemmas.DefectTQFT.FRS.Net.Substar

/-!
# The net of a normal network

The embedding of a model pulls the points of a normal network, with stars at the centres, back to
a set of the surface which is a star in small discs at the pulled centres; at the centres on the
line of depth `1` these are half discs.

## Main definitions

* `DefectTQFT.FRS.Network.RayData.net R P`: the pulled back set.
* `DefectTQFT.FRS.Network.RayData.IsSizing`: radii for the small discs.
* `DefectTQFT.FRS.Network.RayData.IsPulledDisc`: the small discs.

## Main results

* `DefectTQFT.FRS.Network.IsNormal.exists_sizing`: radii exist.
* `DefectTQFT.FRS.Network.IsNormal.exists_pulledDisc`: the discs exist.
-/

open CategoryTheory MonoidalCategory Set Metric Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {P : Model D} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} {r : X.Bulk → ℝ}

namespace RayData

variable (R : RayData N U)

/-- The pulled back points of the network with stars at the centres. -/
def net (P : Model D) : Set X.carrier :=
  P.push ⁻¹' N.starred (centreDisc U) R.angle

/-- Radii between those of the cores and of the discs, so large that at the line of depth `1` the
part of a coupon in the collar lies over the part of the line in the smaller disc. -/
structure IsSizing (P : Model D) (size : N.Centre W → ℝ) : Prop where
  core_lt : ∀ i, R.core i < size i
  lt_radius : ∀ i, size i < (centreDisc U i).radius
  line : ∀ c : {c // N.IsOuterCoupon W c}, N.IsLineCoupon c.1 → ∀ q ∈ RibbonGraphB.unitSquare,
    P.depth (N.plaque c.1 q) ≤ 1 →
      P.push (P.proj (N.plaque c.1 q)) ∈ (U c).chart.source ∧
        dist ((U c).coord (P.push (P.proj (N.plaque c.1 q)))) (U c).centre < size (Sum.inl c)

variable {R}

theorem IsSizing.pos {size : N.Centre W → ℝ} (hS : R.IsSizing P size) (i : N.Centre W) :
    0 < size i :=
  (R.hasRays i).radius.trans (hS.core_lt i)

/-- The smaller disc at a centre. -/
def IsSizing.disc {size : N.Centre W → ℝ} (hS : R.IsSizing P size) (i : N.Centre W) :
    Net.Disc X.carrier :=
  (centreDisc U i).shrink (size i) (hS.pos i) (hS.lt_radius i).le

variable (R)

/-- A small disc at a pulled centre, in which the pulled net is a smooth star. -/
structure IsPulledDisc (P : Model D) {size : N.Centre W → ℝ} (hS : R.IsSizing P size)
    (i : N.Centre W) (Z : Net.Disc X.carrier) {n : ℕ} (θ : Fin n → ℝ → ℝ) : Prop where
  centre : P.push Z.centrePt = (centreDisc U i).centrePt
  carrier : Z.carrier = P.push ⁻¹' (hS.disc i).carrier
  openPart : Z.openPart = P.push ⁻¹' (hS.disc i).openPart
  rim : Z.rim = P.push ⁻¹' (hS.disc i).rim
  smooth : ∀ j, ContDiff ℝ ∞ (θ j)
  star : Net.IsStar (R.net P) Z θ
  cuts : Net.CutsCleanly ∅ (R.net P) Z
  straight : ∀ c, i = Sum.inl c → N.kind c.1 = .edge →
    ∃ (F : Net.Disc X.carrier) (t : ℝ), F.centrePt = Z.centrePt ∧
      Net.IsStar (R.net P) F ![fun _ => t, fun _ => t + Real.pi]

end RayData

namespace IsNormal

variable (h : N.IsNormal P W U r) {R : RayData N U}
include h

/-- The discs of the centres are apart. -/
theorem disjoint_centreDisc :
    Pairwise fun i j => Disjoint (centreDisc U i).carrier (centreDisc U j).carrier :=
  RayData.disjoint_centreDisc h.insertion h.starred

/-- On the line of depth `1` the vertical rays start at every centre. -/
theorem exists_vertical (c : {c // N.IsOuterCoupon W c}) (hc : N.IsLineCoupon c.1) {κ : ℝ}
    (hκ : |κ| = 1) : ∃ j, Net.dir (R.angle (Sum.inl c) j (R.core (Sum.inl c))) = !₂[0, κ] := by
  have hr := R.hasRays (Sum.inl c)
  set w : Net.Plane := R.core (Sum.inl c) • !₂[0, κ] with hw
  have hn : ‖w‖ = R.core (Sum.inl c) := by
    rw [hw, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [abs_of_pos hr.radius, hκ]
  obtain ⟨y, hy, hey⟩ := (U c).exists_point hr.interior (w := w) (hn.trans_le hr.lt.le)
  have hd : dist ((U c).coord y) (U c).centre = R.core (Sum.inl c) := by
    rw [dist_eq_norm, hey, hn]
  have h1 : P.depth y = 1 := (((h.starred.star c).line hc).1 y hy).2.1.2 (by
    have := congrArg (fun z : Net.Plane => z 0) hey
    simpa [hw, sub_eq_zero] using this)
  have hT : y ∈ N.trace := by
    rcases h.settled.shifted.1 y h1 with ⟨i, -, s, hs, e⟩ | ⟨c', -, hq⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, s, hs, e⟩)
    · exact Or.inl (mem_iUnion.2 ⟨c', hq⟩)
  obtain ⟨j, hj⟩ := (hr.trace_iff y hy hd.ge).1 hT
  refine ⟨j, smul_right_injective Net.Plane hr.radius.ne' ?_⟩
  show R.core (Sum.inl c) • Net.dir _ = w
  rw [← hey, show (U c).coord y = Net.polar (U c).centre (dist ((U c).coord y) (U c).centre) _
    from hj, hd]
  simp [Net.polar]

/-- The line of depth `1` belongs to the stars. -/
theorem mem_starred_of_depth {y : X.carrier} (hy : P.depth y = 1) :
    y ∈ N.starred (centreDisc U) R.angle := by
  by_cases hout : R.Outside y
  · refine (mem_starred_iff R.hasRays h.disjoint_centreDisc hout).2 ?_
    rcases h.settled.shifted.1 y hy with ⟨i, -, s, hs, e⟩ | ⟨c', -, hq⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, s, hs, e⟩)
    · exact Or.inl (mem_iUnion.2 ⟨c', hq⟩)
  simp only [RayData.Outside, not_forall, not_le] at hout
  obtain ⟨c | b, hm, hd⟩ := hout
  swap
  · exact absurd hy (h.settled.disc_deep b y hm).ne'
  have hc : N.IsLineCoupon c.1 := by
    by_contra hc
    exact absurd hy (h.one_lt_depth hc hm).ne'
  have h0 : (U c).coord y 0 = (U c).centre 0 := (((h.starred.star c).line hc).1 y hm).2.1.1 hy
  refine Or.inr (mem_iUnion.2 ⟨Sum.inl c, ((R.hasRays _).mem_starSet_iff hm).2
    ((Net.mem_rays_iff_sub hm.2).2 ?_)⟩)
  by_cases hk : (U c).coord y 1 = (U c).centre 1
  · exact Or.inl (by ext i; fin_cases i <;> assumption)
  set κ := ((U c).coord y 1 - (U c).centre 1) / |(U c).coord y 1 - (U c).centre 1| with hκ
  have hne : |(U c).coord y 1 - (U c).centre 1| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hk)
  obtain ⟨j, hj⟩ := h.exists_vertical (R := R) c hc (κ := κ) (by
    rw [hκ, abs_div, abs_abs, div_self hne])
  refine Or.inr ⟨j, ?_⟩
  show (U c).coord y - (U c).centre = ‖(U c).coord y - (U c).centre‖ •
    Net.dir (R.angle (Sum.inl c) j _)
  rw [R.constant (Sum.inl c) (fun c' e => by
    obtain rfl := Sum.inl.inj e
    rcases hc with ⟨b, hb⟩ | ⟨z, hz⟩ <;> simp [*]) j, hj]
  have hn : ‖(U c).coord y - (U c).centre‖ = |(U c).coord y 1 - (U c).centre 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [h0, Real.sqrt_sq_eq_abs]
  rw [hn]
  ext i
  fin_cases i
  · simp [h0]
  · simp [hκ, mul_div_cancel₀ _ hne]

theorem boundary_subset_net : (𝓡∂ 2).boundary X.carrier ⊆ R.net P :=
  fun x hx => h.mem_starred_of_depth (P.push_boundary x hx).1

omit h in
theorem isClosed_net : IsClosed (R.net P) :=
  (isClosed_starred R.hasRays).preimage P.continuous_push

/-- Radii exist. -/
theorem exists_sizing : ∃ size, R.IsSizing P size := by
  have key : ∀ c : {c // N.IsOuterCoupon W c}, ∃ m < (U c).radius, N.IsLineCoupon c.1 →
      ∀ q ∈ RibbonGraphB.unitSquare, P.depth (N.plaque c.1 q) ≤ 1 →
      P.push (P.proj (N.plaque c.1 q)) ∈ (U c).chart.source ∧
        dist ((U c).coord (P.push (P.proj (N.plaque c.1 q)))) (U c).centre < m := by
    intro c
    by_cases hc : N.IsLineCoupon c.1
    swap
    · exact ⟨0, (U c).radius_pos, fun h' => absurd h' hc⟩
    set K := RibbonGraphB.unitSquare ∩ (fun q => P.depth (N.plaque c.1 q)) ⁻¹' Iic 1
    have hcont : ContinuousOn (fun q => P.depth (N.plaque c.1 q)) RibbonGraphB.unitSquare :=
      P.continuous_depth.comp_continuousOn (N.plaque_contMDiffOn c.1).continuousOn
    have hsq : IsCompact RibbonGraphB.unitSquare := isCompact_Icc.prod isCompact_Icc
    have hK : IsCompact K := hsq.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed hsq.isClosed isClosed_Iic) inter_subset_left
    have hin : MapsTo (fun q => P.push (P.proj (N.plaque c.1 q))) K (U c).openPart := by
      rintro q ⟨hq, hd⟩
      obtain ⟨y, hy, hy1, hpy⟩ := ((h.starred.star c).line hc).2 q hq hd
      show P.push (P.proj (N.plaque c.1 q)) ∈ _
      rwa [hpy, ← P.eq_push_proj hy1]
    have hf : ContinuousOn (fun q => P.push (P.proj (N.plaque c.1 q))) K := fun q hq =>
      P.continuous_push.continuousAt.comp_continuousWithinAt
        ((P.continuousAt_proj hq.2).comp_continuousWithinAt
          (((N.plaque_contMDiffOn c.1).continuousOn q hq.1).mono inter_subset_left))
    have hg : ContinuousOn (fun q => (U c).coord (P.push (P.proj (N.plaque c.1 q)))) K :=
      (U c).continuousOn_coord.comp hf fun q hq => (U c).openPart_subset_carrier (hin hq)
    obtain ⟨m, hm, hsub⟩ := exists_lt_subset_ball (hK.image_of_continuousOn hg).isClosed
      (show _ ⊆ ball (U c).centre (U c).radius from image_subset_iff.2 fun q hq => (hin hq).2)
    exact ⟨m, hm, fun _ q hq hd => ⟨(hin ⟨hq, hd⟩).1, hsub (mem_image_of_mem _ ⟨hq, hd⟩)⟩⟩
  choose m hm hline using key
  refine ⟨fun i => (max (R.core i) (Sum.elim m (fun _ => 0) i) + (centreDisc U i).radius) / 2,
    fun i => ?_, fun i => ?_, fun c hc q hq hd => ?_⟩
  · linarith [le_max_left (R.core i) (Sum.elim m (fun _ => 0) i), (R.hasRays i).lt]
  · have : max (R.core i) (Sum.elim m (fun _ => 0) i) < (centreDisc U i).radius := by
      refine max_lt (R.hasRays i).lt ?_
      cases i
      exacts [hm _, (W _).radius_pos]
    linarith
  · obtain ⟨h1, h2⟩ := hline c hc q hq hd
    refine ⟨h1, h2.trans ?_⟩
    simp only [Sum.elim_inl]
    linarith [le_max_right (R.core (Sum.inl c)) (m c), hm c]

/-- The pullback of a star of the network by a disc chart. -/
theorem isStar_pullback {i : N.Centre W} {Z : Net.Disc X.carrier} {A : Net.Plane → Net.Plane}
    (hA : Function.Involutive A) {big : ℝ}
    (hbig : 0 < big) (hle : big ≤ (centreDisc U i).radius)
    (hrad : Z.radius = big)
    (hco : ∀ x ∈ Z.chart.source, Z.coord x = A ((centreDisc U i).coord (P.push x)))
    (hcar : Z.carrier = P.push ⁻¹' ((centreDisc U i).shrink big hbig hle).carrier)
    (hside : ∀ y ∈ ((centreDisc U i).shrink big hbig hle).carrier,
      y ∈ range P.push ↔ 0 ≤ A ((centreDisc U i).coord y) 0)
    {n : ℕ} {θ : Fin n → ℝ → ℝ} (hn : 0 < n) (hθ : ∀ j, ContDiff ℝ ∞ (θ j))
    (hsep : ∀ ρ, Function.Injective fun j => Net.dir (θ j ρ))
    (hrays : ∀ z, z ∈ Net.rays Z.centre θ big ↔
      A z ∈ Net.rays (centreDisc U i).centre (R.angle i) big ∧ 0 ≤ z 0) :
    Net.IsStar (R.net P) Z θ := by
  refine ⟨hn, fun j => (hθ j).continuous, fun j => (hθ j).contDiffOn, fun ρ _ => hsep ρ, ?_⟩
  set V := centreDisc U i
  have hbr : Net.rays V.centre (R.angle i) big =
      Net.rays V.centre (R.angle i) V.radius ∩ closedBall V.centre big :=
    (Net.rays_inter_closedBall _ _ hbig.le hle).symm
  have hnet : ∀ x, P.push x ∈ (V.shrink big hbig hle).carrier →
      (x ∈ R.net P ↔ V.coord (P.push x) ∈ Net.rays V.centre (R.angle i) big) := by
    intro x hx
    have hm : P.push x ∈ V.carrier := V.carrier_shrink_subset hbig hle hx
    have hb : V.coord (P.push x) ∈ closedBall V.centre big := hx.2
    rw [hbr, mem_inter_iff, and_iff_left hb, ← (R.hasRays i).mem_starSet_iff hm,
      ← starred_inter_carrier R.hasRays h.disjoint_centreDisc i]
    exact ⟨fun hs => ⟨hs, hm⟩, fun hs => hs.1⟩
  rw [hrad]
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, ⟨hG, hx⟩, rfl⟩
    have hx' : P.push x ∈ (V.shrink big hbig hle).carrier := by rw [hcar] at hx; exact hx
    rw [hrays, hco x hx.1, hA]
    exact ⟨(hnet x hx').1 hG, (hside _ hx').1 (mem_range_self x)⟩
  · obtain ⟨hzA, hz0⟩ := (hrays z).1 hz
    have hb : A z ∈ closedBall V.centre big :=
      Net.rays_subset_closedBall _ _ hbig.le hzA
    have hu : A z ∈ Net.upper := (R.hasRays i).rays_subset_upper (hbr ▸ hzA).1
    have ht := V.mem_target (closedBall_subset_closedBall hle hb) hu
    set y := V.coord.symm (A z) with hy
    have hye : V.coord y = A z := V.coord.right_inv ht
    have hym : y ∈ (V.shrink big hbig hle).carrier :=
      ⟨V.coord_source ▸ V.coord.map_target ht, show V.coord y ∈ closedBall V.centre big by
        rw [hye]; exact hb⟩
    obtain ⟨x, hx⟩ := (hside y hym).2 (by rw [hye, hA]; exact hz0)
    have hxZ : x ∈ Z.carrier := by rw [hcar, mem_preimage, hx]; exact hym
    exact ⟨x, ⟨(hnet x (hx ▸ hym)).2 (by rw [hx, hye]; exact hzA), hxZ⟩,
      by rw [hco x hxZ.1, hx, hye, hA]⟩

omit h in
/-- Up to the larger radius a pulled disc sees the distances from the centre of the disc. -/
theorem pullback_mem_iff {V Z : Net.Disc X.carrier} {A : Net.Plane → Net.Plane}
    (hdist : ∀ z w, dist (A z) (A w) = dist z w) {big : ℝ} (hbig : 0 < big) (hle : big ≤ V.radius)
    (hc : Z.centre = A V.centre) (hrad : Z.radius = big)
    (hco : ∀ x ∈ Z.chart.source, Z.coord x = A (V.coord (P.push x)))
    (hcar : Z.carrier = P.push ⁻¹' (V.shrink big hbig hle).carrier) {S : Set ℝ} (hS : S ⊆ Iic big)
    (x : X.carrier) :
    (x ∈ Z.chart.source ∧ dist (Z.coord x) Z.centre ∈ S) ↔
      (P.push x ∈ V.chart.source ∧ dist (V.coord (P.push x)) V.centre ∈ S) := by
  have he : x ∈ Z.chart.source → dist (Z.coord x) Z.centre = dist (V.coord (P.push x)) V.centre :=
    fun hx => by rw [hco x hx, hc, hdist]
  constructor
  · rintro ⟨hx, hd⟩
    have hm : x ∈ Z.carrier := ⟨hx, mem_closedBall.2 ((hS hd).trans_eq hrad.symm)⟩
    rw [hcar] at hm
    exact ⟨hm.1, he hx ▸ hd⟩
  · rintro ⟨hx, hd⟩
    have hm : x ∈ Z.carrier := by
      rw [hcar]
      exact ⟨hx, mem_closedBall.2 (hS hd)⟩
    exact ⟨hm.1, (he hm.1).symm ▸ hd⟩

/-- At an insertion the smaller disc itself is pulled back. -/
theorem isPulledDisc_bulk {size : N.Centre W → ℝ} (hS : R.IsSizing P size) (b : X.Bulk) :
    R.IsPulledDisc P hS (Sum.inr b) (hS.disc (Sum.inr b)) (R.angle (Sum.inr b)) := by
  have hpre : ∀ T ⊆ (W b).carrier, P.push ⁻¹' T = T := fun T hT => by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rwa [mem_preimage, h.eq_of_push_mem (hT hx)] at hx
    · rw [mem_preimage, h.push_self (hT hx)]
      exact hx
  have hin : (hS.disc (Sum.inr b)).carrier ⊆ (W b).carrier := (W b).carrier_shrink_subset _ _
  have hstar : Net.IsStar (R.net P) (W b) (R.angle (Sum.inr b)) := by
    refine (R.hasRays (Sum.inr b)).isStar ?_
    rw [← starred_inter_carrier R.hasRays h.disjoint_centreDisc (Sum.inr b)]
    ext x
    exact and_congr_left fun hx =>
      show P.push x ∈ N.starred (centreDisc U) R.angle ↔ _ by rw [h.push_self (b := b) hx]
  refine ⟨?_, (hpre _ hin).symm, (hpre _ ((Net.Disc.openPart_subset_carrier _).trans hin)).symm,
    (hpre _ ((Net.Disc.rim_subset_carrier _).trans hin)).symm, (R.hasRays _).smooth,
    hstar.shrink _ _, hstar.cutsCleanly_shrink isClosed_net (by simp) (hS.pos _) (hS.lt_radius _),
    fun c e => absurd e Sum.inr_ne_inl⟩
  exact h.push_self ((W b).openPart_subset_carrier (W b).centrePt_mem_openPart)

/-- **The small discs exist.** -/
theorem exists_pulledDisc {size : N.Centre W → ℝ} (hS : R.IsSizing P size)
    (i : N.Centre W) : ∃ (Z : Net.Disc X.carrier) (n : ℕ) (θ : Fin n → ℝ → ℝ),
      R.IsPulledDisc P hS i Z θ := by
  classical
  rcases i with c | b
  swap
  · exact ⟨_, _, _, h.isPulledDisc_bulk hS b⟩
  have hr := R.hasRays (Sum.inl c)
  have hszlt : size (Sum.inl c) < (U c).radius := hS.lt_radius (Sum.inl c)
  set big := (size (Sum.inl c) + (U c).radius) / 2 with hbigdef
  have hbs : size (Sum.inl c) < big := by rw [hbigdef]; linarith
  have hbR : big < (U c).radius := by rw [hbigdef]; linarith
  have hb0 : 0 < big := (hS.pos _).trans hbs
  -- the chart after the involution
  obtain ⟨A, hA, hAd, hdist, hside, hcen, n, θ, hn, hθ, hsep, hrays, hid⟩ :
      ∃ A : Net.Plane → Net.Plane, Function.Involutive A ∧ ContDiff ℝ ∞ A ∧
        (∀ z w, dist (A z) (A w) = dist z w) ∧
        (∀ y ∈ (U c).openPart, y ∈ range P.push ↔ 0 ≤ A ((U c).coord y) 0) ∧
        (A (U c).centre 0 = 0 ∨ (U c).radius ≤ A (U c).centre 0) ∧
        ∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), 0 < n ∧ (∀ j, ContDiff ℝ ∞ (θ j)) ∧
          (∀ ρ, Function.Injective fun j => Net.dir (θ j ρ)) ∧
          (∀ z, z ∈ Net.rays (A (U c).centre) θ big ↔
            A z ∈ Net.rays (U c).centre (R.angle (Sum.inl c)) big ∧ 0 ≤ z 0) ∧
          (N.kind c.1 = .edge → ∀ z, A z = z) := by
    by_cases hc : N.IsLineCoupon c.1
    · -- on the line: the mirror at the vertical diameter
      set A : Net.Plane → Net.Plane := fun z => !₂[(U c).centre 0 - z 0, z 1] with hA
      have hA0 : ∀ z, A z 0 = (U c).centre 0 - z 0 := fun z => rfl
      have hA1 : ∀ z, A z 1 = z 1 := fun z => rfl
      have hconst : ∀ j ρ, R.angle (Sum.inl c) j ρ = R.angle (Sum.inl c) j (R.core (Sum.inl c)) :=
        R.constant (Sum.inl c) fun c' e => by
          obtain rfl := Sum.inl.inj e
          rcases hc with ⟨b, hb⟩ | ⟨z, hz⟩ <;> simp [*]
      set J := {j // Real.cos (R.angle (Sum.inl c) j (R.core (Sum.inl c))) ≤ 0}
      set e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
      have hAinv : Function.Involutive A := fun z => by
        ext i
        fin_cases i <;> simp [hA]
      have hpol : ∀ ρ t, A (Net.polar (U c).centre ρ t) =
          Net.polar (A (U c).centre) ρ (Real.pi - t) := fun ρ t => by
        ext i
        fin_cases i <;> simp [hA, Net.polar, Net.dir]
      refine ⟨A, hAinv, ?_, fun z w => ?_, fun y hy => ?_, Or.inl (by simp [hA0]),
        Fintype.card J, fun m _ => Real.pi - R.angle (Sum.inl c) (e m).1 (R.core (Sum.inl c)),
        ?_, fun _ => contDiff_const, fun ρ m m' hmm => ?_, fun z => ?_, fun he => ?_⟩
      · refine contDiff_euclidean.2 fun i => ?_
        fin_cases i <;> simp [hA] <;> fun_prop
      · rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        congr 1
        simp [hA0, hA1]
        ring
      · rw [P.range_push, mem_ofPred_eq, hA0, sub_nonneg, ← not_lt, ← not_lt]
        exact not_congr (((h.starred.star c).line hc).1 y ((U c).openPart_subset_carrier hy)).2.2
      · obtain ⟨j, hj⟩ := h.exists_vertical (R := R) c hc (κ := 1) (by simp)
        exact Fintype.card_pos_iff.2 ⟨⟨j, le_of_eq (congrArg (fun w : Net.Plane => w 0) hj)⟩⟩
      · refine e.injective (Subtype.ext (hr.separated (R.core (Sum.inl c)) ?_))
        have h0 := congrArg (fun w : Net.Plane => w 0) hmm
        have h1 := congrArg (fun w : Net.Plane => w 1) hmm
        simp [Net.dir] at h0 h1
        ext i
        fin_cases i <;> simp [h0, h1]
      · simp only [Net.rays, mem_insert_iff, mem_iUnion, mem_image]
        constructor
        · rintro (rfl | ⟨m, ρ, hρ, rfl⟩)
          · exact ⟨Or.inl (hAinv _), by rw [hA0, sub_self]⟩
          · rw [← hpol]
            refine ⟨Or.inr ⟨(e m).1, ρ, hρ, by rw [hAinv, hconst _ ρ]⟩, ?_⟩
            simp [hA0, Net.polar, Net.dir]
            exact mul_nonpos_of_nonneg_of_nonpos hρ.1 (e m).2
        · rintro ⟨h1 | ⟨j, ρ, hρ, h1⟩, h2⟩
          · exact Or.inl (by rw [← hAinv z, h1])
          · rcases hρ.1.eq_or_lt with h0 | h0
            · exact Or.inl (by rw [← hAinv z, ← h1, ← h0, Net.polar_zero])
            · have hcos : Real.cos (R.angle (Sum.inl c) j (R.core (Sum.inl c))) ≤ 0 := by
                rw [← hAinv z, ← h1, hA0, hconst j ρ] at h2
                simp [Net.polar, Net.dir] at h2
                nlinarith [h0]
              refine Or.inr ⟨e.symm ⟨j, hcos⟩, ρ, hρ, ?_⟩
              rw [e.apply_symm_apply, ← hpol, ← hconst j ρ, h1, hAinv]
      · rcases hc with ⟨b, hb⟩ | ⟨z, hz⟩ <;> simp [*] at he
    · refine ⟨id, fun _ => rfl, contDiff_id, fun _ _ => rfl, fun y hy => ?_, Or.inr hr.interior.le,
        R.count (Sum.inl c), R.angle (Sum.inl c), hr.pos, hr.smooth, hr.separated, fun z => ?_,
        fun _ _ => rfl⟩
      · rw [P.range_push]
        exact iff_of_true (h.one_lt_depth hc ((U c).openPart_subset_carrier hy)).le
          ((U c).coord_nonneg hy.1)
      · refine ⟨fun hz => ⟨hz, ?_⟩, fun hz => hz.1⟩
        exact hr.rays_subset_upper ((Net.rays_inter_closedBall _ _ hb0.le hbR.le).symm ▸ hz).1
  obtain ⟨Z, hZc, hZr, hZp, hco, hcar, -, -⟩ := Net.Disc.exists_pullback P.contMDiff_push
    P.injective_push P.injective_mfderiv_push (U c) hr.interior hA hAd hdist hside hcen hb0 hbR
  have hstar : Net.IsStar (R.net P) Z θ := h.isStar_pullback (i := Sum.inl c) hA hb0 hbR.le hZr
    hco hcar (fun y hy => hside y ((U c).within_subset_openPart hbR hy)) hn hθ hsep
    (hZc ▸ hrays)
  have hlt : size (Sum.inl c) < Z.radius := hZr ▸ hbs
  have hset : ∀ {S : Set ℝ}, S ⊆ Iic big → ∀ x,
      (x ∈ Z.chart.source ∧ dist (Z.coord x) Z.centre ∈ S) ↔
        (P.push x ∈ (U c).chart.source ∧ dist ((U c).coord (P.push x)) (U c).centre ∈ S) :=
    fun hS x => pullback_mem_iff hdist hb0 hbR.le hZc hZr hco hcar hS x
  refine ⟨Z.shrink (size (Sum.inl c)) (hS.pos _) hlt.le, n, θ, hZp, ?_, ?_, ?_, hθ,
    hstar.shrink _ _, hstar.cutsCleanly_shrink isClosed_net (by simp) (hS.pos _) hlt, ?_⟩
  · exact Set.ext (hset (S := Iic (size (Sum.inl c))) (Iic_subset_Iic.2 hbs.le))
  · exact Set.ext (hset (S := Iio (size (Sum.inl c)))
      (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 hbs.le)))
  · exact Set.ext (hset (S := {size (Sum.inl c)}) (singleton_subset_iff.2 hbs.le))
  -- at an edge the rays form a line near the centre
  intro c' e he
  obtain rfl := Sum.inl.inj e
  obtain ⟨d, β, -, hbent⟩ := R.bent c he
  have hAe := hid he
  set ρ₁ := R.core (Sum.inl c) / 2 with hρ₁
  have hρ0 : 0 < ρ₁ := by rw [hρ₁]; linarith [hr.radius]
  have hρb : ρ₁ ≤ Z.radius := by linarith [hS.core_lt (Sum.inl c), hr.radius]
  refine ⟨Z.shrink ρ₁ hρ0 hρb, d - Real.pi / 2, rfl, ?_⟩
  have hs := hstar.shrink hρ0 hρb
  refine ⟨two_pos, fun j => ?_, fun j => ?_, fun ρ _ => ?_, ?_⟩
  · fin_cases j <;> exact continuous_const
  · fin_cases j <;> exact contDiffOn_const
  · have hne : ∀ t, Net.dir t ≠ Net.dir (t + Real.pi) := fun t e' => by
      have h0 := congrArg (fun w : Net.Plane => w 0) e'
      have h1 := congrArg (fun w : Net.Plane => w 1) e'
      simp [Net.dir] at h0 h1
      nlinarith [Real.sin_sq_add_cos_sq t]
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd hij (hne _), absurd hij.symm (hne _), rfl]
  refine hs.image_eq.trans (Set.ext fun z => ?_)
  show z ∈ Net.rays Z.centre θ ρ₁ ↔
    z ∈ Net.rays Z.centre ![fun _ => d - Real.pi / 2, fun _ => d - Real.pi / 2 + Real.pi] ρ₁
  have hZU : Z.centre = (U c).centre := hZc.trans (hAe _)
  by_cases hz : dist z Z.centre ≤ ρ₁
  swap
  · exact iff_of_false (fun h' => hz (Net.rays_subset_closedBall _ _ hρ0.le h'))
      fun h' => hz (Net.rays_subset_closedBall _ _ hρ0.le h')
  have hbig : ρ₁ ≤ big := hρb.trans_eq hZr
  have hin : ∀ {m : ℕ} (η : Fin m → ℝ → ℝ),
      z ∈ Net.rays Z.centre η ρ₁ ↔ z ∈ Net.rays Z.centre η big := fun η => by
    rw [← Net.rays_inter_closedBall _ η hρ0.le hbig]
    exact and_iff_left (mem_closedBall.2 hz)
  rw [hin θ, hZc, hrays, hAe, hAe]
  have hup : 0 ≤ z 0 := by
    have h1 := PiLp.dist_apply_le z Z.centre (0 : Fin 2)
    rw [hZU, Real.dist_eq] at h1
    have := (abs_le.1 h1).1
    have h2 : dist z (U c).centre ≤ ρ₁ := hZU ▸ hz
    linarith [hr.interior, show (centreDisc U (Sum.inl c)).radius = (U c).radius from rfl,
      show (centreDisc U (Sum.inl c)).centre 0 = (U c).centre 0 from rfl]
  have hρU : dist z (U c).centre ≤ ρ₁ := hZU ▸ hz
  rw [and_iff_left hup, Net.mem_rays_iff_sub (hρU.trans hbig), Net.mem_rays_iff_sub hρU]
  refine or_congr_right ?_
  show (∃ j, _ = ‖z - (U c).centre‖ • Net.dir (R.angle (Sum.inl c) j _)) ↔ ∃ j, _
  rw [hbent, Net.bentAngle_near_zero hr.radius ((dist_eq_norm z _).symm.trans_le hρU),
    Net.inner_eq_iff, Fin.exists_fin_two]
  simp [show d - Real.pi / 2 + Real.pi = d + Real.pi / 2 by ring]

end IsNormal

end DefectTQFT.FRS.Network

end
