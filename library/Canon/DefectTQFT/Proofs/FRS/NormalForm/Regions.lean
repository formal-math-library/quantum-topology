/-
A normal network over the small discs of its net.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Division

/-!
# A normal network over the small discs

Over a small disc with the collar below it a normal network is connected, and each ribbon which
enters this region stays in it back to its start or on to its end.

## Main results

* `DefectTQFT.FRS.Network.IsNormal.mem_reach_or`: ribbons stay back or on.
-/

open CategoryTheory MonoidalCategory Set Metric Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {P : Model D} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} {r : X.Bulk → ℝ} {R : RayData N U}
  {size : N.Centre W → ℝ} {hS : R.IsSizing P size}

namespace IsNormal

variable (h : N.IsNormal P W U r) (Z : R.PulledDiscs hS)

/-- What the images of the small discs are. -/
theorem mem_push_image_carrier {i : N.Centre W} {y : X.carrier} :
    y ∈ P.push '' (Z.disc i).carrier ↔
      y ∈ (centreDisc U i).within (size i) ∧ 1 ≤ P.depth y := by
  rw [(Z.pulled i).carrier, image_preimage_eq_inter_range, P.range_push]
  rfl

/-- What the images of the open small discs are. -/
theorem mem_push_image_openPart {i : N.Centre W} {y : X.carrier} :
    y ∈ P.push '' (Z.disc i).openPart ↔
      (y ∈ (centreDisc U i).chart.source ∧
        dist ((centreDisc U i).coord y) (centreDisc U i).centre < size i) ∧ 1 ≤ P.depth y := by
  rw [(Z.pulled i).openPart, image_preimage_eq_inter_range, P.range_push]
  rfl

include h

/-- The coupon of an outer coupon lies in the image of the disc or below it in the collar. -/
theorem plaque_mem_reach {c : {c // N.IsOuterCoupon W c}} {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) :
    N.plaque c.1 q ∈ P.reach (Z.disc (Sum.inl c)).openPart := by
  obtain ⟨j, hj, hj'⟩ := h.plaque_mem_core (R := R) c.1
  obtain rfl : j = Sum.inl c := hj' c.2
  obtain ⟨h1, h2⟩ := hj q hq
  rcases le_or_gt 1 (P.depth (N.plaque c.1 q)) with hd | hd
  · exact Or.inl ((mem_push_image_openPart Z).2 ⟨⟨h1.1, h2.trans (hS.core_lt _)⟩, hd⟩)
  have hc : N.IsLineCoupon c.1 := by
    by_contra hc
    exact absurd hd (not_lt.2 (h.one_lt_depth hc h1).le)
  refine Or.inr ⟨((((h.starred.star c).line hc).1 _ h1).1).le, hd, ?_⟩
  rw [(Z.pulled (Sum.inl c)).openPart]
  exact hS.line c hc q hq hd.le

variable (hR : R.Fits r)
include hR

omit hR in
/-- A time at which a deep or level ribbon is near a centre is in the region over the disc. -/
theorem strand_mem_reach (i : N.Centre W) {S : Set X.carrier} (hS₁ : (Z.disc i).openPart ⊆ S)
    {y₀ : X.carrier} {l : Fin N.graph.ribbons} {s v : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy₀ : (N.strand l s).1 = y₀) (hd : 1 ≤ P.depth y₀) (hv : v ∈ Icc (0 : ℝ) 1)
    (hin : (N.strand l v).1 ∈ (centreDisc U i).carrier)
    (hpush : 1 ≤ P.depth (N.strand l v).1 → (N.strand l v).1 ∈ P.push '' S) :
    (N.strand l v).1 ∈ P.reach S := by
  rcases le_or_gt 1 (P.depth (N.strand l v).1) with h1 | h1
  · exact Or.inl (hpush h1)
  rcases h.settled.collar_cases hv h1.le with h' | ⟨b, h'⟩ | ⟨c, hc, e, hl, rfl⟩
  · linarith [h.settled.shifted.2.1 l h' v hv]
  · linarith [((h.legs.line b l h').2 s hs).1, hy₀ ▸ hd]
  set c' : {c // N.IsOuterCoupon W c} := ⟨c, (h.settled.boundary c hc).2⟩
  obtain ⟨q, hq, hqe⟩ := point_mem_plaque_of_mem_legs hl
  obtain ⟨j, hj, hj'⟩ := h.plaque_mem_core (R := R) c
  obtain rfl : j = Sum.inl c' := hj' c'.2
  obtain rfl : Sum.inl c' = i := by
    by_contra hne
    exact disjoint_left.1 (h.disjoint_centreDisc hne) (hqe ▸ (hj q hq).1) hin
  rw [← hqe]
  exact P.reach_mono hS₁ (h.plaque_mem_reach Z hq)

/-- **A ribbon in the region over an open disc** stays in it back to its start or on to its end. -/
theorem mem_reach_or (i : N.Centre W) {l : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hin : (N.strand l s).1 ∈ P.reach (Z.disc i).openPart) :
    (∀ v ∈ Icc 0 s, (N.strand l v).1 ∈ P.reach (Z.disc i).openPart) ∨
      ∀ v ∈ Icc s 1, (N.strand l v).1 ∈ P.reach (Z.disc i).openPart := by
  rcases hin with hin | ⟨h₁, h₂, h₃⟩
  · obtain ⟨⟨h1, h2⟩, hd⟩ := (mem_push_image_openPart Z).1 hin
    set ρ := max (R.core i) (dist ((centreDisc U i).coord (N.strand l s).1) (centreDisc U i).centre)
    have hρ : ρ < size i := max_lt (hS.core_lt i) h2
    have hρR := hρ.trans (hS.lt_radius i)
    have key : ∀ v ∈ Icc (0 : ℝ) 1, (N.strand l v).1 ∈ (centreDisc U i).within ρ →
        (N.strand l v).1 ∈ P.reach (Z.disc i).openPart := fun v hv hvin =>
      h.strand_mem_reach Z i Subset.rfl hs rfl hd hv
        ((centreDisc U i).within_subset_carrier hρR.le hvin) fun h1 =>
          (mem_push_image_openPart Z).2 ⟨⟨hvin.1, (mem_closedBall.1 hvin.2).trans_lt hρ⟩, h1⟩
    exact (h.near hR i (le_max_left _ _) hρR hs ⟨h1, mem_closedBall.2 (le_max_right _ _)⟩).imp
      (fun hh v hv => key v ⟨hv.1, hv.2.trans hs.2⟩ (hh v hv))
      fun hh v hv => key v ⟨hs.1.trans hv.1, hv.2⟩ (hh v hv)
  have hs' : (N.strand l s).1 ∈ P.reach (Z.disc i).openPart := Or.inr ⟨h₁, h₂, h₃⟩
  rcases h.settled.collar_cases hs h₂.le with h' | ⟨b, h'⟩ | ⟨c, -, e, -, rfl⟩
  · linarith [h.settled.shifted.2.1 l h' s hs]
  · obtain ⟨hmono, hline⟩ := h.legs.line b l h'
    refine Or.inr fun v hv => ?_
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hv.1, hv.2⟩
    refine Or.inr ⟨h₁.trans (hmono.monotoneOn hs hv' hv.1), (hline v hv').1, ?_⟩
    rwa [(hline v hv').2, ← (hline s hs).2]
  · cases e
    · refine Or.inl fun v hv => ?_
      rwa [show v = RibbonGraphB.level false from le_antisymm hv.2 (by
        simpa [RibbonGraphB.level] using hv.1)]
    · refine Or.inr fun v hv => ?_
      rwa [show v = RibbonGraphB.level true from le_antisymm (by
        simpa [RibbonGraphB.level] using hv.2) hv.1]

/-- **Ribbons of `A` start in the discs of the vertices.** -/
theorem starts_mem_reach {i : N.Centre W} (hi : ∀ c, i = Sum.inl c → N.kind c.1 ≠ .edge)
    {l : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : (N.strand l s).1 ∈ P.push '' (Z.disc i).carrier) (hd : 1 < P.depth (N.strand l s).1)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hvs : v ≤ s) :
    (N.strand l v).1 ∈ P.reach (Z.disc i).carrier := by
  have hw := ((mem_push_image_carrier Z).1 hin).1
  have hle := (hS.lt_radius i).le
  have hback : ∀ u ∈ Icc 0 s, (N.strand l u).1 ∈ (centreDisc U i).within (size i) := by
    rcases i with c | b
    swap
    · intro u hu
      obtain ⟨ρ₀, hρ₀, -, hord⟩ := hR.order b
      obtain ⟨h1, h2⟩ := hord _ ⟨(hρ₀.trans (hS.core_lt (Sum.inr b))).le, hle⟩ l s hs
        ((W b).within_subset_carrier hle hw) (mem_closedBall.1 hw.2) u
        ⟨hu.1, hu.2.trans hs.2⟩ hu.2
      exact ⟨h1.1, mem_closedBall.2 h2⟩
    rcases R.confine h.settled h.starred c (hS.core_lt (Sum.inl c)).le (hS.lt_radius (Sum.inl c))
      hs hw with ⟨-, hb⟩ | ⟨hl, -⟩
    · exact hb
    exfalso
    rcases h.outer_cases c with hk | hk | hc
    · obtain ⟨n, top, -, hlg, -, -⟩ := h.settled.vertex c.1 hk
      rw [hlg.1] at hl
      simp at hl
    · exact hi c rfl hk
    · rcases h.settled.line_bottom hc hl with h' | ⟨b, h'⟩
      · linarith [h.settled.shifted.2.1 l h' s hs]
      · linarith [((h.legs.line b l h').2 s hs).1]
  have hvin := hback v ⟨hv.1, hvs⟩
  exact h.strand_mem_reach Z i (Net.Disc.openPart_subset_carrier _) hs rfl hd.le hv
    ((centreDisc U i).within_subset_carrier hle hvin)
    fun h1 => (mem_push_image_carrier Z).2 ⟨hvin, h1⟩

omit hR in
/-- **Ribbons end in the discs of the edges.** -/
theorem ends_mem_push {c : {c // N.IsOuterCoupon W c}} (hc : N.kind c.1 = .edge)
    {l : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : (N.strand l s).1 ∈ P.push '' (Z.disc (Sum.inl c)).carrier) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hsv : s ≤ v) :
    (N.strand l v).1 ∈ P.push '' (Z.disc (Sum.inl c)).carrier := by
  have hw := ((mem_push_image_carrier Z).1 hin).1
  rcases R.confine h.settled h.starred c (hS.core_lt (Sum.inl c)).le (hS.lt_radius (Sum.inl c))
    hs hw with ⟨hl, -⟩ | ⟨-, hb⟩
  · obtain ⟨_, _, hlg, -⟩ := h.settled.edge c.1 hc
    rw [hlg.2] at hl
    simp at hl
  have hvin := hb v ⟨hsv, hv.2⟩
  have hnl : ¬ N.IsLineCoupon c.1 := by
    rintro (⟨b, hb'⟩ | ⟨z, hz⟩) <;> simp [*] at hc
  exact (mem_push_image_carrier Z).2 ⟨hvin, (h.one_lt_depth hnl
    ((U c).within_subset_carrier (hS.lt_radius (Sum.inl c)).le hvin)).le⟩

omit hR in
/-- Over the disc of an outer coupon the network is connected. -/
theorem isPreconnected_coupon (c : {c // N.IsOuterCoupon W c}) :
    IsPreconnected (N.trace ∩ P.push '' (Z.disc (Sum.inl c)).carrier) := by
  classical
  obtain ⟨a, ha, ha2, hsq, htr⟩ := R.square c
  have hr : (U c).radius < (U c).centre 0 := (R.hasRays (Sum.inl c)).interior
  set t := fun j => R.angle (Sum.inl c) j (R.core (Sum.inl c))
  set side : Set Net.Plane :=
    if N.IsLineCoupon c.1 then {z | z 0 ≤ (U c).centre 0} else univ
  set S : Set Net.Plane := {z | z ∈ closedBall (U c).centre (size (Sum.inl c)) ∧ z ∈ side ∧
    (Net.maxAbs (z - (U c).centre) ≤ a ∨
      ∃ j, z = Net.polar (U c).centre (dist z (U c).centre) (t j))}
  have hle := (hS.lt_radius (Sum.inl c)).le
  have hup : ∀ z ∈ closedBall (U c).centre (size (Sum.inl c)), 0 ≤ z 0 := fun z hz => by
    have h1 : dist (z 0) ((U c).centre 0) ≤ dist z (U c).centre := PiLp.dist_apply_le z _ 0
    rw [Real.dist_eq] at h1
    have h3 : size (Sum.inl c) ≤ (U c).radius := hle
    linarith [(abs_le.1 (h1.trans (mem_closedBall.1 hz))).1]
  have hmemc : (U c).centre ∈ S := by
    refine ⟨mem_closedBall_self (hS.pos _).le, ?_, Or.inl (by simp [Net.maxAbs, ha.le])⟩
    simp only [side]
    split_ifs <;> simp
  have hstar : StarConvex ℝ (U c).centre S := by
    rw [starConvex_iff_forall_pos hmemc]
    intro z hz p q hp hq hpq
    obtain ⟨hzb, hzs, hzc⟩ := hz
    have he : p • (U c).centre + q • z - (U c).centre = q • (z - (U c).centre) := by
      rw [show p = 1 - q by linarith]
      module
    refine ⟨(convex_closedBall _ _) (mem_closedBall_self (hS.pos _).le) hzb hp.le hq.le hpq, ?_, ?_⟩
    · simp only [side] at hzs ⊢
      split_ifs with hl
      · rw [if_pos hl] at hzs
        show (p • (U c).centre + q • z) 0 ≤ _
        rw [show p = 1 - q by linarith]
        simp only [mem_ofPred_eq] at hzs
        simp
        nlinarith
      · trivial
    rcases hzc with hm | ⟨j, hj⟩
    · left
      rw [he]
      refine le_trans ?_ hm
      have hq1 : q ≤ 1 := by linarith
      simp only [Net.maxAbs, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hq]
      exact max_le_max (mul_le_of_le_one_left (abs_nonneg _) hq1)
        (mul_le_of_le_one_left (abs_nonneg _) hq1)
    · refine Or.inr ⟨j, ?_⟩
      have hw : z - (U c).centre = dist z (U c).centre • Net.dir (t j) :=
        sub_eq_iff_eq_add'.2 hj
      rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos hq, ← dist_eq_norm, Net.polar,
        mul_smul, ← hw, ← he, add_sub_cancel]
  have himg : N.trace ∩ P.push '' (Z.disc (Sum.inl c)).carrier = (U c).coord.symm '' S := by
    have hiff : ∀ y ∈ (U c).within (size (Sum.inl c)),
        (y ∈ N.trace ∧ 1 ≤ P.depth y ↔ (U c).coord y ∈ S) := by
      intro y hy
      have hyc := (U c).within_subset_carrier hle hy
      refine and_comm.trans (Iff.trans ?_ (and_iff_right hy.2).symm)
      refine and_congr ?_ ?_
      · simp only [side]
        split_ifs with hl
        · show 1 ≤ P.depth y ↔ (U c).coord y 0 ≤ (U c).centre 0
          rw [← not_lt, ← show ¬ (U c).centre 0 < (U c).coord y 0 ↔ _ from not_lt]
          exact not_congr (((h.starred.star c).line hl).1 y hyc).2.2
        · exact iff_of_true (h.one_lt_depth hl hyc).le trivial
      by_cases hp : y ∈ N.plaque c.1 '' RibbonGraphB.unitSquare
      · exact iff_of_true (Or.inl (mem_iUnion.2 ⟨c.1, hp⟩)) (Or.inl ((hsq y).1 hp).2)
      · rw [htr y hyc hp, or_iff_right fun hm => hp ((hsq y).2 ⟨hy.1, hm⟩)]
    ext y
    rw [mem_inter_iff, mem_push_image_carrier]
    constructor
    · rintro ⟨hT, hy, hd⟩
      exact ⟨(U c).coord y, (hiff y hy).1 ⟨hT, hd⟩,
        (U c).coord.left_inv (by rw [(U c).coord_source]; exact hy.1)⟩
    · rintro ⟨z, hz, rfl⟩
      have ht := (U c).mem_target (closedBall_subset_closedBall hle hz.1) (hup z hz.1)
      have hy : (U c).coord.symm z ∈ (U c).within (size (Sum.inl c)) :=
        ⟨(U c).coord_source ▸ (U c).coord.map_target ht, by
          rw [mem_preimage, (U c).coord.right_inv ht]; exact hz.1⟩
      obtain ⟨hT, hd⟩ := (hiff _ hy).2 (by rw [(U c).coord.right_inv ht]; exact hz)
      exact ⟨hT, hy, hd⟩
  rw [himg]
  refine IsPreconnected.image ?_ _ ((U c).continuousOn_coord_symm.mono fun z hz =>
    ⟨closedBall_subset_closedBall hle hz.1, hup z hz.1⟩)
  exact (hstar.isPathConnected hmemc).isConnected.isPreconnected

/-- Over the disc of an insertion the network outside the zone is connected. -/
theorem isPreconnected_bulk (b : X.Bulk) :
    IsPreconnected (N.trace ∩
      P.push '' ((Z.disc (Sum.inr b)).carrier \ ⋃ b', (P.zone b').openPart)) := by
  set V := W b with hV
  set σ := size (Sum.inr b)
  have hσ : σ < V.radius := hS.lt_radius (Sum.inr b)
  have hσ0 : 0 < σ := hS.pos _
  have hrσ : r b < σ := (hR.zone_le b).trans_lt (hS.core_lt (Sum.inr b))
  have hr := R.hasRays (Sum.inr b)
  have hVi : V.radius < V.centre 0 := hr.interior
  set Z₀ := (P.zone b).openPart
  have himg : P.push '' ((Z.disc (Sum.inr b)).carrier \ ⋃ b', (P.zone b').openPart) =
      V.within σ \ Z₀ := by
    have hc : (Z.disc (Sum.inr b)).carrier = V.within σ := by rw [Z.bulk b]; rfl
    have hfix : ∀ y ∈ V.within σ, P.push y = y := fun y hy =>
      h.push_self (V.within_subset_carrier hσ.le hy)
    have hz : ∀ y ∈ V.within σ, (y ∈ ⋃ b', (P.zone b').openPart) ↔ y ∈ Z₀ := by
      refine fun y hy => ⟨fun hu => ?_, fun hu => mem_iUnion.2 ⟨b, hu⟩⟩
      obtain ⟨b', hb'⟩ := mem_iUnion.1 hu
      obtain rfl : b' = b := by
        by_contra hne
        exact disjoint_left.1 (h.insertion.disjoint b' b hne)
          (h.zone_subset b' ((P.zone b').openPart_subset_carrier hb'))
          (V.within_subset_carrier hσ.le hy)
      exact hb'
    rw [hc]
    ext y
    constructor
    · rintro ⟨y', ⟨hy', hyz⟩, rfl⟩
      rw [hfix y' hy']
      exact ⟨hy', fun hh => hyz ((hz y' hy').2 hh)⟩
    · rintro ⟨hy, hyz⟩
      exact ⟨y, ⟨hy, fun hh => hyz ((hz y hy).1 hh)⟩, hfix y hy⟩
  rw [himg]
  set g : X.carrier → Net.Plane := fun x =>
    V.centre + (σ / max σ (dist (V.coord x) V.centre)) • (V.coord x - V.centre)
  have hmax : ∀ x, 0 < max σ (dist (V.coord x) V.centre) := fun x => hσ0.trans_le (le_max_left _ _)
  have hgd : ∀ x, dist (g x) V.centre = min σ (dist (V.coord x) V.centre) := fun x => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hσ0 (hmax x)), ← dist_eq_norm]
    rcases le_total (dist (V.coord x) V.centre) σ with h1 | h1
    · rw [max_eq_left h1, min_eq_right h1, div_self hσ0.ne', _root_.one_mul]
    · rw [max_eq_right h1, min_eq_left h1, div_mul_cancel₀ _ (hσ0.trans_le h1).ne']
  have hgt : ∀ x, g x ∈ closedBall V.centre σ ∧ g x ∈ Net.upper := fun x => by
    have h1 : dist (g x) V.centre ≤ σ := (hgd x).trans_le (min_le_left _ _)
    refine ⟨h1, ?_⟩
    have h2 : dist (g x 0) (V.centre 0) ≤ dist (g x) V.centre := PiLp.dist_apply_le _ _ 0
    rw [Real.dist_eq] at h2
    show 0 ≤ g x 0
    linarith [(abs_le.1 (h2.trans h1)).1]
  set f : X.carrier → X.carrier := fun x => V.coord.symm (g x)
  have hfix : ∀ x ∈ V.within σ, f x = x := fun x hx => by
    show V.coord.symm (g x) = x
    simp only [g, max_eq_left (mem_closedBall.1 hx.2), div_self hσ0.ne', one_smul,
      add_sub_cancel]
    exact V.coord.left_inv (by rw [V.coord_source]; exact hx.1)
  have hAeq : N.trace ∩ (V.carrier \
      ((W b).shrink (r b) (h.exit.bound b).1 (h.exit.bound b).2.le).openPart) =
      N.trace ∩ (V.carrier \ Z₀) := by
    simp only [Z₀, h.zone b, hV]
  have himgA : f '' (N.trace ∩ (V.carrier \ Z₀)) = N.trace ∩ (V.within σ \ Z₀) := by
    refine Subset.antisymm ?_ fun y hy =>
      ⟨y, ⟨hy.1, V.within_subset_carrier hσ.le hy.2.1, hy.2.2⟩, hfix y hy.2.1⟩
    rintro _ ⟨x, ⟨hT, hx, hxz⟩, rfl⟩
    rcases le_or_gt (dist (V.coord x) V.centre) σ with h1 | h1
    · have hxw : x ∈ V.within σ := ⟨hx.1, mem_closedBall.2 h1⟩
      rw [hfix x hxw]
      exact ⟨hT, hxw, hxz⟩
    have ht := V.mem_target (closedBall_subset_closedBall hσ.le (hgt x).1) (hgt x).2
    have hfc : V.coord (f x) = g x := V.coord.right_inv ht
    have hfw : f x ∈ V.within σ :=
      ⟨V.coord_source ▸ V.coord.map_target ht, by rw [mem_preimage, hfc]; exact (hgt x).1⟩
    have hfd : dist (V.coord (f x)) V.centre = σ := by rw [hfc, hgd, min_eq_left h1.le]
    refine ⟨?_, hfw, fun hz => ?_⟩
    · refine (hr.trace_iff _ (V.within_subset_carrier hσ.le hfw)
        (hfd.symm ▸ (hS.core_lt (Sum.inr b)).le)).2 ?_
      obtain ⟨j, hj⟩ := (hr.trace_iff x hx ((hS.core_lt (Sum.inr b)).le.trans h1.le)).1 hT
      refine ⟨j, ?_⟩
      change V.coord (f x) = Net.polar V.centre (dist (V.coord (f x)) V.centre) _
      change V.coord x = Net.polar V.centre (dist (V.coord x) V.centre) _ at hj
      rw [hfd, hfc]
      have hj' := sub_eq_iff_eq_add'.2 hj
      simp only [g, max_eq_right h1.le, Net.polar, hj', smul_smul,
        div_mul_cancel₀ _ (hσ0.trans h1).ne']
    · linarith [(h.mem_zone_iff.1 hz).2, hfd]
  rw [← himgA, ← hAeq]
  refine (h.exit.connected b).image _ ?_
  refine V.continuousOn_coord_symm.comp ?_
    fun x hx => ⟨closedBall_subset_closedBall hσ.le (hgt x).1, (hgt x).2⟩
  have hc : ContinuousOn V.coord (N.trace ∩ (V.carrier \
      ((W b).shrink (r b) (h.exit.bound b).1 (h.exit.bound b).2.le).openPart)) :=
    V.continuousOn_coord.mono fun x hx => hx.2.1
  exact continuousOn_const.add ((continuousOn_const.div
    (continuousOn_const.sup ((continuous_id.dist continuous_const).comp_continuousOn hc))
      fun x _ => (hmax x).ne').smul (hc.sub continuousOn_const))

end IsNormal

end DefectTQFT.FRS.Network

end
