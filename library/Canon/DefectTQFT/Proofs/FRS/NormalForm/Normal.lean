/-
Networks in normal form in a model, before the net is read off.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.StarFaces
import Canon.DefectTQFT.Proofs.FRS.NormalForm.StarLaws
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region

/-!
# Networks in normal form

A network is normal in a model when it is settled for the collar of the model, starred, with
straight legs and with single exits out of the zones of the model, around which the embedding is
the identity.  Outside the cores of its rays such a network consists of ribbons in the slice.

## Main definitions

* `DefectTQFT.FRS.Network.IsNormal N P W U r`: normal networks.
* `DefectTQFT.FRS.Network.RayData.Outside`: the points outside the open cores.

## Main results

* `DefectTQFT.FRS.Network.IsNormal.exists_rayData`: rays with cores holding the zones.
* `DefectTQFT.FRS.Network.IsNormal.exists_strand`: points outside the cores are on planar ribbons.
* `DefectTQFT.FRS.Network.IsNormal.link`: where such ribbons start and end.
-/

open CategoryTheory MonoidalCategory Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- The network is settled, starred and has straight legs for the collar of the model, whose
zones are the discs of the single exits, and the embedding is the identity around the discs of the
insertions. -/
structure IsNormal (N : Network X) (P : Model D) (W : X.Bulk → Net.Disc X.carrier)
    (U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier) (r : X.Bulk → ℝ) : Prop where
  settled : N.IsSettled D P.depth P.proj W
  insertion : IsInsertionDiscs W
  starred : N.IsStarred W U P.depth P.proj
  legs : N.HasStraightLegs P.depth P.proj
  exit : N.HasSingleExit W r
  zone : ∀ b, P.zone b = (W b).shrink (r b) (exit.bound b).1 (exit.bound b).2.le
  push_eq : ∀ b, ∀ x ∈ (W b).carrier, P.push =ᶠ[𝓝 x] id

/-- The point lies outside the open cores. -/
def RayData.Outside {N : Network X} {W : X.Bulk → Net.Disc X.carrier}
    {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} (R : RayData N U) (x : X.carrier) :
    Prop :=
  ∀ i, x ∈ (centreDisc U i).carrier →
    R.core i ≤ dist ((centreDisc U i).coord x) (centreDisc U i).centre

/-- At the insertions the cores hold the zones, and from somewhat smaller circles on the ribbons
run outwards. -/
structure RayData.Fits {N : Network X} {W : X.Bulk → Net.Disc X.carrier}
    {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} (R : RayData N U) (r : X.Bulk → ℝ) :
    Prop where
  zone_le : ∀ b, r b ≤ R.core (Sum.inr b)
  order : ∀ b, ∃ ρ₀ < R.core (Sum.inr b),
    (∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ (W b).carrier →
      dist ((W b).coord (N.plaque c q)) (W b).centre < ρ₀) ∧
    ∀ ρ ∈ Icc ρ₀ (W b).radius, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand i s).1 ∈ (W b).carrier →
      dist ((W b).coord (N.strand i s).1) (W b).centre ≤ ρ → ∀ s' ∈ Icc (0 : ℝ) 1, s' ≤ s →
        (N.strand i s').1 ∈ (W b).carrier ∧
          dist ((W b).coord (N.strand i s').1) (W b).centre ≤ ρ

namespace IsNormal

variable {N : Network X} {P : Model D} {W : X.Bulk → Net.Disc X.carrier}
  {U : {c // N.IsOuterCoupon W c} → Net.Disc X.carrier} {r : X.Bulk → ℝ}
  (h : N.IsNormal P W U r)
include h

theorem push_self {b : X.Bulk} {x : X.carrier} (hx : x ∈ (W b).carrier) : P.push x = x :=
  (h.push_eq b x hx).eq_of_nhds

theorem eq_of_push_mem {b : X.Bulk} {x : X.carrier} (hx : P.push x ∈ (W b).carrier) :
    P.push x = x := by
  have e := P.injective_push (h.push_self hx)
  rw [e]

theorem mem_zone_iff {b : X.Bulk} {x : X.carrier} :
    x ∈ (P.zone b).openPart ↔
      x ∈ (W b).chart.source ∧ dist ((W b).coord x) (W b).centre < r b := by
  rw [h.zone b]
  rfl

theorem zone_subset (b : X.Bulk) : (P.zone b).carrier ⊆ (W b).carrier := by
  rw [h.zone b]
  exact (W b).carrier_shrink_subset _ _

/-- An outer coupon is a vertex, an edge or lies on the line of depth `1`. -/
theorem outer_cases (c : {c // N.IsOuterCoupon W c}) :
    N.kind c.1 = .vertex ∨ N.kind c.1 = .edge ∨ N.IsLineCoupon c.1 := by
  cases hk : N.kind c.1 with
  | vertex => exact Or.inl rfl
  | edge => exact Or.inr (Or.inl rfl)
  | pair b => exact absurd hk (h.settled.not_fragment c b).1
  | bulkField b => exact absurd hk (h.settled.not_fragment c b).2
  | boundaryVertex y => exact Or.inr (Or.inr (Or.inr ⟨y, hk⟩))
  | boundaryField b => exact Or.inr (Or.inr (Or.inl ⟨b, hk⟩))

/-- Away from the line the discs are deeper than depth `1`. -/
theorem one_lt_depth {c : {c // N.IsOuterCoupon W c}} (hc : ¬ N.IsLineCoupon c.1) {x : X.carrier}
    (hx : x ∈ (U c).carrier) : 1 < P.depth x := by
  refine (h.starred.star c).deep ?_ x hx
  rcases h.outer_cases c with h1 | h1 | h1
  exacts [Or.inl h1, Or.inr h1, absurd h1 hc]

/-- Rays at all centres whose cores hold the zones. -/
theorem exists_rayData : ∃ R : RayData N U, R.Fits r := by
  obtain ⟨R⟩ := Network.exists_rayData h.settled h.insertion h.starred
  choose Rb t hRb hRbW hinj htr hins hord using h.settled.exits
  let m : X.Bulk → ℝ := fun b => max (max (R.core (Sum.inr b)) (r b)) (Rb b)
  have hm : ∀ b, m b < (W b).radius := fun b =>
    max_lt (max_lt (R.hasRays (Sum.inr b)).lt (h.exit.bound b).2) (hRbW b)
  let core : N.Centre W → ℝ :=
    Sum.elim (fun c => R.core (Sum.inl c)) fun b => (m b + (W b).radius) / 2
  have hmc : ∀ b, m b < core (Sum.inr b) := fun b => by
    simp only [core, Sum.elim_inr]; linarith [hm b]
  have hle : ∀ i, R.core i ≤ core i := by
    rintro (c | b)
    exacts [le_rfl, (le_max_left _ _).trans ((le_max_left _ _).trans (hmc b).le)]
  have hconst : ∀ b j ρ, R.angle (Sum.inr b) j ρ = R.angle (Sum.inr b) j (core (Sum.inr b)) :=
    fun b j ρ => (R.constant _ (fun _ e => absurd e Sum.inr_ne_inl) j ρ).trans
      (R.constant _ (fun _ e => absurd e Sum.inr_ne_inl) j _).symm
  refine ⟨{
    core := core, count := R.count, angle := R.angle
    hasRays := ?_
    inside := fun i c q hq hm => (R.inside i c q hq hm).trans_le (hle i)
    constant := ?_
    square := R.square
    bent := R.bent }, ⟨fun b => (le_max_right _ _).trans ((le_max_left _ _).trans (hmc b).le),
      fun b => ⟨Rb b, (le_max_right _ _).trans_lt (hmc b), hins b, hord b⟩⟩⟩
  · rintro (c | b)
    · exact R.hasRays (Sum.inl c)
    · have hb := R.hasRays (Sum.inr b)
      refine ⟨hb.pos, hb.radius.trans_le (hle _),
        by show (m b + (W b).radius) / 2 < (W b).radius; linarith [hm b], hb.interior,
        hb.smooth, hb.separated, fun j ρ _ => hconst b j ρ, fun x hx hd => ?_⟩
      rw [hb.trace_iff x hx ((hle _).trans hd)]
      simp only [fun j => hconst b j (R.core (Sum.inr b))]
  · rintro (c | b) hi
    · exact R.constant _ hi
    · exact hconst b

variable {R : RayData N U} (hR : R.Fits r)

/-- The squares of the outer coupons lie in their discs, inside the cores. -/
theorem plaque_mem_core (c : Fin N.graph.coupons) :
    ∃ i : N.Centre W, (∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ (centreDisc U i).carrier ∧
        dist ((centreDisc U i).coord (N.plaque c q)) (centreDisc U i).centre < R.core i) ∧
      ∀ hc : N.IsOuterCoupon W c, i = Sum.inl ⟨c, hc⟩ := by
  rcases h.settled.coupon_cases c with hc | ⟨-, -, b, hb⟩
  · obtain ⟨a, ha, ha2, hsq, -⟩ := R.square ⟨c, hc⟩
    refine ⟨Sum.inl ⟨c, hc⟩, fun q hq => ?_, fun _ => rfl⟩
    obtain ⟨h1, h2⟩ := (hsq _).1 (mem_image_of_mem _ hq)
    have h3 : dist ((U ⟨c, hc⟩).coord (N.plaque c q)) (U ⟨c, hc⟩).centre <
        R.core (Sum.inl ⟨c, hc⟩) := by
      rw [dist_eq_norm]
      linarith [Net.norm_le_two_mul_maxAbs ((U ⟨c, hc⟩).coord (N.plaque c q) -
        (U ⟨c, hc⟩).centre)]
    exact ⟨⟨h1, mem_closedBall.2 (h3.trans (R.hasRays (Sum.inl ⟨c, hc⟩)).lt).le⟩, h3⟩
  · refine ⟨Sum.inr b, fun q hq => ?_, fun hc => ?_⟩
    · have hm := (W b).openPart_subset_carrier (hb (mem_image_of_mem _ hq))
      exact ⟨hm, R.inside (Sum.inr b) c q hq hm⟩
    · have h0 : ((0 : ℝ), (0 : ℝ)) ∈ RibbonGraphB.unitSquare := by constructor <;> simp
      exact absurd ((W b).openPart_subset_carrier (hb (mem_image_of_mem _ h0)))
        (disjoint_left.1 (hc b) (mem_image_of_mem _ h0))

theorem not_plaque_of_outside {x : X.carrier} (hx : R.Outside x) (c : Fin N.graph.coupons) :
    x ∉ N.plaque c '' RibbonGraphB.unitSquare := by
  rintro ⟨q, hq, rfl⟩
  obtain ⟨i, hi, -⟩ := h.plaque_mem_core (R := R) c
  exact not_lt.2 (hx i (hi q hq).1) (hi q hq).2

include hR

theorem isPlanar_of_outside {i : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : R.Outside (N.strand i s).1) : N.IsPlanar i := by
  intro b above hv
  obtain ⟨h1, h2⟩ := h.mem_zone_iff.1 (h.zone b ▸ h.exit.column b i above hv s hs)
  have hm : (N.strand i s).1 ∈ (W b).carrier :=
    ⟨h1, mem_closedBall.2 (h2.trans (h.exit.bound b).2).le⟩
  exact not_lt.2 ((hR.zone_le b).trans (hx (Sum.inr b) hm)) h2

/-- **Outside the cores** the points of the network are on planar ribbons, at inner times save at
the starts of the legs. -/
theorem exists_strand {x : X.carrier} (hx : R.Outside x) (hT : x ∈ N.trace) :
    ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, (N.strand i s).1 = x ∧ N.IsPlanar i ∧
      (P.depth x = 0 ∨ s ∈ Ioo (0 : ℝ) 1) := by
  rcases hT with hc | hT
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hc
    exact absurd hc (h.not_plaque_of_outside hx c)
  obtain ⟨i, hT⟩ := mem_iUnion.1 hT
  obtain ⟨s, hs, rfl⟩ := hT
  have hp := h.isPlanar_of_outside hR hs hx
  refine ⟨i, s, hs, rfl, hp, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨e, rfl⟩ : ∃ e, s = RibbonGraphB.level e := by
    rcases hs.1.eq_or_lt with h0 | h0
    · exact ⟨false, by simp [RibbonGraphB.level, h0]⟩
    · rcases hs.2.eq_or_lt with h1 | h1
      · exact ⟨true, by simp [RibbonGraphB.level, h1]⟩
      · exact absurd ⟨h0, h1⟩ hcon.2
  rcases h.settled.source hp e with ⟨rfl, b, hb⟩ | ⟨c, hc⟩
  · refine hcon.1 ?_
    rw [show RibbonGraphB.level false = 0 from rfl, (h.settled.leg b i hb).1]
    exact (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)
  · exact h.not_plaque_of_outside hx c (point_mem_plaque_of_mem_legs hc)

/-- **A link.** A ribbon with a deep point outside the cores carries `A`, ends at the bottom of
an outer edge and starts at an outer coupon which is no edge, or in the disc of an insertion. -/
theorem link {i : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : R.Outside (N.strand i s).1) (hd : 1 < P.depth (N.strand i s).1) :
    N.colouring.ribbon i = A ∧
      (∃ e : {c // N.IsOuterCoupon W c}, N.kind e.1 = .edge ∧
        (i, true) ∈ N.graph.legs e.1 false) ∧
      ((∃ c : {c // N.IsOuterCoupon W c}, N.kind c.1 ≠ .edge ∧
          (i, false) ∈ N.graph.legs c.1 true) ∨
        ∃ b, (N.strand i 0).1 ∈ (W b).carrier) := by
  have hp := h.isPlanar_of_outside hR hs hx
  obtain ⟨c, hc⟩ : ∃ c, (i, false) ∈ N.graph.legs c true := by
    rcases h.settled.source hp false with ⟨-, b, hb⟩ | hc
    · linarith [((h.legs.line b i hb).2 s hs).1]
    · exact hc
  have hA := h.settled.colour_of_deep h.legs hp hs hd
  have hbulk : ∀ b c', (N.strand i 1).1 ∈ N.plaque c' '' RibbonGraphB.unitSquare →
      N.plaque c' '' RibbonGraphB.unitSquare ⊆ (W b).openPart → False := by
    rintro b c' ⟨q, hq, he⟩ hsub
    obtain ⟨ρ₀, hρ₀, hins, hord⟩ := hR.order b
    have hm := (W b).openPart_subset_carrier (hsub (mem_image_of_mem _ hq))
    have hlt := hins c' q hq hm
    obtain ⟨h1, h2⟩ := hord ρ₀ ⟨le_rfl, (hρ₀.trans (R.hasRays (Sum.inr b)).lt).le⟩ i 1
      ⟨zero_le_one, le_rfl⟩ (he ▸ hm) (he ▸ hlt.le) s hs hs.2
    linarith [show R.core (Sum.inr b) ≤ dist ((W b).coord (N.strand i s).1) (W b).centre from
      hx (Sum.inr b) h1]
  rcases h.settled.target c i hc with hm | ⟨-, hto⟩
  · linarith [h.settled.shifted.2.1 i hm s hs]
  refine ⟨hA, ?_, ?_⟩
  · rcases hto with ⟨b, -, c', hc', hl⟩ | ⟨e, he, hei⟩
    · exact (hbulk b c' (point_mem_plaque_of_mem_legs (List.mem_of_getElem? hl))
        ((h.settled.fragment b).2.2 c' (Or.inr hc')).2).elim
    rcases h.settled.coupon_cases e with ho | ⟨-, -, b, hb⟩
    · exact ⟨⟨e, ho⟩, he, hei⟩
    · exact (hbulk b e (point_mem_plaque_of_mem_legs hei) hb).elim
  · rcases h.settled.coupon_cases c with ho | ⟨-, -, b, hb⟩
    · refine Or.inl ⟨⟨c, ho⟩, fun he => ?_, hc⟩
      obtain ⟨a, b, hl, -⟩ := h.settled.edge c he
      rw [hl.2] at hc
      simp at hc
    · exact Or.inr ⟨b, (W b).openPart_subset_carrier (hb (point_mem_plaque_of_mem_legs hc))⟩

end IsNormal

end DefectTQFT.FRS.Network

end
