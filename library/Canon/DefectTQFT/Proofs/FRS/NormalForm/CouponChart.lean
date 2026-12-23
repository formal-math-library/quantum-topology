/-
Discs around outer coupons in which the network is a square with rays.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.CouponCurves
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SquareDisc

/-!
# Discs around outer coupons

Around an outer coupon of a settled network with straight legs, inside any neighbourhood of its
square, there is a disc of radius `6` in which the coupon is the square `[-1, 1]²` about the
centre and the rest of the network consists of rays from it; at a boundary coupon the line of
depth `1` is the vertical diameter, and the line of the collar at a field runs out along a ray.

## Main definitions

* `DefectTQFT.FRS.Network.OnRay x o q`: the rays beyond the square.
* `DefectTQFT.FRS.Network.IsCouponChart`: the discs.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.exists_couponChart`: they exist.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {W : X.Bulk → Net.Disc X.carrier}

/-- The part outside the open square of the ray from the centre through `(x, o)`. -/
def OnRay (x o : ℝ) (q : ℝ × ℝ) : Prop :=
  1 ≤ q.2 * o ∧ q.1 = x * (o * q.2)

/-- The disc `U` reads the coupon `c` as the square about its centre and the network around it as
rays from the square; a boundary coupon crosses depth `1` along the vertical diameter, and of the
lines of the collar over the insertions only that of its own field meets the disc, along the ray
of its leg beyond the square. -/
structure IsCouponChart (N : Network X) (W : X.Bulk → Net.Disc X.carrier)
    (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier) (c : Fin N.graph.coupons)
    (U : Net.Disc X.carrier) : Prop where
  radius : U.radius = 6
  interior : U.carrier ⊆ (𝓡∂ 2).interior X.carrier
  half : N.IsLineCoupon c → ∀ x ∈ U.carrier, 1 / 2 < depth x
  deep : (N.kind c = .vertex ∨ N.kind c = .edge) → ∀ x ∈ U.carrier, 1 < depth x
  apart : ∀ b, Disjoint U.carrier (W b).carrier
  only : ∀ c', c' ≠ c → Disjoint (N.plaque c' '' unitSquare) U.carrier
  square : ∀ x, x ∈ N.plaque c '' unitSquare ↔
    x ∈ U.chart.source ∧ U.rel x ∈ Plane.closedSquare
  rays : ∃ (n : ℕ) (a o : Fin n → ℝ), 0 < n ∧ (N.kind c = .edge → n = 2) ∧
    (∀ j, a j ∈ Ioo (-1 : ℝ) 1 ∧ (o j = 1 ∨ o j = -1)) ∧
    Function.Injective (fun j => (a j, o j)) ∧
    ∀ x ∈ U.carrier, x ∉ N.plaque c '' unitSquare →
      (x ∈ N.trace ↔ ∃ j, OnRay (a j) (o j) (U.rel x))
  line : N.IsLineCoupon c → ∀ x ∈ U.carrier,
    (depth x = 1 ↔ (U.rel x).1 = 0) ∧ (depth x < 1 ↔ 0 < (U.rel x).1)
  field : ∀ b, N.kind c = .boundaryField b → ∃ a ∈ Ioo (0 : ℝ) 1,
    (∀ x ∈ U.carrier, OnRay a (-1) (U.rel x) → x ∈ collarLine depth proj (X.bdryPt b)) ∧
    (∀ x ∈ U.carrier, x ∈ collarLine depth proj (X.bdryPt b) →
      x ∈ N.plaque c '' unitSquare ∨ OnRay a (-1) (U.rel x)) ∧
    ∀ r, N.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U.carrier →
      OnRay a (-1) (U.rel (N.strand r s).1)
  lines : ∀ b, N.kind c ≠ .boundaryField b →
    Disjoint U.carrier (collarLine depth proj (X.bdryPt b))

namespace IsSettled

variable (hN : N.IsSettled D depth proj W)
include hN

omit hN in
/-- The outward direction of a base is `1` or `-1`. -/
private theorem outward_cases (top : Bool) : outward top = 1 ∨ outward top = -1 := by
  cases top <;> simp [outward]

variable {c : Fin N.graph.coupons} {x₀ : ℝ} {O : Set (ℝ × ℝ)} {G : ℝ × ℝ → X.carrier}
  {a : N.LegIndex c → ℝ} {g : N.LegIndex c → ℝ → ℝ} {σ : N.LegIndex c → ℝ} {ε : ℝ}

/-- What a disc around `c` has to avoid: the other coupons, the discs about the insertions and the
ribbons away from the stubs of the legs. -/
private def bad (N : Network X) (W : X.Bulk → Net.Disc X.carrier) (c : Fin N.graph.coupons)
    (σ : N.LegIndex c → ℝ) : Set X.carrier :=
  (⋃ c' ∈ {c' | c' ≠ c}, N.plaque c' '' unitSquare) ∪
    ((⋃ b, (W b).carrier) ∪
      ⋃ r ∈ {r | N.IsPlanar r}, (fun u => (N.strand r u).1) ''
        {u ∈ Icc (0 : ℝ) 1 | ∀ j : N.LegIndex c, (legAt j).1 = r → σ j ≤ |u - level (legAt j).2|})

/-- A neighbourhood of the square in the parameters avoids all that and stays deep. -/
private theorem exists_nbhd (hG : N.IsCouponParam c x₀ O G)
    (hc : N.IsOuterCoupon W c) (hC : N.IsLegCurves depth c O G a g σ ε)
    (hhalf : N.IsLineCoupon c → ∀ q ∈ unitSquare, 1 / 2 < depth (N.plaque c q))
    {V : Set X.carrier} (hV : IsOpen V) (hcV : N.plaque c '' unitSquare ⊆ V) :
    ∃ O₂ : Set (ℝ × ℝ), IsOpen O₂ ∧ Plane.closedSquare ⊆ O₂ ∧ O₂ ⊆ O ∧
      ∀ q ∈ O₂, |q.2| < 1 + ε ∧ G q ∈ V ∧ (N.IsLineCoupon c → 1 / 2 < depth (G q)) ∧
        ((N.kind c = .vertex ∨ N.kind c = .edge) → 1 < depth (G q)) ∧ G q ∉ bad N W c σ := by
  have hdc : Continuous depth := hN.isCollar.1.contMDiff.continuous
  set K : Fin N.graph.ribbons → Set ℝ := fun r => {u ∈ Icc (0 : ℝ) 1 |
    ∀ j : N.LegIndex c, (legAt j).1 = r → σ j ≤ |u - level (legAt j).2|}
  have hbad : IsClosed (bad N W c σ) := by
    refine ((toFinite _).isClosed_biUnion fun c' _ => ?_).union
      ((isClosed_iUnion_of_finite fun b => (W b).isClosed_carrier).union
        ((toFinite _).isClosed_biUnion fun r _ => ?_))
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (N.plaque_contMDiffOn c').continuousOn).isClosed
    · have hK : IsClosed (K r) := by
        have : K r = Icc (0 : ℝ) 1 ∩ ⋂ j : N.LegIndex c, ⋂ (_ : (legAt j).1 = r),
            {u | σ j ≤ |u - level (legAt j).2|} := by
          ext u
          simp [K]
        rw [this]
        exact isClosed_Icc.inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
      exact ((isCompact_Icc.of_isClosed_subset hK fun u hu => hu.1).image_of_continuousOn
        ((N.continuousOn_fst_strand r).mono fun u hu => hu.1)).isClosed
  have hbadc : Disjoint (N.plaque c '' unitSquare) (bad N W c σ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ (h | h | h)
    · obtain ⟨c', hc', u', hu', e⟩ := mem_iUnion₂.1 h
      exact hc' (N.plaque_injective c' c u' hu' u hu e).1
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hc b) (mem_image_of_mem _ hu) hb
    · obtain ⟨r, hr, s, hs, e⟩ := mem_iUnion₂.1 h
      obtain ⟨e', top, hl, rfl, -⟩ :=
        exists_level_of_mem_plaque hs.1 (hN.slice r hr s hs.1) hu e
      obtain ⟨i, hi⟩ := exists_legAt hl
      have h := hs.2 ⟨top, i⟩ (by rw [hi])
      rw [hi] at h
      simp only [sub_self, abs_zero] at h
      linarith [hC.width ⟨top, i⟩]
  set dep : Set X.carrier := {x | N.IsLineCoupon c → 1 / 2 < depth x} ∩
    {x | (N.kind c = .vertex ∨ N.kind c = .edge) → 1 < depth x}
  have hdep : IsOpen dep := by
    have key : ∀ (p : Prop) (t : ℝ), IsOpen {x : X.carrier | p → t < depth x} := fun p t => by
      by_cases hp : p
      · simpa [hp] using isOpen_lt continuous_const hdc
      · simp [hp]
    exact (key _ _).inter (key _ _)
  refine ⟨(O ∩ G ⁻¹' (V ∩ dep ∩ (bad N W c σ)ᶜ)) ∩ {q | |q.2| < 1 + ε},
    (hG.smooth.continuousOn.isOpen_inter_preimage hG.isOpen
      ((hV.inter hdep).inter hbad.isOpen_compl)).inter
        (isOpen_lt (continuous_snd.abs) continuous_const), fun q hq => ?_, fun q hq => hq.1.1,
    fun q hq => ⟨hq.2, hq.1.2.1.1, hq.1.2.1.2.1, hq.1.2.1.2.2, hq.1.2.2⟩⟩
  have hm : G q ∈ N.plaque c '' unitSquare := hG.image ▸ mem_image_of_mem G hq
  refine ⟨⟨hG.square hq, ⟨hcV hm, ?_⟩, disjoint_left.1 hbadc hm⟩,
    (abs_le.2 hq.2).trans_lt (by linarith [hC.pos])⟩
  obtain ⟨u, hu, e⟩ := hm
  exact ⟨fun hl => e ▸ hhalf hl u hu, fun hv => e ▸ hN.depth_plaque hv hu⟩

omit hN in
/-- A height within `1 + ε` of the axis is at most `1 + ε` outwards of either base. -/
private theorem height_le {b : ℝ} {top : Bool} (hb : |b| < 1 + ε) :
    b * outward top ≤ 1 + ε := by
  rcases outward_cases top with h | h <;> rw [h] <;> linarith [le_abs_self b, neg_abs_le b]

/-- **Discs around outer coupons exist.** -/
theorem exists_couponChart (hlegs : N.HasStraightLegs depth proj) (hc : N.IsOuterCoupon W c)
    (hhalf : N.IsLineCoupon c → ∀ q ∈ unitSquare, 1 / 2 < depth (N.plaque c q))
    {V : Set X.carrier} (hV : IsOpen V) (hcV : N.plaque c '' unitSquare ⊆ V) :
    ∃ U, N.IsCouponChart W depth proj c U ∧ U.carrier ⊆ V := by
  classical
  obtain ⟨x₀, O, G, ax, g, σ, ε, -, hG, hC⟩ := hN.exists_legCurves hc
  set o : N.LegIndex c → ℝ := fun j => outward j.1
  have ho : ∀ j, o j = 1 ∨ o j = -1 := fun j => outward_cases j.1
  have hdist : Function.Injective fun j => (ax j, o j) := hC.injective
  obtain ⟨O₂, hO₂, hQO, hO₂O, hO₂m⟩ := hN.exists_nbhd hG hc hC hhalf hV hcV
  obtain ⟨S, Φ, hS, hQS, hSO, hΦ, hΦi, hΦb, hΦR, hΦsq, hΦQ, hΦray⟩ :=
    Plane.exists_squareCoords (e := o) (x := ax) (c := g) ho hC.place
      (fun i j hij he h => hij (hdist (Prod.ext h he))) hC.smooth hC.start hC.axis hO₂ hQO
      (R := 7) (by norm_num)
  have hSO' : S ⊆ O := hSO.trans hO₂O
  obtain ⟨U, hUR, hUint, hpoint, himage, hinside, hconn⟩ := Net.exists_squareDisc hG.isOpen
    hG.smooth hG.injOn hG.bijective hS hSO' hΦ hΦi hΦb hΦR
  have hsrc : U.carrier ⊆ U.chart.source := inter_subset_left
  have hgood : ∀ x ∈ U.carrier, x ∈ V ∧ (N.IsLineCoupon c → 1 / 2 < depth x) ∧
      ((N.kind c = .vertex ∨ N.kind c = .edge) → 1 < depth x) ∧ x ∉ bad N W c σ := fun x hx => by
    obtain ⟨q, hq, rfl, -⟩ := hpoint x (hsrc hx)
    exact (hO₂m q (hSO hq)).2
  have honly : ∀ c', c' ≠ c → Disjoint (N.plaque c' '' unitSquare) U.carrier := fun c' hc' =>
    disjoint_left.2 fun x hx hxU => (hgood x hxU).2.2.2 (Or.inl (mem_biUnion hc' hx))
  have hapart : ∀ b, Disjoint U.carrier (W b).carrier := fun b => disjoint_left.2 fun x hxU hx =>
    (hgood x hxU).2.2.2 (Or.inr (Or.inl (mem_iUnion.2 ⟨b, hx⟩)))
  have hplane : ∀ x, x ∈ N.plaque c '' unitSquare ↔
      x ∈ U.chart.source ∧ U.rel x ∈ Plane.closedSquare := fun x => by
    refine ⟨fun hx => ?_, fun ⟨hx, hxQ⟩ => ?_⟩
    · rw [← hG.image] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      have h := (hΦsq q (hQS hq)).2 hq
      obtain ⟨h1, h2⟩ := himage q (hQS hq) h
      exact ⟨h1, h2 ▸ h⟩
    · obtain ⟨q, hq, rfl, hr⟩ := hpoint x hx
      rw [hr, hΦsq q hq] at hxQ
      exact hG.image ▸ mem_image_of_mem G hxQ
  -- points of the network are on the graphs
  have hgraph : ∀ x ∈ U.carrier, x ∉ N.plaque c '' unitSquare → x ∈ N.trace →
      ∃ j, OnRay (ax j) (o j) (U.rel x) ∧
        ∃ s ∈ Icc (0 : ℝ) 1, (N.strand (legAt j).1 s).1 = x := by
    intro x hx hxc hxT
    obtain ⟨-, -, -, hxb⟩ := hgood x hx
    rcases hxT with hxT | hxT
    · obtain ⟨c', hx'⟩ := mem_iUnion.1 hxT
      rcases eq_or_ne c' c with rfl | h
      · exact absurd hx' hxc
      · exact absurd (Or.inl (mem_biUnion h hx') : x ∈ bad N W c σ) hxb
    obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 hxT
    change (N.strand r s).1 = x at e
    have hr : N.IsPlanar r := hN.isPlanar_of_notMem hs fun b hb =>
      hxb (Or.inr (Or.inl (mem_iUnion.2 ⟨b, e ▸ (W b).openPart_subset_carrier hb⟩)))
    obtain ⟨j, hj, hjs⟩ : ∃ j : N.LegIndex c, (legAt j).1 = r ∧
        |s - level (legAt j).2| < σ j := by
      by_contra hno
      push Not at hno
      exact hxb (Or.inr (Or.inr (mem_biUnion (show r ∈ {r | N.IsPlanar r} from hr)
        ⟨s, ⟨hs, hno⟩, e⟩)))
    set s' := |s - level (legAt j).2|
    have hss : level (legAt j).2 - outward (legAt j).2 * s' = s := by
      simp only [s']
      cases (legAt j).2 <;> simp only [level, outward, Bool.false_eq_true, ↓reduceIte]
      · rw [abs_of_nonneg (by linarith [hs.1])]; ring
      · rw [abs_of_nonpos (by linarith [hs.2])]; ring
    obtain ⟨q', hq', e', hq2, hq1⟩ := hC.forward j s' ⟨abs_nonneg _, hjs.le⟩
    rw [hss, hj, e] at e'
    obtain ⟨q, hq, eq, hrl⟩ := hpoint x (hsrc hx)
    obtain rfl : q' = q := hG.injOn hq' (hSO' hq) (e'.trans eq.symm)
    refine ⟨j, ?_, s, hs, by rw [hj]; exact e⟩
    rw [hrl]
    exact (hΦray j q' hq).1 ⟨hq2, hq1 (height_le (hO₂m q' (hSO hq)).1)⟩
  have hray : ∀ j, ∀ x ∈ U.carrier, OnRay (ax j) (o j) (U.rel x) →
      ∃ s ∈ Icc (0 : ℝ) 1, (N.strand (legAt j).1 s).1 = x := by
    intro j x hx hon
    obtain ⟨q, hq, rfl, hrl⟩ := hpoint x (hsrc hx)
    rw [hrl] at hon
    obtain ⟨h1, h2⟩ := (hΦray j q hq).2 hon
    obtain ⟨s, hs, e⟩ := hC.backward j q.2 ⟨h1, height_le (hO₂m q (hSO hq)).1⟩
    exact ⟨s, hs, e.trans (congrArg G (Prod.ext h2.symm rfl))⟩
  have htrace : ∀ (r : Fin N.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      (N.strand r s).1 ∈ N.trace := fun r s hs =>
    Or.inr (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)
  have hsame : ∀ {r : Fin N.graph.ribbons} {s : ℝ} {x : X.carrier}, s ∈ Icc (0 : ℝ) 1 →
      (N.strand r s).1 = x → x ∈ U.carrier → x ∉ N.plaque c '' unitSquare →
      ∃ j, OnRay (ax j) (o j) (U.rel x) ∧ (legAt j).1 = r := by
    intro r s x hs e hx hxc
    obtain ⟨j, hj, s', hs', e'⟩ := hgraph x hx hxc (e ▸ htrace r s hs)
    refine ⟨j, hj, (hN.eq_of_fst_eq (hC.planar j) ?_ hs' hs (e'.trans e.symm)).1⟩
    exact hN.isPlanar_of_notMem hs fun b hb => disjoint_left.1 (hapart b) hx
      ((W b).openPart_subset_carrier (e ▸ hb))
  refine ⟨U, ⟨hUR, hUint, fun hl x hx => (hgood x hx).2.1 hl,
    fun hv x hx => (hgood x hx).2.2.1 hv, hapart, honly, hplane, ?_, ?_, ?_, ?_⟩,
    fun x hx => (hgood x hx).1⟩
  · -- the rays
    set ι := Fintype.equivFin (N.LegIndex c)
    have := hN.nonempty_legIndex hc
    refine ⟨Fintype.card (N.LegIndex c), fun i => ax (ι.symm i), fun i => o (ι.symm i),
      Fintype.card_pos, hN.card_legIndex_edge, fun i => ⟨hC.place _, ho _⟩,
      hdist.comp ι.symm.injective, fun x hx hxc => ⟨fun hT => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
    · obtain ⟨j, hj, -⟩ := hgraph x hx hxc hT
      exact ⟨ι j, by simpa using hj⟩
    · obtain ⟨s, hs, e⟩ := hray _ x hx hi
      exact e ▸ htrace _ _ hs
  · -- the line
    intro hl
    have hzero : ∀ x ∈ U.carrier, depth x = 1 ↔ (U.rel x).1 = 0 := by
      intro x hx
      by_cases hxc : x ∈ N.plaque c '' unitSquare
      · obtain ⟨hxs, hxQ⟩ := (hplane x).1 hxc
        obtain ⟨q, hq, rfl, hrl⟩ := hpoint x hxs
        rw [hrl] at hxQ ⊢
        have hqQ := (hΦsq q hq).1 hxQ
        exact (hC.depth_eq hl q hqQ).1.trans (hΦQ q hqQ).2.1.symm
      constructor
      · intro hd
        obtain ⟨r, hr, s, hs, e⟩ : ∃ r, N.EndsAsModule r ∧ ∃ s ∈ Icc (0 : ℝ) 1,
            (N.strand r s).1 = x := by
          rcases hN.shifted.1 x hd with h | ⟨c', -, h⟩
          · obtain ⟨r, hr, s, hs, e⟩ := h
            exact ⟨r, hr, s, hs, e⟩
          · rcases eq_or_ne c' c with rfl | hne
            · exact absurd h hxc
            · exact absurd hx (disjoint_left.1 (honly c' hne) h)
        obtain ⟨j, hj, hjr⟩ := hsame hs e hx hxc
        have h0 : depth (G (ax j, o j)) = 1 := by
          rw [← hC.point j, hjr]
          exact hN.shifted.2.1 r hr _ (level_mem_Icc _)
        have hQ : ((ax j, o j) : ℝ × ℝ) ∈ Plane.closedSquare := by
          refine ⟨Ioo_subset_Icc_self (hC.place j), ?_⟩
          rcases ho j with h | h <;> simp [h]
        rw [hj.2, show ax j = 0 from (hC.depth_eq hl _ hQ).1.1 h0, zero_mul]
      · intro h0
        have h2 : 1 ≤ |(U.rel x).2| := by
          by_contra hn
          refine hxc ((hplane x).2 ⟨hsrc hx, ?_, abs_le.1 (not_le.1 hn).le⟩)
          rw [h0]
          simp
        obtain ⟨j, hj0, hjo, hjm⟩ : ∃ j, ax j = 0 ∧ 1 ≤ (U.rel x).2 * o j ∧
            N.EndsAsModule (legAt j).1 := by
          rcases le_total 0 (U.rel x).2 with h | h
          · obtain ⟨j, a, b, m⟩ := hC.modules hl 1 (Or.inl rfl)
            exact ⟨j, a, by
              simp only [o, b, _root_.mul_one]; rwa [abs_of_nonneg h] at h2, m⟩
          · obtain ⟨j, a, b, m⟩ := hC.modules hl (-1) (Or.inr rfl)
            exact ⟨j, a, by
              simp only [o, b, mul_neg_one]; rwa [abs_of_nonpos h] at h2, m⟩
        obtain ⟨s, hs, e⟩ := hray j x hx ⟨hjo, by rw [hj0, zero_mul, h0]⟩
        exact e ▸ hN.shifted.2.1 _ hjm s hs
    intro x hx
    refine ⟨hzero x hx, ?_⟩
    -- the sign is constant on both halves
    have hside : ∀ σ' : ℝ, σ' = 1 ∨ σ' = -1 → ∀ y ∈ U.carrier, 0 < σ' * (U.rel y).1 →
        (depth y < 1 ↔ σ' = 1) := by
      intro σ' hσ' y hy hyσ
      set H : Set X.carrier := U.carrier ∩ {z | 0 < σ' * (U.rel z).1}
      have hne : ∀ z ∈ H, depth z ≠ 1 := fun z hz h1 => by
        have := hz.2
        rw [mem_ofPred_eq, (hzero z hz.1).1 h1, mul_zero] at this
        exact lt_irrefl 0 this
      set v : ℝ × ℝ := (σ' / 2, 0)
      have hv : v ∈ Plane.closedSquare := by
        rcases hσ' with rfl | rfl <;> (constructor <;> constructor <;> norm_num [v])
      obtain ⟨q, hq, hqv⟩ := hΦR (show v ∈ Icc (-7 : ℝ) 7 ×ˢ Icc (-7 : ℝ) 7 by
        rcases hσ' with rfl | rfl <;> norm_num [v])
      have hqQ := (hΦsq q hq).1 (hqv ▸ hv)
      obtain ⟨h1, h2⟩ := himage q hq (hqv ▸ hv)
      have hr : (U.rel (G q)).1 = σ' / 2 := by rw [h2, hqv]
      have hw : G q ∈ H := ⟨hinside _ h1 (by rw [h2, hqv]; exact hv), by
        rw [mem_ofPred_eq, hr]
        rcases hσ' with rfl | rfl <;> norm_num⟩
      have hsign : depth (G q) < 1 ↔ σ' = 1 := by
        rw [(hC.depth_eq hl q hqQ).2, ← (hΦQ q hqQ).2.2.1, ← h2, hr]
        rcases hσ' with rfl | rfl <;> norm_num
      rw [← hsign]
      have hdc : ContinuousOn depth H := hN.isCollar.1.contMDiff.continuous.continuousOn
      constructor <;> intro h <;> by_contra hn
      · obtain ⟨z, hz, e⟩ := (hconn σ').intermediate_value ⟨hy, hyσ⟩ hw hdc
          ⟨h.le, (not_lt.1 hn)⟩
        exact hne z hz e
      · obtain ⟨z, hz, e⟩ := (hconn σ').intermediate_value hw ⟨hy, hyσ⟩ hdc
          ⟨h.le, (not_lt.1 hn)⟩
        exact hne z hz e
    rcases lt_trichotomy 0 (U.rel x).1 with h | h | h
    · exact iff_of_true ((hside 1 (Or.inl rfl) x hx (by rwa [_root_.one_mul])).2 rfl) h
    · refine iff_of_false ?_ h.not_lt
      rw [(hzero _ hx).2 h.symm]
      exact lt_irrefl 1
    · refine iff_of_false (fun hd => ?_) h.not_gt
      have := (hside (-1) (Or.inr rfl) x hx (by linarith)).1 hd
      norm_num at this
  · -- the field
    intro b hb
    have hl : N.IsLineCoupon c := Or.inl ⟨b, hb⟩
    obtain ⟨⟨bot, tp, hlg, hbot, -, -⟩, -⟩ := hN.boundary c hl
    rw [hb] at hbot
    obtain ⟨m, u, rfl⟩ : ∃ m u, bot = [m, u] :=
      List.length_eq_two.1 (by simpa [CouponKind.bottom] using congrArg List.length hbot)
    have hleg : N.IsBoundaryLeg b u := ⟨c, hb, by rw [hlg.1]; rfl⟩
    obtain ⟨i, hi⟩ := exists_legAt (N := N) (c := c) (top := false) (b := (u, true))
      (by rw [hlg.1]; simp)
    set j₁ : N.LegIndex c := ⟨false, i⟩
    have hu1 := (hlegs.line b u hleg).2
    have ha : 0 < ax j₁ := by
      have hQ : ((ax j₁, o j₁) : ℝ × ℝ) ∈ Plane.closedSquare := by
        refine ⟨Ioo_subset_Icc_self (hC.place j₁), ?_⟩
        rcases ho j₁ with h | h <;> simp [h]
      refine (hC.depth_eq hl _ hQ).2.1 ?_
      rw [← hC.point j₁, hi]
      exact (hu1 1 (right_mem_Icc.2 zero_le_one)).1
    have ho1 : o j₁ = -1 := by simp [o, j₁, outward]
    -- a point of the leg in the disc is on its ray
    have honleg : ∀ r, N.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1,
        (N.strand r s).1 ∈ U.carrier → OnRay (ax j₁) (-1) (U.rel (N.strand r s).1) := by
      intro r hr s hs hx
      have hje : ∀ j : N.LegIndex c, (legAt j).1 = r → j = j₁ := fun j hjr => by
        obtain ⟨cr, hcr, hlr⟩ := hr
        obtain rfl : c = cr := (hN.boundaryField b).unique hb hcr
        have hru : r = u := by
          rw [hlg.1] at hlr
          simpa using hlr.symm
        have hm : ((legAt j).1, (legAt j).2) ∈ N.graph.legs c j.1 := legAt_mem j
        rw [hjr, hru] at hm
        exact injective_legAt
          ((Prod.ext (hjr.trans hru) (hN.eq_of_boundaryLeg hleg hm).1).trans hi.symm)
      by_cases hxc : (N.strand r s).1 ∈ N.plaque c '' unitSquare
      · obtain ⟨q, hq, e⟩ := hxc
        have hp : N.IsPlanar r := hN.isPlanar_of_notMem hs fun b' hb' =>
          disjoint_left.1 (hapart b') hx ((W b').openPart_subset_carrier hb')
        obtain ⟨e₁, top, hl', rfl, -⟩ :=
          exists_level_of_mem_plaque hs (hN.slice r hp s hs) hq e.symm
        obtain ⟨i', hi'⟩ := exists_legAt hl'
        have ej : (⟨top, i'⟩ : N.LegIndex c) = j₁ := hje _ (congrArg Prod.fst hi')
        have hQ : ((ax ⟨top, i'⟩, o ⟨top, i'⟩) : ℝ × ℝ) ∈ S := hQS
          ⟨Ioo_subset_Icc_self (hC.place _), by rcases ho ⟨top, i'⟩ with h | h <;> simp [h]⟩
        have h1 : 1 ≤ o ⟨top, i'⟩ * o ⟨top, i'⟩ := by
          rcases ho ⟨top, i'⟩ with h | h <;> simp [h]
        obtain ⟨q', hq', e', hr'⟩ := hpoint _ (hsrc hx)
        have hpt := hC.point ⟨top, i'⟩
        rw [hi'] at hpt
        obtain rfl : q' = (ax ⟨top, i'⟩, o ⟨top, i'⟩) :=
          hG.injOn (hSO' hq') (hSO' hQ) (e'.trans hpt)
        rw [hr', ← ho1, ← ej]
        exact (hΦray _ _ hQ).1 ⟨h1, (hC.start _).symm⟩
      · obtain ⟨j, hj, hjr⟩ := hsame hs rfl hx hxc
        obtain rfl : j = j₁ := hje j hjr
        rwa [ho1] at hj
    refine ⟨ax j₁, ⟨ha, (hC.place j₁).2⟩, fun x hx hon => ?_, fun x hx hxl => ?_, honleg⟩
    · obtain ⟨s, hs, e⟩ := hray j₁ x hx (by rwa [ho1])
      rw [hi] at e
      exact e ▸ ⟨(hu1 s hs).1.le, (hu1 s hs).2⟩
    refine or_iff_not_imp_left.2 fun hxc => ?_
    rcases hN.shifted.2.2.2.1 b x hxl with ⟨r, hr, s, hs, e⟩ | ⟨c', hc', h⟩
    · have e' : (N.strand r s).1 = x := e
      exact e' ▸ honleg r hr s hs (e'.symm ▸ hx)
    · rcases eq_or_ne c' c with rfl | hne
      · exact absurd h hxc
      · exact absurd hx (disjoint_left.1 (honly c' hne) h)
  · -- other lines
    intro b hb
    refine disjoint_left.2 fun x hx hxl => ?_
    rcases hN.shifted.2.2.2.1 b x hxl with ⟨r, hr, s, hs, e⟩ | ⟨c', hc', h⟩
    · by_cases hxc : x ∈ N.plaque c '' unitSquare
      · obtain ⟨q, hq, e'⟩ := hxc
        have hp : N.IsPlanar r := hN.isPlanar_of_notMem hs fun b' hb' =>
          disjoint_left.1 (hapart b') hx ((W b').openPart_subset_carrier
            ((show (N.strand r s).1 = x from e) ▸ hb'))
        obtain ⟨e₁, top, hl', -, -⟩ :=
          exists_level_of_mem_plaque hs (hN.slice r hp s hs) hq (e.trans e'.symm)
        exact hb (hN.eq_of_boundaryLeg hr hl').2.2
      · obtain ⟨j, -, hjr⟩ := hsame hs e hx hxc
        have hm : ((legAt j).1, (legAt j).2) ∈ N.graph.legs c j.1 := legAt_mem j
        rw [hjr] at hm
        exact hb (hN.eq_of_boundaryLeg hr hm).2.2
    · rcases eq_or_ne c' c with rfl | hne
      · exact hb hc'
      · exact disjoint_left.1 (honly c' hne) h hx

end IsSettled

end DefectTQFT.FRS.Network

end
