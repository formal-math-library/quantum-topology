/-
The coupons outside the discs of the insertions become stars.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.CouponMotion
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SliceMove
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart

/-!
# Star coupons

A settled network with straight legs is moved, without changing the vectors, to one whose coupons
outside the discs of the insertions are small squares about the centres of disjoint discs with
the network along rays from them.

## Main results

* `DefectTQFT.FRS.exists_starCoupons`: the moved network.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter Function DGGPR
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

namespace Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {W : X.Bulk → Net.Disc X.carrier}

/-- The outer coupons have disjoint open neighbourhoods. -/
theorem exists_disjoint_opens (N : Network X) :
    ∃ V : Fin N.graph.coupons → Set X.carrier, (∀ c, IsOpen (V c)) ∧
      (∀ c, N.plaque c '' unitSquare ⊆ V c) ∧ Pairwise fun c c' => Disjoint (V c) (V c') := by
  classical
  have hsep : ∀ p : Fin N.graph.coupons × Fin N.graph.coupons, p.1 ≠ p.2 →
      SeparatedNhds (N.plaque p.1 '' unitSquare) (N.plaque p.2 '' unitSquare) := fun p hp => by
    have hc : ∀ c, IsCompact (N.plaque c '' unitSquare) := fun c =>
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (N.plaque_contMDiffOn c).continuousOn
    refine SeparatedNhds.of_isCompact_isCompact (hc _) (hc _) (disjoint_left.2 ?_)
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    exact hp (N.plaque_injective _ _ q' hq' q hq e).1.symm
  choose S T hS hT hsS hsT hST using hsep
  refine ⟨fun c => ⋂ (c') (h : c ≠ c'), S (c, c') h ∩ T (c', c) h.symm, fun c => ?_, fun c => ?_,
    fun c c' h => ?_⟩
  · exact isOpen_iInter_of_finite fun c' => isOpen_iInter_of_finite fun h => (hS _ _).inter (hT _ _)
  · exact subset_iInter₂ fun c' h => subset_inter (hsS (c, c') h) (hsT (c', c) h.symm)
  · exact (hST (c, c') h).mono ((iInter₂_subset c' h).trans inter_subset_left)
      ((iInter₂_subset c h.symm).trans inter_subset_right)

omit [RightRigidCategory C] in
/-- An isotopy agrees with the one of a disjoint family on the set holding that one's support,
also backwards. -/
theorem eqOn_of_disjointUnion {J : Type*} {ψ : J → Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier}
    {Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} {S : J → Set X.carrier}
    (hS : ∀ i, (ψ i).support ⊆ S i) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hΨ : Ψ.support = ⋃ i, (ψ i).support)
    (h : ∀ i, ∀ x ∈ (ψ i).support, ∀ t, Ψ.toFun t x = (ψ i).toFun t x) (i : J) {x : X.carrier}
    (hx : x ∈ S i) :
    Ψ.toFun 1 x = (ψ i).toFun 1 x ∧ Ψ.invFun 1 x = (ψ i).invFun 1 x ∧
      (ψ i).invFun 1 x ∈ S i := by
  have hto : ∀ y ∈ S i, Ψ.toFun 1 y = (ψ i).toFun 1 y := fun y hy => by
    by_cases hs : y ∈ (ψ i).support
    · exact h i y hs 1
    · rw [(ψ i).fixed 1 y hs, Ψ.fixed 1 y]
      rw [hΨ]
      simp only [mem_iUnion, not_exists]
      intro j hj
      by_cases hij : i = j
      · exact hs (hij ▸ hj)
      · exact disjoint_left.1 (hd i j hij) hy (hS j hj)
  have hin : (ψ i).invFun 1 x ∈ S i := by
    by_cases hs : x ∈ (ψ i).support
    · exact hS i ((ψ i).mapsTo_support_inv 1 hs)
    · rwa [(ψ i).inv_fixed 1 hs]
  refine ⟨hto x hx, ?_, hin⟩
  conv_lhs => rw [← (ψ i).right_inv 1 x, ← hto _ hin, Ψ.left_inv]

/-- The motion of an outer coupon, none for a vertex or an edge. -/
theorem IsSettled.exists_coupon_motion (hN : N.IsSettled D depth proj W)
    (hlegs : N.HasStraightLegs depth proj) {c : Fin N.graph.coupons} {U : Net.Disc X.carrier}
    (hU : N.IsCouponChart W depth proj c U) :
    ∃ (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) (V : Net.Disc X.carrier),
      (N.IsLineCoupon c → N.IsCouponMotion depth proj c U ψ V) ∧
      (¬ N.IsLineCoupon c → ψ = .refl ∧ V = U) := by
  by_cases hl : N.IsLineCoupon c
  · obtain ⟨ψ, V, h⟩ := hU.exists_motion hN hlegs hl
    exact ⟨ψ, V, fun _ => h, fun h' => absurd hl h'⟩
  · exact ⟨.refl, U, fun h => absurd h hl, fun _ => ⟨rfl, rfl⟩⟩

/-- A vertex or an edge is a star in its disc. -/
theorem IsCouponChart.rays_polar {c : Fin N.graph.coupons} {U : Net.Disc X.carrier}
    (hU : N.IsCouponChart W depth proj c U) :
    ∃ (n : ℕ) (t : Fin n → ℝ), 0 < n ∧ (N.kind c = .edge → n = 2) ∧
      Function.Injective (fun j => Net.dir (t j)) ∧
      ∀ x ∈ U.carrier, x ∉ N.plaque c '' unitSquare →
        (x ∈ N.trace ↔ ∃ j ρ, U.coord x = Net.polar U.centre ρ (t j) ∧ 0 ≤ ρ) := by
  obtain ⟨n, a, o, hn, hedge, hao, hinj, hrays⟩ := hU.rays
  choose t l hl ht0 ht1 using fun j => exists_angle (a j) (o j) (hao j).2
  refine ⟨n, t, hn, hedge, injective_angles (fun j => (hao j).2) hl ht0 ht1 hinj,
    fun x hx hxc => (hrays x hx hxc).trans (exists_congr fun j => ?_)⟩
  rw [onRay_iff (hao j).2]
  constructor
  · rintro ⟨s, hs, e⟩
    refine ⟨s / l j, (coord_eq_polar_iff (ht0 j) (ht1 j) _).2 ?_,
      div_nonneg (by linarith) (hl j).le⟩
    rw [e, div_mul_cancel₀ _ (hl j).ne']
  · rintro ⟨ρ, h, hρ⟩
    have e := (coord_eq_polar_iff (ht0 j) (ht1 j) ρ).1 h
    refine ⟨ρ * l j, not_lt.1 fun hlt => hxc ((hU.square x).2 ⟨hx.1, ?_⟩), e⟩
    rw [e]
    exact (smul_mem_closedSquare_iff (hao j).1 (hao j).2 (mul_nonneg hρ (hl j).le)).2 hlt.le

end Network

open Network in
/-- **The coupons outside the discs of the insertions become stars.** -/
theorem exists_starCoupons {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
    {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
    {W : X.Bulk → Net.Disc X.carrier} {depth₀ : X.carrier → ℝ}
    {proj₀ : X.carrier → X.carrier} {N : Network X}
    (hN : N.IsSettled D depth₀ proj₀ W) (hlegs : N.HasStraightLegs depth₀ proj₀)
    (hhalf : ∀ c, ((∃ b, N.kind c = .boundaryField b) ∨ ∃ y, N.kind c = .boundaryVertex y) →
      ∀ q ∈ RibbonGraphB.unitSquare, 1 / 2 < depth₀ (N.plaque c q)) :
    ∃ (N' : Network X) (U : {c // N'.IsOuterCoupon W c} → Net.Disc X.carrier),
      N'.IsSettled D depth₀ proj₀ W ∧ N'.HasStraightLegs depth₀ proj₀ ∧
      N'.IsStarred W U depth₀ proj₀ ∧ HaveEqualVectors Z.map Z.unit D N N' ∧
      Network.AgreeOn D.height N' N ({x | depth₀ x < 1 / 2} ∪ ⋃ b, (W b).openPart) ∧
      ∀ r, N.HasSingleExit W r → N'.HasSingleExit W r := by
  classical
  obtain ⟨O, hO, hcO, hdO⟩ := exists_disjoint_opens N
  have hchart := fun c : {c // N.IsOuterCoupon W c} =>
    hN.exists_couponChart hlegs c.2 (hhalf c.1) (hO c.1) (hcO c.1)
  choose U hU hUO using hchart
  choose ψ V hline hother using fun c => hN.exists_coupon_motion hlegs (hU c)
  have hd : ∀ c c', c ≠ c' → Disjoint (U c).carrier (U c').carrier := fun c c' h =>
    (hdO fun e => h (Subtype.ext e)).mono (hUO c) (hUO c')
  have hsup : ∀ c, (ψ c).support ⊆ (U c).carrier := fun c => by
    by_cases hl : N.IsLineCoupon c.1
    · exact (hline c hl).support
    · rw [(hother c hl).1]
      exact empty_subset _
  obtain ⟨Ψ, hΨs, hΨ⟩ := Clasper.SupportedIsotopy.exists_disjointUnion ψ
    fun c c' h => (hd c c' h).mono (hsup c) (hsup c')
  have heq := eqOn_of_disjointUnion hsup hd hΨs hΨ
  -- a moving point belongs to a boundary coupon
  have hsupp : ∀ x ∈ Ψ.support, ∃ c, N.IsLineCoupon c.1 ∧ x ∈ (U c).carrier := fun x hx => by
    rw [hΨs] at hx
    obtain ⟨c, hc⟩ := mem_iUnion.1 hx
    refine ⟨c, by_contra fun hl => ?_, hsup c hc⟩
    rw [(hother c hl).1] at hc
    exact hc
  have hfix : ∀ x, (∀ c, N.IsLineCoupon c.1 → x ∉ (U c).carrier) → Ψ.toFun 1 x = x := fun x h =>
    Ψ.fixed 1 x fun hx => by
      obtain ⟨c, hl, hc⟩ := hsupp x hx
      exact h c hl hc
  have hplq : ∀ c : {c // N.IsOuterCoupon W c}, N.plaque c.1 '' unitSquare ⊆ (U c).carrier :=
    fun c x hx => ((hU c).mem_plaque_iff.1 hx).1
  have hmove : N.IsSliceMove depth₀ proj₀ W Ψ :=
    { deep := fun x hx => by
        obtain ⟨c, hl, hc⟩ := hsupp x hx
        exact (hU c).half hl x hc
      apart := fun b => disjoint_left.2 fun x hx hxW => by
        obtain ⟨c, -, hc⟩ := hsupp x hx
        exact disjoint_left.1 ((hU c).apart b) hc hxW
      coupon := fun c => by
        by_cases h : N.IsOuterCoupon W c ∧ N.IsLineCoupon c
        · exact Or.inr fun q hq => ⟨hhalf c h.2 q hq, fun b =>
            disjoint_left.1 (h.1 b) (mem_image_of_mem _ hq)⟩
        · refine Or.inl (disjoint_left.2 fun x hx hxc => ?_)
          obtain ⟨c', hl, hc'⟩ := hsupp x hx
          by_cases e : c = c'.1
          · exact h ⟨e ▸ c'.2, e ▸ hl⟩
          · exact disjoint_left.1 ((hU c').only c e) hxc hc'
      depth_lt := fun x => ?_
      depth_eq := fun x => ?_
      named := fun c y hy => ?_
      leg := fun b r hr s hs => ?_
      line := fun b x hx => ?_ }
  rotate_left
  · by_cases h : ∃ c, N.IsLineCoupon c.1 ∧ x ∈ (U c).carrier
    · obtain ⟨c, hl, hc⟩ := h
      rw [(heq c hc).1]
      exact ((hline c hl).side x hc).2
    · rw [hfix x fun c hl hc => h ⟨c, hl, hc⟩]
  · by_cases h : ∃ c, N.IsLineCoupon c.1 ∧ x ∈ (U c).carrier
    · obtain ⟨c, hl, hc⟩ := h
      rw [(heq c hc).1]
      exact ((hline c hl).side x hc).1
    · rw [hfix x fun c hl hc => h ⟨c, hl, hc⟩]
  · have hl : N.IsLineCoupon c := Or.inr ⟨y, hy⟩
    have hc : N.IsOuterCoupon W c := (hN.boundary c hl).2
    obtain ⟨x, hx, hd, hp⟩ := (hline ⟨c, hc⟩ hl).named y hy
    exact ⟨x, hx, hd, by rwa [(heq ⟨c, hc⟩ (hplq ⟨c, hc⟩ hx)).1]⟩
  · by_cases h : ∃ c, N.IsLineCoupon c.1 ∧ (N.strand r s).1 ∈ (U c).carrier
    · obtain ⟨c, hl, hc⟩ := h
      rw [(heq c hc).1]
      exact (hline c hl).leg b r hr s hs hc
    · rw [hfix _ fun c hl hc => h ⟨c, hl, hc⟩]
      exact ((hlegs.line b r hr).2 s hs).2
  · by_cases h : ∃ c, N.IsLineCoupon c.1 ∧ x ∈ (U c).carrier
    · obtain ⟨c, hl, hc⟩ := h
      rw [(heq c hc).2.1]
      exact (hline c hl).line b x hc hx
    · have hns : x ∉ Ψ.support := fun hs => h (hsupp x hs)
      rw [Ψ.inv_fixed 1 hns]
      rcases hN.shifted.2.2.2.1 b x hx with h' | ⟨c', hc', h'⟩
      exacts [Or.inl h', Or.inr ⟨c', hc', h'⟩]
  obtain ⟨a, b, ha, hab, hb⟩ := IsSliceMove.exists_height D Ψ
  set N' := (N.slabMotion Ψ ha hab).moved
  have hplq' : ∀ c, N'.plaque c '' unitSquare = Ψ.toFun 1 '' (N.plaque c '' unitSquare) :=
    fun c => by
      rw [image_image]
      rfl
  have houter : ∀ c, N'.IsOuterCoupon W c → N.IsOuterCoupon W c := fun c hc b =>
    disjoint_left.2 fun x hx hxW => by
      have hfx : Ψ.toFun 1 x = x := Ψ.fixed 1 x fun hs =>
        disjoint_left.1 (hmove.apart b) hs hxW
      refine disjoint_left.1 (hc b) ?_ hxW
      rw [hplq']
      exact ⟨x, hx, hfx⟩
  have hVU : ∀ c, (V c).carrier ⊆ (U c).carrier := fun c => by
    by_cases hl : N.IsLineCoupon c.1
    · exact (hline c hl).subset
    · rw [(hother c hl).2]
  refine ⟨N', fun c => V ⟨c.1, houter c.1 c.2⟩, hmove.isSettled hN hlegs hb,
    hmove.hasStraightLegs hN hlegs, ⟨fun c' => ?_, fun c c' h => ?_, fun c b => ?_⟩,
    N.haveEqualVectors_slabMotion Z Ψ ha hab hb, hmove.agreeOn hb,
    fun r hr => hmove.hasSingleExit hN hr⟩
  rotate_left
  · refine (hd _ _ fun e => h (Subtype.ext ?_)).mono (hVU _) (hVU _)
    exact congrArg (fun z : {c // N.IsOuterCoupon W c} => z.1) e
  · exact ((hU _).apart b).mono_left (hVU _)
  set c : {c // N.IsOuterCoupon W c} := ⟨c'.1, houter c'.1 c'.2⟩
  have himg : N'.plaque c.1 '' unitSquare = (ψ c).toFun 1 '' (N.plaque c.1 '' unitSquare) := by
    rw [hplq']
    exact image_congr fun x hx => (heq c (hplq c hx)).1
  have htr : ∀ x ∈ (U c).carrier, x ∈ N'.trace ↔ x ∈ (ψ c).toFun 1 '' N.trace := fun x hx => by
    obtain ⟨-, hi, -⟩ := heq c hx
    rw [hmove.trace_moved hN]
    constructor <;> rintro ⟨y, hy, rfl⟩
    · refine ⟨y, hy, ?_⟩
      rw [Ψ.left_inv] at hi
      exact (congrArg ((ψ c).toFun 1) hi).trans ((ψ c).right_inv 1 _)
    · refine ⟨y, hy, ?_⟩
      rw [(ψ c).left_inv] at hi
      exact (congrArg (Ψ.toFun 1) hi.symm).trans (Ψ.right_inv 1 _)
  have honly : ∀ c₁, c₁ ≠ c.1 → Disjoint (N'.plaque c₁ '' unitSquare) (U c).carrier :=
    fun c₁ hne => disjoint_left.2 fun x hx hxU => by
      rw [show N'.plaque c₁ '' unitSquare = _ from hplq' c₁] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨-, hi, hin⟩ := heq c hxU
      rw [Ψ.left_inv] at hi
      exact disjoint_left.1 ((hU c).only c₁ hne) hy (hi ▸ hin)
  show N'.IsStarCoupon c.1 (V c) depth₀ proj₀
  by_cases hl : N.IsLineCoupon c.1
  · have hm := hline c hl
    have hne : ¬ (N.kind c.1 = .vertex ∨ N.kind c.1 = .edge) := by
      rcases hl with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    refine
      { interior := hm.interior
        deep := fun h => absurd h hne
        line := fun _ => ⟨fun x hx => ⟨(hU c).half hl x (hm.subset hx), hm.axis x hx⟩,
          fun q hq hd => hm.near_axis _ (himg ▸ mem_image_of_mem _ hq) hd⟩
        field := hm.field_centre
        named := hm.named_centre
        only := fun c₁ h => (honly c₁ h).mono_right hm.subset
        square := ?_
        rays := ?_ }
    · obtain ⟨a', ha', ha2, hs⟩ := hm.square
      exact ⟨a', ha', ha2, fun x => himg ▸ hs x⟩
    · obtain ⟨n, t, hn, he, hi, hr⟩ := hm.rays
      exact ⟨n, t, hn, he, hi, fun x hx hxc =>
        (htr x (hm.subset hx)).trans (hr x hx (himg ▸ hxc))⟩
  · obtain ⟨hψ, hVe⟩ := hother c hl
    have hid : (ψ c).toFun 1 = id := by rw [hψ]; rfl
    rw [hid, image_id] at himg
    simp only [hid, image_id] at htr
    rw [hVe]
    refine
      { interior := (hU c).interior
        deep := (hU c).deep
        line := fun h => absurd h hl
        field := fun b h => absurd (Or.inl ⟨b, h⟩) hl
        named := fun y h => absurd (Or.inr ⟨y, h⟩) hl
        only := honly
        square := ⟨1, one_pos, by rw [(hU c).radius]; norm_num, fun x => ?_⟩
        rays := ?_ }
    · rw [himg, (hU c).square]
      refine and_congr_right fun _ => ?_
      simp only [Plane.closedSquare, mem_prod, mem_Icc, ← abs_le, Net.Disc.rel, Fin.forall_fin_two]
    · obtain ⟨n, t, hn, he, hi, hr⟩ := (hU c).rays_polar
      exact ⟨n, t, hn, he, hi, fun x hx hxc => (htr x hx).trans (hr x hx (himg ▸ hxc))⟩

end DefectTQFT.FRS

end
