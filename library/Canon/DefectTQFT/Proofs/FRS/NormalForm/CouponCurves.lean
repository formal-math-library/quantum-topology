/-
Parametrised squares of outer coupons with the curves followed by their legs.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.CouponParam
import Canon.DefectTQFT.Proofs.FRS.NormalForm.OuterCoupons
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.LevelGraph

/-!
# The curves of the legs of an outer coupon

In a parametrisation of a neighbourhood of the square of an outer coupon of a settled network the
legs run on graphs over the vertical axis; at a boundary coupon depth `1` is a graph too, and
module ribbons leave upwards and downwards along it.

## Main definitions

* `DefectTQFT.FRS.Network.IsLegCurves`: the graphs and their properties.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.exists_legCurves`: they exist.
* `DefectTQFT.FRS.Network.IsSettled.depth_legCurve`: module ribbons stay at depth `1` along theirs.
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

/-- The place and side of the `i`th leg on its base. -/
abbrev LegIndex (N : Network X) (c : Fin N.graph.coupons) : Type :=
  Σ top : Bool, Fin (N.graph.legs c top).length

/-- The end of a ribbon at an index. -/
def legAt {c : Fin N.graph.coupons} (j : N.LegIndex c) : Fin N.graph.ribbons × Bool :=
  (N.graph.legs c j.1)[j.2]

theorem legAt_mem {c : Fin N.graph.coupons} (j : N.LegIndex c) :
    legAt j ∈ N.graph.legs c j.1 :=
  List.getElem_mem j.2.2

theorem exists_legAt {c : Fin N.graph.coupons} {top : Bool}
    {b : Fin N.graph.ribbons × Bool} (hb : b ∈ N.graph.legs c top) :
    ∃ i : Fin (N.graph.legs c top).length, legAt (⟨top, i⟩ : N.LegIndex c) = b := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hb
  exact ⟨⟨i, hi⟩, h⟩

theorem injective_legAt {c : Fin N.graph.coupons} :
       Function.Injective (legAt : N.LegIndex c → _) := by
  rintro ⟨top, i⟩ ⟨top', i'⟩ h
  obtain rfl : top = top' := (eq_of_mem_legs (legAt_mem (N := N) ⟨top, i⟩)
    (h ▸ legAt_mem (N := N) ⟨top', i'⟩)).2
  exact congrArg (Sigma.mk top) (Fin.ext ((N.graph.legs_nodup c top).getElem_inj_iff.1 h))

/-- In the coordinates `G` of the square of `c` the legs leave from the places `a` along the
graphs of `g`, up to height `ε`; at a boundary coupon depth `1` is the vertical axis of the square,
depth below `1` lies to its right and module ribbons leave from both of its ends. -/
structure IsLegCurves (N : Network X) (depth : X.carrier → ℝ) (c : Fin N.graph.coupons)
    (O : Set (ℝ × ℝ)) (G : ℝ × ℝ → X.carrier) (a : N.LegIndex c → ℝ)
    (g : N.LegIndex c → ℝ → ℝ) (σ : N.LegIndex c → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  width : ∀ j, 0 < σ j
  place : ∀ j, a j ∈ Ioo (-1 : ℝ) 1
  planar : ∀ j : N.LegIndex c, N.IsPlanar (legAt j).1
  injective : Function.Injective fun j : N.LegIndex c => (a j, outward j.1)
  point : ∀ j, (N.strand (legAt j).1 (level (legAt j).2)).1 = G (a j, outward j.1)
  smooth : ∀ j, ContDiff ℝ ∞ (g j)
  start : ∀ j, g j (outward j.1) = a j
  axis : ∀ j, a j = 0 → ∀ b ∈ Icc (-1 : ℝ) 1, g j b = 0
  forward : ∀ j, ∀ s ∈ Icc 0 (σ j), ∃ q ∈ O,
    G q = (N.strand (legAt j).1 (level (legAt j).2 - outward (legAt j).2 * s)).1 ∧
      1 ≤ q.2 * outward j.1 ∧ (q.2 * outward j.1 ≤ 1 + ε → q.1 = g j q.2)
  backward : ∀ j b, b * outward j.1 ∈ Icc 1 (1 + ε) →
    ∃ s ∈ Icc (0 : ℝ) 1, (N.strand (legAt j).1 s).1 = G (g j b, b)
  depth_eq : N.IsLineCoupon c → ∀ q ∈ Plane.closedSquare,
    (depth (G q) = 1 ↔ q.1 = 0) ∧ (depth (G q) < 1 ↔ 0 < q.1)
  modules : N.IsLineCoupon c → ∀ o : ℝ, o = 1 ∨ o = -1 →
    ∃ j, a j = 0 ∧ outward j.1 = o ∧ N.EndsAsModule (legAt j).1

namespace IsSettled

variable (hN : N.IsSettled D depth proj W)
include hN

/-- The legs of an outer coupon are planar. -/
theorem isPlanar_leg {c : Fin N.graph.coupons} (hc : N.IsOuterCoupon W c) {top : Bool}
    {b : Fin N.graph.ribbons × Bool} (hb : b ∈ N.graph.legs c top) : N.IsPlanar b.1 :=
  hN.isPlanar_of_notMem (level_mem_Icc b.2) fun b' h =>
    disjoint_left.1 (hc b') (point_mem_plaque_of_mem_legs hb)
      ((W b').openPart_subset_carrier h)

/-- An edge has two legs. -/
theorem card_legIndex_edge {c : Fin N.graph.coupons} (hc : N.kind c = .edge) :
    Fintype.card (N.LegIndex c) = 2 := by
  obtain ⟨a, b, h, -, -, -⟩ := hN.edge c hc
  simp [Fintype.card_sigma, h.1, h.2]

/-- Outer coupons have legs. -/
theorem nonempty_legIndex {c : Fin N.graph.coupons} (hc : N.IsOuterCoupon W c) :
    Nonempty (N.LegIndex c) := by
  obtain ⟨top, b, hb⟩ : ∃ top b, b ∈ N.graph.legs c top := by
    rcases hN.outer_cases hc with hl | hv | he
    · obtain ⟨⟨bot, tp, hl', hbot, -, -⟩, -⟩ := hN.boundary c hl
      cases bot with
      | nil => rcases hl with ⟨b, hb⟩ | ⟨y, hy⟩ <;> simp_all [CouponKind.bottom]
      | cons r _ => exact ⟨false, (r, true), by rw [hl'.1]; simp⟩
    · obtain ⟨n, tp, hlen, h, -, -⟩ := hN.vertex c hv
      cases tp with
      | nil => simp at hlen
      | cons r _ => exact ⟨true, (r, false), by rw [h.2]; simp⟩
    · obtain ⟨r, r', h, -, -, -⟩ := hN.edge c he
      exact ⟨false, (r, true), by rw [h.1]; simp⟩
  obtain ⟨i, -⟩ := exists_legAt hb
  exact ⟨⟨top, i⟩⟩

/-- A centre on the bases: at a boundary coupon that of depth `1`, else one off the legs. -/
theorem exists_centre {c : Fin N.graph.coupons} :
    ∃ x₀ ∈ Ioo (0 : ℝ) 1, (N.IsLineCoupon c → CrossesAt depth (N.plaque c) x₀) ∧
      (¬ N.IsLineCoupon c → ∀ j : N.LegIndex c,
        (N.strand (legAt j).1 (level (legAt j).2)).1 ≠ N.plaque c (x₀, level j.1)) := by
  classical
  by_cases hl : N.IsLineCoupon c
  · obtain ⟨x₀, hx₀, h, -⟩ := hN.shifted.2.2.1 c hl.symm
    exact ⟨x₀, hx₀, fun _ => h, fun h' => absurd hl h'⟩
  · set P : Set X.carrier :=
      range fun j : N.LegIndex c => (N.strand (legAt j).1 (level (legAt j).2)).1
    have hfin : ∀ top, ({x | N.plaque c (x, level top) ∈ P} ∩ Ioo (0 : ℝ) 1).Finite := by
      intro top
      refine Set.Finite.of_finite_image (f := fun x => N.plaque c (x, level top))
        ((show P.Finite from finite_range _).subset ?_) fun a ha b hb e => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.1
      exact congrArg Prod.fst (N.plaque_injective c c _ (mk_level_mem_unitSquare ha.2 top) _
        (mk_level_mem_unitSquare hb.2 top) e).2
    obtain ⟨x₀, hx₀, hn⟩ :=
      ((Ioo_infinite (show (0 : ℝ) < 1 from one_pos)).sdiff
        ((hfin false).union (hfin true))).nonempty
    refine ⟨x₀, hx₀, fun h => absurd h hl, fun _ j e => hn ?_⟩
    cases hj : j.1 <;> rw [hj] at e
    · exact Or.inl ⟨⟨j, e⟩, hx₀⟩
    · exact Or.inr ⟨⟨j, e⟩, hx₀⟩

variable {c : Fin N.graph.coupons} {x₀ : ℝ} {O : Set (ℝ × ℝ)} {G : ℝ × ℝ → X.carrier}

/-- Modules go on along depth `1` beyond the ends of the axis of a boundary coupon. -/
private theorem exists_module_leg (hG : N.IsCouponParam c x₀ O G) {ax : N.LegIndex c → ℝ}
    (hax : ∀ j, ax j ∈ Ioo (-1 : ℝ) 1)
    (hpt : ∀ j, (N.strand (legAt j).1 (level (legAt j).2)).1 = G (ax j, outward j.1))
    {c₀ : ℝ → ℝ} (hc₀ : Continuous c₀) (hc₀0 : ∀ b ∈ Icc (-1 : ℝ) 1, c₀ b = 0) {o' : ℝ}
    (ho' : o' = 1 ∨ o' = -1)
    (hev : ∀ᶠ q in 𝓝 ((0, o') : ℝ × ℝ), depth (G q) = 1 ↔ q.1 = c₀ q.2) :
    ∃ j : N.LegIndex c, ax j = 0 ∧ outward j.1 = o' ∧ N.EndsAsModule (legAt j).1 := by
  set o : N.LegIndex c → ℝ := fun j => outward j.1
  have ho : ∀ j, o j = 1 ∨ o j = -1 := fun j => by cases h : j.1 <;> simp [o, h, outward]
  have hp0 : ((0, o') : ℝ × ℝ) ∈ Plane.closedSquare := by
    rcases ho' with rfl | rfl <;> simp [Plane.closedSquare]
  have ho'2 : o' * o' = 1 := by rcases ho' with rfl | rfl <;> norm_num
  set γ : ℝ → ℝ × ℝ := fun t => (c₀ (o' + o' * t), o' + o' * t)
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (0, o')) := by
    have hcont : Continuous γ := by fun_prop
    have h := hcont.tendsto 0
    simp only [γ, mul_zero, _root_.add_zero] at h
    rw [hc₀0 o' (by rcases ho' with rfl | rfl <;> simp)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcl : G (0, o') ∈ closure ({x | depth x = 1} \ N.plaque c '' unitSquare) := by
    refine mem_closure_of_tendsto (((hG.smooth.continuousOn.continuousAt
      (hG.isOpen.mem_nhds (hG.square hp0))).tendsto).comp hγ) ?_
    filter_upwards [hγ.eventually hev, hγ.eventually (hG.isOpen.mem_nhds (hG.square hp0)),
      self_mem_nhdsWithin] with t ht htO ht0
    refine ⟨ht.2 rfl, fun hm => ?_⟩
    obtain ⟨-, h1, h2⟩ := (hG.mem_square_iff htO).1 hm
    have ht0' : (0 : ℝ) < t := ht0
    rcases ho' with rfl | rfl <;> simp [γ] at h1 h2 <;> linarith
  obtain ⟨r, hr, s, hs, he⟩ :=
    hN.exists_module_through (hG.image ▸ mem_image_of_mem G hp0) hcl
  have hp := hN.isPlanar_of_depth hs (hN.shifted.2.1 r hr s hs).le
  obtain ⟨u, hu, hu'⟩ : G (0, o') ∈ N.plaque c '' unitSquare :=
    hG.image ▸ mem_image_of_mem G hp0
  obtain ⟨e, top, hl', rfl, -⟩ :=
    exists_level_of_mem_plaque hs (hN.slice r hp s hs) hu (he.trans hu'.symm)
  obtain ⟨i, hi⟩ := exists_legAt hl'
  have hq : ((ax ⟨top, i⟩, o ⟨top, i⟩) : ℝ × ℝ) ∈ Plane.closedSquare := by
    refine ⟨Ioo_subset_Icc_self (hax _), ?_⟩
    rcases ho ⟨top, i⟩ with h | h <;> simp [h]
  have h0 : ((ax ⟨top, i⟩, o ⟨top, i⟩) : ℝ × ℝ) = (0, o') := by
    refine hG.injOn (hG.square hq) (hG.square hp0) ((hpt ⟨top, i⟩).symm.trans ?_)
    rw [hi]
    exact he
  exact ⟨⟨top, i⟩, congrArg Prod.fst h0, congrArg Prod.snd h0, by rw [hi]; exact hr⟩

/-- Near the square of a boundary coupon depth `1` is a graph over its axis. -/
private theorem exists_axisCurve (hG : N.IsCouponParam c x₀ O G)
    (hsq : ∀ q ∈ Plane.closedSquare, depth (G q) = 1 ↔ q.1 = 0) :
    ∃ c₀ : ℝ → ℝ, ContDiff ℝ ∞ c₀ ∧ (∀ b ∈ Icc (-1 : ℝ) 1, c₀ b = 0) ∧
      ∀ o' : ℝ, o' = 1 ∨ o' = -1 →
        ∀ᶠ q in 𝓝 ((0, o') : ℝ × ℝ), depth (G q) = 1 ↔ q.1 = c₀ q.2 := by
  set F : ℝ × ℝ → ℝ := depth ∘ G
  have hF : ContDiffOn ℝ ∞ F O := contMDiffOn_iff_contDiffOn.1
    (hN.isCollar.1.contMDiff.comp_contMDiffOn hG.smooth)
  have hseg : ∀ b ∈ Icc (-1 : ℝ) 1, (0, b) ∈ O ∧ F (0, b) = 1 := fun b hb => by
    have hQ : ((0, b) : ℝ × ℝ) ∈ Plane.closedSquare := ⟨by simp, hb⟩
    exact ⟨hG.square hQ, ((hsq _ hQ)).2 rfl⟩
  have hd : ∀ o' : ℝ, o' = 1 ∨ o' = -1 → fderiv ℝ F (0, o') (1, 0) ≠ 0 := by
    intro o' ho' h0
    have hI : o' ∈ Icc (-1 : ℝ) 1 := by rcases ho' with rfl | rfl <;> simp
    obtain ⟨hO', hF1⟩ := hseg o' hI
    have hFd : HasFDerivAt F (fderiv ℝ F (0, o')) (0, o') :=
      ((hF.contDiffAt (hG.isOpen.mem_nhds hO')).differentiableAt (by simp)).hasFDerivAt
    have hv : fderiv ℝ F (0, o') (0, 1) = 0 := by
      have h1 : HasDerivWithinAt (fun b => F (0, b)) (fderiv ℝ F (0, o') (0, 1))
          (Icc (-1) 1) o' :=
        hFd.comp_hasDerivWithinAt o'
          ((hasDerivWithinAt_const o' _ (0 : ℝ)).prodMk (hasDerivWithinAt_id o' _))
      exact (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) o' hI).eq_deriv _ h1
        ((hasDerivWithinAt_const o' _ (1 : ℝ)).congr (fun b hb => (hseg b hb).2) hF1)
    have hall : fderiv ℝ F (0, o') = 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [show w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_add,
        map_smul, map_smul, h0, hv]
      simp
    refine hN.isCollar.mfderiv_ne_zero (x := G (0, o')) hF1.le
      (ContinuousLinearMap.ext fun z => ?_)
    obtain ⟨w, hw⟩ := (hG.bijective _ hO').surjective z
    rw [← hw]
    have h2 := mfderiv_comp (0, o')
      (hN.isCollar.1.contMDiff.mdifferentiableAt (x := G (0, o')) (by simp))
      ((hG.smooth.contMDiffAt (hG.isOpen.mem_nhds hO')).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, show fderiv ℝ (depth ∘ G) (0, o') = 0 from hall] at h2
    exact (DFunLike.congr_fun h2 w).symm
  exact Plane.exists_levelGraph hG.isOpen hF hseg hd

/-- **The curves of the legs exist.** -/
theorem exists_legCurves (hc : N.IsOuterCoupon W c) :
    ∃ (x₀ : ℝ) (O : Set (ℝ × ℝ)) (G : ℝ × ℝ → X.carrier) (a : N.LegIndex c → ℝ)
      (g : N.LegIndex c → ℝ → ℝ) (σ : N.LegIndex c → ℝ) (ε : ℝ),
      x₀ ∈ Ioo (0 : ℝ) 1 ∧ N.IsCouponParam c x₀ O G ∧ N.IsLegCurves depth c O G a g σ ε := by
  classical
  obtain ⟨x₀, hx₀, hline₀, hoff⟩ := hN.exists_centre (c := c)
  obtain ⟨O, G, hG⟩ := exists_couponParam D c hx₀
  have hsq : ∀ q ∈ Plane.closedSquare, N.IsLineCoupon c →
      ((depth (G q) = 1 ↔ q.1 = 0) ∧ (depth (G q) < 1 ↔ 0 < q.1)) := fun q hq hl => by
    obtain ⟨u, hu, e⟩ : G q ∈ N.plaque c '' unitSquare := hG.image ▸ mem_image_of_mem G hq
    have h1 := centredPlace_mem hx₀ hu.1
    have : centredCoord x₀ u = q := hG.injOn (hG.square ⟨h1.1, by
      show 2 * u.2 - 1 ∈ Icc (-1 : ℝ) 1
      constructor <;> linarith [hu.2.1, hu.2.2]⟩) (hG.square hq) ((hG.apply u hu).trans e)
    subst this
    rw [← e]
    exact ⟨((hline₀ hl) u hu).1.trans h1.2.2.1.symm, ((hline₀ hl) u hu).2.trans h1.2.2.2.symm⟩
  -- the legs
  have hstub := fun j : N.LegIndex c => hG.exists_stub
    (r := (legAt j).1) (e := (legAt j).2) (top := j.1) (legAt_mem j)
  choose ax f σ ε hax hσ hσ1 hε hf hf1 hpt hfwd hbwd using hstub
  set o : N.LegIndex c → ℝ := fun j => outward j.1
  have ho : ∀ j, o j = 1 ∨ o j = -1 := fun j => by cases h : j.1 <;> simp [o, h, outward]
  have ho2 : ∀ j, o j * o j = 1 := fun j => by rcases ho j with h | h <;> simp [h]
  have hpl : ∀ j, N.IsPlanar (legAt j).1 := fun j => hN.isPlanar_leg hc (legAt_mem j)
  have hdist : Function.Injective fun j => (ax j, o j) := fun i j h => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
    have he : (N.strand (legAt i).1 (level (legAt i).2)).1 =
        (N.strand (legAt j).1 (level (legAt j).2)).1 := by
      rw [hpt i, hpt j]
      exact congrArg G (Prod.ext h1 h2)
    obtain ⟨e1, e2⟩ := hN.eq_of_fst_eq (hpl i) (hpl j) (level_mem_Icc _) (level_mem_Icc _) he
    refine injective_legAt (Prod.ext e1 ?_)
    cases h3 : (legAt i).2 <;> cases h4 : (legAt j).2 <;> simp_all [level]
  -- the graphs
  obtain ⟨g, hg, hg1, hg0, hgf, hvert⟩ : ∃ g : N.LegIndex c → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (g j)) ∧ (∀ j, g j (o j) = ax j) ∧
      (∀ j, ax j = 0 → ∀ b ∈ Icc (-1 : ℝ) 1, g j b = 0) ∧
      (∀ j, ∀ᶠ b in 𝓝 (o j), 1 ≤ b * o j → g j b = f j b) ∧
      (N.IsLineCoupon c → ∀ o' : ℝ, o' = 1 ∨ o' = -1 →
        ∃ j, ax j = 0 ∧ o j = o' ∧ N.EndsAsModule (legAt j).1) := by
    by_cases hl : N.IsLineCoupon c
    · obtain ⟨c₀, hc₀, hc₀0, hc₀F⟩ := hN.exists_axisCurve hG fun q hq => (hsq q hq hl).1
      have hmodule := fun o' ho' =>
        hN.exists_module_leg hG hax hpt hc₀.continuous hc₀0 ho' (hc₀F o' ho')
      refine ⟨fun j => if ax j = 0 then c₀ else f j, fun j => ?_, fun j => ?_,
        fun j hj b hb => ?_, fun j => ?_, fun _ => hmodule⟩
      · dsimp only; split_ifs <;> first | exact hc₀ | exact hf j
      · dsimp only; split_ifs with h
        · rw [h]; exact hc₀0 _ (by rcases ho j with h' | h' <;> simp [h'])
        · exact hf1 j
      · simp [hj, hc₀0 b hb]
      · by_cases h : ax j = 0
        · simp only [h, if_true]
          obtain ⟨j', hj'0, hj'o, hj'm⟩ := hmodule (o j) (ho j)
          obtain rfl : j' = j := hdist (Prod.ext (hj'0.trans h.symm) hj'o)
          have htend : Tendsto (fun b => (f j' b, b)) (𝓝 (o j')) (𝓝 (0, o j')) := by
            have h' := ((hf j').continuous.prodMk continuous_id).tendsto (o j')
            have e : f j' (o j') = 0 := (hf1 j').trans h
            simpa [e] using h'
          filter_upwards [htend.eventually (hc₀F _ (ho j')),
            ((continuous_id.mul continuous_const).tendsto (o j')).eventually
              (gt_mem_nhds (show o j' * o j' < 1 + ε j' by rw [ho2]; linarith [hε j']))]
            with b hb hbε hb1
          obtain ⟨-, s, hs, e⟩ := hbwd j' b ⟨hb1, hbε.le⟩
          refine (hb.1 ?_).symm
          rw [e]
          refine hN.shifted.2.1 _ hj'm _ ?_
          have hs' := hs.2.trans (hσ1 j')
          cases (legAt j').2 <;> simp [level, outward, hs.1, hs']
        · simp only [h, if_false]
          exact Eventually.of_forall fun b => by simp
    · refine ⟨f, hf, hf1, fun j hj => ?_, fun j => Eventually.of_forall fun b _ => rfl,
        fun h => absurd h hl⟩
      have h0 : centredCoord x₀ (x₀, level j.1) = (ax j, o j) := by
        refine Prod.ext ?_ ?_
        · rw [hj]
          exact ((centredPlace_mem hx₀ (Ioo_subset_Icc_self hx₀)).2.2.1).2 rfl
        · show 2 * level j.1 - 1 = o j
          cases h : j.1 <;> norm_num [o, h, level, outward]
      refine absurd ?_ (hoff hl j)
      rw [← hG.apply _ (mk_level_mem_unitSquare hx₀ j.1), h0]
      exact hpt j
  -- one height for all
  obtain ⟨εm, hεm, hεmε, hεmg⟩ : ∃ εm > (0 : ℝ), (∀ j, εm ≤ ε j) ∧
      ∀ j b, 1 ≤ b * o j → b * o j ≤ 1 + εm → g j b = f j b := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ ≤ ε j ∧
        ∀ b, 1 ≤ b * o j → b * o j ≤ 1 + δ → g j b = f j b := by
      refine eventually_all.2 fun j => ?_
      obtain ⟨d, hd, hds⟩ := Metric.eventually_nhds_iff.1 (hgf j)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hd (hε j))] with δ hδ
      refine ⟨(hδ.2.trans_le (min_le_right _ _)).le, fun b h1 h2 => hds ?_ h1⟩
      have hd' := hδ.2.trans_le (min_le_left _ _)
      rw [Real.dist_eq]
      rcases ho j with h | h <;> rw [h] at h1 h2 ⊢ <;> rw [abs_lt] <;> constructor <;> linarith
    obtain ⟨δ, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, fun j => (h1 j).1, fun j => (h1 j).2⟩
  refine ⟨x₀, O, G, ax, g, σ, εm, hx₀, hG, ?_⟩
  refine ⟨hεm, hσ, hax, hpl, hdist, hpt, hg, hg1, hg0, fun j s hs => ?_, fun j b hb => ?_,
    fun hl q hq => hsq q hq hl, hvert⟩
  · obtain ⟨q, hq, e, hq1, hq2⟩ := hfwd j s hs
    exact ⟨q, hq, e, hq2, fun h => hq1.trans (hεmg j _ hq2 h).symm⟩
  · obtain ⟨-, s, hs, e⟩ := hbwd j b ⟨hb.1, hb.2.trans (by linarith [hεmε j])⟩
    rw [← hεmg j b hb.1 hb.2] at e
    refine ⟨_, ?_, e.symm⟩
    have hs' := hs.2.trans (hσ1 j)
    cases (legAt j).2 <;> simp [level, outward, hs.1, hs']

/-- A leg that leaves a boundary coupon from an end of its axis stays at depth `1` along its graph:
only the module ribbon leaves from there. -/
theorem depth_legCurve {a : N.LegIndex c → ℝ} {g : N.LegIndex c → ℝ → ℝ} {σ : N.LegIndex c → ℝ}
    {ε : ℝ} (hC : N.IsLegCurves depth c O G a g σ ε) (hl : N.IsLineCoupon c) {j : N.LegIndex c}
    (hj : a j = 0) {b : ℝ} (hb : b * outward j.1 ∈ Icc 1 (1 + ε)) : depth (G (g j b, b)) = 1 := by
  obtain ⟨j', h0, ho, hm⟩ := hC.modules hl (outward j.1) (by cases j.1 <;> simp [outward])
  obtain rfl : j' = j := hC.injective (Prod.ext (h0.trans hj.symm) ho)
  obtain ⟨s, hs, e⟩ := hC.backward j' b hb
  exact e ▸ hN.shifted.2.1 _ hm s hs

end IsSettled

end DefectTQFT.FRS.Network

end
