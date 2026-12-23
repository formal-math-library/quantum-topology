/-
Ribbons along circles around an insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.StrandVelocity
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Along
import Canon.Lemmas.DefectTQFT.FRS.Net.Slit.Chart

/-!
# Ribbons along circles

Where the points of a planar network are an arc of a circle around the centre of a disc, one
ribbon runs along the arc with a sign; two networks with the same arc and sign agree near it.

## Main definitions

* `DefectTQFT.Net.Disc.heading`: the component across the radius of the velocity of a curve.
* `DefectTQFT.FRS.Network.IsArcAt`: the network is a circle arc at a point.
* `DefectTQFT.FRS.Network.Heads`: the sign of a ribbon at a point.

## Main results

* `DefectTQFT.FRS.Network.IsArcAt.exists_heads`: there is a sign.
* `DefectTQFT.FRS.Network.IsArcAt.exists_agreeOn`: equal arcs with one sign agree.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

universe w v u

namespace DefectTQFT

namespace Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The component across the radius of the velocity of a curve in the coordinates of a disc. -/
def Disc.heading (W : Disc X) (x : ℝ → X) (s : ℝ) : ℝ :=
  ⟪deriv (W.coord ∘ x) s, turn (Real.pi / 2) (W.coord (x s) - W.centre)⟫

/-- A vector orthogonal to `u` is a multiple of `u` turned by a right angle. -/
theorem eq_smul_turn_of_inner_eq_zero {u v : Plane} (hu : u ≠ 0) (h : ⟪v, u⟫ = 0) :
    v = (⟪v, turn (Real.pi / 2) u⟫ / ‖u‖ ^ 2) • turn (Real.pi / 2) u := by
  have hn : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq_abs]
  have hn0 : 0 < u 0 ^ 2 + u 1 ^ 2 := hn ▸ by positivity
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, hn, PiLp.inner_apply, Fin.sum_univ_two, div_mul_eq_mul_div,
    eq_div_iff hn0.ne']
  fin_cases i <;> simp [turn, RCLike.inner_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · linear_combination u 0 * h
  · linear_combination u 1 * h

/-- The coordinates of an interior disc have injective differentials. -/
theorem Disc.injective_mfderiv_coord [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] (D : Disc X)
    (hD : D.radius < D.centre 0) {y : X} (hy : y ∈ D.openPart) :
    Function.Injective fun v : EuclideanSpace ℝ (Fin 2) =>
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) D.coord y v : Plane) := by
  obtain ⟨hs, -, -⟩ := D.parametrisation hD
  have hc : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Plane) D.coord y :=
    (D.chart.contMDiffAt_extend D.chart_mem hy.1).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd : MDifferentiableAt 𝓘(ℝ, Plane) (𝓡∂ 2) D.coord.symm (D.coord y) :=
    (hs.contMDiffAt (isOpen_ball.mem_nhds hy.2)).mdifferentiableAt (by simp)
  have hev : (D.coord.symm ∘ D.coord) =ᶠ[𝓝 y] id := by
    filter_upwards [D.isOpen_openPart.mem_nhds hy] with w hw
    exact D.coord.left_inv (by rw [D.coord_source]; exact hw.1)
  intro v w h
  have h1 := congrArg (fun L => L v) (hev.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2))
  have h2 := congrArg (fun L => L w) (hev.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2))
  simp only [mfderiv_comp y hd hc, mfderiv_id] at h1 h2
  exact h1.symm.trans ((congrArg (fun u : Plane =>
    (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) D.coord.symm (D.coord y) u : EuclideanSpace ℝ (Fin 2))) h).trans h2)

end Net

namespace FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Near the point `x` of the disc the network is an arc of the circle through it, with ribbons in
the slice, framed upwards and coloured `A`, and no coupon. -/
structure IsArcAt (N : Network X) (W : Net.Disc X.carrier) (x : X.carrier) : Prop where
  mem : x ∈ W.openPart
  ne_centre : W.coord x ≠ W.centre
  planar : ∃ U, IsOpen U ∧ x ∈ U ∧ N.IsPlanarIn U
  ends : ∀ b, (N.strand b.1 (RibbonGraphB.level b.2)).1 = x → ∃ c top, b ∈ N.graph.legs c top
  coupon : ∀ c, x ∉ N.plaque c '' RibbonGraphB.unitSquare
  germ : ∀ᶠ y in 𝓝 x, y ∈ N.trace ↔
    dist (W.coord y) W.centre = dist (W.coord x) W.centre

/-- A ribbon passes through the point `x` with sign `σ` around the centre of the disc. -/
def Heads (N : Network X) (W : Net.Disc X.carrier) (x : X.carrier) (σ : ℝ) : Prop :=
  ∃ r, ∃ s ∈ Ioo (0 : ℝ) 1, (N.strand r s).1 = x ∧
    0 < σ * W.heading (fun u => (N.strand r u).1) s

variable {N N' : Network X} {W : Net.Disc X.carrier} {x : X.carrier}

/-- **The ribbon of an arc.**  One ribbon passes the point at one time; near the point all points
are its points near that time, its coordinates moving across the radius with one sign. -/
theorem IsArcAt.exists_ribbon (h : N.IsArcAt W x) :
    ∃ r, ∃ s ∈ Ioo (0 : ℝ) 1, (N.strand r s).1 = x ∧
      W.heading (fun u => (N.strand r u).1) s ≠ 0 ∧ ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ W.openPart ∧
        (∀ c, Disjoint (N.plaque c '' RibbonGraphB.unitSquare) O) ∧
        (∀ y ∈ O, y ∈ N.trace ↔ dist (W.coord y) W.centre = dist (W.coord x) W.centre) ∧
        ∀ r', ∀ u ∈ Icc (0 : ℝ) 1, (N.strand r' u).1 ∈ O →
          r' = r ∧ u ∈ Ioo (0 : ℝ) 1 ∧ (N.strand r' u).2 = 0 ∧ N.framing r' u = (0, 1) ∧
          N.colouring.ribbon r' = A ∧
          0 < W.heading (fun v => (N.strand r v).1) s * W.heading (fun v => (N.strand r v).1) u ∧
          ∃ v : TangentSpace (𝓡∂ 2) (N.strand r' u).1,
            curveVelocity (N.strand r') u = ((v : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∧
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N.strand r' u).1 v : Net.Plane) =
              (W.heading (fun v => (N.strand r v).1) u /
                ‖W.coord (N.strand r u).1 - W.centre‖ ^ 2) •
                Net.turn (Real.pi / 2) (W.coord (N.strand r u).1 - W.centre) := by
  obtain ⟨U, hU, hxU, hpl⟩ := h.planar
  have hxt : x ∈ N.trace := h.germ.self_of_nhds.2 rfl
  obtain ⟨r, s, hs, hrs⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 = x := by
    rcases hxt with hh | hh
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hh
      exact absurd hc (h.coupon c)
    · obtain ⟨r, s, hs, he⟩ := mem_iUnion.1 hh
      exact ⟨r, s, hs, he⟩
  have hsI : s ∈ Ioo (0 : ℝ) 1 := by
    rcases hs.1.eq_or_lt with e | h0
    · obtain ⟨c, top, hb⟩ := h.ends (r, false) (by rw [← hrs, ← e]; rfl)
      refine absurd ?_ (h.coupon c)
      rw [← hrs, ← e]
      exact N.point_mem_plaque_of_mem_legs hb
    rcases hs.2.eq_or_lt with e | h1
    · obtain ⟨c, top, hb⟩ := h.ends (r, true) (by rw [← hrs, e]; rfl)
      refine absurd ?_ (h.coupon c)
      rw [← hrs, e]
      exact N.point_mem_plaque_of_mem_legs hb
    exact ⟨h0, h1⟩
  have hfc : ContinuousAt (fun u => (N.strand r u).1) s :=
    (N.continuousOn_fst_strand r).continuousAt (Icc_mem_nhds hsI.1 hsI.2)
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
    (h.germ.and ((hU.eventually_mem hxU).and (W.isOpen_openPart.eventually_mem h.mem)))
  set ρ := dist (W.coord x) W.centre
  set f := fun u => (N.strand r u).1
  set g := W.coord ∘ f
  have hfs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1) := N.contMDiffOn_fst_strand r
  -- near the time
  have hev : ∀ᶠ u in 𝓝 s, u ∈ Ioo (0 : ℝ) 1 ∧ f u ∈ V :=
    (isOpen_Ioo.eventually_mem hsI).and (hfc.eventually_mem (hVo.mem_nhds (by
      show (N.strand r s).1 ∈ V
      rw [hrs]
      exact hxV)))
  have key : ∀ u, u ∈ Ioo (0 : ℝ) 1 → (∀ᶠ v in 𝓝 u, f v ∈ V) →
      ContDiffAt ℝ ∞ g u ∧ deriv g u ≠ 0 ∧ ⟪deriv g u, g u - W.centre⟫ = 0 ∧
        curveVelocity (N.strand r) u = ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) u (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∧
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (f u)
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) u (1 : ℝ)) : Net.Plane) = deriv g u := by
    intro u hu hnear
    have hn : Icc (0 : ℝ) 1 ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have huI := Ioo_subset_Icc_self hu
    have hsrc : f u ∈ W.chart.source := (hV _ hnear.self_of_nhds).2.2.1
    have hW := W.chart.contMDiffAt_extend W.chart_mem hsrc
    have hg : ContDiffAt ℝ ∞ g u := (hW.comp u (hfs.contMDiffAt hn)).contDiffAt
    have hzero : ∀ᶠ v in 𝓝[Icc 0 1] u, (N.strand r v).2 = 0 := by
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with v hv hvI
      exact hpl.slice r v hvI (hV _ hv).2.1
    have hmem : ∀ v ∈ Icc (0 : ℝ) 1, f v ∈ V → dist (g v) W.centre = ρ := fun v hv hvV =>
      (hV _ hvV).1.1 (Or.inr (mem_iUnion.2 ⟨r, v, hv, rfl⟩))
    have hd := (hg.differentiableAt (by simp)).hasDerivAt
    have horth : ⟪deriv g u, g u - W.centre⟫ = 0 := by
      have h1 : (fun v => ‖g v - W.centre‖ ^ 2) =ᶠ[𝓝 u] fun _ => ρ ^ 2 := by
        filter_upwards [hnear, hn] with v hv hvI
        rw [← dist_eq_norm, hmem v hvI hv]
      have h2 := ((hd.sub_const W.centre).norm_sq).unique
        ((hasDerivAt_const u (ρ ^ 2)).congr_of_eventuallyEq h1)
      rw [real_inner_comm]
      linarith
    have hne : deriv g u ≠ 0 := by
      refine W.deriv_coord_comp_ne_zero hu hfs hsrc (N.mfderivWithin_fst_strand_ne_zero r huI
        (hzero.self_of_nhdsWithin huI) ?_)
      intro hnot
      have hle : 𝓝[≠] u ≤ 𝓝[Icc 0 1 \ {u}] u := nhdsWithin_le_iff.2
        (inter_mem (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin)
      obtain ⟨v, h1, h2⟩ := ((hnot.filter_mono hle).and
        ((hzero.filter_mono (nhdsWithin_mono _ sdiff_subset)).filter_mono hle)).exists
      exact h1 h2
    refine ⟨hg, hne, horth, ?_, ?_⟩
    · have hfd := (hfs u huI).mdifferentiableWithinAt (n := ∞) (by simp)
      have he : N.strand r =ᶠ[𝓝[Icc 0 1] u] fun v => (f v, (0 : ℝ)) :=
        hzero.mono fun v hv => Prod.ext rfl hv
      refine Eq.trans ?_ (curveVelocity_slice huI hfd)
      unfold curveVelocity
      erw [he.mfderivWithin_eq (I := 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (he.eq_of_nhdsWithin huI)]
      rfl
    · have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f u :=
        (hfs.contMDiffAt hn).mdifferentiableAt (by simp)
      rw [mfderivWithin_of_mem_nhds hn]
      have hc := mfderiv_comp u (hW.mdifferentiableAt (by simp)) hfd
      have hgd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Net.Plane) g u (1 : ℝ) : Net.Plane) = deriv g u := by
        rw [mfderiv_eq_fderiv]
        exact fderiv_apply_one_eq_deriv (f := g)
      rw [← hgd, show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Net.Plane) g u = _ from hc]
      rfl
  have hgs : W.coord (f s) - W.centre ≠ 0 := by
    show W.coord (N.strand r s).1 - W.centre ≠ 0
    rw [hrs, sub_ne_zero]
    exact h.ne_centre
  have hevV : ∀ᶠ u in 𝓝 s, ∀ᶠ v in 𝓝 u, f v ∈ V := (hev.mono fun _ hu => hu.2).eventually_nhds
  obtain ⟨hgs', hgne, hgorth, -, -⟩ := key s hsI hevV.self_of_nhds
  have hhead : W.heading f s ≠ 0 := fun h0 => hgne (by
    rw [Net.eq_smul_turn_of_inner_eq_zero hgs hgorth]
    rw [Net.Disc.heading] at h0
    show (⟪deriv g s, _⟫ / _) • _ = _
    rw [show ⟪deriv g s, Net.turn (Real.pi / 2) (W.coord (f s) - W.centre)⟫ = 0 from h0, zero_div,
      zero_smul])
  have hderc : ContinuousAt (deriv g) s := by
    rw [show deriv g = fun u => fderiv ℝ g u 1 from funext fun u => fderiv_apply_one_eq_deriv.symm]
    exact (hgs'.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have hcont : ContinuousAt (W.heading f) s :=
    hderc.inner
      ((Net.contDiff_turn (Real.pi / 2)).continuous.continuousAt.comp
        (hgs'.continuousAt.sub continuousAt_const))
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1 ((hev.and hevV).and
    ((continuousAt_const.mul hcont).eventually (eventually_gt_nhds (mul_self_pos.2 hhead))))
  obtain ⟨O, hO, hxO, hOtr⟩ := N.exists_isOpen_trace_subset (r := r) (η := η) hs hη
    (fun ρ' u hu e => hpl.slice ρ' u hu (e.trans hrs ▸ hxU))
    (fun c q hq e => h.coupon c ⟨q, hq, e.trans hrs⟩)
  have hOc : ∀ᶠ y in 𝓝 x, ∀ c, y ∉ N.plaque c '' RibbonGraphB.unitSquare :=
    eventually_all.2 fun c =>
      (N.isCompact_image_plaque c).isClosed.isOpen_compl.eventually_mem (h.coupon c)
  obtain ⟨O₁, hO₁, hO₁o, hxO₁⟩ := eventually_nhds_iff.1 hOc
  refine ⟨r, s, hsI, hrs, hhead, O ∩ V ∩ O₁, (hO.inter hVo).inter hO₁o,
    ⟨⟨hrs ▸ hxO, hxV⟩, hxO₁⟩, fun y hy => (hV y hy.1.2).2.2,
    fun c => disjoint_left.2 fun y hy hy' => hO₁ y hy'.2 c hy,
    fun y hy => (hV y hy.1.2).1, fun r' u hu hmem => ?_⟩
  obtain ⟨v, ⟨hvw, hvI⟩, hve⟩ := hOtr ⟨Or.inr (mem_iUnion.2 ⟨r', u, hu, rfl⟩), hmem.1.1⟩
  have hUv := (hV _ hmem.1.2).2.1
  have h0 := hpl.slice r' u hu hUv
  have hve' : (N.strand r v).1 = (N.strand r' u).1 := hve
  obtain ⟨e₁, e₂⟩ := N.strand_injective r' r u hu v hvI (Prod.ext hve'.symm
    (h0.trans (hpl.slice r v hvI (hve'.symm ▸ hUv)).symm))
  subst e₁ e₂
  obtain ⟨⟨⟨huI, -⟩, hnear⟩, hpos⟩ := hηsub (show dist u s < η by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hvw.1, hvw.2])
  obtain ⟨-, -, horth, hvel, hd⟩ := key u huI hnear
  refine ⟨rfl, huI, h0, hpl.framing r' u hu hUv, hpl.colour r' u hu hUv, hpos, _, hvel, ?_⟩
  rw [hd]
  refine Net.eq_smul_turn_of_inner_eq_zero (fun e => ?_) horth
  have hn : dist (g u) W.centre = ρ := (hV _ hmem.1.2).1.1 (Or.inr (mem_iUnion.2 ⟨r', u, hu, rfl⟩))
  rw [show g u = W.centre from sub_eq_zero.1 e, dist_self] at hn
  exact h.ne_centre (dist_eq_zero.1 hn.symm)

/-- **An arc has a sign.** -/
theorem IsArcAt.exists_heads (h : N.IsArcAt W x) :
    ∃ σ ∈ ({1, -1} : Set ℝ), N.Heads W x σ := by
  obtain ⟨r, s, hs, hrs, hne, -⟩ := h.exists_ribbon
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact ⟨-1, Or.inr rfl, r, s, hs, hrs, by linarith⟩
  · exact ⟨1, Or.inl rfl, r, s, hs, hrs, by linarith⟩

/-- **Equal arcs with one sign agree near the point.** -/
theorem IsArcAt.exists_agreeOn (hW : W.radius < W.centre 0) (hX : X.carrier → ℝ) {σ : ℝ}
    (h : N.IsArcAt W x) (h' : N'.IsArcAt W x) (hσ : N.Heads W x σ) (hσ' : N'.Heads W x σ) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ AgreeOn hX N N' O := by
  obtain ⟨r, s, hs, hrs, hne, O, hO, hxO, hOW, hOc, hOtr, hOr⟩ := h.exists_ribbon
  obtain ⟨r', s', hs', hrs', hne', O', hO', hxO', hOW', hOc', hOtr', hOr'⟩ := h'.exists_ribbon
  have hsgn : ∀ {M : Network X} {rm : Fin M.graph.ribbons} {sm : ℝ} {Om : Set X.carrier},
      x ∈ Om → (∀ r₁, ∀ u ∈ Icc (0 : ℝ) 1, (M.strand r₁ u).1 ∈ Om → r₁ = rm ∧
        0 < W.heading (fun v => (M.strand rm v).1) sm *
          W.heading (fun v => (M.strand rm v).1) u) → M.Heads W x σ →
      ∀ r₁, ∀ u ∈ Icc (0 : ℝ) 1, (M.strand r₁ u).1 ∈ Om →
        0 < σ * W.heading (fun v => (M.strand rm v).1) u := by
    intro M rm sm Om hxm hM hσm r₁ u hu hmem
    obtain ⟨r₀, s₀, hs₀, he₀, hpos₀⟩ := hσm
    obtain ⟨e, h0⟩ := hM r₀ s₀ (Ioo_subset_Icc_self hs₀) (he₀.symm ▸ hxm)
    subst e
    obtain ⟨-, h1⟩ := hM r₁ u hu hmem
    nlinarith [mul_pos h0 h1, mul_pos hpos₀ (mul_pos h0 h1)]
  have hsN := hsgn hxO (fun r₁ u hu hm => ⟨(hOr r₁ u hu hm).1, (hOr r₁ u hu hm).2.2.2.2.2.1⟩) hσ
  have hsN' := hsgn hxO'
    (fun r₁ u hu hm => ⟨(hOr' r₁ u hu hm).1, (hOr' r₁ u hu hm).2.2.2.2.2.1⟩) hσ'
  -- one inclusion, for both networks
  have hincl : ∀ {N₁ N₂ : Network X} {r₁ : Fin N₁.graph.ribbons} {r₂ : Fin N₂.graph.ribbons},
      (∀ c, Disjoint (N₂.plaque c '' RibbonGraphB.unitSquare) (O ∩ O')) →
      (∀ y ∈ O ∩ O', y ∈ N₁.trace ↔ y ∈ N₂.trace) →
      (∀ r₀, ∀ u ∈ Icc (0 : ℝ) 1, (N₁.strand r₀ u).1 ∈ O ∩ O' →
          r₀ = r₁ ∧ (N₁.strand r₀ u).2 = 0 ∧ N₁.framing r₀ u = (0, 1) ∧
          N₁.colouring.ribbon r₀ = A ∧ 0 < σ * W.heading (fun v => (N₁.strand r₁ v).1) u ∧
          ∃ v : TangentSpace (𝓡∂ 2) (N₁.strand r₀ u).1,
            curveVelocity (N₁.strand r₀) u = ((v : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∧
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N₁.strand r₀ u).1 v : Net.Plane) =
              (W.heading (fun v => (N₁.strand r₁ v).1) u /
                ‖W.coord (N₁.strand r₁ u).1 - W.centre‖ ^ 2) •
                Net.turn (Real.pi / 2) (W.coord (N₁.strand r₁ u).1 - W.centre)) →
      (∀ r₀, ∀ u ∈ Icc (0 : ℝ) 1, (N₂.strand r₀ u).1 ∈ O ∩ O' →
          r₀ = r₂ ∧ (N₂.strand r₀ u).2 = 0 ∧ N₂.framing r₀ u = (0, 1) ∧
          N₂.colouring.ribbon r₀ = A ∧ 0 < σ * W.heading (fun v => (N₂.strand r₂ v).1) u ∧
          ∃ v : TangentSpace (𝓡∂ 2) (N₂.strand r₀ u).1,
            curveVelocity (N₂.strand r₀) u = ((v : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∧
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N₂.strand r₀ u).1 v : Net.Plane) =
              (W.heading (fun v => (N₂.strand r₂ v).1) u /
                ‖W.coord (N₂.strand r₂ u).1 - W.centre‖ ^ 2) •
                Net.turn (Real.pi / 2) (W.coord (N₂.strand r₂ u).1 - W.centre)) →
      {z ∈ N₁.strandFigure hX | z.1.1 ∈ O ∩ O'} ⊆ {z ∈ N₂.strandFigure hX | z.1.1 ∈ O ∩ O'} := by
    intro N₁ N₂ r₁ r₂ hc₂ htr hloc₁ hloc₂
    rintro z ⟨⟨r₀, u, hu, hlt, a, ha, b, hb, c, rfl⟩, hmem⟩
    obtain ⟨e₁, h0, hfr, hcol, hh₁, v, hv, hdv⟩ := hloc₁ r₀ u hu hmem
    subst e₁
    have ht := (htr _ hmem).1 (Or.inr (mem_iUnion.2 ⟨r₀, u, hu, rfl⟩))
    rcases ht with ht | ht
    · obtain ⟨c', hc'⟩ := mem_iUnion.1 ht
      exact absurd hmem ((hc₂ c').notMem_of_mem_left hc')
    obtain ⟨r₀', u', hu', he⟩ := mem_iUnion.1 ht
    have he' : (N₂.strand r₀' u').1 = (N₁.strand r₀ u).1 := he
    obtain ⟨e₂, h0', hfr', hcol', hh₂, v', hv', hdv'⟩ := hloc₂ r₀' u' hu' (he'.symm ▸ hmem)
    subst e₂
    set H₁ := W.heading (fun v => (N₁.strand r₀ v).1) u
    set H₂ := W.heading (fun v => (N₂.strand r₀' v).1) u'
    have hH₂ : H₂ ≠ 0 := fun e => by rw [e, mul_zero] at hh₂; exact lt_irrefl 0 hh₂
    have hμ : 0 < H₁ / H₂ := by
      rw [show H₁ / H₂ = σ * H₁ * (σ * H₂) / (σ * H₂) ^ 2 by
        have hσ0 : σ ≠ 0 := fun e => by rw [e, zero_mul] at hh₂; exact lt_irrefl 0 hh₂
        field_simp]
      positivity
    have hv₁ : (v : EuclideanSpace ℝ (Fin 2)) = (H₁ / H₂) • (v' : EuclideanSpace ℝ (Fin 2)) := by
      have hinj : Function.Injective fun w : EuclideanSpace ℝ (Fin 2) =>
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N₁.strand r₀ u).1 w : Net.Plane) :=
        W.injective_mfderiv_coord hW (hOW hmem.1)
      apply hinj
      show (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N₁.strand r₀ u).1 v : Net.Plane) =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N₁.strand r₀ u).1 ((H₁ / H₂) • _) : Net.Plane)
      erw [map_smul]
      rw [hdv]
      show _ = (H₁ / H₂) • ((mfderiv (𝓡∂ 2) 𝓘(ℝ, Net.Plane) W.coord (N₁.strand r₀ u).1 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] Net.Plane) v')
      rw [← he', hdv']
      refine Eq.trans ?_ (smul_smul _ _ _).symm
      rw [he']
      congr 1
      field_simp
    refine ⟨⟨r₀', u', hu', ?_, a * (H₁ / H₂), mul_pos ha hμ, b, hb, c * (H₁ / H₂), ?_⟩, hmem⟩
    · rw [he', h0', ← h0]
      exact hlt
    · have hp : N₂.strand r₀' u' = N₁.strand r₀ u := Prod.ext he' (h0'.trans h0.symm)
      refine Sigma.ext hp.symm (heq_of_eq ?_)
      have hpair : ∀ (μ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2)), v₁ = μ • v₂ →
          a • (v₁, (0 : ℝ)) = (a * μ) • (v₂, (0 : ℝ)) ∧
          b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) + c • (v₁, (0 : ℝ)) =
            b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) + (c * μ) • (v₂, (0 : ℝ)) := by
        rintro μ v₁ v₂ rfl
        simp [smul_smul]
      obtain ⟨e₁, e₂⟩ := hpair _ _ _ hv₁
      rw [hfr, hfr', hcol, hcol', hv, hv']
      exact Prod.ext e₁ (Prod.ext e₂ rfl)
  have htr : ∀ y ∈ O ∩ O', y ∈ N.trace ↔ y ∈ N'.trace := fun y hy =>
    (hOtr y hy.1).trans (hOtr' y hy.2).symm
  have hno : ∀ M : Network X, (∀ c, Disjoint (M.plaque c '' RibbonGraphB.unitSquare) (O ∩ O')) →
      {w ∈ M.couponFigure | ∃ q, (w.1 q).1 ∈ O ∩ O'} = ∅ := fun M hM =>
    eq_empty_of_forall_notMem fun w ⟨hw, q, hq⟩ => by
      obtain ⟨c, hc⟩ := exists_plaque_of_mem_couponFigure hw
      obtain ⟨q', hq', he⟩ := hc q
      rw [he] at hq
      exact (hM c).notMem_of_mem_left (mem_image_of_mem _ hq') hq
  have hc₁ := fun c => (hOc c).mono_right (inter_subset_left : O ∩ O' ⊆ O)
  have hc₂ := fun c => (hOc' c).mono_right (inter_subset_right : O ∩ O' ⊆ O')
  refine ⟨O ∩ O', hO.inter hO', ⟨hxO, hxO'⟩, Subset.antisymm ?_ ?_,
    (hno N hc₁).trans (hno N' hc₂).symm⟩
  · refine hincl (r₁ := r) (r₂ := r') hc₂ htr (fun r₀ u hu hm => ?_) (fun r₀ u hu hm => ?_)
    · obtain ⟨e, -, h0, hf, hcl, -, hv⟩ := hOr r₀ u hu hm.1
      exact ⟨e, h0, hf, hcl, hsN r₀ u hu hm.1, hv⟩
    · obtain ⟨e, -, h0, hf, hcl, -, hv⟩ := hOr' r₀ u hu hm.2
      exact ⟨e, h0, hf, hcl, hsN' r₀ u hu hm.2, hv⟩
  · refine hincl (r₁ := r') (r₂ := r) hc₁ (fun y hy => (htr y hy).symm) (fun r₀ u hu hm => ?_)
      (fun r₀ u hu hm => ?_)
    · obtain ⟨e, -, h0, hf, hcl, -, hv⟩ := hOr' r₀ u hu hm.2
      exact ⟨e, h0, hf, hcl, hsN' r₀ u hu hm.2, hv⟩
    · obtain ⟨e, -, h0, hf, hcl, -, hv⟩ := hOr r₀ u hu hm.1
      exact ⟨e, h0, hf, hcl, hsN r₀ u hu hm.1, hv⟩

end FRS.Network

end DefectTQFT

end
