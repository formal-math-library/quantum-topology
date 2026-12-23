/-
Networks in rings around insertions as slit parts, and their dilations.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.Moved
import Canon.DefectTQFT.Proofs.FRS.Mark.Slit
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Dilate
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.RingPart

/-!
# Rings around insertions

A planar network in an open ring whose coupons avoid a radius is a part in the ring slit along it,
if it crosses the boundary well and is connected there.  An arc across the radius moves along it by
a dilation, with the same sense.

## Main results

* `DefectTQFT.FRS.isSlitPart_of_openRing`: the slit part.
* `DefectTQFT.FRS.exists_dilated`: the moved crossing.
-/

open CategoryTheory Set Metric
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (polar slitBoundary IsSlitCrossing)

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

omit [RightRigidCategory C] in
/-- Inside, the height of the double is positive. -/
theorem height_pos_of_interior (D : Double X) {x : X.carrier}
    (hx : x ∈ (𝓡∂ 2).interior X.carrier) : 0 < D.height x :=
  (D.isBoundaryDefining.nonneg x).lt_of_ne' fun e =>
    (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hx
      ((D.isBoundaryDefining.eq_zero_iff x).1 e)

/-- **A slit part from a ring.** -/
theorem isSlitPart_of_openRing {N : Network X} (hN : N.IsInRegion D) (W : Net.Disc X.carrier)
    (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) {α r R : ℝ} (hR : R ≤ W.radius)
    (hpl : N.IsPlanarIn (W.openRing r R))
    (hc : ∀ c, ∀ ρ ∈ Ioo r R,
      W.coord.symm (polar W.centre ρ α) ∉ N.plaque c '' unitSquare)
    (hcross : ∀ p ∈ slitBoundary W.centre α r R, W.coord.symm p ∈ N.trace →
      IsSlitCrossing (closedBall W.centre W.radius ∩ W.coord.symm ⁻¹' N.trace) W.centre α r R p)
    (hconn : IsPreconnected (N.trace ∩ W.slitRegion α r R))
    (henters : ∃ p ∈ slitBoundary W.centre α r R, W.coord.symm p ∈ N.trace) :
    IsSlitPart N W α r R where
  planar :=
    { coupon_subset := fun c q hq hx => by
        rintro y hy
        by_contra hn
        have hr := hpl.coupon_subset c q hq (W.slitRegion_subset_openRing α r R hx) hy
        exact hc c _ hr.2 (W.eq_of_notMem_slitRegion hr hn ▸ hy)
      coupon := fun c q hq hx => hpl.coupon c q hq (W.slitRegion_subset_openRing α r R hx)
      slice := fun i s hs hx => hpl.slice i s hs (W.slitRegion_subset_openRing α r R hx)
      framing := fun i s hs hx => hpl.framing i s hs (W.slitRegion_subset_openRing α r R hx)
      colour := fun i s hs hx => hpl.colour i s hs (W.slitRegion_subset_openRing α r R hx) }
  ends b hb := hN.exists_legs hpl.isLevelIn
    (fun _ hx => height_pos_of_interior D (hW (W.openRing_subset_carrier hR hx))) b
    (W.slitRegion_subset_openRing α r R hb)
  crossing := hcross
  connected := hconn
  enters := henters

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **A crossing moved along the radius.** -/
theorem exists_dilated (W : Net.Disc X.carrier) (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    {α σ r R d₀ d₁ : ℝ} (hr : 0 < r) (hR : R < W.radius) (h₀ : d₀ ∈ Ioo r R) (h₁ : d₁ ∈ Ioo r R)
    {r' R' : ℝ} (hr'0 : 0 ≤ r') (hr' : r' ≤ r) (hR' : R ≤ R') (hR'W : R' ≤ W.radius) {K : Network X}
    (hK : K.IsInRegion D) (hpl : K.IsPlanarIn (W.openRing r' R'))
    (hcoup : ∀ c, ∀ q ∈ unitSquare, K.plaque c q ∈ W.openRing r' R' →
      dist (W.coord (K.plaque c q)) W.centre ∈ Icc r R)
    (hone : ∀ ρ ∈ Ioo r' R', W.coord.symm (polar W.centre ρ α) ∈ K.trace ↔ ρ = d₀)
    (harc : K.IsArcAt W (W.coord.symm (polar W.centre d₀ α)))
    (hσ : K.Heads W (W.coord.symm (polar W.centre d₀ α)) σ)
    (hconn : IsPreconnected (K.trace ∩ W.slitRegion α r' R')) :
    ∃ K₂ : Network X, HaveEqualVectors Z.map Z.unit D K K₂ ∧
      K₂.IsPlanarIn (W.openRing r' R') ∧
      (∀ e, (K₂.strand e.1 (level e.2)).1 ∈ W.openRing r' R' →
        ∃ c top, e ∈ K₂.graph.legs c top) ∧
      Network.AgreeOn D.height K₂ K (W.coord.symm '' (closedBall W.centre R \ ball W.centre r))ᶜ ∧
      (∀ x ∉ W.coord.symm '' (closedBall W.centre R \ ball W.centre r),
        x ∈ K₂.trace ↔ x ∈ K.trace) ∧
      (∀ c, ∀ ρ ∈ Ioo r' R', W.coord.symm (polar W.centre ρ α) ∉ K₂.plaque c '' unitSquare) ∧
      (∀ ρ ∈ Ioo r' R', W.coord.symm (polar W.centre ρ α) ∈ K₂.trace ↔ ρ = d₁) ∧
      K₂.IsArcAt W (W.coord.symm (polar W.centre d₁ α)) ∧
      K₂.Heads W (W.coord.symm (polar W.centre d₁ α)) σ ∧
      IsPreconnected (K₂.trace ∩ W.slitRegion α r' R') := by
  have hoff : W.radius < W.centre 0 :=
    radius_lt_centre_of_interior (hW (W.openPart_subset_carrier W.centrePt_mem_openPart))
  obtain ⟨g, ψ, hg0, hmono, hgd, ⟨a', b', ha', hb', hsupp⟩, hψ⟩ :=
    W.exists_dilate hoff hr hR.le h₀ h₁
  set pt : ℝ → ℝ → X.carrier := fun ρ a => W.coord.symm (polar W.centre ρ a) with hpt
  set E : X.carrier → X.carrier := ψ.toFun 1
  have hsub : ψ.support ⊆ W.coord.symm '' (closedBall W.centre R \ ball W.centre r) :=
    hsupp.trans_subset (image_mono (sdiff_subset_sdiff (closedBall_subset_closedBall hb'.le)
      (ball_subset_ball ha'.le)))
  have hsuppΩ : ψ.support ⊆ W.openRing r' R' := by
    rw [hsupp]
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    have hzR : z ∈ closedBall W.centre W.radius :=
      closedBall_subset_closedBall (by linarith) hz
    obtain ⟨a, ha⟩ := Net.exists_polar_eq W.centre z
    have hd : dist z W.centre ∈ Ioo r' R' := by
      rw [mem_closedBall] at hz
      rw [mem_ball, not_lt] at hz'
      constructor <;> linarith
    rw [← ha]
    exact (Net.Disc.polar_mem_openRing hoff ⟨dist_nonneg, mem_closedBall.1 hzR⟩ a).1.2 hd
  -- the isotopy on points in polar coordinates
  have hEpt : ∀ ρ ∈ Ico 0 W.radius, ∀ a, E (pt ρ a) = pt (ρ + g ρ) a := hψ
  have hgmem : ∀ {ρ}, ρ ∈ Icc 0 W.radius → ρ + g ρ ∈ Icc 0 W.radius := by
    intro ρ hρ
    have e0 : g 0 = 0 := hg0 0 fun h => h.1.not_gt hr
    have eR : g W.radius = 0 := hg0 _ fun h => h.2.not_gt hR
    have h1 := hmono.monotone hρ.1
    have h2 := hmono.monotone hρ.2
    simp only [e0, eR, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hEring : ∀ x, E x ∈ W.openRing r' R' ↔ x ∈ W.openRing r' R' :=
    fun x => ψ.toFun_mem_iff (Or.inl hsuppΩ) 1 x
  obtain ⟨K₂, hv, hpl₂, hends, htr, hplaque, hstr, hagree⟩ :=
    K.exists_moved Z hK ψ hsuppΩ (fun x hx => hW (W.openRing_subset_carrier hR'W hx)) hpl
  -- the preimage of a point of the radius
  have hback : ∀ ρ ∈ Ioo r' R', ∀ y, E y = pt ρ α → ∃ ρ' ∈ Ioo r' R', y = pt ρ' α ∧
      ρ' + g ρ' = ρ := by
    intro ρ hρ y hy
    have hs : ρ ∈ Icc 0 W.radius := ⟨hr'0.trans hρ.1.le, hρ.2.le.trans hR'W⟩
    have hyΩ : y ∈ W.openRing r' R' :=
      (hEring y).1 (hy ▸ (Net.Disc.polar_mem_openRing hoff hs α).1.2 hρ)
    obtain ⟨a, ha⟩ := Net.Disc.exists_polar_eq_of_mem_openRing hyΩ
    set ρ' := dist (W.coord y) W.centre
    have hρ' : ρ' ∈ Ico 0 W.radius := ⟨dist_nonneg, hyΩ.2.2.trans_le hR'W⟩
    have h1 : pt (ρ' + g ρ') a = pt ρ α := by rw [← hEpt ρ' hρ' a, hpt]; simp only [ha]; exact hy
    have h2 := congrArg W.coord h1
    rw [Net.Disc.coord_polar hoff (hgmem (Ico_subset_Icc_self hρ')),
      Net.Disc.coord_polar hoff hs] at h2
    have h3 := congrArg (fun z => dist z W.centre) h2
    simp only [Net.dist_polar, abs_of_nonneg (hgmem (Ico_subset_Icc_self hρ')).1,
      abs_of_nonneg hs.1] at h3
    refine ⟨ρ', hyΩ.2, ?_, h3⟩
    rcases hs.1.eq_or_lt with e | e
    · have hz : ρ' = 0 := hmono.injective (a₂ := (0 : ℝ)) (by
        simp [h3, ← e, hg0 0 fun h => h.1.not_gt hr])
      rw [← ha, hpt]
      simp [hz]
    · rw [h3, polar, polar, add_right_inj] at h2
      rw [← ha, hpt]
      simp only [polar, smul_right_injective _ e.ne' h2]
  have hfwd : ∀ ρ ∈ Ioo r' R', E (pt ρ α) = pt (ρ + g ρ) α :=
    fun ρ hρ => hEpt ρ ⟨hr'0.trans hρ.1.le, hρ.2.trans_le hR'W⟩ α
  have hEslit : ∀ x, E x ∈ W.slitRegion α r' R' ↔ x ∈ W.slitRegion α r' R' := by
    intro x
    by_cases hx : x ∈ W.openRing r' R'
    · rw [Net.Disc.mem_slitRegion_iff hoff hR'W hr'0 ((hEring x).2 hx),
        Net.Disc.mem_slitRegion_iff hoff hR'W hr'0 hx]
      constructor
      · intro h ρ hρ e
        have hI : ρ + g ρ ∈ Icc 0 W.radius :=
          hgmem ⟨hr'0.trans hρ.1.le, hρ.2.le.trans hR'W⟩
        refine h (ρ + g ρ) ((Net.Disc.polar_mem_openRing hoff hI α).1.1 ?_)
          (e ▸ hfwd ρ hρ)
        show pt (ρ + g ρ) α ∈ _
        rw [← hfwd ρ hρ, show pt ρ α = x from e.symm]
        exact (hEring x).2 hx
      · intro h ρ hρ e
        obtain ⟨ρ', hρ', rfl, -⟩ := hback ρ hρ x e
        exact h ρ' hρ' rfl
    · exact iff_of_false (fun h => hx ((hEring x).1 (W.slitRegion_subset_openRing α r' R' h)))
        fun h => hx (W.slitRegion_subset_openRing α r' R' h)
  have hd₀I : d₀ ∈ Ioo r' R' := ⟨hr'.trans_lt h₀.1, h₀.2.trans_le hR'⟩
  have hd₁I : d₁ ∈ Ioo r' R' := ⟨hr'.trans_lt h₁.1, h₁.2.trans_le hR'⟩
  have hx₁ : E (pt d₀ α) = pt d₁ α := by
    rw [hfwd d₀ hd₀I, hgd]
  have htrE : ∀ y, E y ∈ K₂.trace ↔ y ∈ K.trace := fun y => by
    rw [htr]
    exact (ψ.diffeo 1).injective.mem_set_image
  have hone₂ : ∀ ρ ∈ Ioo r' R', pt ρ α ∈ K₂.trace ↔ ρ = d₁ := by
    intro ρ hρ
    rw [htr]
    constructor
    · rintro ⟨y, hy, hyE⟩
      obtain ⟨ρ', hρ', rfl, e⟩ := hback ρ hρ y hyE
      rw [← e, (hone ρ' hρ').1 hy, hgd]
    · intro e
      exact ⟨pt d₀ α, (hone d₀ hd₀I).2 rfl, hx₁.trans (e ▸ rfl)⟩
  have hc₂ : ∀ c, ∀ ρ ∈ Ioo r' R', pt ρ α ∉ K₂.plaque c '' unitSquare := by
    intro c ρ hρ hm
    obtain ⟨c', hc'⟩ := hplaque c
    obtain rfl := (hone₂ ρ hρ).1 (Or.inl (mem_iUnion.2 ⟨c, hm⟩))
    rw [hc', ← hx₁] at hm
    obtain ⟨y, hy, hyE⟩ := hm
    have hy' : y = pt d₀ α := (ψ.diffeo 1).injective hyE
    exact harc.coupon c' (show pt d₀ α ∈ _ from hy' ▸ hy)
  have hd₁W : d₁ ∈ Icc 0 W.radius := ⟨(hr.trans h₁.1).le, (h₁.2.trans hR).le⟩
  have hd₀W : d₀ ∈ Icc 0 W.radius := ⟨(hr.trans h₀.1).le, (h₀.2.trans hR).le⟩
  have hx₁Ω : pt d₁ α ∈ W.openRing r' R' :=
    (Net.Disc.polar_mem_openRing hoff hd₁W α).1.2 hd₁I
  refine ⟨K₂, hv, hpl₂, hends, hagree _ (disjoint_compl_right.mono_left hsub) ?_, fun x hx => by
      rw [← htrE x, show E x = x from ψ.fixed 1 x fun h => hx (hsub h)], hc₂, hone₂,
    ⟨?_, ?_, ⟨_, W.isOpen_openRing r' R', hx₁Ω, hpl₂⟩, fun e he => hends e (he ▸ hx₁Ω),
      fun c => hc₂ c d₁ hd₁I, ?_⟩, ?_, ?_⟩
  · intro c q hq hx
    by_cases hm : ∃ q' ∈ unitSquare, K.plaque c q' ∈ W.openRing r' R'
    · obtain ⟨q', hq', hm⟩ := hm
      have hqΩ := hpl.coupon_subset c q' hq' hm (mem_image_of_mem _ hq)
      obtain ⟨h1, h2⟩ := hcoup c q hq hqΩ
      exact absurd ⟨_, ⟨mem_closedBall.2 h2, fun h => (mem_ball.1 h).not_ge h1⟩,
        W.coord.left_inv (by rw [W.coord_source]; exact hqΩ.1)⟩ hx
    · push Not at hm
      refine disjoint_left.2 ?_
      rintro _ ⟨q', hq', rfl⟩ hs
      exact hm q' hq' (hsuppΩ hs)
  · exact ⟨hx₁Ω.1, mem_ball.2
      ((Net.Disc.polar_mem_openRing (a := r') (b := R') hoff hd₁W α).2.trans_lt
      (h₁.2.trans hR))⟩
  · rw [Net.Disc.coord_polar hoff hd₁W, ← dist_ne_zero, Net.dist_polar,
      abs_of_pos (hr.trans h₁.1)]
    exact (hr.trans h₁.1).ne'
  · -- the germ at the moved point
    rw [(Net.Disc.polar_mem_openRing (a := r') (b := R') hoff hd₁W α).2]
    have hgerm := harc.germ
    rw [(Net.Disc.polar_mem_openRing (a := r') (b := R') hoff hd₀W α).2] at hgerm
    have hev := hgerm.and ((W.isOpen_openRing r' R').eventually_mem
      ((Net.Disc.polar_mem_openRing hoff hd₀W α).1.2 hd₀I))
    have hinv : ∀ᶠ y in 𝓝 (pt d₁ α), ∃ y', E y' = y ∧ (y' ∈ K.trace ↔
        dist (W.coord y') W.centre = d₀) ∧ y' ∈ W.openRing r' R' := by
      have hc := (ψ.diffeo 1).symm.continuous.continuousAt (x := pt d₁ α)
      have he : (ψ.diffeo 1).symm (pt d₁ α) = pt d₀ α :=
        (ψ.diffeo 1).symm_apply_eq.2 hx₁.symm
      rw [ContinuousAt, he] at hc
      filter_upwards [hc.eventually hev] with y hy
      exact ⟨_, (ψ.diffeo 1).apply_symm_apply y, hy⟩
    filter_upwards [hinv] with y ⟨y', hE, hy', hy'Ω⟩
    subst hE
    obtain ⟨a, ha⟩ := Net.Disc.exists_polar_eq_of_mem_openRing hy'Ω
    have hI : dist (W.coord y') W.centre ∈ Ico 0 W.radius :=
      ⟨dist_nonneg, hy'Ω.2.2.trans_le hR'W⟩
    have hd : dist (W.coord (E y')) W.centre =
        dist (W.coord y') W.centre + g (dist (W.coord y') W.centre) := by
      conv_lhs => rw [← ha, show E (W.coord.symm _) = _ from hEpt _ hI a, hpt]
      rw [(Net.Disc.polar_mem_openRing (a := r') (b := R') hoff
        (hgmem (Ico_subset_Icc_self hI)) a).2]
    rw [htrE, hy', hd, ← hgd]
    exact (hmono.injective.eq_iff (a := dist (W.coord y') W.centre) (b := d₀)).symm
  · -- the sense
    obtain ⟨i, s, hs, he, hpos⟩ := hσ
    obtain ⟨i', hi'⟩ := hstr i
    refine ⟨i', s, hs, by rw [hi' s (Ioo_subset_Icc_self hs), he]; exact hx₁, ?_⟩
    set f := fun u => (K.strand i u).1
    have hfc : ContinuousAt f s :=
      (K.continuousOn_fst_strand i).continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hgerm := harc.germ
    rw [(Net.Disc.polar_mem_openRing (a := r') (b := R') hoff hd₀W α).2] at hgerm
    rw [ContinuousAt, show f s = pt d₀ α from he] at hfc
    have hev : ∀ᶠ u in 𝓝 s, W.coord (K₂.strand i' u).1 =
        W.centre + (d₁ / d₀) • (W.coord (f u) - W.centre) := by
      filter_upwards [hfc.eventually (hgerm.and ((W.isOpen_openRing r' R').eventually_mem
        ((Net.Disc.polar_mem_openRing hoff hd₀W α).1.2 hd₀I))), Icc_mem_nhds hs.1 hs.2]
        with u ⟨hu, huΩ⟩ huI
      have hd : dist (W.coord (f u)) W.centre = d₀ :=
        hu.1 (Or.inr (mem_iUnion.2 ⟨i, u, huI, rfl⟩))
      obtain ⟨a, ha⟩ := Net.Disc.exists_polar_eq_of_mem_openRing huΩ
      rw [hd] at ha
      rw [hi' u huI, show ψ.toFun 1 (K.strand i u).1 = pt d₁ a by
        rw [show (K.strand i u).1 = pt d₀ a from ha.symm]
        show E (pt d₀ a) = _
        rw [hEpt d₀ ⟨hd₀W.1, h₀.2.trans hR⟩, hgd], Net.Disc.coord_polar hoff hd₁W, ← ha,
        Net.Disc.coord_polar hoff hd₀W, polar, polar, add_sub_cancel_left, smul_smul,
        div_mul_cancel₀ _ (hr.trans h₀.1).ne']
    have hq : (0 : ℝ) < d₁ / d₀ := div_pos (hr.trans h₁.1) (hr.trans h₀.1)
    have hhead : W.heading (fun u => (K₂.strand i' u).1) s =
        (d₁ / d₀) ^ 2 * W.heading f s := by
      have hlin : ∀ (t : ℝ) (v : Net.Plane),
          Net.turn (Real.pi / 2) (t • v) = t • Net.turn (Real.pi / 2) v := fun t v => by
        ext j
        fin_cases j <;> simp [Net.turn]
      simp only [Net.Disc.heading]
      have hde : deriv (W.coord ∘ fun u => (K₂.strand i' u).1) s =
          (d₁ / d₀) • deriv (W.coord ∘ f) s := by
        have he₂ : (W.coord ∘ fun u => (K₂.strand i' u).1) =ᶠ[𝓝 s]
          fun u => W.centre + (d₁ / d₀) • ((W.coord ∘ f) u - W.centre) := hev.mono fun u hu => hu
        rw [he₂.deriv_eq,
          deriv_const_add, ← deriv_sub_const (f := W.coord ∘ f) (x := s) W.centre]
        exact deriv_const_smul_field (d₁ / d₀) (f := fun u => (W.coord ∘ f) u - W.centre)
      rw [hde, hev.self_of_nhds, add_sub_cancel_left, hlin, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      ring
    rw [hhead]
    have := mul_pos (pow_pos hq 2) hpos
    linarith
  · have he : K₂.trace ∩ W.slitRegion α r' R' = E '' (K.trace ∩ W.slitRegion α r' R') := by
      rw [htr]
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        exact ⟨y, ⟨hy, (hEslit y).1 hx⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (hEslit y).2 hy'⟩
    rw [he]
    exact hconn.image _ (ψ.contMDiff 1).continuous.continuousOn

end DefectTQFT.FRS

end
