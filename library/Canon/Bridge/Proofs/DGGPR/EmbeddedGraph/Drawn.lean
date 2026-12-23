/-
Ribbon graphs embedded in a bordism are drawn in the cube.
-/
import Canon.Bridge.Proofs.DGGPR.EmbeddedGraph.Inverse
import Canon.Bridge.Proofs.DGGPR.EmbeddedGraph.Reading
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.DGGPR.Operations.Basic

/-!
# Ribbon graphs in a bordism are drawn in the cube

A `DGGPR.CobordismGraph` is a ribbon graph in a bordism given by a drawing in the cube and an
embedding of a neighbourhood of the drawing, which is a product with the collars near the ends.
This file shows that every coloured ribbon graph embedded in the bordism, given by framed arcs and
circles and by squares, which ends at the marked points of the two surfaces, arises in this way, up
to a diffeomorphism of the bordism that fixes the boundary.

## Main results

* `DGGPR.exists_cobordismGraph`
-/

universe v u

open CategoryTheory Set Function
open scoped Manifold ContDiff
open RibbonGraphB (openCube spaceOrientation unitSquare det3 outward IsSameCoupon)

noncomputable section

/-- The point of positive height `s` over a point of the outgoing end is an interior point. -/
theorem BordismB.isInteriorPoint_outCollar_halfLineMk {m : ℕ} {M N : ClosedOrientedManifold m}
    (W : BordismB M N) {s : ℝ} (hs : 0 < s) (y : N.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint (W.outCollar (Manifold.halfLineMk s, y)) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  rcases W.boundary_eq.subset hb with h | ⟨q, hq, e⟩
  · exact W.outCollar_notMem_image_inCollar _ _ h
  · rw [W.injective_outCollar e] at hq
    exact hs.ne' ((Manifold.halfLineCoord_mk_of_nonneg hs.le).symm.trans hq)

namespace DGGPR

open Canon (EmbeddedRibbonGraph CouponColour)
open Canon.EmbeddedRibbonGraph (readVec)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {G : EmbeddedRibbonGraph C (CouponColour C) (𝓡∂ (2 + 1)) W.carrier}

/-- **Every coloured ribbon graph in a bordism is drawn in the cube.**  Let `G` be a ribbon graph
embedded in `W` that ends, transversally, at the marked points of the two surfaces, with their
colours, directions and framings, and has no other free ends.  Then there is a `CobordismGraph`
whose figure is the picture of `G`, after a diffeomorphism `ψ` of `W` that preserves the orientation
and fixes the boundary. -/
theorem exists_cobordismGraph (hI : EndsAt W.orientation G W.inEnd false S.marks)
    (hO : EndsAt W.orientation G W.outEnd true S'.marks)
    (hfree : ∀ i k j, G.endpoint (i, k) = Sum.inr j →
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) ∈ (𝓡∂ (2 + 1)).boundary W.carrier) :
    ∃ (T : @CobordismGraph C _ _ _ S S' W)
      (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier),
      W.orientation.Preserves W.orientation ψ ∧ (∀ x, ψ (W.inEnd x) = W.inEnd x) ∧
        (∀ y, ψ (W.outEnd y) = W.outEnd y) ∧
          IsPictureOf W.orientation G (T.figure.map ψ) := by
  obtain ⟨R, f, O, s, A, B, hs, hr, ho, hG, hcube, hA, hB⟩ := exists_cubeReading hI hO hfree
  obtain ⟨D, ⟨m⟩⟩ := hG.exists_diagram hr
  obtain ⟨N, inv, hN, hNf, hinv⟩ := hr.exists_inverse ho
  have hstrand : ∀ ρ, ∀ t ∈ Icc (0 : ℝ) 1, ∃ e, ρ = m.ribbon e ∧ t ∈ G.domain e :=
    fun ρ t ht => ⟨m.ribbon.symm ρ, (m.ribbon.apply_symm_apply ρ).symm, G.Icc_subset_domain' _ ht⟩
  have hsup : ∀ p ∈ D.support, ∃ x ∈ G.image, f x = p := fun p hp => by
    obtain hp | hp := hp
    · obtain ⟨ρ, t, ht, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨e, rfl, he⟩ := hstrand ρ t ht
      exact ⟨_, G.curve_mem e he, (m.strand_eq e t he).symm⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨c, rfl⟩ := m.coupon.surjective c
      obtain ⟨σ, hσ, -⟩ := m.isSameCoupon c
      exact ⟨_, G.coupon_mem c (σ ⟨q, hq⟩).2, (hσ ⟨q, hq⟩).symm⟩
  have hmot : ∀ x ∈ O, (𝓡∂ (2 + 1)).IsInteriorPoint (R.motion x) →
      f x ∈ N ∧ ∀ h, inv h (f x) = x := fun x hx hi => by
    have hint := ((R.motion.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).2 hi
    exact ⟨(hinv x hx hint).1, fun h => ((hinv x hx hint).2 h).1⟩
  obtain ⟨ε, hε, hεm⟩ := R.motion_inCollar
  obtain ⟨δ, hδ, hδm⟩ := R.motion_outCollar
  have hεN : ∀ x, ∀ u ∈ Ioo (0 : ℝ) ε, R.inLine x u ∈ O → f (R.inLine x u) ∈ N ∧
      ∀ h, inv h (f (R.inLine x u)) = R.inLine x u := fun x u hu hxu =>
    hmot _ hxu ((hεm x u hu.2).symm ▸ W.isInteriorPoint_inCollar_halfLineMk hu.1 x)
  have hδN : ∀ y, ∀ u ∈ Ioo (0 : ℝ) δ, R.outLine y u ∈ O → f (R.outLine y u) ∈ N ∧
      ∀ h, inv h (f (R.outLine y u)) = R.outLine y u := fun y u hu hyu =>
    hmot _ hyu ((hδm y u hu.2).symm ▸ W.isInteriorPoint_outCollar_halfLineMk hu.1 y)
  let T : CobordismGraph (S := S) (S' := S') W := {
    bottom := A
    top := B
    diagram := D
    nhd := N
    chart := fun h => R.motion ∘ inv h
    isOpen_nhd := hN
    support_subset_nhd := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := hsup p hp.1
      exact (hinv x (hr.image_subset hx) ((hcube x hx).1 hp.2)).1
    contMDiffOn_chart := fun h p hp => by
      obtain ⟨x, hx, hint, rfl⟩ := hNf p hp
      exact (R.motion.contMDiff.contMDiffAt.comp _
        (((hinv x hx hint).2 h).2.1)).contMDiffWithinAt
    injOn_chart := fun h p hp q hq e => by
      obtain ⟨x, hx, hint, rfl⟩ := hNf p hp
      obtain ⟨y, hy, hint', rfl⟩ := hNf q hq
      have e' := R.motion.injective e
      rw [((hinv x hx hint).2 h).1, ((hinv y hy hint').2 h).1] at e'
      rw [e']
    preservesAt_chart := fun h p hp => by
      obtain ⟨x, hx, hint, rfl⟩ := hNf p hp
      obtain ⟨-, h1, -, h2⟩ := (hinv x hx hint).2 h
      exact (R.preserves_motion _).comp h2 (R.motion.mdifferentiable (by simp) _)
        (h1.mdifferentiableAt (by simp))
    bottom_end := fun a ha => by
      obtain ⟨p, hp, h⟩ := hA.exists_mark a ha
      exact ⟨p, hp, h.exists_isProductEnd hs hε hεN hεm⟩
    marks_bottom := fun p hp => by
      obtain ⟨a, ha, h⟩ := hA.exists_point p hp
      exact ⟨a, ha, h.exists_isProductEnd hs hε hεN hεm⟩
    top_end := fun a ha => by
      obtain ⟨p, hp, h⟩ := hB.exists_mark a ha
      exact ⟨p, hp, h.exists_isProductEnd hs hδ hδN hδm⟩
    marks_top := fun p hp => by
      obtain ⟨a, ha, h⟩ := hB.exists_point p hp
      exact ⟨a, ha, h.exists_isProductEnd hs hδ hδN hδm⟩ }
  have hchart : ∀ h : N.Nonempty, R.motion.symm ∘ T.chart h = inv h := fun h =>
    funext fun p => R.motion.symm_apply_apply _
  have hfig : ∀ z, z ∈ (T.figure.map R.motion.symm).1 ↔
      ∃ h, ∃ w ∈ D.figure.1, w.1 ∈ openCube ∧ pushPoint (inv h) w = z := fun z => by
    have key : ∀ h, ∀ w ∈ D.figure.1, w.1 ∈ openCube →
        (⟨R.motion.symm (pushPoint (T.chart h) w).1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
            R.motion.symm (pushPoint (T.chart h) w).1 (pushPoint (T.chart h) w).2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) R.motion.symm (pushPoint (T.chart h) w).1
            (pushPoint (T.chart h) w).2.2.1, (pushPoint (T.chart h) w).2.2.2⟩ :
          Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
          pushPoint (inv h) w := fun h w hw hwc => by
      refine (map_pushPoint w (R.motion.symm.mdifferentiable (by simp) _) ?_).trans
        (congrArg (fun φ => pushPoint φ w) (hchart h))
      obtain ⟨ρ, t, ht, _, _, _, _, _, rfl⟩ := hw
      exact T.mdifferentiableAt_chart h (T.support_subset_nhd ⟨D.strand_mem_support ρ ht, hwc⟩)
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h, w, hw, hwc, rfl⟩ := (T.mem_figure_fst_iff z).1 hz
      exact ⟨h, w, hw, hwc, (key h w hw hwc).symm⟩
    · rintro ⟨h, w, hw, hwc, rfl⟩
      exact ⟨_, (T.mem_figure_fst_iff _).2 ⟨h, w, hw, hwc, rfl⟩, key h w hw hwc⟩
  have hsame : ∀ h c, IsSameCoupon (fun q : unitSquare => G.coupon c q)
      (R.motion.symm ∘ T.chart h ∘ unitSquare.domRestrict (D.plaque (m.coupon c))) := fun h c => by
    have h1 := (m.isSameCoupon c).comp_left (inv h)
    rw [← Function.comp_assoc, hchart]
    rwa [show (inv h ∘ fun q : unitSquare => f (G.coupon c q)) =
      fun q : unitSquare => G.coupon c q from
        funext fun q => ((hinv _ (hr.image_subset (G.coupon_mem c q.2))
          ((hcube _ (G.coupon_mem c q.2)).1 (hG.coupon_mem c q q.2))).2 h).1] at h1
  refine ⟨T, R.motion.symm, R.preserves_motion.diffeomorph_symm,
    fun x => (congrArg R.motion.symm (R.motion_inEnd x).symm).trans (R.motion.symm_apply_apply _),
    fun y => (congrArg R.motion.symm (R.motion_outEnd y).symm).trans (R.motion.symm_apply_apply _),
    fun w hw => ?_, fun c => ?_, fun z hz => ?_, fun e t ht hint r hr0 => ?_⟩
  · obtain ⟨h, _, ⟨c, rfl⟩, e, hw⟩ := (T.mem_figure_map_snd_iff _ w).1 hw
    obtain ⟨c, rfl⟩ := m.coupon.surjective c
    exact ⟨c, e.trans (m.arrow_eq c), (hsame h c).trans hw⟩
  · have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    have h : N.Nonempty := ⟨_, (hinv _ (hr.image_subset (G.coupon_mem c h0))
      ((hcube _ (G.coupon_mem c h0)).1 (hG.coupon_mem c _ h0))).1⟩
    exact ⟨(fun q => G.coupon c q, _), (T.mem_figure_map_snd_iff _ _).2
      ⟨h, _, ⟨m.coupon c, rfl⟩, (m.arrow_eq c).symm, (hsame h c).symm⟩, rfl, IsSameCoupon.refl _⟩
  · obtain ⟨h, _, ⟨ρ, t, ht, a, ha, b, hb, c, rfl⟩, hwc, rfl⟩ := (hfig z).1 hz
    obtain ⟨e, rfl, he⟩ := hstrand ρ t ht
    have hx := G.curve_mem e he
    have hdir : outward (D.graph.dir (m.ribbon e)) = 1 := by rw [m.dir_eq]; rfl
    obtain ⟨h1, h2, h3, h4⟩ : inv h (D.strand (m.ribbon e) t) = G.curve e t ∧
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (inv h) (D.strand (m.ribbon e) t) ∧
        (∀ v : EuclideanSpace ℝ (Fin (2 + 1)), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (inv h)
          (D.strand (m.ribbon e) t) (readVec f (𝓡∂ (2 + 1)) (G.curve e t) v) = v) ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt W.orientation
          (inv h) (D.strand (m.ribbon e) t) := by
      have hwc' : D.strand (m.ribbon e) t ∈ openCube := hwc
      rw [m.strand_eq e t he] at hwc' ⊢
      exact (hinv _ (hr.image_subset hx) ((hcube _ hx).1 hwc')).2 h
    have hv : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (inv h) (D.strand (m.ribbon e) t)
        ((a * outward (D.graph.dir (m.ribbon e))) • deriv (D.strand (m.ribbon e)) t) :
          EuclideanSpace ℝ (Fin (2 + 1))) = a • G.velocity e t := by
      rw [hdir, mul_one, m.deriv_eq e t he]
      exact (map_smul _ a _).trans (congrArg (a • ·) (h3 _))
    refine ⟨e, t, he, a, ha, h1, hv, m.colour_eq e, ?_⟩
    have hdet : 0 < det3
        ((a * outward (D.graph.dir (m.ribbon e))) • deriv (D.strand (m.ribbon e)) t)
        (readVec f (𝓡∂ (2 + 1)) (G.curve e t) (G.band e t).2)
        (b • D.framing (m.ribbon e) t + c • deriv (D.strand (m.ribbon e)) t) := by
      have h5 := mul_pos (mul_pos ha hb) (m.framing_pos e t he)
      rw [← m.deriv_eq e t he] at h5
      rw [hdir, mul_one]
      refine lt_of_lt_of_eq h5 ?_
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine Eq.subst (motive := fun v : Fin 3 → EuclideanSpace ℝ (Fin (2 + 1)) =>
      Clasper.IsPositiveFrame _ _ v) (funext fun l => ?_)
      (((Clasper.isPositiveFrame_space_iff (p := D.strand (m.ribbon e) t)).2
        hdet).map_of_preservesAt h4)
    fin_cases l
    exacts [rfl, h3 _, rfl]
  · have hx := G.curve_mem e ht
    obtain ⟨hn, hinv'⟩ := hinv _ (hr.image_subset hx) hint
    obtain ⟨h1, -, h3, -⟩ := hinv' ⟨_, hn⟩
    obtain ⟨t', ht', e1, e2⟩ : ∃ t' ∈ Icc (0 : ℝ) 1,
        D.strand (m.ribbon e) t' = f (G.curve e t) ∧ deriv (D.strand (m.ribbon e)) t' =
          readVec f (𝓡∂ (2 + 1)) (G.curve e t) (G.velocity e t) := by
      rw [← m.strand_eq e t ht, ← m.deriv_eq e t ht]
      rcases e with i | i
      · have hp := (D.annular_periodic _ (m.annular_eq (Sum.inl i))).1
        have hd : Periodic (deriv (D.strand (m.ribbon (Sum.inl i)))) 1 := fun t => by
          rw [← deriv_comp_add_const]
          exact congrArg (deriv · t) (funext hp)
        exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
          (RibbonSkein.OtherBridge.periodic_eq_fract hp t).symm,
          (RibbonSkein.OtherBridge.periodic_eq_fract hd t).symm⟩
      · exact ⟨t, ht, rfl, rfl⟩
    rw [← m.colour_eq e]
    refine ⟨_, (hfig _).2 ⟨⟨_, hn⟩, _, ⟨m.ribbon e, t', ht', r, hr0, 1, one_pos, 0, rfl⟩,
      e1.symm ▸ (hcube _ hx).2 hint, figurePoint_ext ((congrArg _ e1).trans h1) ?_ rfl _⟩⟩
    have hdir : r * outward (D.graph.dir (m.ribbon e)) = r := by
      rw [m.dir_eq]
      exact mul_one r
    show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (inv _) (D.strand (m.ribbon e) t')
      ((r * outward (D.graph.dir (m.ribbon e))) • deriv (D.strand (m.ribbon e)) t') :
        EuclideanSpace ℝ (Fin (2 + 1))) = r • G.velocity e t
    rw [hdir, e1, e2]
    exact (map_smul _ r _).trans (congrArg (r • ·) (h3 _))

end DGGPR

end
