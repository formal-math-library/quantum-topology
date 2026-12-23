/-
The exit of a zone in a band, and contents with one ribbon at the zone.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BulkFrame
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.StrandVelocity
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BulkShapes

/-!
# Exits in bands

Where a network leaves a zone, it is in the band the graph of an angle.  A part of vertices and
edges with one ribbon which starts or ends at the zone on this graph, run through in the same
direction, is a content of the disc.

## Main results

* `DefectTQFT.FRS.IsBulkDisc.exists_exit`: the angle of an exit.
* `DefectTQFT.FRS.nonempty_content_of_exit`: contents with one ribbon on the exit.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {b : X.Bulk} {W : Disc X.carrier} {ε₀ : ℝ} {K₁ : Network X} {τ : ℝ → ℝ}

/-- In the band, a point of `K₁` at most `2ε₀` outside the zone is a point of the ring. -/
theorem IsBulkDisc.annulusMap_mem_ring (hB : IsBulkDisc P b W ε₀) {z : Plane}
    (hz : z ∈ band (P.zone b).radius W.radius) (hz1 : z 1 ≤ (P.zone b).radius + 2 * ε₀) :
    annulusMap P.push W τ z ∈
      P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)) :=
  (hB.mem_ring_iff (hB.annulusMap_mem hz).1 b Icc_subset_Iic_self).2
    ⟨rfl, by rw [(hB.annulusMap_mem hz).2.2]; exact ⟨hz.2.1, hz1⟩⟩

/-- **The angle of an exit.** If `K₁` leaves the zone, its points in the band are there the graph
of an angle, and each is passed by a ribbon of the Frobenius object in one direction of the
radius. -/
theorem IsBulkDisc.exists_exit (hB : IsBulkDisc P b W ε₀) (hK₁ : IsFringe P K₁ ε₀)
    (hτ : ContDiffOn ℝ ∞ τ (Icc (P.zone b).radius W.radius))
    (htK : ∀ ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀),
      W.coord.symm (polar W.centre ρ (τ ρ)) ∉ K₁.trace)
    (hmeet : ¬ Disjoint K₁.trace
      (P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)))) :
    ∃ (ψ : ℝ → ℝ) (dir : ℝ), (dir = 1 ∨ dir = -1) ∧
      ContDiffOn ℝ ∞ ψ (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)) ∧
      MapsTo ψ (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)) (Ioo 0 (2 * Real.pi)) ∧
      (∀ z ∈ band (P.zone b).radius W.radius, z 1 ≤ (P.zone b).radius + 2 * ε₀ →
        (annulusMap P.push W τ z ∈ K₁.trace ↔ z 0 = ψ (z 1))) ∧
      ∀ ρ ∈ Ioo (P.zone b).radius ((P.zone b).radius + ε₀), ∀ (γ : ℝ → ℝ) (p q s : ℝ),
        s ∈ Icc (0 : ℝ) 1 → radiusAt p q s = ρ → (∀ᶠ x in 𝓝 ρ, γ x = ψ x) →
        0 < dir * (q - p) → ∃ r₁, ∃ s₁ ∈ Icc (0 : ℝ) 1, A = K₁.colouring.ribbon r₁ ∧
          SameAt (fun u => (annulusMap P.push W τ (graphCurve γ p q u), (0 : ℝ)))
            (fun _ => (0, 1)) s (K₁.strand r₁) (K₁.framing r₁) s₁ := by
  have h0 := (P.zone b).radius_pos
  have hε₀ := hK₁.pos
  have hI : Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀) ⊆
      Icc (P.zone b).radius W.radius := Icc_subset_Icc_right hB.radius.le
  rcases hK₁.exit b with h | ⟨φ, dir, hdir, hφ, htr, hrib⟩
  · exact absurd h hmeet
  rw [← hB.coord_eq, ← hB.centre] at htr hrib
  -- the graph of `φ` misses the cut
  obtain ⟨l, hl⟩ := exists_angle_lift (f := fun ρ => φ ρ - τ ρ) (by linarith)
    (hφ.continuousOn.sub (hτ.continuousOn.mono hI)) fun ρ hρ l e => by
      refine htK ρ hρ ?_
      rw [show polar W.centre ρ (τ ρ) = polar W.centre ρ (φ ρ) by
        simp only [polar, Net.dir_eq_dir_iff.2 ⟨-l, (show τ ρ = φ ρ + (-l : ℤ) * (2 * Real.pi) by
          push_cast; linarith)⟩]]
      exact (htr.symm.subset (mem_image_of_mem _ hρ)).1
  set ψ : ℝ → ℝ := fun ρ => φ ρ - τ ρ + l * (2 * Real.pi) with hψ
  have hψI : MapsTo ψ (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀))
      (Ioo 0 (2 * Real.pi)) := hl
  have hψs : ContDiffOn ℝ ∞ ψ (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)) :=
    (hφ.sub (hτ.mono hI)).add contDiffOn_const
  have hband : ∀ ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀),
      (!₂[ψ ρ, ρ] : Plane) ∈ band (P.zone b).radius W.radius := fun ρ hρ =>
    ⟨by simpa using hψI hρ, by simpa using hI hρ⟩
  have hgraph : ∀ ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀),
      annulusMap P.push W τ !₂[ψ ρ, ρ] = W.coord.symm (polar W.centre ρ (φ ρ)) := fun ρ hρ => by
    obtain ⟨h1, h2, -⟩ := hB.annulusMap_mem (τ := τ) (hband ρ hρ)
    have hd : Net.dir (φ ρ) = Net.dir (ψ ρ + τ ρ) :=
      Net.dir_eq_dir_iff.2 ⟨l, by simp only [hψ]; ring⟩
    rw [← W.coord.left_inv (x := annulusMap P.push W τ !₂[ψ ρ, ρ])
      (by rw [W.coord_source]; exact h1.1), h2]
    simp [polar, hd]
  have hiff : ∀ z ∈ band (P.zone b).radius W.radius, z 1 ≤ (P.zone b).radius + 2 * ε₀ →
      (annulusMap P.push W τ z ∈ K₁.trace ↔ z 0 = ψ (z 1)) := by
    intro z hz hz1
    have hρ : z 1 ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀) := ⟨hz.2.1, hz1⟩
    constructor
    · intro hK
      obtain ⟨ρ', hρ', e⟩ := htr.subset ⟨hK, hB.annulusMap_mem_ring hz hz1⟩
      have hD := isDrawingMap_annulusMap (f := P.push) P.contMDiff_push P.injective_push
        P.injective_mfderiv_push hB.radius_lt_centre h0 (by linarith [hB.radius]) le_rfl hτ
      have e' := hD.injOn (hband ρ' hρ') hz ((hgraph ρ' hρ').trans e)
      rw [← e']
      simp
    · intro e
      have hz' : z = !₂[ψ (z 1), z 1] := by
        ext i
        fin_cases i <;> simp [e]
      rw [hz', hgraph _ hρ]
      exact (htr.symm.subset (mem_image_of_mem _ hρ)).1
  refine ⟨ψ, dir, hdir, hψs, hψI, hiff, fun ρ hρ γ p q s hs hρs hγ hsgn => ?_⟩
  have hρI : ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀) :=
    ⟨hρ.1.le, by linarith [hρ.2]⟩
  set g : ℝ → X.carrier := fun x => annulusMap P.push W τ !₂[ψ x, x] with hg
  set y := g ρ
  obtain ⟨hyW, -, hyd⟩ := hB.annulusMap_mem (τ := τ) (hband ρ hρI)
  have hyd' : dist (W.coord y) W.centre = ρ := by simpa using hyd
  have hyK : y ∈ K₁.trace := (hiff _ (hband ρ hρI) (by simpa using hρI.2)).2 (by simp)
  -- the point is on no coupon
  obtain ⟨r₁, s₁, hs₁, hy⟩ : ∃ r, ∃ u ∈ Icc (0 : ℝ) 1, (K₁.strand r u).1 = y := by
    rcases hyK with hc | hr
    · exfalso
      obtain ⟨c, hc⟩ := mem_iUnion.1 hc
      rcases hK₁.coupon c with hsub | hdis
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 (hsub hc)
        rw [P.openPart_eq_ring] at hb'
        obtain ⟨rfl, hlt⟩ := (hB.mem_ring_iff hyW b' fun x (hx : x < _) =>
          mem_Iic.2 (by linarith [hK₁.pos])).1 hb'
        exact absurd (hyd' ▸ hlt) (not_lt.2 hρ.1.le)
      · refine disjoint_left.1 hdis hc (subset_closure ?_)
        rw [hB.mem_inside_iff (by linarith) hK₁.small hyW, hyd']
        exact hρ.2
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hr
      obtain ⟨u, hu, e⟩ := hr
      exact ⟨r, u, hu, e⟩
  set R : ℝ → ℝ := fun u => dist (W.coord (K₁.strand r₁ u).1) W.centre with hR
  have hring : (K₁.strand r₁ s₁).1 ∈
      P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)) :=
    hy ▸ hB.annulusMap_mem_ring (hband ρ hρI) (by simpa using hρI.2)
  obtain ⟨h2, hfr, hcol, hpos⟩ := hrib r₁ s₁ hs₁ hring
  have hRd : HasDerivWithinAt R (derivWithin R (Icc 0 1) s₁) (Icc 0 1) s₁ :=
    (differentiableWithinAt_of_derivWithin_ne_zero fun e => by
      rw [show derivWithin R (Icc 0 1) s₁ = 0 from e] at hpos
      simp at hpos).hasDerivWithinAt
  have hRs : R s₁ = ρ := by rw [hR]; simp only [hy]; exact hyd'
  -- near the time the ribbon runs on the graph
  have hev : K₁.strand r₁ =ᶠ[𝓝[Icc 0 1] s₁] fun u => (g (R u), 0) := by
    have h1 : ∀ᶠ u in 𝓝[Icc 0 1] s₁, (K₁.strand r₁ u).1 ∈ (P.zone b).chart.source :=
      (K₁.continuousOn_fst_strand r₁ s₁ hs₁).eventually_mem
        ((P.zone b).chart.open_source.mem_nhds hring.1)
    have h2 : ∀ᶠ u in 𝓝[Icc 0 1] s₁,
        R u ∈ Ioo (P.zone b).radius ((P.zone b).radius + 2 * ε₀) :=
      hRd.continuousWithinAt.eventually_mem (isOpen_Ioo.mem_nhds
        (hRs ▸ ⟨hρ.1, by linarith [hρ.2]⟩))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with u hu hRu hu01
    have hmem : (K₁.strand r₁ u).1 ∈
        P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)) :=
      ⟨hu, by rw [mem_preimage, ← hB.coord_eq, ← hB.centre]; exact Ioo_subset_Icc_self hRu⟩
    obtain ⟨ρ', hρ', e⟩ := htr.subset
      ⟨Or.inr (mem_iUnion.2 ⟨r₁, mem_image_of_mem _ hu01⟩), hmem⟩
    have heq : R u = ρ' := by
      simp only [hR]
      rw [← e, coord_symm_polar hB.radius_lt_centre h0.le le_rfl (hI hρ'), Net.dist_polar,
        abs_of_pos (h0.trans_le hρ'.1)]
    refine Prod.ext ?_ (hrib r₁ u hu01 hmem).1
    show _ = g (R u)
    rw [heq, hg]
    exact e.symm.trans (hgraph ρ' hρ').symm
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g ρ := by
    have hD := isDrawingMap_annulusMap (f := P.push) P.contMDiff_push P.injective_push
      P.injective_mfderiv_push hB.radius_lt_centre h0 (by linarith [hB.radius]) le_rfl hτ
    have hc : ContDiffOn ℝ ∞ (fun x => (!₂[ψ x, x] : Plane))
        (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)) := by
      refine (contDiffOn_piLp 2).2 fun i => ?_
      fin_cases i
      · exact hψs.congr fun x _ => by simp
      · exact contDiffOn_id.congr fun x _ => by simp
    exact ((hD.smooth.comp hc.contMDiffOn hband).contMDiffAt
      (Icc_mem_nhds hρ.1 (by linarith [hρ.2]))).mdifferentiableAt (by simp)
  -- the graph near the given time
  have hev' : (fun u => (annulusMap P.push W τ (graphCurve γ p q u), (0 : ℝ))) =ᶠ[𝓝[Icc 0 1] s]
      fun u => (g (radiusAt p q u), 0) := by
    filter_upwards [((hasDerivAt_radiusAt (p := p) (q := q) (s := s)).continuousAt.eventually
      (hρs ▸ hγ)).filter_mono nhdsWithin_le_nhds] with u hu
    simp only [graphCurve, hg, hu]
  have v1 := curveVelocity_eq_of_eventuallyEq hs₁ hev (hRs ▸ hgd) hRd
  have v2 := curveVelocity_eq_of_eventuallyEq hs hev' (hρs ▸ hgd)
    hasDerivAt_radiusAt.hasDerivWithinAt
  refine ⟨r₁, s₁, hs₁, hcol.symm, ?_, hfr.symm, (q - p) / derivWithin R (Icc 0 1) s₁, ?_, ?_⟩
  · refine Prod.ext ?_ h2.symm
    show annulusMap P.push W τ (graphCurve γ p q s) = _
    rw [hy]
    simp [graphCurve, hρs, hγ.self_of_nhds, y, hg]
  · have hp : (0 : ℝ) < dir * derivWithin R (Icc 0 1) s₁ := hpos
    rcases hdir with rfl | rfl
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [v1, v2, hρs, hRs, smul_smul, div_mul_cancel₀ _ (fun e => by
      have hp : (0 : ℝ) < dir * derivWithin R (Icc 0 1) s₁ := hpos
      rw [e] at hp
      simp at hp)]

/-- **Contents with one ribbon on the exit.** A part of the band with one ribbon on the exit, run
through in its direction, is a content. -/
theorem nonempty_content_of_exit (P : Model D) {G E : Set X.carrier} (t : X.Bulk → ℝ → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε₀ : 2 * ε ≤ ε₀) (hK₁ : IsFringe P K₁ ε₀) (hB : IsBulkDisc P b W ε₀) {n : ℕ}
    {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G W θ) (hqE : X.bulkPt b ∉ E)
    (ht : ContDiffOn ℝ ∞ (t b) (Icc (P.zone b).radius W.radius))
    (htK : ∀ ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀),
      W.coord.symm (polar W.centre ρ (t b ρ)) ∉ K₁.trace)
    {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ ∞ (φ j) (Icc (P.zone b).radius W.radius) ∧
      MapsTo (φ j) (Icc (P.zone b).radius W.radius) (Ioo 0 (2 * Real.pi)))
    (heq : ∀ j, ∀ ρ ∈ Icc (P.zone b).radius W.radius,
      annulusMap P.push W (t b) !₂[φ j ρ, ρ] = P.push (W.rayCurve θ j ρ))
    (hmem : ∀ z ∈ band (P.zone b).radius W.radius,
      W.coord.symm (polar W.centre (z 1) (z 0 + t b (z 1))) ∈ G → ∃ j, z 0 = φ j (z 1))
    {m : ℝ} (hm : ∀ j, ∀ ρ ∈ Icc (P.zone b).radius W.radius, m < φ j ρ)
    {a : ℝ} (ha : a ∈ Ioo ((P.zone b).radius + 2 * ε₀) W.radius) {σ : ℝ}
    (hσ : ∀ z ∈ band (P.zone b).radius W.radius, ∀ u v : Plane, 0 < σ * area u v →
      IsPositivePair X.orientation (annulusMap P.push W (t b) z)
        (drawDeriv (annulusMap P.push W (t b)) (band (P.zone b).radius W.radius) z u)
        (drawDeriv (annulusMap P.push W (t b)) (band (P.zone b).radius W.radius) z v))
    {ψ : ℝ → ℝ} {dir : ℝ}
    (hiff : ∀ z ∈ band (P.zone b).radius W.radius, z 1 ≤ (P.zone b).radius + 2 * ε₀ →
      (annulusMap P.push W (t b) z ∈ K₁.trace ↔ z 0 = ψ (z 1)))
    (hsame : ∀ ρ ∈ Ioo (P.zone b).radius ((P.zone b).radius + ε₀), ∀ (γ : ℝ → ℝ) (p q s : ℝ),
      s ∈ Icc (0 : ℝ) 1 → radiusAt p q s = ρ → (∀ᶠ x in 𝓝 ρ, γ x = ψ x) →
      0 < dir * (q - p) → ∃ r₁, ∃ s₁ ∈ Icc (0 : ℝ) 1, A = K₁.colouring.ribbon r₁ ∧
        SameAt (fun u => (annulusMap P.push W (t b) (graphCurve γ p q u), (0 : ℝ)))
          (fun _ => (0, 1)) s (K₁.strand r₁) (K₁.framing r₁) s₁)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : ExitPart (P.zone b).radius ((P.zone b).radius + 2 * ε₀) W.radius a m
      ((P.zone b).radius + 2 * ε) σ (fun j => !₂[φ j a, a]) (fun j => !₂[deriv (φ j) a, 1]) ψ dir
      ι κ) :
    Nonempty (Content P G E t ε K₁ (X.bulkPt b) W θ) := by
  obtain ⟨F, χ, p, q, r₀, hcore, hsquare, himage, hconn, hends, hdir, hχ, hother, hfree⟩ := M
  have hne₀ : p r₀ ≠ q r₀ := fun e => by rw [e, sub_self, mul_zero] at hdir; exact lt_irrefl _ hdir
  refine nonempty_content_of_band P t hε hε₀ hK₁ hB h hqE ht htK hφ heq hmem hm ha hσ
    (F.toPlanePart X) χ p q hcore (fun hD hs hi c => F.isFanOrEdge_toPlanePart hD hs hi c)
    hsquare himage hconn (fun _ => rfl) (fun r => ?_) (fun r e => ?_) (fun z hz hz1 => ?_)
    fun r s hs hρ => ?_
  · by_cases hr : r = r₀
    · subst hr
      refine ⟨hne₀, ?_⟩
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨Or.inl h1, Or.inr h2, Or.inr h2⟩, ⟨Or.inr h2, Or.inl h1, Or.inl h2⟩]
    · obtain ⟨h1, h2, h3⟩ := hother r hr
      exact ⟨h1, Or.inr h2, Or.inr h3, Or.inl h2⟩
  · exact (hfree r e).imp (fun ⟨c, hc, hl⟩ => ⟨c, F.mem_legs_toPlanePart.2 ⟨hc.symm, hl⟩⟩) id
  · have hε₀' := hK₁.pos
    rw [hiff z hz (by linarith)]
    constructor
    · rintro (hzs | hzc)
      · obtain ⟨c, w, hw, e⟩ := mem_iUnion.1 hzs
        have := hsquare c w hw
        rw [show affineSquare (F.corner c) (F.base c) (F.height c) w = z from e] at this
        linarith
      · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 hzc
        rw [show (F.toPlanePart X).core r = _ from hcore r] at e
        subst e
        have hu : radiusAt (p r) (q r) s ∈ uIcc (p r) (q r) := radiusAt_mem_uIcc hs
        simp only [graphCurve_apply_one] at hz1
        by_cases hr : r = r₀
        · subst hr
          simp [hχ _ hz1]
        · obtain ⟨-, h2, h3⟩ := hother r hr
          have := (le_min h2.le h3.le).trans hu.1
          linarith
    · intro e
      refine Or.inr (mem_iUnion.2 ⟨r₀, (z 1 - p r₀) / (q r₀ - p r₀), ?_, ?_⟩)
      · have hz0 := hz.2.1
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).2 (by linarith)⟩
        · exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
            (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
      · rw [show (F.toPlanePart X).core r₀ = _ from hcore r₀]
        have hrad : radiusAt (p r₀) (q r₀) ((z 1 - p r₀) / (q r₀ - p r₀)) = z 1 := by
          rw [radiusAt, div_mul_cancel₀ _ (sub_ne_zero.2 hne₀.symm)]
          ring
        ext i
        fin_cases i <;> simp [hrad, hχ _ hz1, e]
  · by_cases hr : r = r₀
    · subst hr
      rw [show (F.toPlanePart X).core r = _ from hcore r]
      refine hsame _ ⟨hρ.1, by linarith [hρ.2]⟩ (χ r) (p r) (q r) s hs rfl ?_ hdir
      exact (eventually_lt_nhds hρ.2).mono fun x hx => hχ x hx.le
    · obtain ⟨-, h2, h3⟩ := hother r hr
      have := (le_min h2.le h3.le).trans (radiusAt_mem_uIcc (p := p r) (q := q r) hs).1
      linarith [hρ.2, hK₁.pos]

end DefectTQFT.FRS

end
