/-
Contents of discs at bulk insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BulkExit

/-!
# Contents at bulk insertions

A disc around a zone holds a fan with all rays.  If the given network leaves the zone, its ribbon
is continued to an edge whose other leg is one more leg of the fan.

## Main results

* `DefectTQFT.FRS.nonempty_content_bulk`: discs around zones have contents.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar)

/-- Continuous angles on a compact interval are uniformly inside their period. -/
theorem exists_angle_margin {n : ℕ} {φ : Fin n → ℝ → ℝ} {r R : ℝ} (hrR : r ≤ R)
    (hφ : ∀ j, ContinuousOn (φ j) (Icc r R))
    (hI : ∀ j, MapsTo (φ j) (Icc r R) (Ioo 0 (2 * Real.pi))) :
    ∃ m > 0, m < Real.pi ∧ ∀ j, ∀ ρ ∈ Icc r R, φ j ρ ∈ Ioo m (2 * Real.pi - m) := by
  have hev : ∀ᶠ m in 𝓝[>] (0 : ℝ), m < Real.pi ∧
      ∀ j, ∀ ρ ∈ Icc r R, φ j ρ ∈ Ioo m (2 * Real.pi - m) := by
    refine ((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds).and
      (eventually_all.2 fun j => ?_)
    have hne : (Icc r R).Nonempty := nonempty_Icc.2 hrR
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hφ j)
    obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hφ j)
    filter_upwards [(eventually_lt_nhds (hI j hx).1).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.2 (hI j hy).2)).filter_mono nhdsWithin_le_nhds] with m hm hm'
    exact fun ρ hρ => ⟨hm.trans_le (isMinOn_iff.1 hmin ρ hρ),
      (isMaxOn_iff.1 hmax ρ hρ).trans_lt (by linarith)⟩
  obtain ⟨m, ⟨h1, h2⟩, h0 : (0 : ℝ) < m⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨m, h0, h1, h2⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **A disc around a zone has a content.** -/
theorem nonempty_content_bulk (P : Model D) {G E : Set X.carrier} (t : X.Bulk → ℝ → ℝ)
    {ε ε₀ : ℝ} (hε : 0 < ε) (hε₀ : 2 * ε ≤ ε₀) {K₁ : Network X} (hK₁ : IsFringe P K₁ ε₀)
    (b : X.Bulk) {W : Net.Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ}
    (h : Net.IsStar G W θ) (hqE : X.bulkPt b ∉ E)
    (hchart : W.chart = (P.zone b).chart) (hcentre : W.centre = (P.zone b).centre)
    (hrad : (P.zone b).radius + 2 * ε₀ < W.radius)
    (hfix : ∀ x ∈ W.carrier, P.push x = x)
    (hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hrings : ∀ b', b' ≠ b →
      Disjoint W.carrier (P.ring b' (Iic ((P.zone b').radius + 2 * ε₀))))
    (ht : ContDiffOn ℝ ∞ (t b) (Icc (P.zone b).radius W.radius))
    (htG : ∀ ρ ∈ Icc (P.zone b).radius W.radius, ∀ j, ∀ m : ℤ,
      t b ρ ≠ θ j ρ + m * (2 * Real.pi))
    (htK : ∀ ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀),
      W.coord.symm (Net.polar W.centre ρ (t b ρ)) ∉ K₁.trace) :
    Nonempty (Content P G E t ε K₁ (X.bulkPt b) W θ) := by
  classical
  have hB : IsBulkDisc P b W ε₀ := ⟨hchart, hcentre, hrad, hfix, hint, hrings⟩
  have hε₀' := hK₁.pos
  have h0 := (P.zone b).radius_pos
  have hin := hB.radius_lt_centre
  have hrR : (P.zone b).radius < W.radius := by linarith
  obtain ⟨φ, hφ, heq', hinj, hmem⟩ := exists_rayAngles h hin h0 le_rfl hrR.le ht htG
  have heq := heq' P.push
  obtain ⟨m, hm0, hmπ, hm⟩ := exists_angle_margin hrR.le (fun j => (hφ j).1.continuousOn)
    fun j => (hφ j).2
  have hD := isDrawingMap_annulusMap (f := P.push) P.contMDiff_push P.injective_push
    P.injective_mfderiv_push hin h0 hrR le_rfl ht
  obtain ⟨σ, hσ, hsign⟩ := hD.exists_sign X.orientation
  have hσ' : ∀ z ∈ band (P.zone b).radius W.radius, ∀ u v : Plane, 0 < σ * area u v →
      IsPositivePair X.orientation (annulusMap P.push W (t b) z)
        (drawDeriv (annulusMap P.push W (t b)) (band (P.zone b).radius W.radius) z u)
        (drawDeriv (annulusMap P.push W (t b)) (band (P.zone b).radius W.radius) z v) :=
    fun z hz u v huv => (hsign z hz u v).2 huv
  obtain ⟨δ, hδ, hR⟩ : ∃ δ > 0, W.radius = (P.zone b).radius + 2 * ε₀ + 10 * δ :=
    ⟨(W.radius - ((P.zone b).radius + 2 * ε₀)) / 10, by linarith, by ring⟩
  set a := (P.zone b).radius + 2 * ε₀ + 3 * δ with ha'
  have ha : a ∈ Ioo ((P.zone b).radius + 2 * ε₀) W.radius := ⟨by linarith, by linarith⟩
  have haI : a ∈ Icc (P.zone b).radius W.radius := ⟨by linarith, ha.2.le⟩
  have hma : ∀ j, φ j a ∈ Ioo m (2 * Real.pi - m) := fun j => hm j a haI
  have hxi : Function.Injective fun j => φ j a := hinj a haI
  have hmφ : ∀ j, ∀ ρ ∈ Icc (P.zone b).radius W.radius, m < φ j ρ := fun j ρ hρ => (hm j ρ hρ).1
  by_cases hmeet : Disjoint K₁.trace
      (P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀)))
  · -- nothing leaves the zone: one fan
    obtain ⟨o, u, v, hpos, hbox, hpl, hlv⟩ := exists_rectangle hσ true
      (show m / 2 < 2 * Real.pi - m / 2 by linarith) (show a - δ < a by linarith)
    choose x hx hxe using fun j => hpl (φ j a) ⟨by linarith [(hma j).1], by linarith [(hma j).2]⟩
    have hU : MapsTo (affineSquare o u v) unitSquare (band (P.zone b).radius W.radius) := by
      intro z hz
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbox z hz
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith [ha.2]⟩
    set L := PlanePart.single (X := X) (σ := σ) (pt := fun j => !₂[φ j a, a])
      (vec := fun j => !₂[deriv (φ j) a, 1]) (out := fun _ : Fin n => true) (col := fun _ => A)
      o u v hpos hU true .vertex (Arrow.mk (FrobeniusNetwork.fan A (n - 1))) A (fun _ => rfl)
      (fun _ => rfl) x hx
      (fun i j e => hxi (by
        have h2 := hxe i
        rw [e, hxe j] at h2
        simpa using (congrArg (fun z : Plane => z 0) h2).symm))
      (fun j => (hxe j).symm) (fun j => hlv _ (by simp)) (by simp; rfl)
      (by simp [Nat.sub_add_cancel h.pos]) with hL
    have hIE : IsEmpty L.Inner := inferInstanceAs (IsEmpty Empty)
    have himg : L.image = affineSquare o u v '' unitSquare := by
      rw [PlanePart.image, iUnion_of_empty (fun r : L.Inner => L.core r '' Icc (0 : ℝ) 1),
        union_empty]
      have : Nonempty L.Coupon := ⟨()⟩
      show (⋃ _ : L.Coupon, affineSquare o u v '' unitSquare) = _
      exact iUnion_const _
    refine nonempty_content_of_band P t hε hε₀ hK₁ hB h hqE ht htK hφ heq hmem hmφ ha hσ' L
      (fun r => r.elim) (fun r => r.elim) (fun r => r.elim) (fun r => r.elim)
      (fun _ _ _ c => Or.inl ⟨n - 1, by simp [L, PlanePart.toLocalPart, PlanePart.single],
        by simp [L, PlanePart.toLocalPart, PlanePart.single],
        by simp [L, PlanePart.toLocalPart, PlanePart.single, Nat.sub_add_cancel h.pos],
        by simp [L, PlanePart.toLocalPart, PlanePart.single]⟩)
      (fun c z hz => lt_of_lt_of_le (by linarith) (hbox z hz).2.1) ?_ ?_ (fun r => r.elim)
      (fun r => r.elim) (fun r => r.elim) (fun z hz hz1 => ?_) fun r => r.elim
    · rw [himg]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨lt_of_le_of_lt (hbox z hz).2.2 ha.2, Or.inl (hbox z hz).2.2⟩
    · rw [himg]
      exact (isPreconnected_Icc.prod isPreconnected_Icc).image _
        (contDiff_affineSquare o u v).continuous.continuousOn
    · refine iff_of_false ?_ fun hK => disjoint_left.1 hmeet hK
        (hB.annulusMap_mem_ring hz (by linarith))
      rw [himg]
      rintro ⟨w, hw, e⟩
      have := (hbox w hw).2.1
      rw [e] at this
      linarith
  · obtain ⟨ψ, dir, hdir, hψ, hψI, hiff, hsame⟩ := hB.exists_exit hK₁ ht htK hmeet
    have hre : (P.zone b).radius ≤ (P.zone b).radius + 2 * ε := by linarith
    have heR : (P.zone b).radius + 2 * ε < (P.zone b).radius + 2 * ε₀ := by linarith
    have hvec : ∀ j, 0 < (!₂[deriv (φ j) a, 1] : Plane) 1 := fun j => by simp
    rcases hdir with rfl | rfl
    · obtain ⟨M⟩ := nonempty_exitPart_out hσ hm0 hmπ hre heR hδ hma hxi hvec hψ hψI
      exact nonempty_content_of_exit P t hε hε₀ hK₁ hB h hqE ht htK hφ heq hmem hmφ ha hσ' hiff
        hsame (hR ▸ M)
    · obtain ⟨M⟩ := nonempty_exitPart_in hσ hm0 hmπ hre heR hδ hma hxi hvec hψ hψI
      exact nonempty_content_of_exit P t hε hε₀ hK₁ hB h hqE ht htK hφ heq hmem hmφ ha hσ' hiff
        hsame (hR ▸ M)

end DefectTQFT.FRS

end
