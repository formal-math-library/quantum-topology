import Canon.Bridge.Proofs.MullerSkein.Value

/-!
# The class of a link depends only on its homotopy class and crossing data

In a family of links the lift at fixed heights and one small width is an isotopy, and links with
the same points and crossings have one lift at heights read from one field.  So, given the
exchange law, homotopic links have one class and the boundary skein relation holds for the
classes.

## Main results

* `Canon.MarkedSurface.HasLiftExchange.liftValue_eq_of_isHomotopic`;
* `Canon.MarkedSurface.HasLiftExchange.liftValue_eq_smul_of_sameCrossings`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open ShiftBoxes (loopOf arcOf loopOf_isArc arcOf_isArc LoopIndex ArcIndex)

variable {S : MarkedSurface} {hS : S.BoundaryMarked}
  {o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier} {R : Type*} [CommRing R] {v : Rˣ}

/-- In a family, lifts at heights and a width valid for every time are isotopic. -/
theorem LinkFamily.isotopicB_liftTangle (hS : S.BoundaryMarked) (F : LinkFamily S) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) {h : Fin F.numCurves → ℝ → ℝ} {r : ℝ} {s s' : ℝ}
    (hs : τ 0 = s) (hs' : τ 1 = s') (H : ∀ u, IsLiftHeight (F.link (τ u)) h r)
    (Hs : IsLiftHeight (F.link s) h r) (Hs' : IsLiftHeight (F.link s') h r) :
    (liftTangle hS Hs).IsotopicB (liftTangle hS Hs') := by
  subst hs hs'
  refine ⟨Fintype.card (LoopIndex (F.link (τ 0))), Fintype.card (ArcIndex (F.link (τ 0))),
    fun u i => _root_.Skein.verticalBand ((F.link (τ u)).curve (loopOf (F.link (τ 0)) i))
      (h (loopOf (F.link (τ 0)) i)) r,
    fun u j => _root_.Skein.verticalBand ((F.link (τ u)).curve (arcOf (F.link (τ 0)) j))
      (h (arcOf (F.link (τ 0)) j)) r,
    fun _ _ => (), ⟨fun i => ?_, fun j => ?_⟩, fun u _ => (H u).isTangleParam hS, rfl, rfl⟩
  · have hi : F.isArc (loopOf (F.link (τ 0)) i) = false := loopOf_isArc (F.link (τ 0)) i
    have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ => (τ q.1, q.2.1) :=
      ((hτ.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contMDiff
    have h1 := Hs.contDiffOn (loopOf (F.link (τ 0)) i)
    rw [show (F.link (τ 0)).isArc _ = false from hi] at h1
    refine ((F.contMDiffOn (loopOf (F.link (τ 0)) i)).comp_contMDiff hp fun q => ?_).prodMk
      (contMDiff_iff_contDiff.2 ?_)
    · exact ⟨trivial, hi.symm ▸ mem_univ _⟩
    · have := contDiffOn_univ.1 h1
      fun_prop
  · have hj : F.isArc (arcOf (F.link (τ 0)) j) = true := arcOf_isArc (F.link (τ 0)) j
    have hp : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (τ q.1, q.2.1) :=
      (hτ.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
    have hmap : ∀ q ∈ (univ : Set ℝ) ×ˢ _root_.Skein.bandRect, (q : ℝ × ℝ × ℝ).2.1 ∈
        Icc (0 : ℝ) 1 := fun q hq => hq.2.1
    have hpr : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have h1 := Hs.contDiffOn (arcOf (F.link (τ 0)) j)
    rw [show (F.link (τ 0)).isArc _ = true from hj] at h1
    refine ((F.contMDiffOn (arcOf (F.link (τ 0)) j)).comp
      (contMDiff_iff_contDiff.2 hp).contMDiffOn fun q hq => ⟨trivial, hj.symm ▸ hmap q hq⟩).prodMk
      (contMDiffOn_iff_contDiffOn.2 ?_)
    exact ((h1.comp hpr.contDiffOn hmap)).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn

namespace HasLiftExchange

/-- At heights in positive order the lift is the class of the link up to the twist less the
pairs. -/
theorem liftValue_eq_smul_mk_of_order (hex : HasLiftExchange hS o v) {B : ShiftBoxes S}
    {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r)
    (Hs : IsShiftHeight B L h) :
    liftValue hS o v L =
      ((v ^ (L.endpointTwist - L.numEndPairs) : Rˣ) : R) • liftClass hS o v H := by
  rw [hex.liftValue_eq_smul_mk H, liftExponent, B.inversions_eq_empty Hs, Finset.card_empty,
    Nat.cast_zero, mul_zero, add_zero]

/-- Links with the same points and crossings have classes which differ by the power of `v` of the
difference of their twists. -/
theorem liftValue_eq_smul_of_eq (hex : HasLiftExchange hS o v) {L L' : Link S}
    (himg : L.image = L'.image) (h' : ∀ x, x ∉ S.marked → L.IsOver x = L'.IsOver x) :
    liftValue hS o v L =
      ((v ^ (L.endpointTwist - L'.endpointTwist) : Rˣ) : R) • liftValue hS o v L' := by
  obtain ⟨B⟩ := exists_shiftBoxes hS
  obtain ⟨G, hG⟩ := exists_shiftField B L
  have hG' := hG.congr himg h'
  obtain ⟨r, H⟩ := hG.isShiftHeight.toIsLinkHeight.exists_isLiftHeight hS
  obtain ⟨r', H'⟩ := hG'.isShiftHeight.toIsLinkHeight.exists_isLiftHeight hS
  have Hm := H.mono (lt_min H.width_pos H'.width_pos) (min_le_left r r')
  have Hm' := H'.mono (lt_min H.width_pos H'.width_pos) (min_le_right r r')
  have hN : L.numEndPairs = L'.numEndPairs :=
    Link.numEndPairs_eq_of_sdiff_eq isClosed_empty (fun _ _ => id) (by rw [himg])
  rw [hex.liftValue_eq_smul_mk_of_order Hm hG.isShiftHeight,
    hex.liftValue_eq_smul_mk_of_order Hm' hG'.isShiftHeight, smul_smul, ← Units.val_mul,
    ← zpow_add, hN]
  simp only [liftClass, liftTangle_field_eq hS hG.line himg Hm Hm']
  congr 3
  ring

/-- The boundary skein relation holds for the classes of links. -/
theorem liftValue_eq_smul_of_sameCrossings (hex : HasLiftExchange hS o v) {L L' : Link S}
    (h : L.SameCrossings L') :
    liftValue hS o v L =
      ((v ^ (L.endpointTwist - L'.endpointTwist) : Rˣ) : R) • liftValue hS o v L' :=
  hex.liftValue_eq_smul_of_eq h.1 fun x hx => h.2 x (.inl hx)

/-- Links with the same points and crossing data have one class. -/
theorem liftValue_eq_of_eq (hex : HasLiftExchange hS o v) {L L' : Link S}
    (himg : L.image = L'.image) (h' : L.IsOver = L'.IsOver) :
    liftValue hS o v L = liftValue hS o v L' := by
  rw [hex.liftValue_eq_smul_of_eq himg fun x _ => congrFun h' x,
    (Link.endpointTwist_numEndPairs_eq_of_eq himg h').1, sub_self, zpow_zero, Units.val_one,
    one_smul]

/-- Nearby links in a family have one class. -/
theorem eventually_liftValue_eq (hex : HasLiftExchange hS o v) (F : LinkFamily S) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, liftValue hS o v (F.link s) = liftValue hS o v (F.link s₀) := by
  obtain ⟨B⟩ := exists_shiftBoxes hS
  obtain ⟨G, hG⟩ := exists_shiftField B (F.link s₀)
  set h := fieldHeight G (F.link s₀)
  have hl := F.eventually_isLiftHeight hG.isShiftHeight.toIsLinkHeight B
  rw [nhds_prod_eq] at hl
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hl
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨r, hr, hrδ⟩ := exists_between hδ
  have hrQ : Q r := hδQ r (by simpa [Real.dist_eq, abs_of_pos hr] using hrδ)
  have hH : ∀ᶠ s in 𝓝 s₀, IsLiftHeight (F.link s) h r := hP.mono fun s hs => hPQ hs hrQ hr
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hH.and ((F.eventually_isShiftHeight hG.isShiftHeight).and
      (F.eventually_endpointTwist_numEndPairs_eq B s₀)))
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨Hs, Ss, ht, hn⟩ := hball s hs
  obtain ⟨H₀, S₀, -⟩ := hball s₀ (Metric.mem_ball_self hε)
  rw [hex.liftValue_eq_smul_mk_of_order Hs Ss, hex.liftValue_eq_smul_mk_of_order H₀ S₀, ht, hn]
  congr 1
  set τ : ℝ → ℝ := fun σ => s + Real.smoothTransition σ * (s₀ - s) with hτ
  have hτc : ContDiff ℝ ∞ τ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hτb : ∀ σ, τ σ ∈ Metric.ball s₀ ε := fun σ =>
    (convex_ball s₀ ε).add_smul_sub_mem hs (Metric.mem_ball_self hε)
      ⟨Real.smoothTransition.nonneg σ, Real.smoothTransition.le_one σ⟩
  exact _root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _
    (F.isotopicB_liftTangle hS hτc (by simp [hτ]) (by simp [hτ])
      (fun u => (hball _ (hτb u)).1) Hs H₀)

/-- Homotopic links have one class. -/
theorem liftValue_eq_of_isHomotopic (hex : HasLiftExchange hS o v) {L L' : Link S}
    (h : L.IsHomotopic L') : liftValue hS o v L = liftValue hS o v L' := by
  refine Relation.EqvGen.rec (motive := fun a b _ => liftValue hS o v a = liftValue hS o v b)
    (fun a b hab => ?_) (fun _ => rfl) (fun _ _ _ ih => ih.symm)
    (fun _ _ _ _ _ ih ih' => ih.trans ih') h
  obtain ⟨F, ⟨h0, h0'⟩, h1, h1'⟩ := hab.exists_linkFamily
  have hloc : IsLocallyConstant fun s => liftValue hS o v (F.link s) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => hex.eventually_liftValue_eq F s₀
  have := hloc.apply_eq_of_preconnectedSpace 0 1
  rwa [hex.liftValue_eq_of_eq h0 h0', hex.liftValue_eq_of_eq h1 h1'] at this

end HasLiftExchange

end Canon.MarkedSurface

end
