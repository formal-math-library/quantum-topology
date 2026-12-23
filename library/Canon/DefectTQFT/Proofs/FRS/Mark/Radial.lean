/-
Networks in a ring which differ across a radius have equal vectors once loops can be added.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.Loops
import Canon.DefectTQFT.Proofs.FRS.Mark.Ring

/-!
# The invariance across a radius

In a disc two planar networks agree outside a ring, next to which the first is a radius.  The first
misses another radius and the second meets it once at most, on a circle.  If a loop can be added to
the first on the inner side, the loop is dilated onto the circle, and both networks are parts in the
ring slit along the radius which differ in a compact set.

## Main results

* `DefectTQFT.FRS.fillingVector_eq_of_radial`: equal vectors.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter Metric DGGPR
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (polar slitBoundary IsSlitCrossing)

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
  (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {X : WorldSheet k A} {D : Double X}

include hθ hd hs hμΔ in
/-- **The invariance across a radius.** -/
theorem fillingVector_eq_of_radial (W : Net.Disc X.carrier)
    (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier) {α β rₐ rb rm r₀ r₁ R₁ R₂ : ℝ} (ha : 0 ≤ rₐ)
    (hab : rₐ < rb) (hbm : rb < rm) (hm : rm < r₀) (h01 : r₀ < r₁) (h1R : r₁ < R₁) (hR : R₁ < R₂)
    (hR₂ : R₂ ≤ W.radius) (hdir : Net.dir α ≠ Net.dir β)
    (hM : Disjoint (markSet X) (W.openRing rb R₁)) {N N' : Network X} (hN : N.IsInRegion D)
    (hN' : N'.IsInRegion D) (hpl : N.IsPlanarIn (W.openRing rₐ R₂))
    (hpl' : N'.IsPlanarIn (W.openRing rₐ R₂))
    (hcoup : ∀ c, ∀ q ∈ unitSquare, N.plaque c q ∈ W.openRing rₐ R₂ →
      dist (W.coord (N.plaque c q)) W.centre ∈ Ioo r₀ r₁)
    (hcoup' : ∀ c, ∀ q ∈ unitSquare, N'.plaque c q ∈ W.openRing rₐ R₂ →
      dist (W.coord (N'.plaque c q)) W.centre ∈ Ioo r₀ r₁)
    (hag : Network.AgreeOn D.height N N'
      (W.coord.symm '' (closedBall W.centre r₁ \ ball W.centre r₀))ᶜ)
    (hray : ∀ ρ ∈ Ioc rₐ r₀, ∀ a,
      W.coord.symm (polar W.centre ρ a) ∈ N.trace ↔ Net.dir a = Net.dir β)
    (hout : ∀ p, dist p W.centre = R₁ → W.coord.symm p ∈ N.trace →
      IsSlitCrossing (closedBall W.centre W.radius ∩ W.coord.symm ⁻¹' N.trace) W.centre α rb R₁ p)
    (hconn : _root_.IsPreconnected ((N.trace ∩ W.slitRegion α rb R₁) \ W.openRing rb r₀))
    (hconn' : _root_.IsPreconnected ((N'.trace ∩ W.slitRegion α rb R₁) \ W.openRing rb r₀))
    (hmiss : ∀ ρ ∈ Icc r₀ R₁, W.coord.symm (polar W.centre ρ α) ∉ N.trace)
    (hcross : (∀ ρ ∈ Icc r₀ R₁, W.coord.symm (polar W.centre ρ α) ∉ N'.trace) ∨
      ∃ e ∈ Ioo r₀ r₁, (∀ c, W.coord.symm (polar W.centre e α) ∉ N'.plaque c '' unitSquare) ∧
        (∀ ρ ∈ Icc r₀ R₁, W.coord.symm (polar W.centre ρ α) ∈ N'.trace ↔ ρ = e) ∧
        ∀ᶠ y in 𝓝 (W.coord.symm (polar W.centre e α)),
          y ∈ N'.trace ↔ dist (W.coord y) W.centre = e)
    (hloop : ∀ σ ∈ ({1, -1} : Set ℝ),
      ∃ K, HaveEqualVectors Z.map Z.unit D N K ∧ IsLooped D N K W α σ rm r₀)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hMN : IsCarried D N M)
    (hM'N : IsCarried D N' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  classical
  have hoff : W.radius < W.centre 0 :=
    radius_lt_centre_of_interior (hW (W.openPart_subset_carrier W.centrePt_mem_openPart))
  set c := W.centre with hc
  set pt : ℝ → ℝ → X.carrier := fun ρ a => W.coord.symm (polar c ρ a) with hpt
  set U := W.openRing rₐ R₂ with hU
  have hI : ∀ {ρ}, ρ ∈ Icc rₐ R₂ → ρ ∈ Icc 0 W.radius := fun h =>
    ⟨ha.trans h.1, h.2.trans hR₂⟩
  have hptU : ∀ {ρ}, ρ ∈ Ioo rₐ R₂ → ∀ a, pt ρ a ∈ U := fun h a =>
    (Net.Disc.polar_mem_openRing hoff (hI (Ioo_subset_Icc_self h)) a).1.2 h
  have hdist : ∀ {ρ}, ρ ∈ Icc rₐ R₂ → ∀ a, dist (W.coord (pt ρ a)) c = ρ := fun h a =>
    (Net.Disc.polar_mem_openRing (a := rₐ) (b := R₂) hoff (hI h) a).2
  have hpos : ∀ x ∈ U, 0 < D.height x := fun x hx =>
    height_pos_of_interior D (hW (W.openRing_subset_carrier hR₂ hx))
  have hsub : W.openRing rb R₁ ⊆ U := W.openRing_mono hab.le hR.le
  -- outside a closed ring
  have hring : ∀ {a b : ℝ}, b ≤ W.radius → ∀ {x : X.carrier},
      dist (W.coord x) c ∉ Icc a b → x ∈ (W.coord.symm '' (closedBall c b \ ball c a))ᶜ := by
    rintro a b hb _ hx ⟨z, ⟨hz, hz'⟩, rfl⟩
    refine hx ?_
    obtain ⟨θ', hθ'⟩ := Net.exists_polar_eq c z
    have hz0 : dist z c ∈ Icc 0 W.radius := ⟨dist_nonneg, (mem_closedBall.1 hz).trans hb⟩
    rw [← hθ', (Net.Disc.polar_mem_openRing (a := a) (b := b) hoff hz0 θ').2]
    exact ⟨not_lt.1 fun h => hz' (mem_ball.2 h), mem_closedBall.1 hz⟩
  have hNN' : ∀ x ∈ U, dist (W.coord x) c ∉ Icc r₀ r₁ → (x ∈ N'.trace ↔ x ∈ N.trace) :=
    fun x hx h => (hag.symm.mem_trace_iff hpl' hpl hx
      (hring (h1R.le.trans (hR.le.trans hR₂)) h) (hpos x hx))
  have hring₀ : ∀ ρ ∈ Ioc rₐ r₀, pt ρ α ∉ N.trace := fun ρ hρ h =>
    hdir ((hray ρ hρ α).1 h)
  have hray₀ : ∀ ρ ∈ Ioc rₐ r₀, pt ρ β ∈ N.trace := fun ρ hρ => (hray ρ hρ β).2 rfl
  have hnear : ∀ {x : Net.Plane}, dist x c ∈ Ioo rₐ R₂ → W.coord (W.coord.symm x) = x := by
    intro x hx
    obtain ⟨a, ha'⟩ := Net.exists_polar_eq c x
    rw [← ha']
    exact Net.Disc.coord_polar hoff (hI (Ioo_subset_Icc_self hx)) a
  -- crossings of the boundary of the slit ring
  have hcrossing : ∀ {M : Network X},
      (∀ x ∈ U, dist (W.coord x) c ∉ Icc rm r₁ → (x ∈ M.trace ↔ x ∈ N.trace)) →
      (∀ ρ ∈ Ioo rb R₁, pt ρ α ∈ M.trace →
        ∀ᶠ y in 𝓝 (pt ρ α), y ∈ M.trace ↔ dist (W.coord y) c = ρ) →
      ∀ p ∈ slitBoundary c α rb R₁, W.coord.symm p ∈ M.trace →
        IsSlitCrossing (closedBall c W.radius ∩ W.coord.symm ⁻¹' M.trace) c α rb R₁ p := by
    intro M hsame hslit p hp hpM
    obtain ⟨hpI, hp⟩ := hp
    have hpU : dist p c ∈ Ioo rₐ R₂ := ⟨hab.trans_le hpI.1, hpI.2.trans_lt hR⟩
    obtain ⟨a, hpa⟩ := Net.exists_polar_eq c p
    set ρ := dist p c with hρ
    have hcont : ContinuousAt W.coord.symm p := by
      refine W.continuousOn_coord_symm.continuousAt (Filter.inter_mem ?_ ?_)
      · exact closedBall_mem_nhds_of_mem (mem_ball.2 (hpU.2.trans_le hR₂))
      · refine mem_of_superset (isOpen_ball.mem_nhds (mem_ball.2 (hpU.2.trans_le hR₂)))
          (?_ : ball c W.radius ⊆ Net.upper)
        intro z hz
        have := (abs_le.1 ((Real.dist_eq _ _).ge.trans
          (PiLp.dist_apply_le (p := 2) z c 0))).1
        show (0 : ℝ) ≤ z 0
        linarith [mem_ball.1 hz]
    have hev : ∀ᶠ z in 𝓝 p, dist z c ∈ Ioo rₐ R₂ :=
      (isOpen_Ioo.preimage (f := fun z : Net.Plane => dist z c) (by fun_prop)).eventually_mem hpU
    have hball : ∀ {z : Net.Plane}, dist z c ∈ Ioo rₐ R₂ → z ∈ closedBall c W.radius :=
      fun h => mem_closedBall.2 (h.2.le.trans hR₂)
    have hmem : ∀ {z : Net.Plane}, dist z c ∈ Ioo rₐ R₂ → W.coord.symm z ∈ U := fun {z} h => by
      obtain ⟨b, hb⟩ := Net.exists_polar_eq c z
      rw [← hb]
      exact hptU h b
    -- next to the two circles the points are those of the first network
    have hsameN : dist p c ∉ Icc rm r₁ → ∀ᶠ z in 𝓝 p,
        z ∈ closedBall c W.radius ∩ W.coord.symm ⁻¹' M.trace ↔
          z ∈ closedBall c W.radius ∩ W.coord.symm ⁻¹' N.trace := fun h => by
      filter_upwards [hev, (isClosed_Icc.isOpen_compl.preimage
        (f := fun z : Net.Plane => dist z c) (by fun_prop)).eventually_mem h] with z hz hz'
      exact and_congr_right fun _ => hsame _ (hmem hz) (by rw [hnear hz]; exact hz')
    rcases hp with hp | hp | hp
    · -- the inner circle
      have hni : dist p c ∉ Icc rm r₁ := fun h => by linarith [h.1]
      refine IsSlitCrossing.congr_set ?_ (hsameN hni)
      have hpN : W.coord.symm p ∈ N.trace :=
        (hsame _ (hmem hpU) (by rw [hnear hpU]; exact hni)).1 hpM
      have hda : Net.dir a = Net.dir β :=
        (hray ρ ⟨hpU.1, hp.trans_le (hbm.trans hm).le⟩ a).1 (by rw [hpa]; exact hpN)
      have hpβ : polar c ρ β = p := by rw [← hpa, polar, polar, hda]
      rw [← hpβ]
      refine Net.isSlitCrossing_ray hdir.symm (ha.trans_lt hpU.1) (Or.inl hp) ?_
      rw [hpβ]
      have hlt : ∀ᶠ z in 𝓝 p, dist z c ∈ Ioo rₐ r₀ :=
        (isOpen_Ioo.preimage (f := fun z : Net.Plane => dist z c) (by fun_prop)).eventually_mem
          ⟨hpU.1, hp.trans_lt (hbm.trans hm)⟩
      filter_upwards [hlt, hev] with z hz hz'
      obtain ⟨b, hb⟩ := Net.exists_polar_eq c z
      have hiff := hray (dist z c) (Ioo_subset_Ioc_self hz) b
      rw [hb] at hiff
      rw [mem_inter_iff, mem_preimage, hiff]
      refine ⟨fun h => ?_, fun h => ⟨hball hz', ?_⟩⟩
      · conv_lhs => rw [← hb, polar, h.2]
        rfl
      · have h' := hb.trans h
        rw [polar, polar, add_right_inj] at h'
        exact smul_right_injective _ (ha.trans_lt hz.1).ne' h'
    · -- the outer circle
      have hni : dist p c ∉ Icc rm r₁ := fun h => by linarith [h.2]
      exact (hout p hp ((hsame _ (hmem hpU) (by rw [hnear hpU]; exact hni)).1 hpM)).congr_set
        (hsameN hni)
    · -- the slit
      have hpα : p = polar c ρ α := Net.eq_polar_of_slit hp.le
      have hρI : ρ ∈ Ioo rb R₁ := by
        refine ⟨hpI.1.lt_of_ne fun e => ?_, hpI.2.lt_of_ne fun e => ?_⟩
        · refine hring₀ ρ ⟨hpU.1, e ▸ (hbm.trans hm).le⟩ ((hsame _ (hptU hpU α) ?_).1 ?_)
          · rw [hdist (Ioo_subset_Icc_self hpU) α, ← e]
            exact fun h => by linarith [h.1]
          · show W.coord.symm (polar c ρ α) ∈ _
            rwa [← hpα]
        · refine hmiss ρ ⟨by linarith, e.le⟩ ((hsame _ (hptU hpU α) ?_).1 ?_)
          · rw [hdist (Ioo_subset_Icc_self hpU) α, e]
            exact fun h => by linarith [h.2]
          · show W.coord.symm (polar c ρ α) ∈ _
            rwa [← hpα]
      rw [hpα] at hpM hcont hev ⊢
      refine Net.isSlitCrossing_circle (ha.trans_lt hpU.1) hρI ?_
      filter_upwards [hev, hcont.eventually (hslit ρ hρI hpM)] with z hz hz'
      rw [mem_inter_iff, mem_preimage, hz', hnear hz]
      exact and_iff_right (hball hz)
  -- points of the slit ring
  have hmemS : ∀ {ρ a}, ρ ∈ Ioo rb R₁ → Net.dir a ≠ Net.dir α → pt ρ a ∈ W.slitRegion α rb R₁ := by
    intro ρ a hρ hne
    have hρU : ρ ∈ Ioo rₐ R₂ := ⟨hab.trans hρ.1, hρ.2.trans hR⟩
    have hmem : pt ρ a ∈ W.openRing rb R₁ :=
      (Net.Disc.polar_mem_openRing hoff (hI (Ioo_subset_Icc_self hρU)) a).1.2 hρ
    rw [Net.Disc.mem_slitRegion_iff hoff (hR.le.trans hR₂) (ha.trans hab.le) hmem]
    intro u hu e
    have huU : u ∈ Ioo rₐ R₂ := ⟨hab.trans hu.1, hu.2.trans hR⟩
    obtain rfl : ρ = u := by
      rw [← hdist (Ioo_subset_Icc_self hρU) a, e]
      exact hdist (Ioo_subset_Icc_self huU) α
    have h' := congrArg W.coord e
    rw [Net.Disc.coord_polar hoff (hI (Ioo_subset_Icc_self hρU)),
      Net.Disc.coord_polar hoff (hI (Ioo_subset_Icc_self hρU)), polar, polar, add_right_inj] at h'
    exact hne (smul_right_injective _ (ha.trans_lt hρU.1).ne' h')
  have hr₀I : r₀ ∈ Ioo rb R₁ := ⟨hbm.trans hm, h01.trans h1R⟩
  have hr₀U : r₀ ∈ Ioo rₐ R₂ := ⟨hab.trans hr₀I.1, hr₀I.2.trans hR⟩
  set pe := pt r₀ β with hpe
  have hpeS : pe ∈ W.slitRegion α rb R₁ := hmemS hr₀I hdir.symm
  have hpe_ring : pe ∉ W.openRing rb r₀ := fun h =>
    (((Net.Disc.polar_mem_openRing hoff (hI (Ioo_subset_Icc_self hr₀U)) β).1).1 h).2.false
  have hrad : ∀ {s : Set ℝ}, _root_.IsPreconnected s → s ⊆ Icc rₐ R₂ →
      _root_.IsPreconnected ((fun ρ => pt ρ β) '' s) := fun hs hsub =>
    Net.Disc.isPreconnected_radial hoff hs (fun ρ hρ => hI (hsub hρ)) β
  -- connected pieces join at the exit
  have hjoin : ∀ {M : Network X} {B : Set X.carrier}, pe ∈ M.trace →
      _root_.IsPreconnected ((M.trace ∩ W.slitRegion α rb R₁) \ W.openRing rb r₀) →
      _root_.IsPreconnected B → pe ∈ B → B ⊆ M.trace ∩ W.slitRegion α rb R₁ →
      (M.trace ∩ W.slitRegion α rb R₁) ∩ W.openRing rb r₀ ⊆ B →
      _root_.IsPreconnected (M.trace ∩ W.slitRegion α rb R₁) := by
    intro M B hpeM hout hB hpB hBsub hcov
    have he : M.trace ∩ W.slitRegion α rb R₁ =
        B ∪ (M.trace ∩ W.slitRegion α rb R₁) \ W.openRing rb r₀ := by
      refine Subset.antisymm (fun x hx => ?_) (union_subset hBsub sdiff_subset)
      by_cases h : x ∈ W.openRing rb r₀
      exacts [Or.inl (hcov ⟨hx, h⟩), Or.inr ⟨hx, h⟩]
    rw [he]
    exact hB.union pe hpB ⟨⟨hpeM, hpeS⟩, hpe_ring⟩ hout
  -- the points of the first network below the ring
  have hlow : ∀ {x}, x ∈ W.openRing rb R₁ → dist (W.coord x) c ≤ r₀ → x ∈ N.trace →
      x = pt (dist (W.coord x) c) β := fun {x} hx hle hxN => by
    obtain ⟨a, hxa⟩ := Net.Disc.exists_polar_eq_of_mem_openRing hx
    have := (hray _ ⟨hab.trans hx.2.1, hle⟩ a).1 (by rwa [hxa])
    conv_lhs => rw [← hxa]
    simp only [hpt, polar, this]
    rfl
  have henters : ∀ {M : Network X},
      (∀ x ∈ U, dist (W.coord x) c ∉ Icc rm r₁ → (x ∈ M.trace ↔ x ∈ N.trace)) →
      ∃ p ∈ slitBoundary c α rb R₁, W.coord.symm p ∈ M.trace := fun {M} hsame => by
    have hrbU : rb ∈ Ioo rₐ R₂ := ⟨hab, by linarith⟩
    refine ⟨polar c rb β, ⟨?_, Or.inl ?_⟩, (hsame _ (hptU hrbU β) ?_).2
      (hray₀ rb ⟨hab, (hbm.trans hm).le⟩)⟩
    · rw [Net.dist_polar, abs_of_nonneg (ha.trans hab.le)]
      exact ⟨le_rfl, by linarith⟩
    · rw [Net.dist_polar, abs_of_nonneg (ha.trans hab.le)]
    · rw [hdist (Ioo_subset_Icc_self hrbU) β]
      exact fun h => by linarith [h.1]
  have hplΩ : ∀ {M : Network X}, M.IsPlanarIn U → (∀ c', ∀ q ∈ unitSquare, M.plaque c' q ∈ U →
      dist (W.coord (M.plaque c' q)) c ∈ Icc rm r₁) → M.IsPlanarIn (W.openRing rb R₁) :=
    fun {M} h hcM => ⟨fun c' q hq hx => by
      rintro _ ⟨q', hq', rfl⟩
      have hU' := h.coupon_subset c' q hq (hsub hx) (mem_image_of_mem _ hq')
      exact ⟨hU'.1, lt_of_lt_of_le hbm (hcM c' q' hq' hU').1,
        lt_of_le_of_lt (hcM c' q' hq' hU').2 h1R⟩,
      fun c' q hq hx => h.coupon c' q hq (hsub hx), fun i s hs hx => h.slice i s hs (hsub hx),
      fun i s hs hx => h.framing i s hs (hsub hx), fun i s hs hx => h.colour i s hs (hsub hx)⟩
  have hwide : Ioo r₀ r₁ ⊆ Icc rm r₁ := fun ρ hρ => ⟨(hm.trans hρ.1).le, hρ.2.le⟩
  have hN'same : ∀ x ∈ U, dist (W.coord x) c ∉ Icc rm r₁ → (x ∈ N'.trace ↔ x ∈ N.trace) :=
    fun x hx h => hNN' x hx fun h' => h ⟨hm.le.trans h'.1, h'.2⟩
  have hlow' : ∀ {x}, x ∈ U → dist (W.coord x) c < r₀ → (x ∈ N'.trace ↔ x ∈ N.trace) :=
    fun {x} hx h => hNN' x hx fun h' => h'.1.not_gt h
  have hpeN : pe ∈ N.trace := hray₀ r₀ ⟨hr₀U.1, le_rfl⟩
  have hpeN' : pe ∈ N'.trace := by
    have hcl : pe ∈ closure ((fun ρ => pt ρ β) '' Ioo rb r₀) := by
      refine ContinuousWithinAt.mem_closure_image (s := Ioo rb r₀) ?_ ?_
      · refine ((W.continuousOn_coord_symm.comp (Continuous.continuousOn (s := Icc rₐ R₂)
          (Net.continuous_polar c continuous_id continuous_const)) fun ρ hρ => ?_)
            r₀ ⟨hr₀U.1.le, hr₀U.2.le⟩).mono (fun ρ hρ => ⟨(hab.trans hρ.1).le, by linarith [hρ.2]⟩)
        exact polar_mem_disc (W := W) (r := 0) hoff le_rfl le_rfl (hI hρ) β
      · rw [closure_Ioo (hbm.trans hm).ne]
        exact right_mem_Icc.2 (hbm.trans hm).le
    refine (N'.isClosed_trace.closure_subset_iff.2 ?_) hcl
    rintro _ ⟨ρ, hρ, rfl⟩
    have hρU : ρ ∈ Ioo rₐ R₂ := ⟨hab.trans hρ.1, by linarith [hρ.2]⟩
    refine (hlow' (hptU hρU β) ?_).2 (hray₀ ρ ⟨hρU.1, hρ.2.le⟩)
    rw [hdist (Ioo_subset_Icc_self hρU) β]
    exact hρ.2
  -- the straight part of a network
  have hB : ∀ {M : Network X}, (∀ ρ ∈ Ioc rb r₀, pt ρ β ∈ M.trace) →
      (fun ρ => pt ρ β) '' Ioc rb r₀ ⊆ M.trace ∩ W.slitRegion α rb R₁ := fun h => by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact ⟨h ρ hρ, hmemS ⟨hρ.1, by linarith [hρ.2]⟩ hdir.symm⟩
  have hBc : _root_.IsPreconnected ((fun ρ => pt ρ β) '' Ioc rb r₀) :=
    hrad isPreconnected_Ioc fun ρ hρ => ⟨(hab.trans hρ.1).le, by linarith [hρ.2]⟩
  have hMS : Disjoint (markSet X) (W.slitRegion α rb R₁) :=
    hM.mono_right (W.slitRegion_subset_openRing α rb R₁)
  have hC : ∀ {a b : ℝ}, b ≤ W.radius →
      IsCompact (W.coord.symm '' (closedBall c b \ ball c a)) := fun {a b} hb =>
    ((isCompact_closedBall c b).diff isOpen_ball).image_of_continuousOn
      (W.continuousOn_coord_symm.mono fun z hz => ⟨closedBall_subset_closedBall hb hz.1, by
        have h1 := (abs_le.1 ((Real.dist_eq _ _).ge.trans
          (PiLp.dist_apply_le (p := 2) z c 0))).1
        show (0 : ℝ) ≤ z 0
        linarith [mem_closedBall.1 hz.1]⟩)
  have hr₁W : r₁ ≤ W.radius := by linarith
  -- an open set around the slit on which two networks agree gives the vectors
  have hfinish : ∀ {M₁ M₂ : Network X}, IsSlitPart M₁ W α rb R₁ → IsSlitPart M₂ W α rb R₁ →
      Network.AgreeOn D.height M₁ M₂ (W.coord.symm '' (closedBall c r₁ \ ball c rm))ᶜ →
      ∀ O, IsOpen O → (∀ ρ ∈ Icc rm r₁, pt ρ α ∈ O) → Network.AgreeOn D.height M₁ M₂ O →
      ∀ F F', IsCarried D M₁ F → IsCarried D M₂ F' →
        fillingVector Z.map Z.unit F = fillingVector Z.map Z.unit F' := by
    intro M₁ M₂ h1 h2 hag₁ O hO hslitO hagO F F' hF hF'
    refine fillingVector_eq_of_slit Z hθ hd hs hμΔ W hW α (ha.trans_lt hab) (by linarith)
      (by linarith) hMS h1 h2 ((hC (a := rm) hr₁W).diff hO)
      ?_ ((hag₁.sup hagO).mono fun x hx => ?_) hF hF'
    · rintro x ⟨⟨z, hz, rfl⟩, hzO⟩
      obtain ⟨a, hza⟩ := Net.exists_polar_eq c z
      have hzI : dist z c ∈ Icc rm r₁ :=
        ⟨not_lt.1 fun h => hz.2 (mem_ball.2 h), mem_closedBall.1 hz.1⟩
      rw [← hza] at hzO ⊢
      refine hmemS ⟨hbm.trans_le hzI.1, hzI.2.trans_lt h1R⟩ fun e => hzO ?_
      rw [polar, e]
      exact hslitO _ hzI
    · rw [mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hx
      by_cases h : x ∈ W.coord.symm '' (closedBall c r₁ \ ball c rm)
      exacts [Or.inr (hx h), Or.inl h]
  have hagC : Network.AgreeOn D.height N N' (W.coord.symm '' (closedBall c r₁ \ ball c rm))ᶜ :=
    hag.mono (compl_subset_compl.2 (image_mono (sdiff_subset_sdiff Subset.rfl
      (ball_subset_ball hm.le))))
  have hmissN : ∀ ρ ∈ Icc rb R₁, pt ρ α ∉ N.trace := fun ρ hρ => by
    rcases le_or_gt ρ r₀ with h | h
    exacts [hring₀ ρ ⟨hab.trans_le hρ.1, h⟩, hmiss ρ ⟨h.le, hρ.2⟩]
  have hN'low : ∀ ρ ∈ Ico rb r₀, pt ρ α ∉ N'.trace := fun ρ hρ h => by
    have hρU : ρ ∈ Ioo rₐ R₂ := ⟨hab.trans_le hρ.1, by linarith [hρ.2]⟩
    refine hmissN ρ ⟨hρ.1, by linarith [hρ.2]⟩ ((hlow' (hptU hρU α) ?_).1 h)
    rw [hdist (Ioo_subset_Icc_self hρU) α]
    exact hρ.2
  have hcoupN' : ∀ c', ∀ q ∈ unitSquare, N'.plaque c' q ∈ U →
      dist (W.coord (N'.plaque c' q)) c ∈ Icc rm r₁ := fun c' q hq h => hwide (hcoup' c' q hq h)
  have hN'conn : _root_.IsPreconnected (N'.trace ∩ W.slitRegion α rb R₁) := by
    have hsame : ∀ ρ ∈ Ioc rb r₀, pt ρ β ∈ N'.trace := fun ρ hρ => by
      rcases hρ.2.eq_or_lt with rfl | h
      · exact hpeN'
      · have hρU : ρ ∈ Ioo rₐ R₂ := ⟨hab.trans hρ.1, by linarith⟩
        refine (hlow' (hptU hρU β) ?_).2 (hray₀ ρ ⟨hρU.1, hρ.2⟩)
        rw [hdist (Ioo_subset_Icc_self hρU) β]
        exact h
    refine hjoin hpeN' hconn' hBc ⟨r₀, right_mem_Ioc.2 (hbm.trans hm), rfl⟩ (hB hsame) ?_
    rintro x ⟨⟨hx, -⟩, hxr⟩
    have hxU : x ∈ U := W.openRing_mono hab.le (by linarith) hxr
    exact ⟨_, ⟨hxr.2.1, hxr.2.2.le⟩, (hlow (W.openRing_mono le_rfl (by linarith) hxr)
      hxr.2.2.le ((hlow' hxU hxr.2.2).1 hx)).symm⟩
  rcases hcross with hmiss' | ⟨e, he, hcoupe, hone', hgerm'⟩
  · -- both miss the radius
    have hmissN' : ∀ ρ ∈ Icc rb R₁, pt ρ α ∉ N'.trace := fun ρ hρ => by
      rcases lt_or_ge ρ r₀ with h | h
      exacts [hN'low ρ ⟨hρ.1, h⟩, hmiss' ρ ⟨h, hρ.2⟩]
    have h1 : IsSlitPart N W α rb R₁ := isSlitPart_of_openRing hN W hW (by linarith)
      (hplΩ hpl fun c' q hq h => hwide (hcoup c' q hq h))
      (fun c' ρ hρ h => hmissN ρ (Ioo_subset_Icc_self hρ) (Or.inl (mem_iUnion.2 ⟨c', h⟩)))
      (hcrossing (fun x _ _ => Iff.rfl) fun ρ hρ h => absurd h (hmissN ρ (Ioo_subset_Icc_self hρ)))
      (hjoin hpeN hconn hBc ⟨r₀, right_mem_Ioc.2 (hbm.trans hm), rfl⟩
        (hB fun ρ hρ => hray₀ ρ ⟨hab.trans hρ.1, hρ.2⟩)
        fun x hx => ⟨_, ⟨hx.2.2.1, hx.2.2.2.le⟩,
          (hlow (W.openRing_mono le_rfl (by linarith) hx.2) hx.2.2.2.le hx.1.1).symm⟩)
      (henters fun x _ _ => Iff.rfl)
    have h2 : IsSlitPart N' W α rb R₁ := isSlitPart_of_openRing hN' W hW (by linarith)
      (hplΩ hpl' hcoupN')
      (fun c' ρ hρ h => hmissN' ρ (Ioo_subset_Icc_self hρ) (Or.inl (mem_iUnion.2 ⟨c', h⟩)))
      (hcrossing hN'same fun ρ hρ h => absurd h (hmissN' ρ (Ioo_subset_Icc_self hρ)))
      hN'conn (henters hN'same)
    exact hfinish h1 h2 hagC (N.trace ∪ N'.trace)ᶜ
      (N.isClosed_trace.union N'.isClosed_trace).isOpen_compl
      (fun ρ hρ h => h.elim (hmissN ρ ⟨hbm.le.trans hρ.1, hρ.2.trans h1R.le⟩)
        (hmissN' ρ ⟨hbm.le.trans hρ.1, hρ.2.trans h1R.le⟩))
      (Network.AgreeOn.of_disjoint_trace (disjoint_compl_right.mono_left subset_union_left)
        (disjoint_compl_right.mono_left subset_union_right)) M M' hMN hM'N
  -- the second meets the radius once
  have heI : e ∈ Ioo rb R₁ := ⟨(hbm.trans hm).trans he.1, he.2.trans h1R⟩
  have heU : e ∈ Ioo rₐ R₂ := ⟨hab.trans heI.1, heI.2.trans hR⟩
  have honeN' : ∀ ρ ∈ Icc rb R₁, pt ρ α ∈ N'.trace ↔ ρ = e := fun ρ hρ => by
    rcases lt_or_ge ρ r₀ with h | h
    · exact iff_of_false (hN'low ρ ⟨hρ.1, h⟩) fun h' => by linarith [he.1]
    · exact hone' ρ ⟨h, hρ.2⟩
  have hd_e : dist (W.coord (pt e α)) c = e := hdist (Ioo_subset_Icc_self heU) α
  have harc' : N'.IsArcAt W (pt e α) :=
    { mem := ⟨(hptU heU α).1, mem_ball.2 (hd_e.trans_lt (heU.2.trans_le hR₂))⟩
      ne_centre := fun h => by
        rw [h, dist_self] at hd_e
        linarith [heU.1]
      planar := ⟨U, W.isOpen_openRing rₐ R₂, hptU heU α, hpl'⟩
      ends := fun b hb => hN'.exists_legs hpl'.isLevelIn hpos b (hb ▸ hptU heU α)
      coupon := hcoupe
      germ := by rw [hd_e]; exact hgerm' }
  obtain ⟨σ, hσ, hσN'⟩ := harc'.exists_heads
  obtain ⟨K, hvK, hK⟩ := hloop σ hσ
  obtain ⟨a, b, hra, hab', hbr, hagK⟩ := hK.agree
  obtain ⟨d₀, hd₀, honeK, harcK, hσK⟩ := hK.crossing
  have hKU : K.IsPlanarIn U :=
    hK.planar U (W.isOpen_openRing rₐ R₂) rₐ (hab.trans hbm).le (fun x hx hd =>
      ⟨fun h => h.2.1, fun h => ⟨hx, h, hd.trans (by linarith)⟩⟩) hpl
  have hplNΩ := hplΩ hpl fun c' q hq h => hwide (hcoup c' q hq h)
  have hKΩ : K.IsPlanarIn (W.openRing rb R₁) :=
    hK.planar _ (W.isOpen_openRing rb R₁) rb hbm.le (fun x hx hd =>
      ⟨fun h => h.2.1, fun h => ⟨hx, h, hd.trans (by linarith)⟩⟩) hplNΩ
  have hKN : ∀ x ∈ U, dist (W.coord x) c ∉ Icc a b → (x ∈ K.trace ↔ x ∈ N.trace) :=
    fun x hx h => hagK.mem_trace_iff hKU hpl hx (hring (by linarith) h) (hpos x hx)
  have hcoupK : ∀ c', ∀ q ∈ unitSquare, K.plaque c' q ∈ W.openRing rb R₁ →
      dist (W.coord (K.plaque c' q)) c ∈ Icc rm r₁ := by
    intro c' q hq hx
    by_cases h : dist (W.coord (K.plaque c' q)) c ∈ Icc a b
    · exact ⟨(hra.trans_le h.1).le, by linarith [h.2]⟩
    · obtain ⟨c₂, hsub₂⟩ := hagK.exists_plaque hq (hring (by linarith) h)
      obtain ⟨q₂, hq₂, e₂⟩ := hsub₂ (mem_image_of_mem _ hq)
      rw [← e₂] at hx ⊢
      exact hwide (hcoup c₂ q₂ hq₂ (hsub hx))
  have honeK' : ∀ ρ ∈ Ioo rb R₁, pt ρ α ∈ K.trace ↔ ρ = d₀ := by
    intro ρ hρ
    by_cases h : ρ ∈ Ioo rm r₀
    · exact honeK ρ h
    · refine iff_of_false (fun hK' => ?_) fun h' => h (h' ▸ hd₀)
      have hρU : ρ ∈ Ioo rₐ R₂ := ⟨hab.trans hρ.1, hρ.2.trans hR⟩
      refine hmissN ρ (Ioo_subset_Icc_self hρ) ((hKN _ (hptU hρU α) ?_).1 hK')
      rw [hdist (Ioo_subset_Icc_self hρU) α]
      exact fun h' => h ⟨hra.trans_le h'.1, h'.2.trans_lt hbr⟩
  have hKray : ∀ ρ ∈ Ioc rb r₀, ρ ∉ Icc a b → pt ρ β ∈ K.trace := fun ρ hρ h => by
    have hρU : ρ ∈ Ioo rₐ R₂ := ⟨hab.trans hρ.1, by linarith [hρ.2]⟩
    refine (hKN _ (hptU hρU β) ?_).2 (hray₀ ρ ⟨hρU.1, hρ.2⟩)
    rwa [hdist (Ioo_subset_Icc_self hρU) β]
  have hKconn : _root_.IsPreconnected (K.trace ∩ W.slitRegion α rb R₁) := by
    set B₀ := K.trace ∩ W.slitRegion α rm r₀
    set J₁ := (fun ρ => pt ρ β) '' Ioo rb a
    set J₂ := (fun ρ => pt ρ β) '' Ioc b r₀
    have hband : ∀ {ρ}, ρ ∈ Ioo rm r₀ → ρ ∉ Icc a b → pt ρ β ∈ B₀ := fun {ρ} hρ h => by
      refine ⟨hKray ρ ⟨hbm.trans hρ.1, hρ.2.le⟩ h, ?_⟩
      have hρU : ρ ∈ Ioo rₐ R₂ := ⟨(hab.trans hbm).trans hρ.1, by linarith [hρ.2]⟩
      have hS := (hmemS (a := β) ⟨hbm.trans hρ.1, by linarith [hρ.2]⟩ hdir.symm).2.2
      exact ⟨(hptU hρU β).1, by rw [hdist (Ioo_subset_Icc_self hρU) β]; exact hρ, hS⟩
    have hJ₁ : _root_.IsPreconnected (J₁ ∪ B₀) := by
      refine _root_.IsPreconnected.union' ⟨pt ((rm + a) / 2) β, ?_, ?_⟩
        (hrad isPreconnected_Ioo fun ρ hρ => ⟨(hab.trans hρ.1).le, by linarith [hρ.2]⟩) hK.connected
      · exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
      · exact hband ⟨by linarith, by linarith⟩ fun h => by linarith [h.1]
    have hJ₂ : _root_.IsPreconnected (J₁ ∪ B₀ ∪ J₂) := by
      refine _root_.IsPreconnected.union' ⟨pt ((b + r₀) / 2) β, Or.inr ?_, ?_⟩ hJ₁
        (hrad isPreconnected_Ioc fun ρ hρ => ⟨by linarith [hρ.1], by linarith [hρ.2]⟩)
      · exact hband ⟨by linarith, by linarith⟩ fun h => by linarith [h.2]
      · exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
    have hpeK : pe ∈ K.trace :=
      hKray r₀ ⟨hbm.trans hm, le_rfl⟩ fun h => by linarith [h.2]
    refine hjoin hpeK ?_ hJ₂ (Or.inr ⟨r₀, ⟨hbr, le_rfl⟩, rfl⟩)
      (union_subset (union_subset ?_ ?_) ?_) ?_
    · have he : (K.trace ∩ W.slitRegion α rb R₁) \ W.openRing rb r₀ =
          (N.trace ∩ W.slitRegion α rb R₁) \ W.openRing rb r₀ := by
        ext x
        simp only [Set.mem_sdiff, mem_inter_iff]
        refine and_congr_left fun hn => and_congr_left fun hS => ?_
        have hx := W.slitRegion_subset_openRing α rb R₁ hS
        refine hKN x (hsub hx) fun h => hn ⟨hx.1, hx.2.1, ?_⟩
        exact h.2.trans_lt hbr
      rw [he]
      exact hconn
    · rintro _ ⟨ρ, hρ, rfl⟩
      exact ⟨hKray ρ ⟨hρ.1, by linarith [hρ.2]⟩ (fun h => by linarith [h.1, hρ.2]),
        hmemS ⟨hρ.1, by linarith [hρ.2]⟩ hdir.symm⟩
    · exact inter_subset_inter_right _ fun x hx =>
        ⟨hx.1, ⟨hbm.trans hx.2.1.1, by linarith [hx.2.1.2]⟩, hx.2.2⟩
    · rintro _ ⟨ρ, hρ, rfl⟩
      have hρb : rb < ρ := by linarith [hρ.1]
      exact ⟨hKray ρ ⟨hρb, hρ.2⟩ (fun h => by linarith [h.2, hρ.1]),
        hmemS ⟨hρb, by linarith [hρ.2]⟩ hdir.symm⟩
    · rintro x ⟨⟨hxK, hxS⟩, hxr⟩
      have hxU : x ∈ U := W.openRing_mono hab.le (by linarith) hxr
      by_cases hab'' : dist (W.coord x) c ∈ Ioo rm r₀
      · exact Or.inl (Or.inr ⟨hxK, hxS.1, hab'', hxS.2.2⟩)
      · have hnI : dist (W.coord x) c ∉ Icc a b := fun h =>
          hab'' ⟨hra.trans_le h.1, h.2.trans_lt hbr⟩
        have hle : dist (W.coord x) c ≤ rm := not_lt.1 fun h => hab'' ⟨h, hxr.2.2⟩
        refine Or.inl (Or.inl ⟨_, ⟨hxr.2.1, hle.trans_lt hra⟩, ?_⟩)
        exact (hlow (W.openRing_mono le_rfl (by linarith) hxr) hxr.2.2.le
          ((hKN x hxU hnI).1 hxK)).symm
  obtain ⟨K₂, hvK₂, hpl₂, hends₂, hagK₂, hsame₂, hc₂, hone₂, harc₂, hσ₂, hconn₂⟩ :=
    exists_dilated Z W hW (r := rm) (R := r₁) (d₀ := d₀) (d₁ := e) (σ := σ) (by linarith)
      (by linarith) ⟨hd₀.1, hd₀.2.trans h01⟩ ⟨hm.trans he.1, he.2⟩ (r' := rb) (R' := R₁)
      (ha.trans hab.le) hbm.le h1R.le (by linarith) hK.region hKΩ hcoupK honeK' harcK hσK hKconn
  have hK₂N : ∀ x ∈ U, dist (W.coord x) c ∉ Icc rm r₁ → (x ∈ K₂.trace ↔ x ∈ N.trace) :=
    fun x hx h => (hsame₂ x (hring hr₁W h)).trans (hKN x hx fun h' =>
      h ⟨hra.le.trans h'.1, by linarith [h'.2]⟩)
  have hgerm₂ := harc₂.germ
  rw [hd_e] at hgerm₂
  have h1 : IsSlitPart K₂ W α rb R₁ :=
    { planar :=
        { coupon_subset := fun c' q hq hx => by
            rintro y hy
            by_contra hn
            have hr := hpl₂.coupon_subset c' q hq (W.slitRegion_subset_openRing α rb R₁ hx) hy
            exact hc₂ c' _ hr.2 (W.eq_of_notMem_slitRegion hr hn ▸ hy)
          coupon := fun c' q hq hx =>
            hpl₂.coupon c' q hq (W.slitRegion_subset_openRing α rb R₁ hx)
          slice := fun i s hs hx =>
            hpl₂.slice i s hs (W.slitRegion_subset_openRing α rb R₁ hx)
          framing := fun i s hs hx =>
            hpl₂.framing i s hs (W.slitRegion_subset_openRing α rb R₁ hx)
          colour := fun i s hs hx =>
            hpl₂.colour i s hs (W.slitRegion_subset_openRing α rb R₁ hx) }
      ends := fun b hb => hends₂ b (W.slitRegion_subset_openRing α rb R₁ hb)
      crossing := hcrossing hK₂N fun ρ hρ h => by
        obtain rfl := (hone₂ ρ hρ).1 h
        exact hgerm₂
      connected := hconn₂
      enters := henters hK₂N }
  have h2 : IsSlitPart N' W α rb R₁ := isSlitPart_of_openRing hN' W hW (by linarith)
    (hplΩ hpl' hcoupN')
    (fun c' ρ hρ h => hcoupe c'
      ((honeN' ρ (Ioo_subset_Icc_self hρ)).1 (Or.inl (mem_iUnion.2 ⟨c', h⟩)) ▸ h))
    (hcrossing hN'same fun ρ hρ h => by
      obtain rfl := (honeN' ρ (Ioo_subset_Icc_self hρ)).1 h
      exact hgerm') hN'conn (henters hN'same)
  obtain ⟨O, hO, heO, hagO⟩ := harc₂.exists_agreeOn hoff D.height harc' hσ₂ hσN'
  obtain ⟨F, hF⟩ := hvK.carried_iff.1 ⟨M, hMN⟩
  obtain ⟨F₂, hF₂⟩ := hvK₂.carried_iff.1 ⟨F, hF⟩
  rw [hvK.vector_eq M F hMN hF, hvK₂.vector_eq F F₂ hF hF₂]
  have hagF : Network.AgreeOn D.height K₂ N'
      (W.coord.symm '' (closedBall c r₁ \ ball c rm))ᶜ :=
    (hagK₂.trans (hagK.mono (compl_subset_compl.2 (image_mono (sdiff_subset_sdiff
      (closedBall_subset_closedBall (by linarith)) (ball_subset_ball hra.le)))))).trans hagC
  refine hfinish h1 h2 hagF (O ∪ (K₂.trace ∪ N'.trace)ᶜ)
    (hO.union (K₂.isClosed_trace.union N'.isClosed_trace).isOpen_compl) (fun ρ hρ => ?_)
    (hagO.sup (Network.AgreeOn.of_disjoint_trace
      (disjoint_compl_right.mono_left subset_union_left)
      (disjoint_compl_right.mono_left subset_union_right))) F₂ M' hF₂ hM'N
  have hρI : ρ ∈ Ioo rb R₁ := ⟨hbm.trans_le hρ.1, hρ.2.trans_lt h1R⟩
  by_cases h : ρ = e
  · exact Or.inl (h ▸ heO)
  · exact Or.inr fun h' => h'.elim (fun h1' => h ((hone₂ ρ hρI).1 h1'))
      fun h2' => h ((honeN' ρ (Ioo_subset_Icc_self hρI)).1 h2')

end DefectTQFT.FRS

end
