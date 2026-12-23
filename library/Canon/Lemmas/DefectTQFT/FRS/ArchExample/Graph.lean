/-
A gluing cobordism of one pair of caps.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.TubeChart
import Canon.Lemmas.DefectTQFT.FRS.ArchExample.Diagram
import Canon.Lemmas.DefectTQFT.FRS.ArchExample.Surface
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Ends

/-!
# A gluing cobordism of one pair of caps

The cylinder over two spheres closed by forgetting the copy, with the tube about the arch drawn
along the way through the identified discs, is a gluing cobordism: two ribbons rise from the
marked points and meet in a coupon across the identified discs.

## Main results

* `DefectTQFT.ArchExample.exists_isFoldedCobordism_archPairs`: it exists for all colours and
  morphisms.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter
open DefectTQFT.FRS DefectTQFT.FRS.CapModel DefectTQFT.ArcBall CGP.UnitBall
open DefectTQFT.RoundSphere (sqLength)
open CGP (planeEuclid)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArchExample

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {c : Bool → C} (e : (c false)ᘁ ⟶ c true)

/-- The coordinates of the way through at a point of the tube. -/
def toThrough : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))

theorem toThrough_apply (p : ℝ × ℝ × ℝ) : toThrough p = (p.1, p.2.2, -p.2.1) := rfl

theorem toThrough_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) : toThrough p ∈ throughDomain := by
  refine ⟨hp.1, ?_⟩
  rw [← sq_lt_one_iff₀ (norm_nonneg _), throughPlane, CGP.norm_planeEuclid_sq]
  have h : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2 := hp.2
  simp only [toThrough_apply]
  nlinarith

/-- The colour of a band. -/
def bandColour (c : Bool → C) (r : Fin 2) : C :=
  c (decide (r = 0))

theorem side_decide (r : Fin 2) : side (decide (r = 0)) = ribbonSign r := by
  fin_cases r <;> simp [side, ribbonSign]

theorem exists_decide_eq (b : Bool) : ∃ r : Fin 2, decide (r = 0) = b := by
  cases b
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

variable {W : BordismB (archSurface c).surface (archTarget : DecoratedSurface C).surface}
  (q : Icc (0 : ℝ) 1 × (archSurface c).surface.carrier → W.carrier)

/-- The properties of the projection of the cylinder that the drawing uses. -/
structure IsProjection : Prop where
  eq_iff : ∀ a b, q a = q b ↔
    a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ (archPairs c e).Identified a.2 b.2)
  inCollar : ∀ p, W.inCollar p = q (cylinderInCollar _ p)
  smooth : ∀ a ∉ (archPairs c e).seam,
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q a
  through : ∀ p ∈ throughDomain,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        ((archPairs c e).through q ⟨0, Nat.one_pos⟩) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation ((archPairs c e).through q ⟨0, Nat.one_pos⟩) p

/-- The point of the glued cylinder at a point of the tube. -/
def tubePoint (p : ℝ × ℝ × ℝ) : W.carrier :=
  q (topHeight (side (sideOf p.1) * p.1),
    archCap (sideOf p.1) (discPoint (sideOf p.1) (planeEuclid (p.2.2, p.2.1))))

theorem through_toThrough {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    (archPairs c e).through q ⟨0, Nat.one_pos⟩ (toThrough p) = tubePoint q p := by
  have h : -2 < (toThrough p).1 := by
    show -2 < p.1
    linarith [(abs_lt.1 hp.1).1]
  simp only [ArcPairs.through, CapCharts.discMap]
  rw [depth_throughCoord h]
  simp only [tubePoint, throughCoord, throughPlane, toThrough_apply, neg_neg]
  rfl

/-- The drawing map. -/
def archChart (x : ℝ × ℝ × ℝ) : W.carrier :=
  (archPairs c e).through q ⟨0, Nat.one_pos⟩
    (toThrough (Function.invFunOn cupTube tubeDomain (cubeTurn x)))

/-- Its domain. -/
def archNhd : Set (ℝ × ℝ × ℝ) :=
  cubeTurn ⁻¹' tubeNhd

theorem exists_archTube {x : ℝ × ℝ × ℝ} (hx : x ∈ archNhd) :
    ∃ p ∈ tubeDomain, archTube p = x := by
  obtain ⟨p, hp, h⟩ := (image_cupTube ▸ hx : cubeTurn x ∈ cupTube '' tubeDomain)
  exact ⟨p, hp, (congrArg cubeTurn h).trans (cubeTurn_cubeTurn x)⟩

theorem archTube_mem_archNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) : archTube p ∈ archNhd := by
  show cubeTurn (cubeTurn (cupTube p)) ∈ tubeNhd
  rw [cubeTurn_cubeTurn, ← image_cupTube]
  exact mem_image_of_mem _ hp

theorem isOpen_archNhd : IsOpen archNhd :=
  isOpen_tubeNhd.preimage contDiff_cubeTurn.continuous

theorem archChart_archTube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    archChart e q (archTube p) = tubePoint q p := by
  rw [archChart, archTube, cubeTurn_cubeTurn, injOn_cupTube.leftInvOn_invFunOn hp,
    through_toThrough e q hp]

theorem injOn_tubePoint (hq : IsProjection e q) : InjOn (tubePoint q) tubeDomain := by
  intro p hp p' hp' h
  have hd : ∀ {p : ℝ × ℝ × ℝ}, p ∈ tubeDomain → ∀ b, discPoint b (planeEuclid (p.2.2, p.2.1)) ∈
      hemisphere b := fun {p} hp b => discPoint_mem b (by
    rw [← sq_le_one_iff₀ (norm_nonneg _), CGP.norm_planeEuclid_sq]
    have h : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 8) ^ 2 := hp.2
    nlinarith)
  have ht : ∀ {p : ℝ × ℝ × ℝ}, p ∈ tubeDomain →
      (topHeight (side (sideOf p.1) * p.1) : ℝ) = 1 - side (sideOf p.1) * p.1 := fun {p} hp =>
    coe_topHeight ⟨side_sideOf_mul _,
      (le_abs_self _).trans (by rw [abs_side_mul]; exact hp.1.le)⟩
  rcases (hq.eq_iff _ _).1 h with h | ⟨h1, h2, i, r, hr, hi⟩
  · obtain ⟨hh, hc⟩ := Prod.ext_iff.1 h
    obtain ⟨hb, hv⟩ := archCap_injective (hd hp _).1 (hd hp' _).1 hc
    have hu := congrArg Subtype.val hh
    rw [ht hp, ht hp', ← hb] at hu
    have hu' : p.1 = p'.1 := by
      have := congrArg (side (sideOf p.1) * ·) (sub_right_inj.1 hu)
      simpa [← mul_assoc, side_mul_self] using this
    have hv' := planeEuclid.injective (((planePart_discPoint _ _).symm.trans
      (congrArg planePart (hb ▸ hv))).trans (planePart_discPoint _ _))
    simp only [Prod.mk.injEq] at hv'
    exact Prod.ext hu' (Prod.ext hv'.2 hv'.1)
  · have key : ∀ {p : ℝ × ℝ × ℝ}, p ∈ tubeDomain →
        (topHeight (side (sideOf p.1) * p.1) : ℝ) = 1 → sideOf p.1 = true := fun {p} hp h => by
      rw [ht hp, sub_eq_self, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h (by cases sideOf p.1 <;> simp [side])
      · simp [sideOf, h]
    have hf : flipZ r ∈ hemisphere false := by
      refine ⟨show r.1 ^ 2 + r.2.1 ^ 2 + (-r.2.2) ^ 2 = 1 by rw [neg_sq]; exact hr.1, ?_⟩
      simpa [flipZ] using hr.2
    rcases hi with ⟨-, hi⟩ | ⟨-, hi⟩
    · have := (archCap_injective (p := discPoint (sideOf p'.1) (planeEuclid (p'.2.2, p'.2.1)))
        (b := sideOf p'.1) (b' := false) (hd hp' _).1 hf.1 hi).1
      rw [key hp' h2] at this
      exact absurd this (by simp)
    · have := (archCap_injective (p := discPoint (sideOf p.1) (planeEuclid (p.2.2, p.2.1)))
        (b := sideOf p.1) (b' := false) (hd hp _).1 hf.1 hi).1
      rw [key hp h1] at this
      exact absurd this (by simp)

theorem contMDiffAt_archChart (hq : IsProjection e q) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (archChart e q) (archTube p) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt W.orientation
        (archChart e q) (archTube p) := by
  set R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun x => toThrough (Function.invFunOn cupTube tubeDomain (cubeTurn x))
  have hR0 : R (archTube p) = toThrough p := by
    simp only [R, archTube, cubeTurn_cubeTurn, injOn_cupTube.leftInvOn_invFunOn hp]
  have hR : ContDiffAt ℝ ∞ R (archTube p) := by
    have h1 : ContDiffAt ℝ ∞ (Function.invFunOn cupTube tubeDomain) (cubeTurn (archTube p)) := by
      rw [archTube, cubeTurn_cubeTurn]
      exact contDiffAt_invFunOn_cupTube hp
    exact toThrough.contDiff.contDiffAt.comp _ (h1.comp _ contDiff_cubeTurn.contDiffAt)
  obtain ⟨hs, ho⟩ := hq.through _ (toThrough_mem hp)
  rw [← hR0] at hs ho
  refine ⟨hs.comp _ hR.contMDiffAt, ho.comp ?_ (hs.mdifferentiableAt (by simp))
    (hR.differentiableAt (by simp)).mdifferentiableAt⟩
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hd : R ∘ archTube =ᶠ[𝓝 p] toThrough := by
    filter_upwards [isOpen_tubeDomain.mem_nhds hp] with z hz
    simp only [R, Function.comp_apply, archTube, cubeTurn_cubeTurn,
      injOn_cupTube.leftInvOn_invFunOn hz]
  have hv : ∀ v, fderiv ℝ R (archTube p) (fderiv ℝ archTube p v) = toThrough v := fun v => by
    have h := fderiv_comp p (hR.differentiableAt (by simp))
      (contDiff_archTube.differentiable (by simp) p)
    rw [hd.fderiv_eq, toThrough.fderiv] at h
    exact (congrArg (fun L => L v) h).symm
  have hmap := det3_map (fderiv ℝ R (archTube p)) (fderiv ℝ archTube p (1, 0, 0))
    (fderiv ℝ archTube p (0, 1, 0)) (fderiv ℝ archTube p (0, 0, 1))
  rw [hv, hv, hv] at hmap
  have hl : 0 < det3 (toThrough (1, 0, 0)) (toThrough (0, 1, 0)) (toThrough (0, 0, 1)) := by
    simp [toThrough_apply, det3]
  rw [hmap] at hl
  have hpos := (mul_pos_iff_of_pos_right (det3_fderiv_archTube_pos hp)).1 hl
  have h := det_spaceCoord_eq_det3 fun i =>
    fderiv ℝ R (archTube p) ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2] at h
  refine lt_of_lt_of_eq hpos (h.symm.trans (congrArg (Module.Basis.ofEquivFun spaceCoord).det ?_))
  funext i
  rw [mfderiv_eq_fderiv]
  rfl

theorem injOn_archChart (hq : IsProjection e q) : InjOn (archChart e q) archNhd := by
  intro x hx y hy h
  obtain ⟨p, hp, rfl⟩ := exists_archTube hx
  obtain ⟨p', hp', rfl⟩ := exists_archTube hy
  rw [archChart_archTube e q hp, archChart_archTube e q hp'] at h
  rw [injOn_tubePoint e q hq hp hp' h]

theorem discPoint_zero (b : Bool) : discPoint b 0 = pole b := by
  cases b <;> simp [discPoint, pole, side]

theorem hasDerivAt_discPoint_line (b : Bool) :
    HasDerivAt (fun y => discPoint b (planeEuclid (0, y))) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 0 := by
  have e : (fun y => discPoint b (planeEuclid (0, y))) =
      fun y : ℝ => ((0 : ℝ), y, side b * Real.sqrt (1 - y ^ 2)) := by
    funext y
    simp [discPoint, CGP.norm_planeEuclid_sq]
  rw [e]
  refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk ?_)
  simpa using ((((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).sqrt (by simp)).const_mul (side b)

/-- Along the arch the drawing map runs along the vertical over the centre, and the framing of
the tube becomes that of the marked point. -/
theorem mfderiv_tubePoint_axis (hq : IsProjection e q) {b : Bool} {u : ℝ} (hu : 0 < side b * u)
    (hu' : side b * u < 1) :
    let j : ℝ → (archSurface c).surface.carrier → W.carrier :=
      fun t x => q (projIcc (0 : ℝ) 1 zero_le_one t, x)
    tubePoint q (u, 0, 0) = j (1 - side b * u) (archMark c b).pt ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePoint q) (u, 0, 0) (1, 0, 0) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      -side b • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => j t (archMark c b).pt)
        (1 - side b * u) 1 : EuclideanSpace ℝ (Fin (2 + 1))) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePoint q) (u, 0, 0) (0, 1, 0) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j (1 - side b * u)) (archMark c b).pt (archMark c b).vec := by
  intro j
  set t := 1 - side b * u with hts
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmem : ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ tubeDomain := axis_mem (by
    rw [← abs_side_mul b, abs_of_pos hu]; exact hu')
  have hside : ∀ v : ℝ, 0 < side b * v → sideOf v = b := fun v hv => by
    cases b <;> simp [side] at hv <;> simp [sideOf, hv, hv.le]
  have hval : tubePoint q (u, 0, 0) = j t (archMark c b).pt := by
    simp [tubePoint, hside u hu, topHeight, hts, j, Prod.mk_zero_zero, discPoint_zero, archMark]
  have hsm : ∀ x, ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q
      (projIcc (0 : ℝ) 1 zero_le_one t, x) := fun x => hq.smooth _ fun h => by
    have h1 : ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = 1 := h.1
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at h1
    exact ht.2.ne h1
  have hproj : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) t :=
    contMDiffOn_projIcc.contMDiffAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have htube : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePoint q) (u, 0, 0) := by
    refine MDifferentiableAt.congr_of_eventuallyEq
      ((((contMDiffAt_archChart e q hq hmem).1).comp _
        contDiff_archTube.contMDiff.contMDiffAt).mdifferentiableAt (by simp)) ?_
    filter_upwards [isOpen_tubeDomain.mem_nhds hmem] with z hz
    exact (archChart_archTube e q hz).symm
  refine ⟨hval, ?_, ?_⟩
  · have hvert : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => j s (archMark c b).pt) t :=
      ((hsm _).mdifferentiableAt (by simp)).comp t
        ((hproj.mdifferentiableAt (by simp)).prodMk mdifferentiableAt_const)
    have hline : HasFDerivAt (fun v : ℝ => ((v, 0, 0) : ℝ × ℝ × ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)) u :=
      (hasFDerivAt_id u).prodMk (hasFDerivAt_const _ _)
    have h1 := mfderiv_comp_apply u htube hline.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv, hline.fderiv] at h1
    have haff : HasFDerivAt (fun v : ℝ => 1 - side b * v)
        (-(side b • ContinuousLinearMap.id ℝ ℝ)) u :=
      ((hasFDerivAt_id u).const_mul (side b)).const_sub 1
    have h2 := mfderiv_comp_apply u (g := fun s => j s (archMark c b).pt) (f := fun v =>
      1 - side b * v) hvert haff.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv, haff.fderiv] at h2
    have hev : (tubePoint q ∘ fun v : ℝ => ((v, 0, 0) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 u]
        (fun s => j s (archMark c b).pt) ∘ fun v => 1 - side b * v := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds
        (show 0 < side b * u from hu)] with v hv
      simp [tubePoint, hside v hv, topHeight, j, Prod.mk_zero_zero, discPoint_zero, archMark]
    rw [hev.mfderiv_eq] at h1
    refine Eq.trans (congrArg _ ?_) ((h1.symm.trans h2).trans ((congrArg _ ?_).trans
      (map_smul _ (-side b) (1 : ℝ))))
    · show ((1, 0, 0) : ℝ × ℝ × ℝ) = ((ContinuousLinearMap.id ℝ ℝ).prod 0) (1 : ℝ)
      simp [Prod.mk_zero_zero]
    · show (-(side b • ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) = -side b • (1 : ℝ)
      simp
  · let γ : ℝ × ℝ × ℝ → (archSurface c).surface.carrier := archCap b
    have hcap : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) γ (pole b) :=
      (contMDiffAt_archCap b (sqLength_pos_of_mem_roundSphere
        (pole_mem_roundSphere b))).mdifferentiableAt (by simp)
    have hdisc := hasDerivAt_discPoint_line b
    have h0 : discPoint b (planeEuclid (0, 0)) = pole b := by
      simp [Prod.mk_zero_zero, discPoint_zero]
    have hjt : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) (archMark c b).pt :=
      ((hsm _).mdifferentiableAt (by simp)).comp _
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hline : HasFDerivAt (fun v : ℝ => ((u, v, 0) : ℝ × ℝ × ℝ))
        ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) 0 :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const _ _))
    have h1 := mfderiv_comp_apply (0 : ℝ) htube hline.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv, hline.fderiv] at h1
    have hev : (tubePoint q ∘ fun v : ℝ => ((u, v, 0) : ℝ × ℝ × ℝ)) =
        (j t ∘ γ) ∘ fun y => discPoint b (planeEuclid (0, y)) := by
      funext v
      simp [tubePoint, hside u hu, topHeight, hts, j, γ]
      rfl
    rw [hev, mfderiv_comp_apply_of_eq (g := j t ∘ archCap b) _ (hjt.comp (pole b) hcap)
      hdisc.differentiableAt.mdifferentiableAt h0 (1 : ℝ), mfderiv_eq_fderiv] at h1
    refine Eq.trans (congrArg _ ?_) (h1.symm.trans ?_)
    · show ((0, 1, 0) : ℝ × ℝ × ℝ) = _
      rfl
    · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j t ∘ γ) (pole b)
        (fderiv ℝ (fun y => discPoint b (planeEuclid (0, y))) 0 1) = _
      rw [hdisc.hasFDerivAt.fderiv]
      refine Eq.trans ?_ (mfderiv_comp_apply (pole b) hjt hcap _)
      simp

theorem mfderiv_archChart_band (hq : IsProjection e q) (r : Fin 2) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (a b : ℝ) :
    let j : ℝ → (archSurface c).surface.carrier → W.carrier :=
      fun t x => q (projIcc (0 : ℝ) 1 zero_le_one t, x)
    archChart e q (archBand r s) = j (3 / 4 * (1 - s)) (archMark c (decide (r = 0))).pt ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) (archBand r s)
        (a • deriv (archBand r) s + b • ((0, 1, 0) : ℝ × ℝ × ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
      (-(3 / 4) * a) • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun t => j t (archMark c (decide (r = 0))).pt) (3 / 4 * (1 - s)) 1 :
            EuclideanSpace ℝ (Fin (2 + 1))) +
        b • (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j (3 / 4 * (1 - s))) (archMark c (decide (r = 0))).pt
          (archMark c (decide (r = 0))).vec : EuclideanSpace ℝ (Fin (2 + 1))) := by
  intro j
  have hmem := param_mem r hs
  have hu : side (decide (r = 0)) * param r s = 1 / 4 + 3 / 4 * s := by
    rw [param, ← side_decide, side_mul_side_mul]
  obtain ⟨hv, h1, h2⟩ := mfderiv_tubePoint_axis e q hq (b := decide (r = 0)) (u := param r s)
    (by rw [hu]; linarith [hs.1]) (by rw [hu]; linarith [hs.2])
  rw [hu, show 1 - (1 / 4 + 3 / 4 * s) = 3 / 4 * (1 - s) by ring] at hv h1 h2
  have key : ∀ w : ℝ × ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q)
      (archBand r s) (fderiv ℝ archTube (param r s, 0, 0) w) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePoint q) (param r s, 0, 0) w := fun w => by
    have hev : archChart e q ∘ archTube =ᶠ[𝓝 (param r s, 0, 0)] tubePoint q := by
      filter_upwards [isOpen_tubeDomain.mem_nhds hmem] with z hz
      exact archChart_archTube e q hz
    rw [← hev.mfderiv_eq, archBand_eq]
    refine (Eq.trans ?_ (mfderiv_comp_apply _
      ((contMDiffAt_archChart e q hq hmem).1.mdifferentiableAt (by simp))
      (contDiff_archTube.differentiable (by simp) _).mdifferentiableAt w).symm)
    rw [mfderiv_eq_fderiv]
    rfl
  have dd : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) (archBand r s)
        (deriv (archBand r) s) : EuclideanSpace ℝ (Fin (2 + 1))) =
      (-(3 / 4) : ℝ) • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun t => j t (archMark c (decide (r = 0))).pt) (3 / 4 * (1 - s)) 1 :
          EuclideanSpace ℝ (Fin (2 + 1))) := by
    refine (congrArg _ (hasDerivAt_archBand r s).deriv).trans ((map_smul _ _ _).trans ?_)
    refine (congrArg ((ribbonSign r * (3 / 4)) • ·) ((key (1, 0, 0)).trans h1)).trans ?_
    refine (smul_smul _ _ _).trans (congrArg (· • _) ?_)
    rw [side_decide]
    rcases ribbonSign_cases r with h | h <;> rw [h] <;> norm_num
  have de : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) (archBand r s)
        (0, 1, 0) : EuclideanSpace ℝ (Fin (2 + 1))) =
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j (3 / 4 * (1 - s))) (archMark c (decide (r = 0))).pt
        (archMark c (decide (r = 0))).vec : EuclideanSpace ℝ (Fin (2 + 1))) :=
    ((congrArg _ (fderiv_archTube_two (param r s, 0, 0)).symm).trans (key _)).trans h2
  refine ⟨(congrArg _ (archBand_eq r s)).trans ((archChart_archTube e q hmem).trans hv), ?_⟩
  refine ((map_add _ _ _).trans (congrArg₂ (· + ·) ((map_smul _ a _).trans (congrArg (a • ·) dd))
    ((map_smul _ b _).trans (congrArg (b • ·) de)))).trans ?_
  rw [show (-(3 / 4) * a : ℝ) = a * -(3 / 4) by ring, ← smul_smul]
  rfl

theorem tendsto_depth : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
    ContinuousOn (fun d => 1 / 2 - shift (ε * (1 - collarProfile d)) ^ 2 / 2) (Ioo 0 (1 / 10)) ∧
      Tendsto (fun d => 1 / 2 - shift (ε * (1 - collarProfile d)) ^ 2 / 2) (𝓝[>] 0)
        (𝓝 (level false)) := by
  intro ε hε
  have hs : Continuous fun t => 1 / 2 - shift (ε * (1 - t)) ^ 2 / 2 :=
    continuous_const.sub (((contDiff_shift.continuous.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).pow 2).div_const 2)
  refine ⟨hs.comp_continuousOn (contDiffOn_collarProfile.continuousOn.mono fun d hd =>
    show -(1 / 2 : ℝ) < d by linarith [hd.1]), ?_⟩
  have h := (hs.continuousAt.comp (contDiffOn_collarProfile.continuousOn.continuousAt
    (Ioi_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)))).tendsto
  simp only [Function.comp_apply, collarProfile_zero] at h
  rw [show 1 / 2 - shift (ε * (1 - 0)) ^ 2 / 2 = level false by
    rcases hε with rfl | rfl <;> norm_num [shift, level]] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem isProductEnd_archMark (hq : IsProjection e q) (r : Fin 2) :
    IsProductEnd W.inCollar archNhd (archChart e q) false (footPoint (bandColour c) r)
      (archMark c (decide (r = 0))) := by
  obtain ⟨ε, hεr⟩ : ∃ ε, ribbonSign r = ε := ⟨_, rfl⟩
  have hε : ε = 1 ∨ ε = -1 := hεr ▸ ribbonSign_cases r
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hb : side (decide (r = 0)) = ε := (side_decide r).trans hεr
  set b := decide (r = 0)
  set x₀ : ℝ := 1 / 2 + ε / 4 with hx
  set g : ℝ × ℝ → (archSurface c).surface.carrier :=
    fun z => archCap b (discPoint b (planeEuclid (ε * (z.1 - x₀), z.2 - 1 / 2)))
  have ha : (footPoint (bandColour c) r).1 = (x₀, 1 / 2) := by simp [footPoint, hεr, hx]
  obtain ⟨hk, hk0⟩ := tendsto_depth ε hε
  have hg0 : g (x₀, 1 / 2) = (archMark c b).pt := by
    simp [g, Prod.mk_zero_zero, discPoint_zero, archMark]
    rfl
  refine ⟨rfl, rfl, g, fun d => 1 / 2 - shift (ε * (1 - collarProfile d)) ^ 2 / 2,
    {z | (z.2 - 1 / 2) ^ 2 + (z.1 - x₀) ^ 2 < (1 / 8) ^ 2}, 1 / 10,
    isOpen_lt (by fun_prop) continuous_const, ha ▸ by simp, by norm_num, hk, ?_, hk0, ?_, ?_, ?_⟩
  · rintro d ⟨h0, h1⟩
    have h2 := collarProfile_nonneg h0.le
    have h3 := collarProfile_lt_half h0.le
    have hd : |ε * (1 - collarProfile d)| < 1 := by
      have hpos : 0 < collarProfile d := by unfold collarProfile; positivity
      rcases hε with rfl | rfl <;> simp <;> rw [abs_lt] <;> constructor <;> linarith
    obtain ⟨a1, a2⟩ := abs_lt.1 (abs_shift_lt hd)
    constructor <;> nlinarith
  · rw [ha]
    exact hg0
  · rw [ha]
    have hd := hasDerivAt_discPoint_line b
    set f : ℝ × ℝ → ℝ × ℝ × ℝ :=
      fun z => discPoint b (planeEuclid (ε * (z.1 - x₀), z.2 - 1 / 2)) with hf
    have hf0 : f (x₀, 1 / 2) = pole b := by simp [hf, Prod.mk_zero_zero, discPoint_zero]
    have hfd : DifferentiableAt ℝ f (x₀, 1 / 2) := by
      have h1 : DifferentiableAt ℝ
          (fun z : ℝ × ℝ => planeEuclid (ε * (z.1 - x₀), z.2 - 1 / 2)) (x₀, 1 / 2) :=
        (planeEuclid.differentiable _).comp _ (by fun_prop)
      refine ((contMDiffAt_discPoint b (v := planeEuclid (ε * (x₀ - x₀), 1 / 2 - 1 / 2))
        (by simp [Prod.mk_zero_zero])).contDiffAt.differentiableAt (by simp)).comp (x₀, 1 / 2) h1
    have hdv : fderiv ℝ f (x₀, 1 / 2) (0, 1) = (0, 1, 0) := by
      have hc : HasDerivAt (fun y : ℝ => ((x₀, 1 / 2 + y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) x₀).prodMk
          ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2))
      refine (hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)).unique
        (hd.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
      simp [hf]
    have hcap : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (archCap b) (f (x₀, 1 / 2)) :=
      hf0 ▸ (contMDiffAt_archCap b (sqLength_pos_of_mem_roundSphere
        (pole_mem_roundSphere b))).mdifferentiableAt (by simp)
    refine (mfderiv_comp_apply _ hcap hfd.mdifferentiableAt _).trans ?_
    rw [mfderiv_eq_fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (archCap b) (f (x₀, 1 / 2))
      (fderiv ℝ f (x₀, 1 / 2) (0, 1)) = _
    rw [hdv, hf0]
    rfl
  · rintro z hz d ⟨hd0, hd1⟩
    have hz' : (z.2 - 1 / 2) ^ 2 + (z.1 - x₀) ^ 2 < (1 / 8) ^ 2 := hz
    set t := collarProfile d with ht
    have ht0 : 0 < t := by rw [ht]; unfold collarProfile; positivity
    have ht1 : t < 1 / 10 := by
      rw [ht]
      unfold collarProfile
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have h1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have habs : |ε * (1 - t)| = 1 - t := by
      rw [abs_mul, h1, one_mul, abs_of_pos]; linarith
    have hdom : ((ε * (1 - t), z.2 - 1 / 2, ε * (z.1 - x₀)) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
      refine ⟨?_, ?_⟩
      · show |ε * (1 - t)| < 1
        rw [habs]
        linarith
      · show (z.2 - 1 / 2) ^ 2 + (ε * (z.1 - x₀)) ^ 2 < (1 / 8) ^ 2
        rw [mul_pow, hε2, one_mul]
        exact hz'
    obtain ⟨hs1, hs2⟩ := le_abs_shift (u := ε * (1 - t)) (by rw [habs]; linarith)
      (by rw [habs]; linarith)
    have hside : bendSide (shift (ε * (1 - t))) = ε := by
      rcases hε with rfl | rfl
      · have hp := hs2.2 (by linarith)
        rw [bendSide_of_ge (by rwa [abs_of_pos hp] at hs1)]
      · have hn : ¬ 0 < shift (-1 * (1 - t)) := fun hc => by linarith [hs2.1 hc]
        rw [bendSide_of_le (by rw [abs_of_nonpos (not_lt.1 hn)] at hs1; linarith)]
    have hcube : archTube (ε * (1 - t), z.2 - 1 / 2, ε * (z.1 - x₀)) =
        (z.1, z.2, 1 / 2 - shift (ε * (1 - t)) ^ 2 / 2) := by
      simp only [archTube, cubeTurn, cupTube, cubeTube, hside, bendCap_of_le_abs hs1,
        Prod.mk.injEq]
      refine ⟨?_, by ring, by ring⟩
      rcases hε with rfl | rfl <;> simp [hx] <;> ring
    have hsd : sideOf (ε * (1 - t)) = b := by
      rw [← hb]
      cases b <;> simp [sideOf, side] <;> linarith
    refine ⟨hcube ▸ archTube_mem_archNhd hdom, ?_⟩
    rw [← hcube, archChart_archTube e q hdom, hq.inCollar, cylinderInCollar,
      Manifold.halfLineCoord_mk_of_nonneg hd0.le]
    simp only [tubePoint, hsd, hb, topHeight]
    rw [show 1 - ε * (ε * (1 - t)) = t by rw [← mul_assoc, ← sq, hε2]; ring]

/-- The graph: the arch with its coupon. -/
def archCobordismGraph (hq : IsProjection e q) :
    CobordismGraph (S := archSurface c) (S' := (archTarget : DecoratedSurface C)) W where
  bottom := footPoints (bandColour c)
  top := Boundary.empty
  diagram := archDiagram (bandColour c) e
  nhd := archNhd
  chart _ := archChart e q
  isOpen_nhd := isOpen_archNhd
  support_subset_nhd := by
    rintro p ⟨hp, hcube⟩
    rcases hp with hp | hp
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      change Fin 2 at r
      refine archTube_mem_archNhd (param_mem r ⟨hs.1, lt_of_le_of_ne hs.2 ?_⟩)
      rintro rfl
      have h1 : 0 < (archBand r 1).2.2 := hcube.2.1
      rw [archBand_one] at h1
      exact lt_irrefl _ h1
    · obtain ⟨_, z, hz, rfl⟩ := mem_iUnion.1 hp
      exact archTube_mem_archNhd (archSquare_mem hz)
  contMDiffOn_chart _ x hx := by
    obtain ⟨p, hp, rfl⟩ := exists_archTube hx
    exact (contMDiffAt_archChart e q hq hp).1.contMDiffWithinAt
  injOn_chart _ := injOn_archChart e q hq
  preservesAt_chart _ x hx := by
    obtain ⟨p, hp, rfl⟩ := exists_archTube hx
    exact (contMDiffAt_archChart e q hq hp).2
  bottom_end := by
    rintro _ ⟨r, rfl⟩
    exact ⟨_, mem_range_self _, ⟨_, archTube_mem_archNhd
      (param_mem r (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp))⟩, isProductEnd_archMark e q hq r⟩
  marks_bottom := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨r, rfl⟩ := exists_decide_eq b
    exact ⟨footPoint (bandColour c) r, mem_range_self r, ⟨_, archTube_mem_archNhd
      (param_mem r (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp))⟩, isProductEnd_archMark e q hq r⟩
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := (Set.notMem_empty p hp).elim

theorem archNhd_nonempty : archNhd.Nonempty :=
  ⟨_, archTube_mem_archNhd (param_mem 0 (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp))⟩

theorem ribbon_figure (hq : IsProjection e q) :
    (archCobordismGraph e q hq).figure.1 =
      {z ∈ (verticalFigure (archSurface c) fun t x => q (projIcc (0 : ℝ) 1 zero_le_one t, x)).1 |
        ∀ a, z.1 = q a → a ∈ (archPairs c e).ribbonRange} := by
  have hfig : (archCobordismGraph e q hq).figure.1 =
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (⟨archChart e q z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) z.1 z.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) z.1 z.2.2.1, z.2.2.2⟩ :
          Σ w : W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)) ''
        {z ∈ (archDiagram (bandColour c) e).figure.1 | z.1 ∈ openCube} :=
    congrArg Prod.fst (iSup_pos archNhd_nonempty)
  have hunique : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ∀ x a,
      q (projIcc (0 : ℝ) 1 zero_le_one t, x) = q a →
      a = (projIcc (0 : ℝ) 1 zero_le_one t, x) := fun {t} ht x a h => by
    rcases (hq.eq_iff _ _).1 h with h | ⟨h1, -⟩
    · exact h.symm
    · rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at h1
      exact absurd h1 ht.2.ne
  rw [hfig]
  ext z
  constructor
  · rintro ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, x, rfl⟩, hin⟩, rfl⟩
    change Fin 2 at r
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 fun h => by
      have h1 : 0 < (archBand r s).2.2 := hin.2.1
      rw [h, archBand_one] at h1
      exact lt_irrefl _ h1⟩
    have ht : 3 / 4 * (1 - s) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    obtain ⟨hv, hτ⟩ := mfderiv_archChart_band e q hq r hs' (a * outward true) 0
    obtain ⟨-, hn⟩ := mfderiv_archChart_band e q hq r hs' x b
    refine ⟨⟨archMark c (decide (r = 0)), mem_range_self _, _, ht, 3 / 4 * a, by positivity,
      b, hb, -(3 / 4) * x, ?_⟩, fun w hw h34 => ?_⟩
    · refine Sigma.ext hv (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · refine Eq.trans ?_ (hτ.trans ?_)
        · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) (archBand r s)
            ((a * outward true) • deriv (archBand r) s) = _
          rw [zero_smul, add_zero]
        · refine (congrArg₂ (· + ·) (congrArg (· • _) ?_) (zero_smul ℝ _)).trans (add_zero _)
          simp [outward, archMark]
      · refine Eq.trans ?_ (hn.trans (add_comm _ _))
        show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) (archBand r s)
          (b • ((0, 1, 0) : ℝ × ℝ × ℝ) + x • deriv (archBand r) s) = _
        exact congrArg _ (add_comm _ _)
    · rw [hunique ht _ w (hv.symm.trans hw)] at h34
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at h34
      exact absurd h34 (not_lt.2 (by show 3 / 4 * (1 - s) ≤ 3 / 4; linarith [hs'.1]))
  · rintro ⟨⟨_, ⟨bb, rfl⟩, t, ht, a, ha, b, hb, x, rfl⟩, hrange⟩
    obtain ⟨r, rfl⟩ := exists_decide_eq bb
    have h34 : t ≤ 3 / 4 := by
      by_contra hc
      refine hrange (projIcc (0 : ℝ) 1 zero_le_one t, (archMark c (decide (r = 0))).pt) rfl ?_ ?_
      · rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
        exact not_le.1 hc
      · exact ⟨((0 : Fin 1), decide (r = 0)), rfl⟩
    set s := 1 - 4 / 3 * t with hsdef
    have hs : s ∈ Ico (0 : ℝ) 1 :=
      ⟨by rw [hsdef]; linarith, by rw [hsdef]; linarith [ht.1]⟩
    have hts : 3 / 4 * (1 - s) = t := by rw [hsdef]; ring
    obtain ⟨hv, hτ⟩ := mfderiv_archChart_band e q hq r hs (4 / 3 * a * outward true) 0
    obtain ⟨-, hn⟩ := mfderiv_archChart_band e q hq r hs (-(4 / 3) * x) b
    rw [hts] at hv hτ hn
    refine ⟨(archBand r s, (4 / 3 * a * outward true) • deriv (archBand r) s,
      b • ((0, 1, 0) : ℝ × ℝ × ℝ) + (-(4 / 3) * x) • deriv (archBand r) s, bandColour c r),
      ⟨⟨r, s, ⟨hs.1, hs.2.le⟩, 4 / 3 * a, by positivity, b, hb, -(4 / 3) * x, rfl⟩,
        cubeTurn_mem_openCube (band_mem_openCube r hs)⟩, ?_⟩
    refine Sigma.ext hv (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · refine Eq.trans ?_ (hτ.trans ?_)
      · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) (archBand r s)
          ((4 / 3 * a * outward true) • deriv (archBand r) s) = _
        rw [zero_smul, add_zero]
      · refine (congrArg₂ (· + ·) (congrArg (· • _) ?_) (zero_smul ℝ _)).trans (add_zero _)
        simp [outward, archMark]
        ring
    · refine Eq.trans ?_ (hn.trans ?_)
      · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (archChart e q) (archBand r s)
          (b • ((0, 1, 0) : ℝ × ℝ × ℝ) + (-(4 / 3) * x) • deriv (archBand r) s) = _
        exact congrArg _ (add_comm _ _)
      · rw [show -(3 / 4) * (-(4 / 3) * x) = x by ring]
        exact add_comm _ _

theorem coupon_figure (hq : IsProjection e q) :
    (archCobordismGraph e q hq).figure.2 =
      {w | ∃ i, w.2 = Arrow.mk ((archPairs c e).coupon i) ∧
        IsSameCoupon ((archPairs c e).couponSquare q (1 / 16) i) w.1} := by
  have hfig : (archCobordismGraph e q hq).figure.2 =
      {w | ∃ w₀ ∈ (archDiagram (bandColour c) e).figure.2, w.2 = w₀.2 ∧
        IsSameCoupon (archChart e q ∘ w₀.1) w.1} :=
    congrArg Prod.snd (iSup_pos archNhd_nonempty)
  have hsq : ∀ i, archChart e q ∘ unitSquare.domRestrict archSquare =
      (archPairs c e).couponSquare q (1 / 16) i := fun i => funext fun z => by
    obtain ⟨z, hz⟩ := z
    obtain ⟨hu, hw⟩ := archSquare_bounds hz
    show archChart e q (archSquare z) = _
    rw [archSquare, archChart_archTube e q (archSquare_mem hz)]
    have hdisc : ∀ b (x : ℝ), discPoint b (planeEuclid (x, 0)) =
        (x, 0, side b * Real.sqrt (1 - x ^ 2)) := fun b x => by
      simp [discPoint, CGP.norm_planeEuclid_sq]
    rcases lt_trichotomy z.2 (1 / 2) with h | h | h
    · have hs : sideOf (z.2 / 2 - 1 / 4) = false := decide_eq_false (by linarith)
      simp only [tubePoint, ArcPairs.couponSquare, if_pos h.le, hs, topHeight]
      rw [hdisc]
      simp only [side, Bool.false_eq_true, if_false, neg_mul, one_mul, sub_neg_eq_add]
      rw [show (1 : ℝ) + (z.2 / 2 - 1 / 4) = 3 / 4 + z.2 / 2 by ring]
      rfl
    · have hs : sideOf (z.2 / 2 - 1 / 4) = true := decide_eq_true (by linarith)
      simp only [tubePoint, ArcPairs.couponSquare, if_pos h.le, hs]
      refine (hq.eq_iff _ _).2 (Or.inr ⟨?_, ?_, i,
        discPoint true (planeEuclid (1 / 16 * (z.1 - 1 / 2), 0)),
        discPoint_mem true ?_, Or.inl ⟨?_, ?_⟩⟩)
      · simp [h, topHeight]; norm_num
      · simp [h]; norm_num
      · rw [← sq_le_one_iff₀ (norm_nonneg _), CGP.norm_planeEuclid_sq]
        simp only
        nlinarith [abs_le.1 hw]
      · simp only [hdisc]
        rfl
      · simp only [hdisc]
        simp [side, flipZ]
    · have hs : sideOf (z.2 / 2 - 1 / 4) = true := decide_eq_true (by linarith)
      simp only [tubePoint, ArcPairs.couponSquare, if_neg (not_le.2 h), hs, topHeight]
      rw [hdisc]
      simp only [side, if_true, one_mul]
      rw [show (1 : ℝ) - (z.2 / 2 - 1 / 4) = 1 - (z.2 - 1 / 2) / 2 by ring]
      rfl
  rw [hfig]
  ext w
  constructor
  · rintro ⟨_, ⟨_, rfl⟩, hw, hs⟩
    exact ⟨⟨0, Nat.one_pos⟩, hw, hsq ⟨0, Nat.one_pos⟩ ▸ hs⟩
  · rintro ⟨i, hw, hs⟩
    exact ⟨_, ⟨(0 : Fin 1), rfl⟩, hw, (hsq i).symm ▸ hs⟩

omit q in
/-- **A gluing cobordism with a pair**: two spheres with one pair of caps close to one sphere by a
cobordism with an arch and a coupon. -/
theorem exists_isFoldedCobordism_archPairs :
    ∃ N : DecoratedCobordism (archSurface c) (archTarget : DecoratedSurface C),
      IsFoldedCobordism (T := (archTarget : DecoratedSurface C)) (archPairs c e) archGlue N := by
  obtain ⟨W, q, hcont, hsurj, heq, hin, hout, hsm, hthr, -⟩ :=
    (isFolded_archGlue e).exists_bordism
  have hq : IsProjection e q :=
    ⟨heq, hin, fun a ha => (hsm a ha).1, fun p hp => hthr ⟨0, Nat.one_pos⟩ p hp⟩
  refine ⟨⟨W, archCobordismGraph e q hq, 0⟩, rfl, q, hcont, hsurj, heq, fun s => ?_, hout,
    (isFolded_archGlue e).surj, hsm, ribbon_figure e q hq, 1 / 16, by norm_num,
    coupon_figure e q hq⟩
  show _ = W.inEnd s
  rw [show W.inEnd s = W.inCollar (Manifold.halfLineMk 0, s) from rfl, hin, cylinderInCollar,
    Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]
  exact congrArg q (Prod.ext (Subtype.ext (by simp)) rfl)

end DefectTQFT.ArchExample

end
