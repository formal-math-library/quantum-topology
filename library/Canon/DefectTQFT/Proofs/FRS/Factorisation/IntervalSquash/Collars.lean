/-
Connecting manifolds of a sheet and of the sheet cut along an interval with matched collars.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Filling
import Canon.DefectTQFT.Proofs.FRS.Filling.Adapted
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Collar

/-!
# Matched connecting manifolds for the interval

For collars of a world sheet and of the sheet cut along an interval which correspond through the
rest near the old boundary insertions, the collar of the cut sheet running radially from the new
ones, connecting manifolds of the doubles may be chosen with outgoing collars adapted to the two
collars at one speed, that of the cut sheet vertical over the middle parts of the caps, which
correspond near the marks through the squash.

## Main results

* `DefectTQFT.FRS.IntervalCut.IsSquashData.exists_matched_fillings`: the pair of connecting
  manifolds.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB Manifold
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f r M N U U' ψ ψ'} {D : Double X} {D' : Double Y.sheet} {c : ℝ}
  {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ} {m : X.carrier → ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e : U ≅ U'ᘁ} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

namespace IntervalCut

variable (Y) in
/-- The part of the half-disc of the side `b` over `side b * z ≥ 1/8`. -/
def capTop (b : Bool) : Set Y.sheet.carrier :=
  (Y.cap b ∘ flatCoord) '' heightPart {z | 1 / 8 ≤ side b * z}

omit [RightRigidCategory C] in
/-- The rest misses the upper parts of the half-discs. -/
theorem rest_notMem_capTop (hr : 0 < r) {x : X.carrier} (hx : x ∉ f '' chord) (b : Bool) :
    Y.rest x ∉ Y.capTop b := by
  rintro ⟨y, hy, e⟩
  have hy' : 1 / 8 ≤ side b * (flatCoord y).2 := hy
  obtain ⟨hneg, -⟩ := (Y.overlap x hx b _
    ⟨flatCoord_mem y, show -r < side b * (flatCoord y).2 by linarith⟩).1 e.symm
  linarith

omit [RightRigidCategory C] in
/-- The upper parts of the two half-discs are disjoint. -/
theorem capTop_disjoint (hr : 0 < r) {s : Y.sheet.carrier} {b b' : Bool} (h : s ∈ Y.capTop b)
    (h' : s ∈ Y.capTop b') : b = b' :=
  Y.eq_of_mem_image_cap (image_mono (fun y hy => show -r < side b * (flatCoord y).2 by
      linarith [show 1 / 8 ≤ side b * (flatCoord y).2 from hy]) h)
    (image_mono (fun y hy => show -r < side b' * (flatCoord y).2 by
      linarith [show 1 / 8 ≤ side b' * (flatCoord y).2 from hy]) h')

namespace IsSquashData

variable (hd : Y.IsSquashData D.height D'.height c S κ κ' m)

include hd

/-- A point of the double of the cut sheet over a point of the rest is that of the given height. -/
theorem incl_eq_of_glue (hH : Y.IsFoldedData θ e D D' P glue) {s : D'.surface.surface.carrier}
    (hs : s ∉ P.openCaps) {x : X.carrier} (hx : x ∉ f '' chord) {τ : ℝ}
    (hτ : τ ^ 2 ≤ D'.height (Y.rest x))
    (he : Y.squashRegion S κ κ' m (Y.rest x, τ) = D.incl (glue s)) :
    D'.incl s = (Y.rest x, τ) := by
  have key : ∀ b, ∀ p ∈ hemisphere b,
      (Y.rest x, τ) ≠ lensPoint (Y.cap b ∘ flatCoord) (κ' b) p := by
    intro b p hp hpe
    have hmem := (hd.lensPoint_hemisphere hp).1
    have h1 : Y.rest x = Y.cap b (p.1, p.2.2) := (congrArg Prod.fst hpe).trans
      (congrArg (Y.cap b) (flatCoord_flatPt (mem_disc_of_mem_ballPart hmem)))
    obtain ⟨hneg, -⟩ := (Y.overlap x hx b _ ⟨mem_disc_of_mem_ballPart hmem, hmem.2⟩).1 h1
    linarith [show 0 ≤ side b * p.2.2 from hp.2]
  rcases (hd.squashRegion_eq_iff (D'.incl_level s).le hτ).1
    ((hd.squashRegion_incl hH hs).trans he.symm) with h | ⟨p, hp, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact h
  · refine absurd h (key false _ ⟨?_, by simpa [flipZ] using hp.2⟩)
    show p.1 ^ 2 + p.2.1 ^ 2 + (-p.2.2) ^ 2 = 1
    rw [neg_sq]
    exact hp.1
  · exact absurd h (key true p hp)

omit [RightRigidCategory C] in
/-- At a new insertion a cap-vertical collar runs straight towards the middle of the half-disc
and pushes vectors along the fibres to positive multiples. -/
theorem collarLine_at_pole
    {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
    {j' : W'.carrier → Y.sheet.carrier × ℝ} (hW' : D'.IsConnectingManifold W' j') {ν δ : ℝ}
    (hvert : Y.IsCapVertical κ' W' j' ν δ) (hν : 0 < ν) {σ : ℝ} (hσ : σ ∈ Icc 0 δ)
    (hνσ : ν * σ < 1) {b : Bool} {p : MarkedPoint C D'.surface.surface}
    (hp : D'.incl p.pt = (Y.cap b (0, side b), 0)) :
    j' (W'.outCollar (halfLineMk σ, p.pt)) = (Y.cap b (0, side b * (1 - ν * σ)), 0) ∧
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D'.incl z).1) p.pt p.vec = 0 →
        ∃ a > (0 : ℝ),
          pushedVec W' j' p σ = (0, a * rateAlong (fun z => (D'.incl z).2) p.pt p.vec)) := by
  have hs2 : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
  have hr := hd.collar.width.1
  have hR0 : chordRadius 0 0 = 1 := by simp [chordRadius]
  set G := Y.cap b ∘ flatCoord with hG
  set q := lensCoord G (κ' b) (capHeights r b) with hq
  set H := G '' heightPart (capHeights r b) with hH'
  have hdisc : ∀ u : ℝ, |u| ≤ 1 → ((0 : ℝ), side b * u) ∈ FlatDisc.disc := fun u hu => by
    show (0 : ℝ) ^ 2 + (side b * u) ^ 2 ≤ 1
    rw [mul_pow, pow_two (side b), hs2, ← sq_abs u]
    simpa using pow_le_one₀ (n := 2) (abs_nonneg u) hu
  have hJ : ∀ u : ℝ, 0 ≤ u → side b * u ∈ capHeights r b := fun u hu => by
    show -r < side b * (side b * u)
    rw [← _root_.mul_assoc, hs2, _root_.one_mul]
    linarith
  have hone : ((0 : ℝ), side b) ∈ FlatDisc.disc := by simpa using hdisc 1 (by simp)
  have hpole : D'.incl p.pt = lensPoint G (κ' b) (0, 0, side b) := by
    rw [hp]
    simp [lensPoint, hG, flatCoord_flatPt hone]
  have hin : |1 - ν * σ| ≤ 1 :=
    abs_le.2 ⟨by linarith, by linarith [mul_nonneg hν.le hσ.1]⟩
  have hflat : ∀ u ∈ Icc (0 : ℝ) 1,
      flatPt (0, side b * u) ∈ heightPart (capHeights r b) := fun u hu => by
    simp only [heightPart, mem_ofPred_eq, flatCoord_flatPt (hdisc u (abs_le.2 ⟨by linarith [hu.1],
      hu.2⟩))]
    exact hJ u hu.1
  have hflat1 : flatPt (0, side b) ∈ heightPart (capHeights r b) := by
    simpa using hflat 1 (right_mem_Icc.2 zero_le_one)
  have hline : j' (W'.outCollar (halfLineMk σ, p.pt)) =
      (Y.cap b (0, side b * (1 - ν * σ)), 0) := by
    rw [hvert σ hσ b 0 0 (by norm_num) p.pt (by rw [hR0, _root_.mul_one]; exact hpole), hR0]
    simp [lensPoint, flatCoord_flatPt (hdisc _ hin)]
  refine ⟨hline, fun hvec => ?_⟩
  rcases hσ.1.eq_or_lt with rfl | hσpos
  · refine ⟨1, one_pos, ?_⟩
    rw [pushedVec_eq hW', show (fun z => j' (W'.outCollar (halfLineMk 0, z))) = fun z =>
      ((D'.incl z).1, (D'.incl z).2) from funext hW'.outEnd, _root_.one_mul]
    have h1 := ((contMDiff_fst.comp D'.contMDiff_incl).mdifferentiableAt (by simp)
      (x := p.pt)).hasMFDerivAt
    have h2 := ((contMDiff_snd.comp D'.contMDiff_incl).mdifferentiableAt (by simp)
      (x := p.pt)).hasMFDerivAt
    refine (congrArg (fun T => T p.vec) (h1.prodMk h2).mfderiv).trans ?_
    exact Prod.ext hvec rfl
  -- the collar near the pole in ball coordinates
  set v : ℝ × ℝ × ℝ := (0, 0, side b * (ν * σ)) with hv
  set Φ : Y.sheet.carrier × ℝ → Y.sheet.carrier × ℝ := fun w => lensPoint G (κ' b) (q w - v)
    with hΦ
  have hqp : q (D'.incl p.pt) = (0, 0, side b) := by
    rw [hpole]
    exact (hd.cap b).lensCoord_lensPoint hone (by simpa using hJ 1 zero_le_one)
  have hpH : (D'.incl p.pt).1 ∈ H := hpole ▸ mem_image_of_mem G hflat1
  have hform : ∀ᶠ z in 𝓝 p.pt, j' (W'.outCollar (halfLineMk σ, z)) = Φ (D'.incl z) := by
    have hc : ContinuousAt (fun z => q (D'.incl z)) p.pt :=
      ((hd.cap b).contMDiffAt_lensCoord hpH).continuousAt.comp D'.incl.continuous.continuousAt
    have ho : IsOpen {u : ℝ × ℝ × ℝ | u.1 ^ 2 + u.2.1 ^ 2 < 1 / 2 ∧ 0 < side b * u.2.2} :=
      (isOpen_lt (f := fun u : ℝ × ℝ × ℝ => u.1 ^ 2 + u.2.1 ^ 2) (by fun_prop)
        continuous_const).inter (isOpen_lt continuous_const
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
    filter_upwards [(continuous_fst.comp D'.incl.continuous).continuousAt.preimage_mem_nhds
        ((hd.cap b).isOpen_image.mem_nhds hpH), hc.preimage_mem_nhds (ho.mem_nhds (by
      show q (D'.incl p.pt) ∈ {u : ℝ × ℝ × ℝ | _}
      rw [hqp]
      exact ⟨by norm_num, by rw [hs2]; exact one_pos⟩))] with z hz hzo
    obtain ⟨hxy, hpos⟩ := hzo
    obtain ⟨hzp, -, -⟩ := (hd.cap b).lensPoint_lensCoord hz
    have hball := (hd.cap b).regionFun_eq hz
    rw [regionFun, D'.incl_level, sub_self] at hball
    have hsph : (q (D'.incl z)).1 ^ 2 + (q (D'.incl z)).2.1 ^ 2 + (q (D'.incl z)).2.2 ^ 2 = 1 := by
      have := (mul_eq_zero.1 hball.symm).resolve_left
        ((hd.cap b).height _ (invFunOn_mem hz)).1.ne'
      rw [ballDefect] at this
      exact (sub_eq_zero.1 this).symm
    have hR : chordRadius (q (D'.incl z)).1 (q (D'.incl z)).2.1 =
        side b * (q (D'.incl z)).2.2 := by
      rw [chordRadius, show 1 - (q (D'.incl z)).1 ^ 2 - (q (D'.incl z)).2.1 ^ 2 =
        (side b * (q (D'.incl z)).2.2) ^ 2 by
          rw [mul_pow, pow_two (side b), hs2]; linarith, Real.sqrt_sq hpos.le]
    rw [hvert σ hσ b _ _ hxy.le z ?_, hR, hΦ]
    · refine congrArg _ (Prod.ext (sub_zero _).symm (Prod.ext (sub_zero _).symm ?_))
      show side b * (side b * (q (D'.incl z)).2.2 - ν * σ) =
        (q (D'.incl z)).2.2 - side b * (ν * σ)
      rw [mul_sub, ← _root_.mul_assoc, hs2, _root_.one_mul]
    · rw [hR, ← _root_.mul_assoc, hs2, _root_.one_mul]
      exact hzp.symm
  -- along the fibre the map is linear
  have hκ0 := ((hd.cap b).height _ hflat1).1
  have hκσ := ((hd.cap b).height _ (hflat (1 - ν * σ) ⟨by linarith, by
    linarith [mul_nonneg hν.le hσ.1]⟩)).1
  set a : ℝ := Real.sqrt (κ' b (flatPt (0, side b * (1 - ν * σ)))) /
    Real.sqrt (κ' b (flatPt (0, side b))) with ha
  refine ⟨a, div_pos (Real.sqrt_pos.2 hκσ) (Real.sqrt_pos.2 hκ0), ?_⟩
  have hΦs : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
      (D'.incl p.pt) := by
    have hmem : q (D'.incl p.pt) - v ∈ openBallPart (capHeights r b) := by
      rw [hqp, hv]
      refine ⟨?_, ?_⟩
      · show ((0 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 + (side b - side b * (ν * σ)) ^ 2 < 1
        rw [show side b - side b * (ν * σ) = side b * (1 - ν * σ) by ring, mul_pow,
          pow_two (side b), hs2]
        nlinarith [mul_pos hν hσpos]
      · show side b - side b * (ν * σ) ∈ capHeights r b
        rw [show side b - side b * (ν * σ) = side b * (1 - ν * σ) by ring]
        exact hJ _ (by linarith)
    exact (((hd.cap b).contMDiffAt_lensPoint hmem).comp (D'.incl p.pt)
      (((hd.cap b).contMDiffAt_lensCoord hpH).sub contMDiffAt_const)).mdifferentiableAt (by simp)
  set P₀ : Y.sheet.carrier := Y.cap b (0, side b) with hP₀
  have hcurve : ∀ t : ℝ, Φ (P₀, t) = (Y.cap b (0, side b * (1 - ν * σ)), t * a) := fun t => by
    have hqt : q (P₀, t) = (0, t / Real.sqrt (κ' b (flatPt (0, side b))), side b) := by
      have hinv : invFunOn G (heightPart (capHeights r b)) P₀ = flatPt (0, side b) := by
        have h0 := (hd.cap b).injOn.leftInvOn_invFunOn hflat1
        simpa [hG, hP₀, flatCoord_flatPt hone] using h0
      simp only [hq, lensCoord, hinv, flatCoord_flatPt hone]
    simp only [hΦ, hqt, hv, lensPoint, Prod.mk_sub_mk, sub_zero]
    rw [show side b - side b * (ν * σ) = side b * (1 - ν * σ) by ring,
      hG, Function.comp_apply, flatCoord_flatPt (hdisc _ hin), ha, ← mul_comm_div]
  let dΦ : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (D'.incl p.pt)
  have hfib : dΦ (0, 1) = (0, a) := by
    have hγ := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) P₀ (0 : ℝ)).prodMk
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ))
    have hδ := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2)
      (Y.cap b (0, side b * (1 - ν * σ))) (0 : ℝ)).prodMk
      (((hasFDerivAt_id (0 : ℝ)).mul_const a).hasMFDerivAt)
    have hcomp := (hp ▸ hΦs : MDifferentiableAt _ _ Φ (P₀, (0 : ℝ))).hasMFDerivAt.comp (0 : ℝ) hγ
    have he := hasMFDerivAt_unique hcomp
      (hδ.congr_of_eventuallyEq (Eventually.of_forall hcurve))
    have h1 : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (P₀, (0 : ℝ))
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = (0, a) :=
      by
        refine (congrArg (fun T => T (1 : ℝ)) he).trans ?_
        exact Prod.ext rfl (show a • (1 : ℝ) = a by rw [smul_eq_mul, _root_.mul_one])
    rw [← hp] at h1
    exact h1
  have hincl : mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D'.incl p.pt p.vec =
      ((0 : EuclideanSpace ℝ (Fin 2)), rateAlong (fun z => (D'.incl z).2) p.pt p.vec) := by
    refine (congrArg (fun T => T p.vec)
      (((contMDiff_fst.comp D'.contMDiff_incl).mdifferentiableAt (by simp)
        (x := p.pt)).hasMFDerivAt.prodMk
      ((contMDiff_snd.comp D'.contMDiff_incl).mdifferentiableAt (by simp)
        (x := p.pt)).hasMFDerivAt).mfderiv).trans ?_
    exact Prod.ext hvec rfl
  rw [pushedVec_eq hW', Filter.EventuallyEq.mfderiv_eq hform]
  refine ((congrArg (fun T => T p.vec) (mfderiv_comp p.pt hΦs
    (D'.contMDiff_incl.mdifferentiableAt (by simp)))).trans (congrArg dΦ hincl)).trans ?_
  rw [show (((0 : EuclideanSpace ℝ (Fin 2)), rateAlong (fun z => (D'.incl z).2) p.pt p.vec) :
      EuclideanSpace ℝ (Fin 2) × ℝ) = rateAlong (fun z => (D'.incl z).2) p.pt p.vec •
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) by simp]
  refine (dΦ.map_smul _ _).trans ?_
  rw [hfib]
  exact Prod.ext (smul_zero _) (_root_.mul_comm _ _)

omit [RightRigidCategory C] in
/-- A point off the band and the band's edge is off the chord and off the open band. -/
theorem notMem_band {x : X.carrier} (hx : x ∉ f '' closedBand c) :
    x ∉ f '' chord ∧ ∀ p ∈ discStrip r, |p.2| < c → f p ≠ x :=
  ⟨fun ⟨p, hp, e⟩ =>
    hx ⟨p, ⟨hp.1, by rw [show p.2 = 0 from hp.2, abs_zero]; exact hd.profile.width.1.le⟩, e⟩,
    fun p hp hlt e => hx ⟨p, ⟨hp.1, hlt.le⟩, e⟩⟩

/-- Off the band the shrunk fibres correspond through the squash. -/
theorem exists_squashRegion_shrink (hH : Y.IsFoldedData θ e D D' P glue)
    {y : D.surface.surface.carrier} (hx : (D.incl y).1 ∉ f '' closedBand c)
    {s : D'.surface.surface.carrier} (hs : s ∉ P.openCaps) (hsy : glue s = y) :
    ∃ τ, D'.incl s = (Y.rest (D.incl y).1, τ) ∧ ∀ σ ∈ Icc (0 : ℝ) (1 / 2),
      Y.squashRegion S κ κ' m (Y.rest (D.incl y).1, (1 - σ) * τ) =
        ((D.incl y).1, (1 - σ) * (D.incl y).2) := by
  obtain ⟨hch, hband⟩ := hd.notMem_band hx
  obtain ⟨hm, hmh⟩ := hd.ratio _ hch
  have hyl : (D.incl y).2 ^ 2 = D.height (D.incl y).1 := D.incl_level y
  set τ : ℝ := (D.incl y).2 / Real.sqrt (m (D.incl y).1) with hτ
  have hτ2 : τ ^ 2 = D'.height (Y.rest (D.incl y).1) := by
    rw [hτ, div_pow, Real.sq_sqrt hm.le, hyl, hmh]
    field_simp
  have hback : τ * Real.sqrt (m (D.incl y).1) = (D.incl y).2 :=
    div_mul_cancel₀ _ (Real.sqrt_pos.2 hm).ne'
  refine ⟨τ, hd.incl_eq_of_glue hH hs hch hτ2.le ?_, fun σ hσ => ?_⟩
  · rw [hd.squashRegion_rest hch hband hτ2.le, hback, hsy]
  · rw [hd.squashRegion_rest hch hband ?_, _root_.mul_assoc, hback]
    rw [mul_pow, hτ2]
    exact mul_le_of_le_one_left (hd.defining'.nonneg _)
      (pow_le_one₀ (by linarith [hσ.2]) (by linarith [hσ.1]))

/-- Where the lines of two collars correspond through the rest, so do pushes along them. -/
theorem squashRegion_push (hH : Y.IsFoldedData θ e D D' P glue) {cX : BoundaryCollar X.carrier}
    {cY : BoundaryCollar Y.sheet.carrier} {a : ℝ}
    {Ψ : EuclideanHalfSpace 1 × X.carrier → X.carrier}
    {Ψ' : EuclideanHalfSpace 1 × Y.sheet.carrier → Y.sheet.carrier}
    (hmap : ∀ s q, Ψ (s, cX.map q) = cX.map (halfLineMk (halfLineCoord q.1 +
      halfLineCoord s * pushCutoff a (halfLineCoord q.1)), q.2))
    (hmap' : ∀ s q, Ψ' (s, cY.map q) = cY.map (halfLineMk (halfLineCoord q.1 +
      halfLineCoord s * pushCutoff a (halfLineCoord q.1)), q.2))
    {q : cX.base.carrier} {q' : cY.base.carrier}
    (hq : ∀ u ∈ Icc (0 : ℝ) (1 / 2), cX.point u q ∉ f '' closedBand c ∧
      cY.point u q' = Y.rest (cX.point u q) ∧
        D'.height (Y.rest (cX.point u q)) = D.height (cX.point u q))
    {y : D.surface.surface.carrier} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 4))
    (hy : cX.point u q = (D.incl y).1) {s : D'.surface.surface.carrier} (hs : s ∉ P.openCaps)
    (hsy : glue s = y) :
    (D.incl y).1 ∉ f '' chord ∧ D'.incl s = (Y.rest (D.incl y).1, (D.incl y).2) ∧
      ∀ v ∈ Icc (0 : ℝ) (1 / 4), ∀ t : ℝ, t ^ 2 ≤ D.height (Ψ (halfLineMk v, (D.incl y).1)) →
        Y.squashRegion S κ κ' m (Ψ' (halfLineMk v, Y.rest (D.incl y).1), t) =
          (Ψ (halfLineMk v, (D.incl y).1), t) := by
  obtain ⟨hx, hxq, hxh⟩ := hq u ⟨hu.1, by linarith [hu.2]⟩
  rw [hy] at hx hxq hxh
  obtain ⟨hch, hband⟩ := hd.notMem_band hx
  have hyl : (D.incl y).2 ^ 2 = D.height (D.incl y).1 := D.incl_level y
  refine ⟨hch, hd.incl_eq_of_glue hH hs hch (hyl.trans hxh.symm).le ?_, fun v hv t ht => ?_⟩
  · rw [hd.squashRegion_rest_eq hch hband hxh hyl.le, hsy]
  set u' : ℝ := u + v * pushCutoff a u
  have hu' : u' ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨add_nonneg hu.1 (mul_nonneg hv.1 (pushCutoff_nonneg _ _)), by
      linarith [mul_le_of_le_one_right hv.1 (pushCutoff_le_one a u), hu.2, hv.2]⟩
  have hpushX : Ψ (halfLineMk v, (D.incl y).1) = cX.point u' q := by
    rw [← hy, BoundaryCollar.point, hmap]
    simp only [halfLineCoord_mk_of_nonneg hv.1, halfLineCoord_mk_of_nonneg hu.1]
    rfl
  have hpushY : Ψ' (halfLineMk v, Y.rest (D.incl y).1) = cY.point u' q' := by
    rw [← hxq, BoundaryCollar.point, hmap']
    simp only [halfLineCoord_mk_of_nonneg hv.1, halfLineCoord_mk_of_nonneg hu.1]
    rfl
  obtain ⟨hx', hxq', hxh'⟩ := hq u' hu'
  rw [hpushX] at ht ⊢
  obtain ⟨hch', hband'⟩ := hd.notMem_band hx'
  rw [hpushY, hxq', hd.squashRegion_rest_eq hch' hband' hxh' ht]

/-- **Matched connecting manifolds of a sheet and of the sheet cut along an interval.**  Their
collars are adapted to `cX` and `cY` with one speed and one depth, that of the cut sheet is
vertical over the middle parts of the caps, and near the marks they correspond through the
squash. -/
theorem exists_matched_fillings (hH : Y.IsFoldedData θ e D D' P glue)
    (hoff : ∀ p, X.bulkPt p ∉ f '' closedBand c) (cX : BoundaryCollar X.carrier)
    (cY : BoundaryCollar Y.sheet.carrier) {ν : ℝ} (hν : 0 < ν)
    (hpole : ∀ b, ∃ q, ∀ u ∈ Icc (0 : ℝ) (1 / 4),
      cY.point u q = Y.cap b (0, side b * (1 - ν * u)))
    (hcc : ∀ i, ∃ q₀, cX.point 0 q₀ = X.bdryPt i ∧ ∀ᶠ q in 𝓝 q₀, ∃ q', ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      cX.point u q ∉ f '' closedBand c ∧ cY.point u q' = Y.rest (cX.point u q) ∧
        D'.height (Y.rest (cX.point u q)) = D.height (cX.point u q)) :
    ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
      (j : W.carrier → X.carrier × ℝ)
      (W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface)
      (j' : W'.carrier → Y.sheet.carrier × ℝ) (ρ δ : ℝ),
      D.IsConnectingManifold W j ∧ D'.IsConnectingManifold W' j' ∧
      IsAdaptedTo D W j cX ρ δ ∧ IsAdaptedTo D' W' j' cY ρ δ ∧
      Y.IsCapVertical κ' W' j' (ν * ρ) δ ∧
      ∀ p ∈ D.surface.marks, ∀ᶠ y in 𝓝 p.pt, ∀ s ∉ P.openCaps, glue s = y → ∀ σ ∈ Icc 0 δ,
        Y.squashRegion S κ κ' m (j' (W'.outCollar (halfLineMk σ, s))) =
          j (W.outCollar (halfLineMk σ, y)) := by
  have hr := hd.collar.width.1
  -- pushes along the two collars up to one depth
  obtain ⟨δX, hδX, havX⟩ := cX.exists_depth_avoid (finite_range X.bulkPt).isClosed
    (range_subset_iff.2 X.bulkPt_interior)
  obtain ⟨δY, hδY, havY⟩ := cY.exists_depth_avoid (finite_range Y.sheet.bulkPt).isClosed
    (range_subset_iff.2 Y.sheet.bulkPt_interior)
  set a : ℝ := min (min δX δY) (1 / 4) with ha
  have ha0 : 0 < a := lt_min (lt_min hδX hδY) (by norm_num)
  obtain ⟨Ψ, hΨ, hΨ0, hcl, hout, hmap, hline, hrate⟩ := cX.exists_linePush ha0
  obtain ⟨Ψ', hΨ', hΨ0', hcl', hout', hmap', hline', hrate'⟩ := cY.exists_linePush ha0
  have hfix : ∀ x ∈ range X.bulkPt, ∀ᶠ y in 𝓝 x, ∀ s, Ψ (s, y) = y := fun x hx => by
    have hx' : x ∉ cX.map '' {q | halfLineCoord q.1 ≤ a} := fun ⟨q, hq, e⟩ =>
      havX q (hq.trans ((min_le_left _ _).trans (min_le_left _ _))) (e ▸ hx)
    filter_upwards [hcl.isOpen_compl.mem_nhds hx'] with y hy s
    exact hout s y hy
  have hfix' : ∀ x ∈ range Y.sheet.bulkPt, ∀ᶠ y in 𝓝 x, ∀ s, Ψ' (s, y) = y := fun x hx => by
    have hx' : x ∉ cY.map '' {q | halfLineCoord q.1 ≤ a} := fun ⟨q, hq, e⟩ =>
      havY q (hq.trans ((min_le_left _ _).trans (min_le_right _ _))) (e ▸ hx)
    filter_upwards [hcl'.isOpen_compl.mem_nhds hx'] with y hy s
    exact hout' s y hy
  obtain ⟨ρ₁, hρ₁, h₁⟩ :=
    exists_isAdaptedTo_of_push D cX hΨ hΨ0 hfix hline (hrate _ D.isBoundaryDefining)
  have hh' := D'.isBoundaryDefining
  obtain ⟨ρ₂, hρ₂, hgerm⟩ := exists_regionCollarGerm_of_push hh'.contMDiff hh'.nonneg
    hh'.eq_zero_iff D'.contMDiff_incl D'.incl_level hΨ' hΨ0' (hrate' _ hh')
  set ρ : ℝ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  obtain ⟨W, j, hW, δ₁, hδ₁, hform, had⟩ := h₁ ρ ⟨hρ, min_le_left _ _⟩
  let g : EuclideanHalfSpace 1 × D'.surface.surface.carrier → Y.sheet.carrier × ℝ := fun p =>
    (Ψ' (halfLineMap (fun t => ρ * t) p.1, (D'.incl p.2).1),
      (1 - halfLineCoord p.1) * (D'.incl p.2).2)
  obtain ⟨hg, hg0, hgrate⟩ := hgerm ρ ⟨hρ, min_le_right _ _⟩ g fun _ => rfl
  have hJ : ∀ b z, 0 < side b * z → z ∈ capHeights r b := fun b z hz =>
    show -r < side b * z by linarith
  obtain ⟨g₁, η₁, hη₁, hg₁, hg₁0, hg₁rate, hg₁eq, hg₁v⟩ :=
    (hd.cap true).exists_verticalGerm true (hJ true) hh'.contMDiff D'.contMDiff_incl
      D'.incl_level hg hg0 hgrate (mul_pos hν hρ)
  obtain ⟨g₂, η₂, hη₂, hg₂, hg₂0, hg₂rate, hg₂eq, hg₂v⟩ :=
    (hd.cap false).exists_verticalGerm false (hJ false) hh'.contMDiff D'.contMDiff_incl
      D'.incl_level hg₁ hg₁0 hg₁rate (mul_pos hν hρ)
  obtain ⟨col, δ₂, hδ₂, hcol, hcinj, hcbij, hc0, hcpos, hcrate, hnear⟩ :=
    exists_regionCollar_of_germ hh'.contMDiff D'.injective_incl D'.injective_mfderiv_incl
      D'.incl_level hg₂ hg₂0 hg₂rate
  obtain ⟨W', j', he, hinj, ho, hrange, hout₁, heout⟩ :=
    D'.isDoubling.exists_connectingManifold_of_collar hcol hcinj hcbij hc0 hcpos hcrate
  have hW' : D'.IsConnectingManifold W' j' := ⟨he, hinj, ho, hrange, hout₁⟩
  -- one depth
  set δ : ℝ := min (min (min δ₁ δ₂) (min η₁ η₂))
    (min (min (1 / 2) (1 / (4 * ρ))) (1 / (2 * (ν * ρ))))
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hη₁ hη₂))
    (lt_min (lt_min one_half_pos (by positivity)) (by positivity))
  have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂' : δ ≤ δ₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη₁' : δ ≤ η₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₂' : δ ≤ η₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhalf : δ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hquarter : ∀ σ ∈ Icc 0 δ, ρ * σ ∈ Icc (0 : ℝ) (1 / 4) := fun σ hσ => by
    refine ⟨mul_nonneg hρ.le hσ.1, (mul_le_mul_of_nonneg_left (hσ.2.trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))) hρ.le).trans_eq ?_⟩
    field_simp
  have hspeed : ∀ σ ∈ Icc 0 δ, ν * ρ * σ < 1 := fun σ hσ => by
    refine ((mul_le_mul_of_nonneg_left (hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (mul_pos hν hρ).le).trans_eq ?_).trans_lt one_half_lt_one
    field_simp
  have hj' : ∀ σ ∈ Icc 0 δ, ∀ z,
      j' (W'.outCollar (halfLineMk σ, z)) = g₂ (halfLineMk σ, z) := fun σ hσ z => by
    refine (heout _).trans (hnear _ ?_)
    rw [halfLineCoord_mk_of_nonneg hσ.1]
    exact hσ.2.trans hδ₂'
  have hfar : ∀ σ ∈ Icc 0 δ, ∀ z, (∀ b, (D'.incl z).1 ∉ Y.capTop b) →
      j' (W'.outCollar (halfLineMk σ, z)) =
        (Ψ' (halfLineMk (ρ * σ), (D'.incl z).1), (1 - σ) * (D'.incl z).2) := fun σ hσ z hz => by
    rw [hj' σ hσ, hg₂eq σ ⟨hσ.1, hσ.2.trans hη₂'⟩ z (hz false),
      hg₁eq σ ⟨hσ.1, hσ.2.trans hη₁'⟩ z (hz true)]
    show (Ψ' (halfLineMap _ (halfLineMk σ), _), (1 - halfLineCoord (halfLineMk σ)) * _) = _
    rw [halfLineMap_mk _ hσ.1, halfLineCoord_mk_of_nonneg hσ.1]
  have hev : ∀ σ ∈ Icc 0 δ, ∀ z₀, (∀ b, (D'.incl z₀).1 ∉ Y.capTop b) →
      ∀ᶠ z in 𝓝 z₀, j' (W'.outCollar (halfLineMk σ, z)) =
        (Ψ' (halfLineMk (ρ * σ), (D'.incl z).1), (1 - σ) * (D'.incl z).2) := fun σ hσ z₀ hz₀ => by
    have hcl : ∀ b, IsClosed (Y.capTop b) := fun b => (hd.cap b).isClosed_image_top fun z hz =>
      hJ b z (lt_of_lt_of_le (by norm_num) hz)
    filter_upwards [((continuous_fst.comp D'.incl.continuous).tendsto z₀).eventually
      (((hcl true).union (hcl false)).isOpen_compl.mem_nhds
        (not_or.2 ⟨hz₀ true, hz₀ false⟩))] with z hz
    exact hfar σ hσ z fun b h => hz (by cases b; exacts [Or.inr h, Or.inl h])
  have hvert : Y.IsCapVertical κ' W' j' (ν * ρ) δ := fun σ hσ b x y hxy s hs => by
    rw [hj' σ hσ]
    cases b
    · exact hg₂v σ ⟨hσ.1, hσ.2.trans hη₂'⟩ x y hxy s hs
    · have hR : 1 / 2 ≤ chordRadius x y := Real.le_sqrt_of_sq_le (by linarith)
      have hdisc : (x, side true * chordRadius x y) ∈ FlatDisc.disc := by
        show x ^ 2 + (side true * chordRadius x y) ^ 2 ≤ 1
        rw [show side true = 1 from rfl, _root_.one_mul,
          show chordRadius x y ^ 2 = 1 - x ^ 2 - y ^ 2 from Real.sq_sqrt (by linarith)]
        linarith [sq_nonneg y]
      have hmem : (D'.incl s).1 ∈ Y.capTop true := hs ▸ mem_image_of_mem _ (by
        show 1 / 8 ≤ side true * (flatCoord (flatPt _)).2
        rw [flatCoord_flatPt hdisc, show side true = 1 from rfl, _root_.one_mul, _root_.one_mul]
        linarith)
      rw [hg₂eq σ ⟨hσ.1, hσ.2.trans hη₂'⟩ s
        fun h => Bool.noConfusion (Y.capTop_disjoint hr hmem h)]
      exact hg₁v σ ⟨hσ.1, hσ.2.trans hη₁'⟩ x y hxy s hs
  refine ⟨W, j, W', j', ρ, δ, hW, hW', had δ ⟨hδ, hδ₁'⟩,
    ⟨hρ, hδ, fun σ hσ p b hb => ?_, fun σ hσ p hp q hq => ?_⟩, hvert, fun p hp => ?_⟩
  · obtain ⟨i, rfl⟩ := Y.bulkEquiv.surjective b
    exact collarLine_over_bulk hW' hΨ' hb (hfix' _ (mem_range_self _)) (hev σ hσ _ fun b' =>
      (hb.trans (Y.bulk_old i).1) ▸ rest_notMem_capTop hr (hd.collar.bulk_notMem i) b')
  · have hbd : (D'.incl p.pt).1 ∈ (𝓡∂ 2).boundary Y.sheet.carrier :=
      hq ▸ cY.mem_boundary_iff.2 ⟨q, rfl⟩
    rcases D'.marks_over p hp with ⟨b, hb⟩ | ⟨i, hi⟩
    · exact absurd (hb ▸ hbd)
        (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (Y.sheet.bulkPt_interior b))
    obtain ⟨i | b, rfl⟩ := Y.bdryEquiv.surjective i
    · exact collarLine_at_seam hW' hΨ' hρ.le ⟨hσ.1, hσ.2.trans hhalf⟩ (hline' _ q) hq
        (hev σ hσ _ fun b' => (hi.symm.trans (Y.bdry_old i).1) ▸
          rest_notMem_capTop hr (hd.collar.bdry_notMem i) b')
    · have hpt : (D'.incl p.pt).1 = Y.cap b (0, side b) := hi.symm.trans (Y.bdry_new b).1
      obtain ⟨qb, hqb⟩ := hpole b
      obtain rfl : q = qb := congrArg Prod.snd (cY.injective (show cY.point 0 q = cY.point 0 qb by
        rw [hqb 0 ⟨le_rfl, by norm_num⟩, mul_zero, sub_zero, _root_.mul_one, ← hpt, hq]))
      obtain ⟨h1, h2⟩ := hd.collarLine_at_pole hW' hvert (mul_pos hν hρ) hσ (hspeed σ hσ)
        (Prod.ext hpt (by rw [hq]) : D'.incl p.pt = (Y.cap b (0, side b), 0))
      exact ⟨by rw [h1, hqb _ (hquarter σ hσ), _root_.mul_assoc], h2⟩
  · have hlevel : (D.incl p.pt).2 ^ 2 = D.height (D.incl p.pt).1 := D.incl_level _
    have hDcont : Continuous fun y => (D.incl y).1 := continuous_fst.comp D.incl.continuous
    rcases D.marks_over p hp with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hrest : ContinuousAt Y.rest (X.bulkPt i) :=
        (Y.rest_smooth _ (hd.collar.bulk_notMem i)).1.continuousAt
      have hev' : ∀ᶠ x in 𝓝 (X.bulkPt i), x ∉ f '' closedBand c ∧ (∀ s, Ψ (s, x) = x) ∧
          ∀ s, Ψ' (s, Y.rest x) = Y.rest x :=
        (show ∀ᶠ x in 𝓝 (X.bulkPt i), x ∉ f '' closedBand c from
          (hd.collar.isClosed_band hd.lt_width).isOpen_compl.mem_nhds (hoff i)).and
          ((hfix _ (mem_range_self i)).and (hrest.eventually
            (hfix' _ ⟨_, (Y.bulk_old i).1⟩)))
      filter_upwards [(hDcont.tendsto p.pt).eventually (hi ▸ hev')]
        with y ⟨hx, hxfix, hxfix'⟩ s hs hsy σ hσ
      obtain ⟨τ, hss, hsq⟩ := hd.exists_squashRegion_shrink hH hx hs hsy
      rw [hfar σ hσ s fun b => by rw [hss]; exact rest_notMem_capTop hr (hd.notMem_band hx).1 b,
        hss, hxfix', hform σ ⟨hσ.1, hσ.2.trans hδ₁'⟩, hxfix, hsq σ ⟨hσ.1, hσ.2.trans hhalf⟩]
    · obtain ⟨q₀, hq₀, hnb⟩ := hcc i
      obtain ⟨Q, hQ, hQo, hq₀Q⟩ := eventually_nhds_iff.1 hnb
      have hnhd : cX.map '' ({t | halfLineCoord t < 1 / 4} ×ˢ Q) ∈ 𝓝 (D.incl p.pt).1 := by
        rw [← hi, ← hq₀]
        exact cX.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.image_mem_nhds
          (((isOpen_lt (contMDiff_halfLineCoord (n := ∞)).continuous
            continuous_const).prod hQo).mem_nhds
            ⟨show halfLineCoord (halfLineMk 0) < 1 / 4 by
              rw [halfLineCoord_mk_of_nonneg le_rfl]; norm_num, hq₀Q⟩)
      filter_upwards [(hDcont.tendsto p.pt).eventually hnhd]
        with y ⟨⟨t, q⟩, ⟨ht, hq⟩, hty⟩ s hs hsy σ hσ
      obtain ⟨q', hq'⟩ := hQ q hq
      have hty' : cX.point (halfLineCoord t) q = (D.incl y).1 := by
        rw [← hty, BoundaryCollar.point, halfLineMk_coord]
      obtain ⟨hch, hss, hsq⟩ := hd.squashRegion_push hH hmap hmap' hq'
        ⟨halfLineCoord_nonneg t, le_of_lt ht⟩ hty' hs hsy
      rw [hfar σ hσ s fun b => by rw [hss]; exact rest_notMem_capTop hr hch b, hss,
        hform σ ⟨hσ.1, hσ.2.trans hδ₁'⟩ y]
      refine hsq _ (hquarter σ hσ) _ ?_
      have h1 := mem_range_self (f := j) (W.outCollar (halfLineMk σ, y))
      rw [hW.range_eq, hform σ ⟨hσ.1, hσ.2.trans hδ₁'⟩ y] at h1
      exact h1

end IsSquashData

end IntervalCut

end DefectTQFT.FRS

end
