import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Curves
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Local

/-!
# The new link vectors over a source

The new link vector at a vector in the band is the retracted point of the segment at the time of
the band, with the derivative of the retraction at the velocity of the segment along the vector.
So it is a vector of the link at the label of the stratum, linear over each point, with the old
label; it is constant along the inner band and old near the edge of the band.

## Main definitions

* `CobordismSingularities.Extend.segCurve`: the segment along a vector.
* `CobordismSingularities.Extend.reArg`, `reDir`: the coordinates along a vector that it depends
  on, and their velocity.

## Main results

* `CobordismSingularities.Extend.IsStage.exists_hasDerivAt_segCurve`: the new link vector.
* `CobordismSingularities.Extend.IsStage.reLink_mem`, `label_reLink`, `reLink_fst_eq`,
  `reLink_smul_add`, `reLink_eq_old_of_lt`, `reLink_const`: what follows.
-/

open Bundle Filter HigherBord Set Topology
open Function (update)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {q q' : FamilyVector n l × PointVector} {zS : X.toStructured.Graph i.succ l}

variable (R W τ G j β) in
/-- The segment along a vector, in the free coordinates of the retraction at `x`. -/
def segCurve (x : (X.toStructured.bundle i.succ).Base) (z : FamilyVector n l) (e : PointVector)
    (h : ℝ) : Fin (R x).N → ℝ :=
  restrictSeq (R x).N (reSegment i W τ G j β (e.1 + h • e.2) (lineMap z h))

/-- What the segment at a vector depends on: the point and the old link point in `N`
coordinates. -/
def reArg (k i N : ℕ) (z : FamilyVector n l) (e : PointVector) :
    Ambient N n l × (Fin N → ℝ) :=
  ((restrictSeq N z.1.1, z.1.2.1, z.1.2.2.1), restrictSeq N (linkEmb k i e.1))

/-- The velocity of what the segment depends on. -/
def reDir (k i N : ℕ) (z : FamilyVector n l) (e : PointVector) : Ambient N n l × (Fin N → ℝ) :=
  ((restrictSeq N z.2.1, z.2.2, 0), restrictSeq N (linkEmb k i e.2))

/-- The free part does not see a coordinate outside the link. -/
theorem freePart_update {r : ℕ} (hr : r ∉ range (linkCoord k i)) (v : ℕ → ℝ) (a : ℝ) :
    freePart k i (update v r a) = freePart k i v :=
  congrArg (linkEmb k i) (funext fun c => Function.update_of_ne (fun he => hr ⟨c, he⟩) _ _)

/-- The value of the approximation does not depend on the coordinate of the band. -/
theorem approxValue_update (v : ℕ → ℝ) (t : (Fin n → ℝ) × ExtSimplex l) (a : ℝ) :
    approxValue i W G j β (update v (radialCoord k i) a, t) =
      approxValue i W G j β (v, t) := by
  have h1 := freePart_update (radialCoord_notMem_range i) v a
  have h2 : (stratumCoords k ((i : ℕ) + 1)).indicator (update v (radialCoord k i) a) =
      (stratumCoords k ((i : ℕ) + 1)).indicator v := by
    refine indicator_congr fun c hc => Function.update_of_ne ?_ _ _
    rintro rfl
    exact radialCoord_notMem_stratumCoords i.isLt hc
  simp only [approxValue, stratumPoint, h1, h2]

/-- The line along a moved vector of the wall. -/
theorem lineMap_bandVector (a b h : ℝ) :
    lineMap (bandVector p i j β q a b) h =
      ((update ((wallFun p i j β q).1 + h • (wallFun p i j β q).2) (radialCoord k i) (a + h * b),
        (q.1.1.2.1 + h • q.1.2.2, q.1.1.2.2)) : TotalInf n l) := by
  refine Prod.ext (funext fun c => ?_) rfl
  rcases eq_or_ne c (radialCoord k i) with rfl | hc
  · simp [lineMap, bandVector, setCoord]
  · simp [lineMap, bandVector, setCoord, wallImage, hc]

/-- The new curve is the retracted segment. -/
theorem reCurve_eq (x : (X.toStructured.bundle i.succ).Base) (z : FamilyVector n l)
    (e : PointVector) (h : ℝ) :
    reCurve X i R W τ G x j β z e h =
      linkProj k i (extendZero (R x).N ((R x).R j (segCurve R W τ G j β x z e h, 0))) :=
  rfl

/-- Linear operations on the velocities. -/
theorem reDir_smul_add (N : ℕ) (y y' : FamilyVector n l) (e e' : PointVector) (c c' : ℝ) :
    reDir k i N (y.1, c • y.2 + c' • y'.2) (e.1, c • e.2 + c' • e'.2) =
      c • reDir k i N y e + c' • reDir k i N y' e' := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · simp [reDir]
  · simp [reDir, linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le, restrictSeq_add,
      restrictSeq_smul]

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  (hq : q ∈ wallSource p i j β) (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1)

variable (τ) in
/-- The time of the segment at a band vector. -/
def segTime (W : ℝ) (q : FamilyVector n l × PointVector) (a : ℝ) : ℝ :=
  τ q.1.1.2.2.1 * bandProfile W a

include h in
/-- The time of the segment lies between zero and one. -/
theorem IsStage.segTime_mem (q : FamilyVector n l × PointVector) (a : ℝ) :
    segTime τ W q a ∈ Icc (0 : ℝ) 1 :=
  h.time_mem_Icc _ W a

include hq in
/-- The start of the segment along a band vector. -/
theorem segCurve_zero (x : (X.toStructured.bundle i.succ).Base) (a b : ℝ) :
    segCurve R W τ G j β x (bandVector p i j β q a b) q.2 0 =
      segPoint R W G p j β x q (segTime τ W q a) := by
  have h0 : lineMap (bandVector p i j β q a b) 0 = (bandVector p i j β q a b).1 := by
    simp [lineMap]
  rw [segCurve, h0, zero_smul, add_zero, reSegment, approxValue_bandVector hq]
  simp only [segPoint, segTime, (bandVector_radial q a b).1]
  rfl

include h hX hk in
/-- **The segment is given by smooth functions** of finitely many coordinates. -/
theorem IsStage.exists_segFormula (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∃ (N : ℕ) (U : Set (Ambient N n l × (Fin N → ℝ)))
      (Θ : ∀ x, Ambient N n l × (Fin N → ℝ) → Fin (R x).N → ℝ),
      k ≤ N ∧ IsOpen U ∧ (∀ x, ContDiffOn ℝ ∞ (Θ x) U) ∧
      ∀ q ∈ wallSource p i j β, ∀ a b : ℝ,
        reArg k i N (bandVector p i j β q a b) q.2 ∈ U ∧
        (∀ c, N ≤ c → (bandVector p i j β q a b).1.1 c = 0 ∧ linkEmb k i q.2.1 c = 0) ∧
        ∀ x, segCurve R W τ G j β x (bandVector p i j β q a b) q.2 =ᶠ[𝓝 0] fun t =>
          Θ x (reArg k i N (bandVector p i j β q a b) q.2 +
            t • reDir k i N (bandVector p i j β q a b) q.2) := by
  obtain ⟨N, O, Φ, hkN, -, hΦ, hmem⟩ := h.exists_approxValue_local hX hk β
  obtain ⟨hO, hΦj, hΦv⟩ := hΦ j
  have hr : radialCoord k i < N := by
    have := i.isLt
    unfold radialCoord
    omega
  let σ : Ambient N n l × (Fin N → ℝ) → ℝ := fun y =>
    τ y.1.2.2 * bandProfile W (y.1.1 ⟨radialCoord k i, hr⟩)
  have hσ : ContDiff ℝ ∞ σ := (h.contDiff.1.comp (contDiff_snd.comp
    (contDiff_snd.comp contDiff_fst))).mul ((contDiff_bandProfile W).comp
      ((contDiff_apply ℝ ℝ _).comp (contDiff_fst.comp contDiff_fst)))
  refine ⟨N, Prod.fst ⁻¹' O j, fun x y => restrictSeq (R x).N
    (extendZero N ((1 - σ y) • y.2 + σ y • Φ j y.1)), hkN, hO.preimage continuous_fst,
    fun x => ?_, fun q hq a b => ?_⟩
  · refine contDiffOn_pi.2 fun c => ?_
    simp only [restrictSeq, extendZero]
    split_ifs with hc
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ((contDiff_const.sub hσ).mul
        ((contDiff_apply ℝ ℝ _).comp contDiff_snd)).contDiffOn.add
        (hσ.contDiffOn.mul ((contDiff_apply ℝ ℝ _).comp_contDiffOn
          (hΦj.comp contDiff_fst.contDiffOn fun y hy => hy)))
    · exact contDiffOn_const
  obtain ⟨hzero, hO0⟩ := hmem j q hq a b
  refine ⟨hO0, fun c hc => ⟨(hzero c hc).1, (hzero c hc).2.2.1⟩, fun x => ?_⟩
  set z := bandVector p i j β q a b with hz
  have hcont : Continuous fun t : ℝ => (reArg k i N z q.2 + t • reDir k i N z q.2).1 := by
    fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (reArg k i N z q.2 + t • reDir k i N z q.2).1 ∈ O j :=
    hcont.continuousAt.eventually_mem (hO.mem_nhds (by rw [zero_smul, add_zero]; exact hO0))
  filter_upwards [hev] with t ht
  have hval : approxValue i W G j β (lineMap z t) =
      extendZero N (Φ j (reArg k i N z q.2 + t • reDir k i N z q.2).1) := by
    have ht' : (restrictSeq N (z.1.1 + t • z.2.1), z.1.2.1 + t • z.2.2, z.1.2.2.1) =
        (reArg k i N z q.2 + t • reDir k i N z q.2).1 := by
      simp [reArg, reDir, restrictSeq_add, restrictSeq_smul]
    rw [← ht'] at ht ⊢
    exact hΦv _ (fun c hc => by simp [lineMap, (hzero c hc).1, (hzero c hc).2.1]) ht
  have hemb : linkEmb k i (q.2.1 + t • q.2.2) =
      extendZero N ((reArg k i N z q.2 + t • reDir k i N z q.2).2) := by
    funext c
    simp only [linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le, reArg, reDir, extendZero,
      Prod.snd_add, Prod.smul_snd]
    split_ifs with hc
    · rfl
    · simp [(hzero c (not_lt.1 hc)).2.2.1, (hzero c (not_lt.1 hc)).2.2.2]
  simp only [segCurve, reSegment, hval, hemb]
  refine congrArg _ (funext fun c => ?_)
  simp only [σ, extendZero, lineMap, reArg, reDir, restrictSeq, Pi.add_apply, Pi.smul_apply,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_zero, add_zero]
  split_ifs <;> simp

/-- The velocity of the segment. -/
theorem hasDerivAt_segCurve_formula {N : ℕ} {U : Set (Ambient N n l × (Fin N → ℝ))}
    {x : (X.toStructured.bundle i.succ).Base}
    {Θ : Ambient N n l × (Fin N → ℝ) → Fin (R x).N → ℝ} (hU : IsOpen U)
    (hΘ : ContDiffOn ℝ ∞ Θ U) {z : FamilyVector n l} {e : PointVector}
    (hz : reArg k i N z e ∈ U)
    (hev : segCurve R W τ G j β x z e =ᶠ[𝓝 0] fun t =>
      Θ (reArg k i N z e + t • reDir k i N z e)) :
    HasDerivAt (segCurve R W τ G j β x z e)
      (fderiv ℝ Θ (reArg k i N z e) (reDir k i N z e)) 0 := by
  have hd := ((hΘ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => reArg k i N z e + t • reDir k i N z e)
      (reDir k i N z e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (reDir k i N z e)).const_add (reArg k i N z e)
  exact (hd.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_of_eventuallyEq hev

include h hX hk hq hS hzS in
/-- **The new link vector** at a band vector: the retracted segment and the derivative of the
retraction at its velocity. -/
theorem IsStage.exists_hasDerivAt_segCurve (a b : ℝ) :
    let r := R zS.2.proj
    ∃ d, HasDerivAt (segCurve R W τ G j β zS.2.proj (bandVector p i j β q a b) q.2) d 0 ∧
      reLink X i R W τ G p j β (bandVector p i j β q a b) =
        (linkProj k i (extendZero r.N
            (r.R j (segPoint R W G p j β zS.2.proj q (segTime τ W q a), 0))),
          linkProj k i (extendZero r.N (fderiv ℝ (fun e => r.R j (e, 0))
            (segPoint R W G p j β zS.2.proj q (segTime τ W q a)) d))) := by
  intro r
  obtain ⟨N, U, Θ, -, hU, hΘ, hform⟩ := h.exists_segFormula hX hk j β
  obtain ⟨hz, -, hev⟩ := hform q hq a b
  have hd := hasDerivAt_segCurve_formula hU (hΘ zS.2.proj) hz (hev zS.2.proj)
  refine ⟨_, hd, ?_⟩
  rw [reLink_bandVector hq hS hzS]
  have hO := (h.segPoint_mem hq hS hzS (h.segTime_mem q a)).1
  have h0 := segCurve_zero (R := R) (W := W) (τ := τ) (G := G) hq zS.2.proj a b
  set e₀ := segPoint R W G p j β zS.2.proj q (segTime τ W q a)
  set d := fderiv ℝ (Θ zS.2.proj) (reArg k i N (bandVector p i j β q a b) q.2)
    (reDir k i N (bandVector p i j β q a b) q.2)
  have hdR : DifferentiableAt ℝ (fun e => r.R j (e, 0)) e₀ :=
    DifferentiableAt.comp (g := r.R j) e₀ (((r.isBandedRetraction.contDiffOn j).contDiffAt
      ((r.isBandedRetraction.isOpen j).mem_nhds hO)).differentiableAt (by simp))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hR : HasDerivAt
      (fun t => r.R j (segCurve R W τ G j β zS.2.proj (bandVector p i j β q a b) q.2 t, 0))
      (fderiv ℝ (fun e => r.R j (e, 0)) e₀ d) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hdR.hasFDerivAt hd h0.symm
  refine Prod.ext ?_ (funext fun c => ?_)
  · show reCurve X i R W τ G zS.2.proj j β _ q.2 0 = _
    rw [reCurve_eq, h0]
  · show deriv (fun t => reCurve X i R W τ G zS.2.proj j β _ q.2 t c) 0 = _
    simp only [reCurve_eq, linkProj, extendZero]
    split_ifs with hc
    · exact (hasDerivAt_pi.1 hR ⟨_, hc⟩).deriv
    · exact deriv_const 0 0

include h hX hk hq in
/-- **The new link vector is one of the link** at the label of the stratum. -/
theorem IsStage.reLink_mem (a b : ℝ) :
    (q.1, reLink X i R W τ G p j β (bandVector p i j β q a b)) ∈ wallSource p i j β := by
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨d, -, hval⟩ := h.exists_hasDerivAt_segCurve hX hk hq hS hzS a b
  have hO := (h.segPoint_mem hq hS hzS (h.segTime_mem q a)).1
  have hpos := fun p' hp => h.retract_segPoint_nonneg hX hk hq hS hzS (h.segTime_mem q a)
    (p' := p') hp
  rw [hval]
  refine mem_wallSource_iff.2 ⟨zS, hS, hzS, ?_⟩
  have hmem := (R zS.2.proj).isBandedRetraction.mem j _ hO
  obtain ⟨v, hv, -⟩ := id hmem
  dsimp only at hv
  have hvp : linkProj k i (extendZero (R zS.2.proj).N
      ((R zS.2.proj).R j (segPoint R W G p j β zS.2.proj q (segTime τ W q a), 0))) = v := by
    rw [hv]
    exact funext fun c => linkEmb_apply_linkCoord i.isLt.le v c
  rw [hvp] at hpos ⊢
  obtain ⟨w, hw, hlk⟩ := (mem_span_tangentConeAt_linkDouble
    (SingularityShape.isLinkFibre_toStructured hX i) (i.isLt.trans_le hk) (R zS.2.proj).room
      hv hmem hpos _).1 ((R zS.2.proj).fderiv_mem hO d)
  rw [hw, show linkProj k i (linkEmb k i w) = w from
    funext fun c => linkEmb_apply_linkCoord i.isLt.le w c]
  exact hlk

include h hX hk hq in
/-- **The new link vector has the old label.** -/
theorem IsStage.label_reLink (a b : ℝ) :
    ∀ zE ∈ X.toStructured.link i j, ∀ zE' ∈ X.toStructured.link i j,
      zE.1.2.2.proj = zE'.1.2.2.proj →
        zE.1.1.1 = (reLink X i R W τ G p j β (bandVector p i j β q a b)).1 →
        zE'.1.1.1 = q.2.1 →
        (∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧ zS.2.proj = zE.1.2.2.proj) →
          zE.2.proj = zE'.2.proj := by
  rintro zE hE zE' hE' hxx he he' ⟨zS, hS, hzS, hx⟩
  obtain ⟨d, -, hval⟩ := h.exists_hasDerivAt_segCurve hX hk hq hS hzS a b
  obtain ⟨b₀, h0, hb⟩ := h.exists_segment_label hX hk hq hS hzS
  have hσ := h.segTime_mem q a
  have hO := (h.segPoint_mem hq hS hzS hσ).1
  have hpos := fun p' hp => h.retract_segPoint_nonneg hX hk hq hS hzS hσ (p' := p') hp
  set r := R zS.2.proj
  set y := r.R j (segPoint R W G p j β zS.2.proj q (segTime τ W q a), 0)
  obtain ⟨v, hv, -⟩ := id (r.isBandedRetraction.mem j _ hO :
    y ∈ linkDouble X.toStructured i zS.2.proj r.N j)
  have hvp : linkProj k i (extendZero r.N y) = v := by
    rw [hv]
    exact funext fun c => linkEmb_apply_linkCoord i.isLt.le v c
  rw [hval, hvp] at he
  rw [hvp] at hpos
  have hlk := mem_linkVectors_of_mem_wallSource hq hS hzS
  have h1 : y ∈ linkLabelDouble X.toStructured i zS.2.proj r.N j zE.2.proj :=
    ⟨v, hv, zE, hE, hx.symm, by rw [StrataSmoothing.foldSeq_of_nonneg hpos]; exact he, rfl⟩
  have h2 : restrictSeq r.N (linkEmb k i q.2.1) ∈
      linkLabelDouble X.toStructured i zS.2.proj r.N j zE'.2.proj :=
    ⟨q.2.1, (extendZero_restrictSeq_linkVectors hlk).1, zE', hE', hxx.symm.trans hx.symm, by
      rw [StrataSmoothing.foldSeq_of_nonneg fun _ hp =>
        StrataSmoothing.radial_nonneg_of_mem_linkVectors
          (SingularityShape.isLinkFibre_toStructured hX i) hlk hp]
      exact he', rfl⟩
  exact (eq_of_mem_linkLabelDouble hX (i.isLt.trans_le hk) h1 (hb _ hσ)).trans
    (eq_of_mem_linkLabelDouble hX (i.isLt.trans_le hk) h2 h0).symm

include hq in
/-- What the segment depends on is the same at one point. -/
theorem reArg_bandVector_eq (hq' : q' ∈ wallSource p i j β) (h1 : q.1.1 = q'.1.1)
    (h2 : q.2.1 = q'.2.1) (N : ℕ) (a b b' : ℝ) :
    reArg k i N (bandVector p i j β q a b) q.2 =
      reArg k i N (bandVector p i j β q' a b') q'.2 := by
  unfold reArg
  rw [bandVector_fst_eq (b' := b') hq hq' h1 h2, h2]

include hq in
/-- **The point of the new link vector depends on the points alone.** -/
theorem reLink_fst_eq (hq' : q' ∈ wallSource p i j β) (h1 : q.1.1 = q'.1.1)
    (h2 : q.2.1 = q'.2.1) (a b b' : ℝ) :
    (reLink X i R W τ G p j β (bandVector p i j β q a b)).1 =
      (reLink X i R W τ G p j β (bandVector p i j β q' a b')).1 := by
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨zS', hS', hzS', -⟩ := mem_wallSource_iff.1 hq'
  rw [reLink_bandVector hq hS hzS, reLink_bandVector hq' hS' hzS']
  show reCurve X i R W τ G zS.2.proj j β _ q.2 0 = reCurve X i R W τ G zS'.2.proj j β _ q'.2 0
  rw [proj_eq (p.2.1 i.succ) β hS hS' (by rw [hzS, hzS', h1])]
  simp only [reCurve, lineMap, zero_smul, add_zero, h2,
    bandVector_fst_eq (b' := b') hq hq' h1 h2]

include h hX hk hq in
/-- **The new link vectors are linear over each point.** -/
theorem IsStage.reLink_smul_add (hq' : q' ∈ wallSource p i j β) (h1 : q.1.1 = q'.1.1)
    (h2 : q.2.1 = q'.2.1) (a b b' c c' : ℝ) :
    (reLink X i R W τ G p j β (bandVector p i j β
        ((q.1.1, c • q.1.2 + c' • q'.1.2), (q.2.1, c • q.2.2 + c' • q'.2.2))
        a (c * b + c' * b'))).2 =
      c • (reLink X i R W τ G p j β (bandVector p i j β q a b)).2 +
        c' • (reLink X i R W τ G p j β (bandVector p i j β q' a b')).2 := by
  obtain ⟨hq₁, hband⟩ := bandVector_smul_add (isRegularLink_toStructured hk hX i j) hq hq' h1 h2
    c c' (a := a) (b := b) (b' := b')
  set q₁ : FamilyVector n l × PointVector :=
    ((q.1.1, c • q.1.2 + c' • q'.1.2), (q.2.1, c • q.2.2 + c' • q'.2.2))
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨zS', hS', hzS', -⟩ := mem_wallSource_iff.1 hq'
  obtain ⟨zS₁, hS₁, hzS₁, -⟩ := mem_wallSource_iff.1 hq₁
  obtain ⟨N, U, Θ, -, hU, hΘ, hform⟩ := h.exists_segFormula hX hk j β
  have hval : ∀ (q₂ : FamilyVector n l × PointVector) (hq₂ : q₂ ∈ wallSource p i j β)
      (zS₂ : X.toStructured.Graph i.succ l), zS₂ ∈ p.strata i.succ β → zS₂.1 = q₂.1 →
      q₂.1.1 = q.1.1 → q₂.2.1 = q.2.1 → ∀ b₂,
      (reLink X i R W τ G p j β (bandVector p i j β q₂ a b₂)).2 =
        linkProj k i (extendZero (R zS.2.proj).N
          (fderiv ℝ (fun e => (R zS.2.proj).R j (e, 0))
            (segPoint R W G p j β zS.2.proj q (segTime τ W q a))
            (fderiv ℝ (Θ zS.2.proj) (reArg k i N (bandVector p i j β q a b) q.2)
              (reDir k i N (bandVector p i j β q₂ a b₂) q₂.2)))) := by
    intro q₂ hq₂ zS₂ hS₂ hzS₂ e1 e2 b₂
    obtain ⟨d, hd, hre⟩ := h.exists_hasDerivAt_segCurve hX hk hq₂ hS₂ hzS₂ a b₂
    obtain ⟨hz, -, hev⟩ := hform q₂ hq₂ a b₂
    have hx : zS₂.2.proj = zS.2.proj :=
      proj_eq (p.2.1 i.succ) β hS₂ hS (by rw [hzS₂, hzS, e1])
    obtain rfl := hd.unique (hasDerivAt_segCurve_formula hU (hΘ _) hz (hev _))
    rw [hre]
    have hA := reArg_bandVector_eq hq₂ hq e1 e2 N a b₂ b
    have ht : segTime τ W q₂ a = segTime τ W q a := by rw [segTime, segTime, e1]
    have hseg : ∀ x σ, segPoint R W G p j β x q₂ σ = segPoint R W G p j β x q σ := fun x σ => by
      rw [segPoint, segPoint, sourceApprox, sourceApprox, e1, e2, wallFun_fst_eq hq₂ hq e1 e2]
    dsimp only
    rw [hA, ht, hx, hseg]
  rw [hval q₁ hq₁ zS₁ hS₁ hzS₁ rfl rfl, hval q hq zS hS hzS rfl rfl,
    hval q' hq' zS' hS' hzS' h1.symm h2.symm, hband,
    show q₁.2 = (q.2.1, c • q.2.2 + c' • q'.2.2) from rfl, reDir_smul_add, map_add, map_smul,
    map_smul, map_add, map_smul, map_smul]
  funext e
  simp only [linkProj, extendZero, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> simp

include h hX hk hq in
/-- **Near the edge of the band the link vector is the old one.** -/
theorem IsStage.reLink_eq_old_of_lt {a : ℝ} (b : ℝ) (ha : W / 2 < a) :
    reLink X i R W τ G p j β (bandVector p i j β q a b) = q.2 := by
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  rw [reLink_bandVector hq hS hzS]
  refine (curveVector_congr ?_).trans (curveVector_retract (R := R) hX hk
    (mem_linkVectors_of_mem_wallSource hq hS hzS) (γ := fun t => linkEmb k i (q.2.1 + t • q.2.2))
    fun t => rfl)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, W / 2 < a + t * b :=
    (by fun_prop : Continuous fun t : ℝ => a + t * b).continuousAt.eventually
      (lt_mem_nhds (by simpa using ha))
  filter_upwards [hev] with t ht
  have h0 : bandProfile W ((lineMap (bandVector p i j β q a b) t).1 (radialCoord k i)) = 0 := by
    rw [lineMap_bandVector]
    refine bandProfile_eq_zero h.pos ?_
    simp only [Function.update_self]
    exact ht.le.trans (le_abs_self _)
  simp [reCurve, reSegment, h0]

include h hq in
/-- **In the inner band the link vector is constant.** -/
theorem IsStage.reLink_const {a : ℝ} (b : ℝ) (ha : 0 ≤ a) (ha' : a < W / 4) :
    reLink X i R W τ G p j β (bandVector p i j β q a b) =
      reLink X i R W τ G p j β (bandVector p i j β q 0 0) := by
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  rw [reLink_bandVector hq hS hzS, reLink_bandVector hq hS hzS]
  refine curveVector_congr ?_
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |a + t * b| < W / 4 :=
    (by fun_prop : Continuous fun t : ℝ => |a + t * b|).continuousAt.eventually
      (gt_mem_nhds (by simpa [abs_of_nonneg ha] using ha'))
  filter_upwards [hev] with t ht
  have h0 : ∀ {a' : ℝ}, |a'| ≤ W / 4 → bandProfile W a' = 1 :=
    fun ha' => bandProfile_eq_one h.pos ha'
  simp only [reCurve, reSegment, lineMap_bandVector, approxValue_update, Function.update_self,
    h0 ht.le,
    h0 (a' := 0 + t * 0) (by simp only [mul_zero, add_zero, abs_zero]; linarith [h.pos])]

end CobordismSingularities.Extend
