import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Squash
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Retraction
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Retract

/-!
# The segments of a stage

Over a source of the wall of codimension `i + 1` the segment from the old link point to the value
of the approximation lies where the retraction is defined.  In the bands it is the product of the
old link point with the segment of the deeper stratum, so the retracted segment has non-negative
radial coordinates and one label.

## Main definitions

* `CobordismSingularities.Extend.sourceApprox`: the value of the approximation at a source.
* `CobordismSingularities.Extend.segPoint`: the points of the segment, in the free coordinates of
  the retraction.

## Main results

* `CobordismSingularities.Extend.IsStage.segPoint_mem`: the retraction is defined there.
* `CobordismSingularities.Extend.IsStage.exists_segment_band`: the product in a band.
* `CobordismSingularities.Extend.IsStage.retract_segPoint_nonneg`: the retracted points lie in
  the orthant.
* `CobordismSingularities.Extend.IsStage.exists_segment_label`: they have one label.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {q : FamilyVector n l × PointVector} {zS : X.toStructured.Graph i.succ l}

/-- The value of the approximation at a source. -/
def sourceApprox (i : Fin k) (W : ℝ)
    (G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ)
    (p : X.toStructured.Tuple m K l) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    (q : FamilyVector n l × PointVector) : ℕ → ℝ :=
  G j β (freePart k i (wallFun p i j β q).1) (squashPoint k i W q.1.1)

variable (R W G p j β) in
/-- The point at the time `σ` of the segment of a source, in the free coordinates of the
retraction at `x`. -/
def segPoint (x : (X.toStructured.bundle i.succ).Base) (q : FamilyVector n l × PointVector)
    (σ : ℝ) : Fin (R x).N → ℝ :=
  restrictSeq (R x).N ((1 - σ) • linkEmb k i q.2.1 + σ • sourceApprox i W G p j β q)

/-- Restricting is additive. -/
theorem restrictSeq_add (N : ℕ) (v w : ℕ → ℝ) :
    restrictSeq N (v + w) = restrictSeq N v + restrictSeq N w :=
  rfl

/-- Restricting commutes with multiples. -/
theorem restrictSeq_smul (N : ℕ) (t : ℝ) (v : ℕ → ℝ) :
    restrictSeq N (t • v) = t • restrictSeq N v :=
  rfl

/-- Restricting undoes the extension by zeros. -/
theorem restrictSeq_extendZero (N : ℕ) (y : Fin N → ℝ) : restrictSeq N (extendZero N y) = y := by
  funext c
  simp [restrictSeq, extendZero]

/-- Keeping coordinates commutes with restricting. -/
theorem keepCoords_restrictSeq (N : ℕ) (S : Set ℕ) (v : ℕ → ℝ) :
    keepCoords N S (restrictSeq N v) = restrictSeq N (S.indicator v) := by
  classical
  funext c
  simp [keepCoords_apply, restrictSeq, indicator_apply]

/-- A radial coordinate of a shallower codimension is a coordinate of the link. -/
theorem freePart_radialCoord (m' : Fin (i : ℕ)) (v : ℕ → ℝ) :
    freePart k i v (radialCoord k m') = v (radialCoord k m') := by
  rw [← Collar.linkCoord_radialCoord m'.isLt i.isLt.le]
  exact linkEmb_apply_linkCoord i.isLt.le _ _

/-- A vector of a source is one of the link at the label of the stratum. -/
theorem mem_linkVectors_of_mem_wallSource (hq : q ∈ wallSource p i j β)
    (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1) :
    (zS.2.proj, q.2) ∈ X.toStructured.linkVectors i j := by
  obtain ⟨zS', hS', h1, h2⟩ := mem_wallSource_iff.1 hq
  rwa [eq_of_fst_eq (p.2.1 i.succ) β hS hS' (hzS.trans h1.symm)]

/-- The stratum of a vector of a link has moved coordinates in its slots. -/
theorem indicator_linkSlots_of_mem_linkVectors (hX : ∀ i x, X.IsLink i x) {m' : Fin (i : ℕ)}
    {x : (X.toStructured.bundle i.succ).Base} {e : PointVector}
    (he : (x, e) ∈ X.toStructured.linkVectors i m'.succ) :
    (linkSlots k i m').indicator (linkEmb k i e.1) = linkEmb k i e.1 ∧
      (linkSlots k i m').indicator (linkEmb k i e.2) = linkEmb k i e.2 := by
  obtain ⟨z, hz, hze⟩ := he
  obtain rfl : z.1.1 = e := congrArg Prod.snd hze
  have h : ∀ c, c ∉ stratumCoords i ((m' : ℕ) + 1) → z.1.1.1 c = 0 ∧ z.1.1.2 c = 0 :=
    fun c hc => eq_zero_of_mem_link hX hz hc
  rw [indicator_linkSlots_linkEmb i.isLt m'.isLt, indicator_linkSlots_linkEmb i.isLt m'.isLt]
  exact ⟨congrArg _ (indicator_eq_self.2 fun c hc => by_contra fun hn => hc (h c hn).1),
    congrArg _ (indicator_eq_self.2 fun c hc => by_contra fun hn => hc (h c hn).2)⟩

/-- The approximation at a point of finitely many coordinates. -/
theorem IsWallApproxOn.apply_extendZero {N : ℕ}
    {O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l)}
    {F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ}
    (hF : IsWallApproxOn X i R W p β (fun j => G j β) N O F) {y : Fin N → ℝ}
    {u : HigherBord.Total N n l} (hy : (y, u.toAmbient) ∈ O j) :
    G j β (extendZero N y) u.toInf = extendZero N (F j (y, u.toAmbient)) := by
  have hamb : restrictPoint N (u.toInf : TotalInf n l) = u.toAmbient :=
    congrArg (fun v => (v, _)) (restrictSeq_extendZero N u.1)
  refine (hF.eq j (extendZero N y) u.toInf (by
    rw [restrictSeq_extendZero, hamb]
    exact hy)).trans (funext fun c => ?_)
  simp only [extendMap, restrictSeq_extendZero, hamb]
  unfold extendZero
  split_ifs <;> rfl

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  (hq : q ∈ wallSource p i j β) (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1)

include h hq hS hzS in
/-- **The retraction is defined on the segment**, where it keeps the radial coordinates positive
outside the narrower bands. -/
theorem IsStage.segPoint_mem {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (segPoint R W G p j β zS.2.proj q σ, 0) ∈ (R zS.2.proj).O j ∧
      ∀ m' : Fin (i : ℕ), j ≤ m'.castSucc →
        W / 4 ≤ (wallFun p i j β q).1 (radialCoord k m') →
          0 < (linkBandCoords (R zS.2.proj).N i.isLt).radial m'
            ((R zS.2.proj).R j (segPoint R W G p j β zS.2.proj q σ, 0)) := by
  obtain ⟨N, O, F, hF⟩ := h.approx β
  obtain ⟨y, y', u, v, hy, -, hy', hu, hO, hseg⟩ := hF.source j q hq
  obtain ⟨h1, h2, -⟩ := hseg zS.2.proj ⟨zS, hS, hzS, rfl⟩ σ hσ
  have hval : sourceApprox i W G p j β q = extendZero N (F j (y, u.toAmbient)) := by
    rw [sourceApprox, hu, ← hy, hF.apply_extendZero hO]
  have he : segPoint R W G p j β zS.2.proj q σ =
      fun c : Fin (R zS.2.proj).N => extendZero N ((1 - σ) • y' + σ • F j (y, u.toAmbient)) c := by
    funext c
    simp only [segPoint, hval, ← hy', restrictSeq, extendZero, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  rw [he]
  refine ⟨h1, fun m' hm hW => h2 m' hm ?_⟩
  show W / 4 ≤ radialFunctional N k m' y
  rwa [radialFunctional_apply, hy, freePart_radialCoord]

include h hX hk hq in
/-- **A source in a band lies over one of the deeper stratum**, differing from it as the old link
points do. -/
theorem IsStage.exists_source_band {m' : Fin (i : ℕ)} (hj : j ≤ m'.castSucc)
    (hlt : (wallFun p i j β q).1 (radialCoord k m') < W) :
    ∃ eS, (q.1, eS) ∈ wallSource p i m'.succ β ∧
      ((linkSlots k i m').indicator (linkEmb k i q.2.1) = linkEmb k i eS.1 ∧
        (linkSlots k i m').indicator (linkEmb k i q.2.2) = linkEmb k i eS.2) ∧
      ((linkSlots k i m').indicator (freePart k i (wallFun p i j β q).1) =
          freePart k i (wallFun p i m'.succ β (q.1, eS)).1 ∧
        (linkSlots k i m').indicator (freePart k i (wallFun p i j β q).2) =
          freePart k i (wallFun p i m'.succ β (q.1, eS)).2) ∧
      (linkEmb k i q.2.1 - freePart k i (wallFun p i j β q).1 =
          linkEmb k i eS.1 - freePart k i (wallFun p i m'.succ β (q.1, eS)).1 ∧
        linkEmb k i q.2.2 - freePart k i (wallFun p i j β q).2 =
          linkEmb k i eS.2 - freePart k i (wallFun p i m'.succ β (q.1, eS)).2) ∧
      linkEmb k i q.2.1 (radialCoord k m') = (wallFun p i j β q).1 (radialCoord k m') := by
  obtain ⟨eS, hqS, ⟨hi1, hi2⟩, ⟨hd1, hd2⟩, hr⟩ :=
    exists_band_source h.flat h.pos h.straight hX hk m' hj hq hlt
  obtain ⟨zS, hzS, hzS1, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨hfix1, hfix2⟩ := indicator_linkSlots_of_mem_linkVectors hX
    (mem_linkVectors_of_mem_wallSource hqS hzS hzS1)
  have hind : ∀ a b c d : ℕ → ℝ, a - b = c - d → (linkSlots k i m').indicator b = d →
      (linkSlots k i m').indicator c = c → (linkSlots k i m').indicator a = c := by
    intro a b c d hab hb hc
    have h1 : a = c - d + b := by rw [← hab, sub_add_cancel]
    have hd : (linkSlots k i m').indicator d = d := by
      rw [← hb, indicator_indicator, inter_self]
    rw [h1, indicator_add', indicator_sub', hb, hc, hd, sub_add_cancel]
  exact ⟨eS, hqS, ⟨hind _ _ _ _ hd1 hi1 hfix1, hind _ _ _ _ hd2 hi2 hfix2⟩, ⟨hi1, hi2⟩,
    ⟨hd1, hd2⟩, hr⟩

include h hX hk hq in
/-- **The approximation is a product in the bands** at the sources. -/
theorem IsStage.exists_approx_band {m' : Fin (i : ℕ)} (hj : j ≤ m'.castSucc)
    (hlt : (wallFun p i j β q).1 (radialCoord k m') < W / 2) :
    ∃ eS, (q.1, eS) ∈ wallSource p i m'.succ β ∧
      (linkSlots k i m').indicator (linkEmb k i q.2.1) = linkEmb k i eS.1 ∧
      (linkSlots k i m').indicator (linkEmb k i q.2.2) = linkEmb k i eS.2 ∧
      (linkSlots k i m').indicator (sourceApprox i W G p j β q) =
        sourceApprox i W G p m'.succ β (q.1, eS) ∧
      sourceApprox i W G p j β q -
          (linkSlots k i m').indicator (sourceApprox i W G p j β q) =
        linkEmb k i q.2.1 - linkEmb k i eS.1 ∧
      0 ≤ q.2.1 (radialCoord i m') ∧
      (wallFun p i j β q).1 (radialCoord k m') = q.2.1 (radialCoord i m') := by
  have hW := h.pos
  obtain ⟨eS, hqS, ⟨hE1, hE2⟩, ⟨hi1, hi2⟩, ⟨hd1, hd2⟩, hr⟩ :=
    h.exists_source_band hX hk hq hj (by linarith)
  obtain ⟨zS, hzS, hzS1, hlk⟩ := mem_wallSource_iff.1 hq
  have hr' : (wallFun p i j β q).1 (radialCoord k m') = q.2.1 (radialCoord i m') := by
    rw [← hr, ← Collar.linkCoord_radialCoord m'.isLt i.isLt.le]
    exact linkEmb_apply_linkCoord i.isLt.le _ _
  have h0 : 0 ≤ q.2.1 (radialCoord i m') :=
    StrataSmoothing.radial_nonneg_of_mem_linkVectors
      (SingularityShape.isLinkFibre_toStructured hX i) hlk (by
        have := m'.isLt
        have : (j : ℕ) ≤ m' := hj
        unfold radialCoord
        omega)
  obtain ⟨N, O, F, hF⟩ := h.approx β
  obtain ⟨y, y', u, v, hy, -, hy', hu, hO, -⟩ := hF.source j q hq
  have hyr : |(linkBandCoords N i.isLt).radial m' y| < W / 2 := by
    show |radialFunctional N k m' y| < W / 2
    rw [radialFunctional_apply, hy, freePart_radialCoord, abs_of_nonneg (hr' ▸ h0)]
    exact hlt
  obtain ⟨hPO, hFb⟩ := hF.band m' j hj (y, u.toAmbient) hO hyr
  dsimp only at hPO hFb
  have hsupp := hF.support m' ((linkBandCoords N i.isLt).proj m' y, u.toAmbient) hPO
    ((linkBandCoords N i.isLt).proj_proj le_rfl y).1
  have hSy : extendZero N ((linkBandCoords N i.isLt).proj m' y) =
      freePart k i (wallFun p i m'.succ β (q.1, eS)).1 := by
    show extendZero N (keepCoords N _ y) = _
    rw [extendZero_keepCoords, hy, hi1]
  have hA : sourceApprox i W G p j β q = extendZero N (F j (y, u.toAmbient)) := by
    rw [sourceApprox, hu, ← hy, hF.apply_extendZero hO]
  have hAS : sourceApprox i W G p m'.succ β (q.1, eS) =
      extendZero N (F m'.succ ((linkBandCoords N i.isLt).proj m' y, u.toAmbient)) := by
    rw [sourceApprox, hu, ← hSy, hF.apply_extendZero hPO]
  have hproj : (linkSlots k i m').indicator (sourceApprox i W G p j β q) =
      sourceApprox i W G p m'.succ β (q.1, eS) := by
    rw [hA, hAS, ← extendZero_keepCoords]
    exact congrArg (extendZero N) (by
      show (linkBandCoords N i.isLt).proj m' _ = _
      rw [hFb, BandCoords.proj_replace m' y hsupp])
  refine ⟨eS, hqS, hE1, hE2, hproj, ?_, h0, hr'⟩
  rw [hproj, hA, hAS, hFb]
  funext c
  have hdc := congrFun hd1 c
  have hyc := congrFun hy c
  have hSc := congrFun hSy c
  simp only [BandCoords.replace, extendZero, Pi.sub_apply, Pi.add_apply] at hdc hyc hSc ⊢
  split_ifs at hyc hSc ⊢ <;> linarith

include h hX hk hq hS hzS in
/-- **In a band the segment is a product**, and so is its retraction. -/
theorem IsStage.exists_segment_band {m' : Fin (i : ℕ)} (hj : j ≤ m'.castSucc)
    (hlt : (wallFun p i j β q).1 (radialCoord k m') < W / 2) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    let r := R zS.2.proj
    let B := linkBandCoords r.N i.isLt
    let y := restrictSeq r.N (linkEmb k i q.2.1)
    ∃ eS, (q.1, eS) ∈ wallSource p i m'.succ β ∧
      (linkSlots k i m').indicator (linkEmb k i q.2.1) = linkEmb k i eS.1 ∧
      (linkSlots k i m').indicator (linkEmb k i q.2.2) = linkEmb k i eS.2 ∧
      y ∈ linkDouble X.toStructured i zS.2.proj r.N j ∧
      |B.radial m' y| < r.c / 2 ∧ 0 ≤ B.radial m' y ∧
      B.proj m' (segPoint R W G p m'.succ β zS.2.proj (q.1, eS) σ) =
        segPoint R W G p m'.succ β zS.2.proj (q.1, eS) σ ∧
      (segPoint R W G p m'.succ β zS.2.proj (q.1, eS) σ, 0) ∈ r.O m'.succ ∧
      B.replace m' y (segPoint R W G p m'.succ β zS.2.proj (q.1, eS) σ) =
        segPoint R W G p j β zS.2.proj q σ ∧
      ∃ b, B.proj m' y ∈ linkLabelDouble X.toStructured i zS.2.proj r.N m'.succ b ∧
        r.R m'.succ (segPoint R W G p m'.succ β zS.2.proj (q.1, eS) σ, 0) ∈
          linkLabelDouble X.toStructured i zS.2.proj r.N m'.succ b := by
  intro r B y
  obtain ⟨eS, hqS, hE1, hE2, hAS, hdiff, h0, hrad⟩ := h.exists_approx_band hX hk hq hj hlt
  have hreg := isRegularLink_toStructured hk hX i
  have hlk := mem_linkVectors_of_mem_wallSource hq hS hzS
  have hlkS := mem_linkVectors_of_mem_wallSource hqS hS hzS
  have hXf := SingularityShape.isLinkFibre_toStructured hX i
  have hy : y ∈ linkDouble X.toStructured i zS.2.proj r.N j :=
    restrictSeq_mem_linkDouble hlk
      (fun _ hp => StrataSmoothing.radial_nonneg_of_mem_linkVectors hXf hlk hp)
      ((hreg j).zero_mem hlk)
  have hyS : restrictSeq r.N (linkEmb k i eS.1) ∈
      linkDouble X.toStructured i zS.2.proj r.N m'.succ :=
    restrictSeq_mem_linkDouble hlkS
      (fun _ hp => StrataSmoothing.radial_nonneg_of_mem_linkVectors hXf hlkS hp)
      ((hreg m'.succ).zero_mem hlkS)
  have hPy : B.proj m' y = restrictSeq r.N (linkEmb k i eS.1) := by
    show keepCoords r.N _ (restrictSeq r.N _) = _
    rw [keepCoords_restrictSeq, hE1]
  have hr : B.radial m' y = q.2.1 (radialCoord i m') := by
    show radialFunctional r.N k m' y = _
    rw [radialFunctional_apply]
    show extendZero (R zS.2.proj).N (restrictSeq (R zS.2.proj).N (linkEmb k i q.2.1)) _ = _
    rw [(extendZero_restrictSeq_linkVectors hlk).1,
      ← Collar.linkCoord_radialCoord m'.isLt i.isLt.le]
    exact linkEmb_apply_linkCoord i.isLt.le _ _
  have hc : |B.radial m' y| < r.c / 2 := by
    rw [hr, abs_of_nonneg h0]
    linarith [h.width β zS hS, h.pos]
  have hproj : ∀ s : ℝ, B.proj m' (segPoint R W G p m'.succ β zS.2.proj (q.1, eS) s) =
      segPoint R W G p m'.succ β zS.2.proj (q.1, eS) s := fun s => by
    show keepCoords r.N _ (restrictSeq r.N _) = restrictSeq r.N _
    rw [keepCoords_restrictSeq]
    refine congrArg _ ?_
    dsimp only
    rw [← hAS, ← hE1]
    funext c
    by_cases hc : c ∈ linkSlots k i m' <;> simp [indicator, hc]
  have hsplit : ∀ s : ℝ, B.replace m' y (segPoint R W G p m'.succ β zS.2.proj (q.1, eS) s) =
      segPoint R W G p j β zS.2.proj q s := fun s => by
    rw [BandCoords.replace, hPy]
    funext c
    have hc := congrFun hdiff (c : ℕ)
    rw [hAS] at hc
    simp only [segPoint, y, restrictSeq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hc ⊢
    linear_combination (-s) * hc
  have hO : ∀ s ∈ Icc (0 : ℝ) 1,
      (segPoint R W G p m'.succ β zS.2.proj (q.1, eS) s, 0) ∈ r.O m'.succ := fun s hs =>
    (h.segPoint_mem hqS hS hzS hs).1
  obtain ⟨b, hb⟩ := exists_mem_linkLabelDouble_path hX (i.isLt.trans_le hk)
    (γ := fun s => r.R m'.succ (segPoint R W G p m'.succ β zS.2.proj (q.1, eS) s, 0))
    (((r.isBandedRetraction.contDiffOn m'.succ).continuousOn).comp
      (((continuous_pi fun c : Fin r.N => by
        simp only [segPoint, restrictSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop).prodMk continuous_const).continuousOn) hO)
    fun s hs => r.isBandedRetraction.mem m'.succ _ (hO s hs)
  have hb0 : B.proj m' y ∈ linkLabelDouble X.toStructured i zS.2.proj r.N m'.succ b := by
    have h1 := hb 0 (left_mem_Icc.2 zero_le_one)
    have h2 : segPoint R W G p m'.succ β zS.2.proj (q.1, eS) 0 =
        restrictSeq r.N (linkEmb k i eS.1) := by
      simp [segPoint, r]
    rw [h2, show r.R m'.succ (restrictSeq r.N (linkEmb k i eS.1), 0) =
        restrictSeq r.N (linkEmb k i eS.1) from
      r.isBandedRetraction.eq_self m'.succ (_, 0) hyS] at h1
    rwa [hPy]
  exact ⟨eS, hqS, hE1, hE2, hy, hc, hr ▸ h0, hproj σ, hO σ hσ, hsplit σ, b, hb0, hb σ hσ⟩

include h hX hk hq hS hzS in
/-- **The retracted segment lies in the orthant.** -/
theorem IsStage.retract_segPoint_nonneg {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {p' : ℕ}
    (hp : p' < (i : ℕ) - (j : ℕ)) :
    0 ≤ linkProj k i (extendZero (R zS.2.proj).N
      ((R zS.2.proj).R j (segPoint R W G p j β zS.2.proj q σ, 0))) p' := by
  obtain ⟨m', rfl, hj⟩ : ∃ m' : Fin (i : ℕ), radialCoord i m' = p' ∧ j ≤ m'.castSucc := by
    refine ⟨⟨(i : ℕ) - 1 - p', by omega⟩, by unfold radialCoord; simp only; omega, ?_⟩
    show (j : ℕ) ≤ (i : ℕ) - 1 - p'
    omega
  show 0 ≤ extendZero _ _ (linkCoord k i (radialCoord i m'))
  rw [Collar.linkCoord_radialCoord m'.isLt i.isLt.le, ← radialFunctional_apply]
  rcases le_or_gt (W / 4) ((wallFun p i j β q).1 (radialCoord k m')) with hW | hW
  · exact ((h.segPoint_mem hq hS hzS hσ).2 m' hj hW).le
  obtain ⟨eS, hqS, -, -, hy, hc, h0, hz, hzO, hsplit, b, hby, hbz⟩ :=
    h.exists_segment_band hX hk hq hS hzS hj (by linarith [h.pos]) hσ
  have hval := ((R zS.2.proj).replace hX (i.isLt.trans_le hk) hj hy hc hz hzO
    (by rw [hsplit]; exact (h.segPoint_mem hq hS hzS hσ).1) hby hbz).1
  rw [hsplit] at hval
  show 0 ≤ (linkBandCoords (R zS.2.proj).N i.isLt).radial m' _
  rw [hval, BandCoords.radial_replace m' _ ((R zS.2.proj).proj_apply m' hzO)]
  exact h0

include h hX hk hq hS hzS in
/-- **The retracted segment has one label**, that of the old link point. -/
theorem IsStage.exists_segment_label :
    ∃ b, restrictSeq (R zS.2.proj).N (linkEmb k i q.2.1) ∈
        linkLabelDouble X.toStructured i zS.2.proj (R zS.2.proj).N j b ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, (R zS.2.proj).R j (segPoint R W G p j β zS.2.proj q σ, 0) ∈
        linkLabelDouble X.toStructured i zS.2.proj (R zS.2.proj).N j b := by
  have hlk := mem_linkVectors_of_mem_wallSource hq hS hzS
  have hy : restrictSeq (R zS.2.proj).N (linkEmb k i q.2.1) ∈
      linkDouble X.toStructured i zS.2.proj (R zS.2.proj).N j :=
    restrictSeq_mem_linkDouble hlk (fun _ hp => StrataSmoothing.radial_nonneg_of_mem_linkVectors
      (SingularityShape.isLinkFibre_toStructured hX i) hlk hp)
      ((isRegularLink_toStructured hk hX i j).zero_mem hlk)
  obtain ⟨b, hb⟩ := exists_mem_linkLabelDouble_path hX (i.isLt.trans_le hk)
    (γ := fun s => (R zS.2.proj).R j (segPoint R W G p j β zS.2.proj q s, 0))
    ((((R zS.2.proj).isBandedRetraction.contDiffOn j).continuousOn).comp
      (((continuous_pi fun c : Fin (R zS.2.proj).N => by
        simp only [segPoint, restrictSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop).prodMk continuous_const).continuousOn)
      fun s hs => (h.segPoint_mem hq hS hzS hs).1)
    fun s hs => (R zS.2.proj).isBandedRetraction.mem j _ (h.segPoint_mem hq hS hzS hs).1
  refine ⟨b, ?_, hb⟩
  have h1 := hb 0 (left_mem_Icc.2 zero_le_one)
  rwa [show segPoint R W G p j β zS.2.proj q 0 = restrictSeq (R zS.2.proj).N (linkEmb k i q.2.1) by
    simp [segPoint], show (R zS.2.proj).R j (restrictSeq (R zS.2.proj).N (linkEmb k i q.2.1), 0) =
      restrictSeq (R zS.2.proj).N (linkEmb k i q.2.1) from
      (R zS.2.proj).isBandedRetraction.eq_self j (_, 0) hy] at h1

end CobordismSingularities.Extend
