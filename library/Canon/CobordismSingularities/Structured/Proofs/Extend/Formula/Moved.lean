import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Curves

/-!
# The moved points of a stage

The moved point differs from the point by a function of the free part, the squashed point of the
stratum and the profile of the band.  So it keeps the coordinates outside those of the link or of
the stratum, and commutes with the radial coordinates from that of the band on.

## Main results

* `CobordismSingularities.Extend.IsStage.moveVector_coord`: the coordinates that stay.
* `CobordismSingularities.Extend.IsStage.moveVector_band`: constant near the wall.
* `CobordismSingularities.Extend.IsStage.moveVector_slide`: along the deeper bands.
* `CobordismSingularities.Extend.IsStage.moveVector_radial_pos`: the shallower radial coordinates
  stay positive.
-/

open Filter HigherBord Set Topology Function

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {x : (X.toStructured.bundle i.succ).Base} {q : FamilyVector n l × PointVector}
  {zS : X.toStructured.Graph i.succ l} {a b : ℝ}

/-- **The displacement** depends on the free part, the squashed point of the stratum and the
profile of the band alone. -/
theorem movedPoint_congr {y y' : TotalInf n l} (hfree : freePart k i y.1 = freePart k i y'.1)
    (hsq : squashPoint k i W (stratumPoint k i y) = squashPoint k i W (stratumPoint k i y'))
    (hprof : bandProfile (W / 4) (y.1 (radialCoord k i)) =
      bandProfile (W / 4) (y'.1 (radialCoord k i))) (c : ℕ) :
    movedPoint X i R W τ A C G x j β y c =
      y.1 c + (movedPoint X i R W τ A C G x j β y' c - y'.1 c) := by
  have hs : y.2.2 = y'.2.2 := (congrArg (fun u : TotalInf n l => u.2.2) hsq :)
  simp only [movedPoint, approxValue, hfree, hsq, hprof, hs, Pi.add_apply, Pi.sub_apply]
  ring

/-- **A coordinate that the target and the free part leave at zero stays.** -/
theorem movedPoint_apply_of_zero {y : TotalInf n l} {c : ℕ}
    (hc : ∀ b, blockCoord k i b ≠ c) (hq : freePart k i y.1 c = 0)
    (he : retract X i R x j (approxValue i W G j β y) c = 0) :
    movedPoint X i R W τ A C G x j β y c = y.1 c := by
  simp [movedPoint, isotopy_of_forall_ne _ _ _ _ _ _ hc, hq, he]

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

include h hX hk in
/-- Along a vector in the band a coordinate outside those of the link or of the stratum stays. -/
theorem IsStage.movedPoint_eventually_coord (hq : q ∈ wallSource p i j β)
    (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1) (ha : 0 ≤ a) (ha' : a < W) {c : ℕ}
    (hc : c ∉ range (linkCoord k i) ∨ c ∉ stratumCoords k (j : ℕ)) :
    ∀ᶠ t in 𝓝 0,
      movedPoint X i R W τ A C G zS.2.proj j β (lineMap (bandVector p i j β q a b) t) c =
      (lineMap (bandVector p i j β q a b) t).1 c := by
  obtain ⟨-, -, hO⟩ := h.retract_curve hX hk (a := a) (b := b) hq hS hzS
  have hblock : ∀ b, blockCoord k i b ≠ c := fun b hb => by
    obtain ⟨h1, h2⟩ := blockCoord_mem_coords (i := i) (Nat.le_of_lt_succ j.isLt) b
    rw [hb] at h1 h2
    exact hc.elim (fun h => h h1) fun h => h h2
  obtain ⟨z, hz, hzb⟩ :=
    bandVector_mem h.flat (isRegularLink_toStructured hk hX i j) hq ha ha' b
  refine hO.mono fun t ht => movedPoint_apply_of_zero hblock ?_ ?_
  · rw [freePart_eq_indicator i.isLt.le]
    by_cases hr : c ∈ range (linkCoord k i)
    · obtain ⟨h1, h2⟩ := p.2.2.1 _ β z hz c (hc.resolve_left fun h => h hr)
      rw [hzb] at h1 h2
      simp [indicator_of_mem hr, lineMap, h1, h2]
    · exact indicator_of_notMem hr _
  · obtain ⟨e, he, heq⟩ := retract_mem_linkDouble (R := R) ht
    rw [heq]
    exact apply_eq_zero_of_mem_linkDouble hX he hc

variable {z : FamilyVector n l}
  (hz : z ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)

include h hz in
/-- A vector of a stratum is away from the band or a moved vector of the wall under a label. -/
theorem IsStage.le_or_exists_band :
    3 * W / 16 ≤ z.1.1 (radialCoord k i) ∨
      ∃ q ∈ wallSource p i j β, ∃ zS ∈ p.strata i.succ β, ∃ a b : ℝ, zS.1 = q.1 ∧ 0 ≤ a ∧
        a < W ∧
        z = bandVector p i j β q a b ∧ zS.1 = stratumPart k i z := by
  refine (le_or_gt (3 * W / 16) (z.1.1 (radialCoord k i))).imp id fun hlt => ?_
  have hW := h.pos
  obtain ⟨q, hq, ha, he⟩ := exists_eq_bandVector h.flat hz (by linarith)
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  refine ⟨q, hq, zS, hS, _, _, hzS, ha, by linarith, he, ?_⟩
  rw [hzS, he, stratumPart_bandVector hq]

include h hX hk hz in
/-- **The coordinates outside those of the link stay, and those outside the stratum vanish.** -/
theorem IsStage.moveVector_coord :
    (∀ c ∉ range (linkCoord k i), (moveVector X i R W τ A C G p j β z).1.1 c = z.1.1 c ∧
      (moveVector X i R W τ A C G p j β z).2.1 c = z.2.1 c) ∧
    ∀ c ∉ stratumCoords k (j : ℕ), (moveVector X i R W τ A C G p j β z).1.1 c = 0 ∧
      (moveVector X i R W τ A C G p j β z).2.1 c = 0 := by
  obtain ⟨z₀, hz₀, rfl⟩ := id hz
  have key : ∀ c, c ∉ range (linkCoord k i) ∨ c ∉ stratumCoords k (j : ℕ) →
      (moveVector X i R W τ A C G p j β z₀.1).1.1 c = z₀.1.1.1 c ∧
        (moveVector X i R W τ A C G p j β z₀.1).2.1 c = z₀.1.2.1 c := fun c hc => by
    rcases h.le_or_exists_band hz with hle | ⟨q, hq, zS, hS, a, b, hzS, ha, ha', he, hst⟩
    · rw [moveVector_eq_self_of_le h.pos hle]
      exact ⟨rfl, rfl⟩
    · rw [moveVector_of_label hS hst]
      have hev := h.movedPoint_eventually_coord (τ := τ) (b := b) hX hk hq hS hzS ha ha' hc
      rw [← he] at hev
      refine ⟨hev.self_of_nhds.trans (by simp [lineMap]), ?_⟩
      refine (Filter.EventuallyEq.deriv_eq hev).trans ?_
      simp [lineMap]
  exact ⟨fun c hc => key c (Or.inl hc), fun c hc =>
    ⟨(key c (Or.inr hc)).1.trans (p.2.2.1 _ β z₀ hz₀ c hc).1,
      (key c (Or.inr hc)).2.trans (p.2.2.1 _ β z₀ hz₀ c hc).2⟩⟩

/-- Setting a coordinate along a curve sets it in the start and velocity. -/
theorem curveVector_update (γ : ℝ → ℕ → ℝ) (r : ℕ) (a b : ℝ) :
    curveVector (fun t => update (γ t) r (a + t * b)) =
      (update (curveVector γ).1 r a, update (curveVector γ).2 r b) := by
  refine Prod.ext (by simp [curveVector]) (funext fun c => ?_)
  show deriv (fun t => update (γ t) r (a + t * b) c) 0 = update (curveVector γ).2 r b c
  rcases eq_or_ne c r with rfl | hc
  · simp
  · simp only [update_of_ne hc]
    rfl

/-- Where the displacement is the same, setting a kept coordinate commutes with moving. -/
theorem moveVector_setCoord {r : ℕ} {zS zS' : X.toStructured.Graph i.succ l}
    {z' : FamilyVector n l}
    (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = stratumPart k i z)
    (hS' : zS' ∈ p.strata i.succ β) (hzS' : zS'.1 = stratumPart k i z')
    (hlab : zS'.2.proj = zS.2.proj) (he : z' = setCoord r a b z)
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      freePart k i (lineMap z' t).1 = freePart k i (lineMap z t).1 ∧
      squashPoint k i W (stratumPoint k i (lineMap z' t)) =
        squashPoint k i W (stratumPoint k i (lineMap z t)) ∧
      bandProfile (W / 4) ((lineMap z' t).1 (radialCoord k i)) =
        bandProfile (W / 4) ((lineMap z t).1 (radialCoord k i)) ∧
      movedPoint X i R W τ A C G zS.2.proj j β (lineMap z t) r = (lineMap z t).1 r) :
    moveVector X i R W τ A C G p j β z' =
      setCoord r a b (moveVector X i R W τ A C G p j β z) := by
  rw [moveVector_of_label hS hzS, moveVector_of_label hS' hzS', hlab]
  have hc : curveVector (fun t => movedPoint X i R W τ A C G zS.2.proj j β (lineMap z' t)) =
      curveVector (fun t =>
        update (movedPoint X i R W τ A C G zS.2.proj j β (lineMap z t)) r (a + t * b)) := by
    refine curveVector_congr (hev.mono fun t ht => funext fun c => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := ht
    rw [movedPoint_congr h1 h2 h3]
    rcases eq_or_ne c r with rfl | hne
    · rw [h4, update_self]
      simp [he, lineMap, setCoord]
    · rw [update_of_ne hne]
      simp [he, lineMap, setCoord, hne]
  rw [hc, curveVector_update, he]
  rfl

/-- The radial coordinate of a line with small start stays small. -/
theorem eventually_abs_line_le {a b δ : ℝ} (ha : |a| < δ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |a + t * b| ≤ δ := by
  have h : Continuous fun t : ℝ => |a + t * b| := by fun_prop
  filter_upwards [(h.tendsto 0).eventually (gt_mem_nhds (by simpa using ha))] with t ht
  exact ht.le

include h hX hk in
/-- **Near the wall the moved vectors are constant along the radial coordinate.** -/
theorem IsStage.moveVector_band (hq : q ∈ wallSource p i j β) (ha : 0 ≤ a) (ha' : a < W / 16) :
    moveVector X i R W τ A C G p j β (bandVector p i j β q a b) =
      setCoord (radialCoord k i) a b
        (moveVector X i R W τ A C G p j β (wallImage p i j β q)) := by
  have hW := h.pos
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  rw [← bandVector_zero hq]
  have hst : ∀ a b, zS.1 = stratumPart k i (bandVector p i j β q a b) := fun a b => by
    rw [hzS, stratumPart_bandVector hq]
  refine moveVector_setCoord hS (hst 0 0) hS (hst a b) rfl (setCoord_bandVector q 0 0 a b).symm ?_
  filter_upwards [eventually_abs_line_le (b := b)
      (show |a| < W / 16 by rwa [abs_of_nonneg ha]),
    h.movedPoint_eventually_coord (τ := τ) (b := (0 : ℝ)) hX hk hq hS hzS le_rfl hW
      (c := radialCoord k i) (Or.inl (radialCoord_notMem_range i))] with t h1 h4
  have hsame : ∀ c, c ≠ radialCoord k i → (lineMap (bandVector p i j β q a b) t).1 c =
      (lineMap (bandVector p i j β q 0 0) t).1 c := fun c hc => by
    simp [lineMap, bandVector, setCoord, hc]
  have h2 : stratumPoint k i (lineMap (bandVector p i j β q a b) t) =
      stratumPoint k i (lineMap (bandVector p i j β q 0 0) t) :=
    Prod.ext (indicator_congr fun c hc => hsame c
      fun h : c = _ => radialCoord_notMem_stratumCoords i.isLt (h ▸ hc)) rfl
  refine ⟨freePart_congr fun c hc =>
      hsame c fun h : c = _ => radialCoord_notMem_range i (h ▸ hc),
    by rw [h2], ?_, h4⟩
  have hW4 : 0 < W / 4 := by linarith
  rw [bandProfile_eq_one hW4, bandProfile_eq_one hW4]
  · simp only [lineMap, Pi.add_apply, Pi.smul_apply, bandVector_radial, smul_eq_mul]
    simp only [mul_zero, add_zero, abs_zero]
    linarith
  · simp only [lineMap, Pi.add_apply, Pi.smul_apply, bandVector_radial, smul_eq_mul]
    linarith

include h hX hk hz in
/-- **The moved vectors commute with the deeper radial coordinates.** -/
theorem IsStage.moveVector_slide {i' : Fin k} (hi : i < i')
    (hlt : z.1.1 (radialCoord k i') < W / 4) (ha : 0 ≤ a) (ha' : a < W / 4) :
    moveVector X i R W τ A C G p j β (setCoord (radialCoord k i') a b z) =
      setCoord (radialCoord k i') a b (moveVector X i R W τ A C G p j β z) := by
  have hW := h.pos
  have hr : radialCoord k i' ∈ stratumCoords k ((i : ℕ) + 1) :=
    radialCoord_mem_stratumCoords hi i'.isLt
  have hrange : radialCoord k i' ∉ range (linkCoord k i) := fun h' =>
    ((mem_range_linkCoord i.isLt).1 h').1 hr
  have hne : radialCoord k i ≠ radialCoord k i' := fun e =>
    radialCoord_notMem_stratumCoords i.isLt (e ▸ hr)
  rcases h.le_or_exists_band hz with
    hle | ⟨q, hq, zS, hS, a₀, b₀, hzS, ha₀, ha₀', he, hst⟩
  · rw [moveVector_eq_self_of_le hW hle, moveVector_eq_self_of_le hW]
    simpa [setCoord, hne] using hle
  have hqr : zS.1.1.1 (radialCoord k i') = z.1.1 (radialCoord k i') := by
    rw [hst]
    exact indicator_of_mem hr _
  have h0 : 0 ≤ z.1.1 (radialCoord k i') :=
    hqr ▸ radialCoord_nonneg h.flat hi hS (by rw [hqr]; linarith)
  let i₀ : Fin (i' : ℕ) := ⟨i, hi⟩
  obtain ⟨zS', hS', hz1, hlab⟩ := exists_mem_setCoord p i' i₀ β
    (isRegularLink_toStructured hk hX i' i₀.succ) (h.flat.collared i' i₀.succ β) (zS' := zS) hS
    (by rw [hqr]; linarith) a b ha (by linarith)
  have hst' : zS'.1 = stratumPart k i (setCoord (radialCoord k i') a b z) := by
    rw [hz1, hst]
    refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) (Prod.ext (funext fun c => ?_) rfl) <;>
    · rcases eq_or_ne c (radialCoord k i') with rfl | hc
      · simp [setCoord, stratumPart, stratumPoint, indicator_of_mem hr]
      · by_cases hm : c ∈ stratumCoords k ((i : ℕ) + 1) <;>
          simp [setCoord, stratumPart, stratumPoint, hc, hm]
  refine moveVector_setCoord hS hst hS' hst' hlab rfl ?_
  have hev := h.movedPoint_eventually_coord (τ := τ) (b := b₀) hX hk hq hS hzS ha₀ ha₀'
    (c := radialCoord k i') (Or.inl hrange)
  rw [← he] at hev
  filter_upwards [eventually_abs_line_le (b := b)
      (show |a| < W / 2 by rw [abs_of_nonneg ha]; linarith),
    eventually_abs_line_le (b := z.2.1 (radialCoord k i'))
      (show |z.1.1 (radialCoord k i')| < W / 2 by rw [abs_of_nonneg h0]; linarith), hev]
    with t h1 h2 h4
  have hsame : ∀ c, c ≠ radialCoord k i' →
      (lineMap (setCoord (radialCoord k i') a b z) t).1 c = (lineMap z t).1 c := fun c hc => by
    simp [lineMap, setCoord, hc]
  refine ⟨freePart_congr fun c hc => hsame c fun h : c = _ => hrange (h ▸ hc), ?_,
    by rw [hsame _ hne], h4⟩
  refine Prod.ext (funext fun c => ?_) rfl
  rcases eq_or_ne c (radialCoord k i') with rfl | hc
  · have hlt' : radialCoord k i' < k - ((i : ℕ) + 1) := by
      unfold radialCoord
      omega
    simp only [squashPoint, stratumPoint, indicator_of_mem hr, if_pos hlt']
    rw [squashCoord_eq_zero hW, squashCoord_eq_zero hW]
    · simpa [lineMap] using h2
    · simpa [lineMap, setCoord] using h1
  · by_cases hm : c ∈ stratumCoords k ((i : ℕ) + 1) <;>
      simp [squashPoint, stratumPoint, hm, hsame c hc]

include h hX hk hz in
/-- **The shallower radial coordinates stay positive.** -/
theorem IsStage.moveVector_radial_pos {i' : Fin (i : ℕ)} (hj : j ≤ i'.castSucc)
    (hle : W / 16 ≤ z.1.1 (radialCoord k i')) :
    0 < (moveVector X i R W τ A C G p j β z).1.1 (radialCoord k i') := by
  have hW := h.pos
  rcases h.le_or_exists_band hz with hle' | ⟨q, hq, zS, hS, a₀, b₀, hzS, -, -, he, hst⟩
  · rw [moveVector_eq_self_of_le hW hle']
    linarith
  rw [moveVector_of_label hS hst]
  have hne : radialCoord k i' ≠ radialCoord k i := by
    have := i'.isLt
    have := i.isLt
    unfold radialCoord
    omega
  have hwall : (wallFun p i j β q).1 (radialCoord k i') = z.1.1 (radialCoord k i') := by
    simp [he, bandVector, setCoord, wallImage, hne]
  have hpt : stratumPoint k i z.1 = q.1.1 :=
    (congrArg Prod.fst (hst.symm.trans hzS) :)
  have htarget : 0 < retract X i R zS.2.proj j (approxValue i W G j β z.1) (radialCoord k i') := by
    have hseg : restrictSeq (R zS.2.proj).N (approxValue i W G j β z.1) =
        segPoint R W G p j β zS.2.proj q 1 := by
      rw [approxValue, hpt]
      simp only [segPoint, sub_self, zero_smul, one_smul, zero_add, sourceApprox, he,
        (freePart_bandVector q a₀ b₀).1]
    rw [retract, hseg, ← radialFunctional_apply]
    rcases le_or_gt (W / 4) (z.1.1 (radialCoord k i')) with hW4 | hW4
    · exact (h.segPoint_mem hq hS hzS (right_mem_Icc.2 zero_le_one)).2 i' hj (hwall ▸ hW4)
    obtain ⟨eS, -, -, -, -, -, h0, hr⟩ :=
      h.exists_approx_band hX hk hq hj (by rw [hwall]; linarith)
    obtain ⟨eS', hqS, -, -, hy, hc, -, hz', hzO, hsplit, b, hby, hbz⟩ :=
      h.exists_segment_band hX hk hq hS hzS hj (by rw [hwall]; linarith)
        (right_mem_Icc.2 zero_le_one)
    have hval := ((R zS.2.proj).replace hX (i.isLt.trans_le hk) hj hy hc hz' hzO
      (by rw [hsplit]; exact (h.segPoint_mem hq hS hzS (right_mem_Icc.2 zero_le_one)).1) hby hbz).1
    rw [hsplit] at hval
    show 0 < (linkBandCoords (R zS.2.proj).N i.isLt).radial i' _
    rw [hval, BandCoords.radial_replace i' _ ((R zS.2.proj).proj_apply i' hzO)]
    show 0 < radialFunctional _ k i' _
    rw [radialFunctional_apply,
      (extendZero_restrictSeq_linkVectors (mem_linkVectors_of_mem_wallSource hq hS hzS)).1,
      ← Collar.linkCoord_radialCoord i'.isLt i.isLt.le, linkEmb_apply_linkCoord i.isLt.le, ← hr,
      hwall]
    linarith
  show 0 < movedPoint X i R W τ A C G zS.2.proj j β (lineMap z 0) (radialCoord k i')
  have hblock : ∀ b, blockCoord k i b ≠ radialCoord k i' := fun b hb => by
    have := le_blockCoord (k := k) (i := i) b
    have := i'.isLt
    have := i.isLt
    unfold radialCoord at hb
    omega
  simp only [movedPoint, lineMap_zero, Pi.add_apply, Pi.sub_apply, freePart_radialCoord,
    isotopy_of_forall_ne _ _ _ _ _ _ hblock, sub_self, zero_add]
  have hzpos : 0 < z.1.1 (radialCoord k i') := by linarith
  set t := stepWeight (τ z.1.2.2.1 * bandProfile (W / 4) (z.1.1 (radialCoord k i)))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  rcases ht1.lt_or_eq with ht | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hzpos) (mul_nonneg ht0 htarget.le)
  · rw [ht]
    simpa using htarget

end CobordismSingularities.Extend
