import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Moved

/-!
# The moved vectors at the corners

Near a corner of the link a vector of a stratum is a vector of the deeper stratum plus one in
coordinates that the deeper stratum leaves free.  There the approximation is a product, the
retraction is one to first order and the isotopy is one, so the moved vector is the product with
the moved vector of the deeper stratum.

## Main results

* `CobordismSingularities.Extend.IsStage.approxValue_corner`: the approximation along such a
  vector.
* `CobordismSingularities.Extend.IsStage.retract_corner`: the retraction to first order.
* `CobordismSingularities.Extend.IsStage.moveVector_corner`: the moved vectors.
-/

open Filter HigherBord Set Topology Function

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {β : Fin m} {a b : ℝ}

/-- The coordinates of the deeper stratum at a corner, among those of the link, are its slots. -/
theorem mem_linkSlots_iff_of_range {i' : ℕ} {c : ℕ} (hc : c ∈ range (linkCoord k i)) :
    c ∈ linkSlots k i i' ↔ c ∈ stratumCoords k (i' + 1) := by
  obtain ⟨h1, h2⟩ := (mem_range_linkCoord i.isLt).1 hc
  simp [linkSlots, h1, h2]

/-- The vector of the corner in the coordinates that the deeper stratum leaves free. -/
def cornerOffset (k i' : ℕ) (a : ℝ) (e : ℕ → ℝ) : ℕ → ℝ :=
  Pi.single (radialCoord k i') a + linkEmb k i' e

/-- The offset vanishes on the coordinates of the deeper stratum and outside those of the link. -/
theorem cornerOffset_apply_eq_zero (i' : Fin (i : ℕ)) (a : ℝ) (e : ℕ → ℝ) {c : ℕ}
    (hc : c ∈ stratumCoords k ((i' : ℕ) + 1) ∨ c ∉ range (linkCoord k i)) :
    cornerOffset k i' a e c = 0 := by
  have hik := i'.isLt.trans i.isLt
  have hne : c ≠ radialCoord k i' := by
    rintro rfl
    refine hc.elim (radialCoord_notMem_stratumCoords hik) fun h => h ⟨radialCoord i i', ?_⟩
    exact Collar.linkCoord_radialCoord i'.isLt i.isLt.le
  have hemb : linkEmb k i' e c = 0 := linkEmb_eq_zero (fun d hd => by
    rcases hc with h | h
    · exact ((mem_range_linkCoord hik).1 ⟨d, hd⟩).1 h
    · refine h ⟨linkCoord i i' d, ?_⟩
      rw [Collar.linkCoord_linkCoord i'.isLt i.isLt.le, hd]) _
  simp [cornerOffset, hne, hemb]

/-- The offset is linear along a vector. -/
theorem cornerOffset_line (i' : Fin (i : ℕ)) (a b : ℝ) (e u : ℕ → ℝ) (t : ℝ) :
    cornerOffset k i' (a + t * b) (e + t • u) =
      cornerOffset k i' a e + t • cornerOffset k i' b u := by
  have hik := i'.isLt.trans i.isLt
  simp only [cornerOffset, linkEmb_add hik.le, linkEmb_smul hik.le, Pi.single_add, smul_add,
    show Pi.single (radialCoord k i') (t * b) = t • Pi.single (radialCoord k i') b by
      rw [← Pi.single_smul, smul_eq_mul]]
  abel

/-- A point of a link at a corner, moved. -/
theorem linkEmb_cornerPoint (i' : Fin (i : ℕ)) (a b : ℝ) (eS e : PointVector) :
    linkEmb k i (cornerPoint i i' a b eS e).1 = cornerOffset k i' a e.1 + linkEmb k i eS.1 ∧
      linkEmb k i (cornerPoint i i' a b eS e).2 = cornerOffset k i' b e.2 + linkEmb k i eS.2 := by
  have hm := i'.isLt
  have hi := i.isLt.le
  constructor <;>
  · simp only [cornerPoint, productPoint, cornerOffset, linkEmb_add hi, linkEmb_single hi,
      linkEmb_linkEmb hm hi, Collar.linkCoord_radialCoord hm hi]
    abel

variable {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)} {s z : FamilyVector n l} {e : PointVector}

/-- What a vector over a corner is: the offset added to one of the deeper stratum. -/
structure IsCornerLine (k : ℕ) (i' : ℕ) (a b : ℝ) (e : PointVector) (s z : FamilyVector n l) :
    Prop where
  line : ∀ t : ℝ, (lineMap z t).1 =
    cornerOffset k i' (a + t * b) (e.1 + t • e.2) + (lineMap s t).1
  snd : ∀ t : ℝ, (lineMap z t).2 = (lineMap s t).2
  zero : ∀ c ∉ stratumCoords k (i' + 1), s.1.1 c = 0 ∧ s.2.1 c = 0

section Line

variable (hz : IsCornerLine k i' a b e s z)

include hz in
/-- The deeper part vanishes off its coordinates. -/
theorem IsCornerLine.line_apply_eq_zero (t : ℝ) {c : ℕ}
    (hc : c ∉ stratumCoords k ((i' : ℕ) + 1)) :
    (lineMap s t).1 c = 0 := by
  simp [lineMap, hz.zero c hc]

include hz in
/-- The free parts, the points of the stratum and the radial coordinate of the band. -/
theorem IsCornerLine.parts (t : ℝ) :
    freePart k i (lineMap z t).1 =
        cornerOffset k i' (a + t * b) (e.1 + t • e.2) + freePart k i (lineMap s t).1 ∧
      stratumPoint k i (lineMap z t) = stratumPoint k i (lineMap s t) ∧
      (lineMap z t).1 (radialCoord k i) = (lineMap s t).1 (radialCoord k i) ∧
      (linkSlots k i i').indicator (freePart k i (lineMap z t).1) =
        freePart k i (lineMap s t).1 := by
  have hoff : ∀ c, c ∈ stratumCoords k ((i' : ℕ) + 1) ∨ c ∉ range (linkCoord k i) →
      cornerOffset k i' (a + t * b) (e.1 + t • e.2) c = 0 :=
    fun c hc => cornerOffset_apply_eq_zero i' _ _ hc
  have hfree : freePart k i (lineMap z t).1 =
      cornerOffset k i' (a + t * b) (e.1 + t • e.2) + freePart k i (lineMap s t).1 := by
    rw [hz.line, freePart_add i.isLt.le]
    congr 1
    rw [freePart_eq_indicator i.isLt.le]
    exact indicator_eq_self.2 fun c hc => by_contra fun h => hc (hoff c (Or.inr h))
  refine ⟨hfree, Prod.ext (indicator_congr fun c hc => ?_) (hz.snd t), ?_, ?_⟩
  · rw [hz.line, Pi.add_apply,
      hoff c (Or.inl (stratumCoords_anti (by omega) hc)), zero_add]
  · rw [hz.line, Pi.add_apply, hoff _ (Or.inl (radialCoord_mem_stratumCoords i'.isLt i.isLt)),
      zero_add]
  · rw [hfree, freePart_eq_indicator i.isLt.le]
    funext c
    by_cases hs : c ∈ linkSlots k i i'
    · rw [indicator_of_mem hs, Pi.add_apply, hoff c (Or.inl hs.1), zero_add]
    · rw [indicator_of_notMem hs]
      by_cases hr : c ∈ range (linkCoord k i)
      · rw [indicator_of_mem hr,
          hz.line_apply_eq_zero t fun h => hs ((mem_linkSlots_iff_of_range hr).2 h)]
      · rw [indicator_of_notMem hr]

variable (h : IsStage X i R W τ A C G p) {q : FamilyVector n l × PointVector}
  (hq : q ∈ wallSource p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β) {a₀ b₀ : ℝ}
  (hzq : z = bandVector p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β q a₀ b₀)
  (ha : 0 ≤ a) (ha' : a < W / 16)

include hz h hq hzq ha ha' in
/-- **The approximation at a corner** is the offset plus that of the deeper stratum, whose values
lie in its slots. -/
theorem IsStage.approxValue_corner :
    ∀ᶠ t in 𝓝 0, approxValue i W G (j.castLE (Nat.succ_le_succ i'.isLt.le)) β (lineMap z t) =
        cornerOffset k i' (a + t * b) (e.1 + t • e.2) +
          approxValue i W G i'.succ β (lineMap s t) ∧
      (linkSlots k i i').indicator (approxValue i W G i'.succ β (lineMap s t)) =
        approxValue i W G i'.succ β (lineMap s t) := by
  have hW := h.pos
  obtain ⟨N, O, F, hF⟩ := h.approx β
  obtain ⟨y, y', u, v, hy, -, -, hu, hO, -⟩ := hF.source _ q hq
  have hpt : stratumPoint k i z.1 = q.1.1 := by
    rw [hzq]
    exact congrArg Prod.fst (stratumPart_bandVector hq a₀ b₀)
  let Λ : ℝ → (Fin N → ℝ) × Ambient N n l := fun t =>
    (restrictSeq N (freePart k i (lineMap z t).1),
      restrictPoint N (squashPoint k i W (stratumPoint k i (lineMap z t))))
  have hΛ : Continuous Λ := by
    refine (continuous_pi fun c => ?_).prodMk
      ((continuous_pi fun c => ?_).prodMk ((continuous_fst.comp ?_).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp ?_))))
    · simp only [restrictSeq, freePart_eq_indicator i.isLt.le]
      by_cases hc : (c : ℕ) ∈ range (linkCoord k i)
      · simp only [indicator_of_mem hc]
        exact (continuous_apply _).comp (continuous_fst.comp (continuous_lineMap z))
      · simpa only [indicator_of_notMem hc] using continuous_const
    · exact (continuous_apply _).comp (continuous_fst.comp (continuous_squashLine z))
    all_goals exact continuous_snd.comp (continuous_squashLine z)
  have hΛ0 : Λ 0 = (y, u.toAmbient) := by
    simp only [Λ, lineMap_zero, hpt, hu]
    rw [hzq, (freePart_bandVector q a₀ b₀).1, ← hy, restrictSeq_extendZero]
    exact congrArg (Prod.mk y) (congrArg (fun v => (v, _)) (restrictSeq_extendZero N u.1))
  have hk' : radialCoord k i' < N := by
    have := hF.le
    have := i'.isLt
    have := i.isLt
    unfold radialCoord
    omega
  have hpart : ∀ t, (lineMap z t).1 (radialCoord k i') = a + t * b := fun t => by
    rw [hz.line, Pi.add_apply,
      hz.line_apply_eq_zero t (radialCoord_notMem_stratumCoords (i'.isLt.trans i.isLt))]
    simp [cornerOffset, linkEmb_eq_zero (linkCoord_ne_radialCoord (i'.isLt.trans i.isLt))]
  filter_upwards [(hΛ.tendsto 0).eventually ((hF.isOpen _).mem_nhds (hΛ0 ▸ hO)),
    eventually_abs_line_le (b := b) (show |a| < W / 4 by rw [abs_of_nonneg ha]; linarith)]
    with t ht hta
  obtain ⟨hfree, hst, -, hind⟩ := hz.parts t
  have hrad : |(linkBandCoords N i.isLt).radial i' (Λ t).1| < W / 2 := by
    show |radialFunctional N k i' _| < W / 2
    rw [radialFunctional_apply]
    simp only [Λ, extendZero, restrictSeq, dif_pos hk']
    rw [freePart_radialCoord, hpart]
    linarith
  obtain ⟨hPO, hFb⟩ := hF.band i' _ (show (j : ℕ) ≤ i' from Nat.le_of_lt_succ j.isLt) _ ht hrad
  have hproj : (linkBandCoords N i.isLt).proj i' (Λ t).1 =
      restrictSeq N (freePart k i (lineMap s t).1) :=
    (keepCoords_restrictSeq N _ _).trans (congrArg (restrictSeq N) hind)
  have hΛS : ((linkBandCoords N i.isLt).proj i' (Λ t).1, (Λ t).2) =
      (restrictSeq N (freePart k i (lineMap s t).1),
        restrictPoint N (squashPoint k i W (stratumPoint k i (lineMap s t)))) := by
    rw [hproj]
    simp only [Λ, hst]
  have hS : approxValue i W G i'.succ β (lineMap s t) = extendMap N (F i'.succ)
      (freePart k i (lineMap s t).1) (squashPoint k i W (stratumPoint k i (lineMap s t))) :=
    hF.eq i'.succ _ _ (hΛS ▸ hPO)
  have hsupp := hF.support i' _ hPO ((linkBandCoords N i.isLt).proj_proj le_rfl _).1
  refine ⟨?_, ?_⟩
  · rw [approxValue, hF.eq _ _ _ ht, hS]
    funext c
    have hc := congrFun hfree c
    simp only [extendMap, Pi.add_apply]
    split_ifs with hcN
    · refine (congrFun hFb ⟨c, hcN⟩).trans ?_
      rw [BandCoords.replace, hΛS, hproj]
      simp only [Λ, restrictSeq, Pi.add_apply, Pi.sub_apply] at hc ⊢
      linarith
    · exact hc
  · rw [hS]
    funext c
    by_cases hs : c ∈ linkSlots k i i'
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs, extendMap]
      split_ifs with hcN
      · have := congrFun hsupp ⟨c, hcN⟩
        rw [hΛS] at this
        show 0 = F i'.succ _ ⟨c, hcN⟩
        rw [← this]
        show 0 = keepCoords N _ _ _
        simp [keepCoords_apply, hs]
      · rw [← hind, indicator_of_notMem hs]

end Line

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  (hz : IsCornerLine k i' a b e s z)
  {q : FamilyVector n l × PointVector} {eS : PointVector} {a₀ b₀ : ℝ}
  (hq : q ∈ wallSource p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β)
  (hqS : (q.1, eS) ∈ wallSource p i i'.succ β)
  (hq2 : q.2 = cornerPoint i i' a b eS e)
  (hzq : z = bandVector p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β q a₀ b₀)
  (hsq : s = bandVector p i i'.succ β (q.1, eS) a₀ b₀)
  {zS : X.toStructured.Graph i.succ l} (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1)
  (ha : 0 ≤ a) (ha' : a < W / 16)

include h hX hk hz hq hqS hq2 hzq hsq hS hzS ha ha' in
/-- **The retraction at a corner** is to first order the offset plus that of the deeper stratum. -/
theorem IsStage.retract_corner (c : ℕ) :
    retract X i R zS.2.proj (j.castLE (Nat.succ_le_succ i'.isLt.le))
        (approxValue i W G (j.castLE (Nat.succ_le_succ i'.isLt.le)) β z.1) =
      cornerOffset k i' a e.1 +
        retract X i R zS.2.proj i'.succ (approxValue i W G i'.succ β s.1) ∧
    HasDerivAt (fun t => retract X i R zS.2.proj (j.castLE (Nat.succ_le_succ i'.isLt.le))
          (approxValue i W G (j.castLE (Nat.succ_le_succ i'.isLt.le)) β (lineMap z t)) c -
        (cornerOffset k i' (a + t * b) (e.1 + t • e.2) c +
          retract X i R zS.2.proj i'.succ (approxValue i W G i'.succ β (lineMap s t)) c)) 0 0 := by
  have hW := h.pos
  set x := zS.2.proj
  set jj : Fin ((i : ℕ) + 1) := j.castLE (Nat.succ_le_succ i'.isLt.le)
  have hjj : jj ≤ i'.castSucc := show (j : ℕ) ≤ i' from Nat.le_of_lt_succ j.isLt
  set r := R x
  set B := linkBandCoords r.N i.isLt
  obtain ⟨hj0, hjd, -⟩ := h.retract_curve hX hk (a := a₀) (b := b₀) hq hS hzS
  obtain ⟨hS0, hSd, -⟩ := h.retract_curve hX hk (a := a₀) (b := b₀) hqS hS hzS
  rw [← hzq] at hj0 hjd
  rw [← hsq] at hS0 hSd
  set ej := fun t => restrictSeq r.N (approxValue i W G jj β (lineMap z t))
  set es := fun t => restrictSeq r.N (approxValue i W G i'.succ β (lineMap s t))
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt es w 0 := ⟨_, hSd.hasDerivAt⟩
  have hev := h.approxValue_corner hz hq hzq ha ha'
  have hew : B.proj i' w = w := by
    have h1 : HasDerivAt (fun t => B.proj i' (es t)) (B.proj i' w) 0 :=
      (B.proj i').hasFDerivAt.comp_hasDerivAt 0 hw
    refine h1.unique (hw.congr_of_eventuallyEq (hev.mono fun t ht => ?_))
    exact (keepCoords_restrictSeq _ _ _).trans (congrArg (restrictSeq r.N) ht.2)
  set o := restrictSeq r.N (cornerOffset k i' a e.1)
  set o' := restrictSeq r.N (cornerOffset k i' b e.2)
  have hej : ∀ᶠ t in 𝓝 0, ej t = o + t • o' + es t := hev.mono fun t ht => by
    show restrictSeq r.N _ = _
    rw [ht.1, cornerOffset_line]
    rfl
  have hejd : HasDerivAt ej (o' + w) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hej
    simpa using ((((hasDerivAt_id (0 : ℝ)).smul_const o').const_add o).fun_add hw)
  -- the split of the old link vector
  obtain ⟨hsplit1, hsplit2⟩ := linkEmb_cornerPoint (i := i) i' a b eS e
  rw [← hq2] at hsplit1 hsplit2
  have hlk := mem_linkVectors_of_mem_wallSource hq hS hzS
  have hlkS := mem_linkVectors_of_mem_wallSource hqS hS hzS
  obtain ⟨hfix1, hfix2⟩ := indicator_linkSlots_of_mem_linkVectors hX hlkS
  have hind : ∀ (t : ℝ) (u : ℕ → ℝ),
      (linkSlots k i i').indicator (cornerOffset k i' t u) = 0 := fun t u => funext fun c => by
    by_cases hc : c ∈ linkSlots k i i'
    · rw [indicator_of_mem hc, cornerOffset_apply_eq_zero i' t u (Or.inl hc.1)]
      rfl
    · rw [indicator_of_notMem hc]
      rfl
  obtain ⟨eS', hqS', hE1, hE2, hy, hc, -, hz', hzO, hsplit, bl, hby, hbz⟩ :=
    h.exists_segment_band hX hk hq hS hzS hjj (m' := i') (by
      have hr := congrFun (congrArg (fun z : FamilyVector n l => z.1.1) hzq)
        (radialCoord k i')
      have hne : radialCoord k i' ≠ radialCoord k i := by
        have := i'.isLt
        have := i.isLt
        unfold radialCoord
        omega
      have hza : z.1.1 (radialCoord k i') = a := by
        have := congrFun (hz.line 0) (radialCoord k i')
        simpa [lineMap, cornerOffset,
          linkEmb_eq_zero (linkCoord_ne_radialCoord (i'.isLt.trans i.isLt)),
          hz.zero _ (radialCoord_notMem_stratumCoords (i'.isLt.trans i.isLt))] using this
      simp only [bandVector, setCoord, wallImage, update_of_ne hne] at hr
      rw [← hr, hza]
      linarith) (right_mem_Icc.2 zero_le_one)
  obtain rfl : eS' = eS := by
    refine Prod.ext (linkEmb_injective i.isLt.le ?_) (linkEmb_injective i.isLt.le ?_)
    · rw [← hE1, hsplit1, indicator_add', hind, zero_add, hfix1]
    · rw [← hE2, hsplit2, indicator_add', hind, zero_add, hfix2]
  obtain ⟨hval, hder⟩ := r.replace hX (i.isLt.trans_le hk) hjj hy hc hz' hzO
    (by rw [hsplit]; exact (h.segPoint_mem hq hS hzS (right_mem_Icc.2 zero_le_one)).1) hby hbz
  rw [hsplit] at hval hder
  set y := restrictSeq r.N (linkEmb k i q.2.1)
  set v := restrictSeq r.N (linkEmb k i q.2.2)
  have hyr : ∀ u, B.replace i' y u = o + u := fun u => by
    rw [BandCoords.replace, show B.proj i' y = restrictSeq r.N _ from keepCoords_restrictSeq _ _ _,
      hsplit1, indicator_add', hind, zero_add, hfix1]
    simp only [y, o, hsplit1, restrictSeq_add]
    abel
  have hvr : ∀ u, B.replace i' v u = o' + u := fun u => by
    rw [BandCoords.replace, show B.proj i' v = restrictSeq r.N _ from keepCoords_restrictSeq _ _ _,
      hsplit2, indicator_add', hind, zero_add, hfix2]
    simp only [v, o', hsplit2, restrictSeq_add]
    abel
  rw [hyr] at hval
  have hXf := SingularityShape.isLinkFibre_toStructured hX i
  have hpos : ∀ p' < (i : ℕ) - (jj : ℕ), 0 ≤ q.2.1 p' :=
    fun _ hp => StrataSmoothing.radial_nonneg_of_mem_linkVectors hXf hlk hp
  have htan : v ∈ Submodule.span ℝ (tangentConeAt ℝ (linkDouble X.toStructured i x r.N jj) y) :=
    (mem_span_tangentConeAt_linkDouble hXf (i.isLt.trans_le hk) r.room
      (extendZero_restrictSeq_linkVectors hlk).1 hy hpos v).2
      ⟨q.2.2, (extendZero_restrictSeq_linkVectors hlk).2, hlk⟩
  have hdw := hder v w htan hew
  rw [hvr, hvr] at hdw
  have hR : ∀ (j' : Fin ((i : ℕ) + 1)) (u : Fin r.N → ℝ), (u, 0) ∈ r.O j' →
      HasFDerivAt (fun e => r.R j' (e, 0)) (fderiv ℝ (fun e => r.R j' (e, 0)) u) u := fun j' u hu =>
    ((((r.isBandedRetraction.contDiffOn j').contDiffAt
      ((r.isBandedRetraction.isOpen j').mem_nhds hu)).differentiableAt (by simp)).comp u
      (differentiableAt_id.prodMk (differentiableAt_const _))).hasFDerivAt
  have hOj : (segPoint R W G p jj β x q 1, 0) ∈ r.O jj :=
    (h.segPoint_mem hq hS hzS (right_mem_Icc.2 zero_le_one)).1
  have hd1 : HasDerivAt (fun t => r.R jj (ej t, 0))
      (o' + fderiv ℝ (fun e => r.R i'.succ (e, 0)) (segPoint R W G p i'.succ β x (q.1, eS') 1) w)
      0 := by
    refine ((hR jj _ hOj).comp_hasDerivAt_of_eq 0 hejd hj0.symm).congr_deriv ?_
    exact hdw
  have hd2 : HasDerivAt (fun t => o + t • o' + r.R i'.succ (es t, 0))
      (o' + fderiv ℝ (fun e => r.R i'.succ (e, 0)) (segPoint R W G p i'.succ β x (q.1, eS') 1) w)
      0 := by
    have h1 : HasDerivAt (fun t : ℝ => o + t • o') o' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const o').const_add o
    exact h1.add ((hR i'.succ _ hzO).comp_hasDerivAt_of_eq 0 hw hS0.symm)
  have hval0 : r.R jj (ej 0, 0) = o + r.R i'.succ (es 0, 0) := by
    rw [hj0, hS0]
    exact hval
  have houtside : ∀ c, r.N ≤ c → cornerOffset k i' a e.1 c = 0 ∧ cornerOffset k i' b e.2 c = 0 := by
    intro c hc
    have hN : ∀ u : Fin r.N → ℝ, extendZero r.N u c = 0 := fun u => dif_neg (not_lt.2 hc)
    have h1 : linkEmb k i q.2.1 c = 0 ∧ linkEmb k i q.2.2 c = 0 ∧
        linkEmb k i eS'.1 c = 0 ∧ linkEmb k i eS'.2 c = 0 := by
      rw [← (extendZero_restrictSeq_linkVectors (R := R) hlk).1,
        ← (extendZero_restrictSeq_linkVectors (R := R) hlk).2,
        ← (extendZero_restrictSeq_linkVectors (R := R) hlkS).1,
        ← (extendZero_restrictSeq_linkVectors (R := R) hlkS).2]
      exact ⟨hN _, hN _, hN _, hN _⟩
    obtain ⟨g1, g2, g3, g4⟩ := h1
    rw [hsplit1, Pi.add_apply, g3, add_zero] at g1
    rw [hsplit2, Pi.add_apply, g4, add_zero] at g2
    exact ⟨g1, g2⟩
  refine ⟨funext fun c => ?_, ?_⟩
  · by_cases hcN : c < r.N
    · have := congrFun hval0 ⟨c, hcN⟩
      simpa [retract, extendZero, hcN, ej, es, o, restrictSeq, lineMap_zero, r, x] using this
    · simp [retract, extendZero, hcN, r, x, (houtside c (not_lt.1 hcN)).1]
  · by_cases hcN : c < r.N
    · have hsub := (hasDerivAt_pi.1 (hd1.sub hd2)) ⟨c, hcN⟩
      rw [sub_self] at hsub
      refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [retract, extendZero, hcN, ej, es, o, o', restrictSeq, cornerOffset_line, r, x]
    · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      obtain ⟨g1, g2⟩ := houtside c (not_lt.1 hcN)
      simp [retract, extendZero, hcN, cornerOffset_line, g1, g2, r, x]

include h hX hk hz hq hqS hq2 hzq hsq hS hzS ha ha' in
/-- **The moved vector at a corner** is the offset plus that of the deeper stratum. -/
theorem IsStage.curveVector_corner :
    curveVector (fun t => movedPoint X i R W τ A C G zS.2.proj
        (j.castLE (Nat.succ_le_succ i'.isLt.le)) β (lineMap z t)) =
      (cornerOffset k i' a e.1 +
          (curveVector fun t =>
            movedPoint X i R W τ A C G zS.2.proj i'.succ β (lineMap s t)).1,
        cornerOffset k i' b e.2 +
          (curveVector fun t =>
            movedPoint X i R W τ A C G zS.2.proj i'.succ β (lineMap s t)).2) := by
  have hW := h.pos
  set x := zS.2.proj
  set jj : Fin ((i : ℕ) + 1) := j.castLE (Nat.succ_le_succ i'.isLt.le)
  let σ : ℝ → ℝ := fun t =>
    τ z.1.2.2.1 * bandProfile (W / 4) ((lineMap z t).1 (radialCoord k i))
  let ej : ℝ → ℕ → ℝ := fun t => retract X i R x jj (approxValue i W G jj β (lineMap z t))
  let es : ℝ → ℕ → ℝ := fun t =>
    retract X i R x i'.succ (approxValue i W G i'.succ β (lineMap s t))
  let off : ℝ → ℕ → ℝ := fun t => cornerOffset k i' (a + t * b) (e.1 + t • e.2)
  let mz : ℝ → ℕ → ℝ := fun t => movedPoint X i R W τ A C G x jj β (lineMap z t)
  let ms : ℝ → ℕ → ℝ := fun t => movedPoint X i R W τ A C G x i'.succ β (lineMap s t)
  let iso : (ℝ → ℕ → ℝ) → ℝ → ℕ → ℝ := fun e' t => isotopy k i (W / 8)
    (spreadWeight (A z.1.2.2.1) (σ t)) (witnessAmount (C z.1.2.2.1) (σ t)) (stepWeight (σ t))
    (freePart k i (lineMap z t).1) (e' t)
  classical
  -- with the product target the moved point is the offset plus that of the deeper stratum
  obtain ⟨-, -, hOS⟩ := h.retract_curve hX hk (a := a₀) (b := b₀) hqS hS hzS
  rw [← hsq] at hOS
  have hzero : z.1.2.2 = s.1.2.2 := (congrArg Prod.snd (hz.snd 0) :)
  have hexact : ∀ᶠ t in 𝓝 (0 : ℝ),
      (lineMap z t).1 - freePart k i (lineMap z t).1 + iso (fun t => off t + es t) t =
        off t + ms t := by
    filter_upwards [hOS, eventually_abs_line_le (b := b)
      (show |a| < W / 16 by rwa [abs_of_nonneg ha])] with t ht hta
    obtain ⟨hfree, -, hr, hind⟩ := hz.parts t
    obtain ⟨w, hw, hwe⟩ := retract_mem_linkDouble (R := R) ht
    have hes : (linkSlots k i i').indicator (es t) = es t := by
      show (linkSlots k i i').indicator (retract X i R x i'.succ _) = retract X i R x i'.succ _
      rw [hwe, ← extendZero_keepCoords]
      exact congrArg (extendZero _) (proj_linkDouble
        (SingularityShape.isLinkFibre_toStructured hX i) i' hw)
    have hoff : ∀ c ∈ linkSlots k i i', off t c = 0 := fun c hc =>
      cornerOffset_apply_eq_zero i' _ _ (Or.inl hc.1)
    have hes0 : ∀ c ∉ linkSlots k i i', es t c = 0 := fun c hc => by
      rw [← hes, indicator_of_notMem hc]
    have hfs0 : ∀ c ∉ linkSlots k i i', freePart k i (lineMap s t).1 c = 0 := fun c hc => by
      rw [← hind, indicator_of_notMem hc]
    have hband := isotopy_band (k := k) (a := spreadWeight (A z.1.2.2.1) (σ t))
      (c := witnessAmount (C z.1.2.2.1) (σ t)) (t := stepWeight (σ t)) i.isLt
      (show 0 < W / 8 by linarith) i'.isLt (q := freePart k i (lineMap z t).1)
      (e := off t + es t)
      (by
        rw [freePart_radialCoord, hz.line, Pi.add_apply,
          hz.line_apply_eq_zero t (radialCoord_notMem_stratumCoords (i'.isLt.trans i.isLt))]
        simp only [cornerOffset, Pi.add_apply, Pi.single_eq_same,
          linkEmb_eq_zero (linkCoord_ne_radialCoord (i'.isLt.trans i.isLt))]
        rw [add_zero, add_zero]
        linarith)
      (fun c hc => by
        rw [hfree]
        simp only [Pi.add_apply, hes0 c hc, hfs0 c hc, off])
    rw [show iso (fun t => off t + es t) t = _ from hband]
    have e1 : (fun c => if c ∈ linkSlots k i i' then 0 else freePart k i (lineMap z t).1 c) =
        off t := funext fun c => by
      split_ifs with hc
      · exact (hoff c hc).symm
      · rw [hfree, Pi.add_apply, hfs0 c hc, add_zero]
    have e2 : (fun c => if c ∈ linkSlots k i i' then freePart k i (lineMap z t).1 c else 0) =
        freePart k i (lineMap s t).1 := funext fun c => by
      split_ifs with hc
      · rw [hfree, Pi.add_apply, show cornerOffset k i' _ _ c = 0 from hoff c hc, zero_add]
      · exact (hfs0 c hc).symm
    have e3 : (fun c => if c ∈ linkSlots k i i' then (off t + es t) c else 0) = es t :=
      funext fun c => by
        split_ifs with hc
        · rw [Pi.add_apply, hoff c hc, zero_add]
        · exact (hes0 c hc).symm
    rw [e1, e2, e3, hfree, hz.line]
    simp only [ms, movedPoint, off, es, σ, hr, hzero]
    simp only [lineMap]
    abel
  -- the target differs from the product one to first order
  have hcorner := fun c => h.retract_corner hX hk hz hq hqS hq2 hzq hsq hS hzS ha ha' c
  have he0 : ej 0 = off 0 + es 0 := by
    simp only [ej, es, off, lineMap_zero, zero_mul, add_zero, zero_smul]
    exact (hcorner 0).1
  have hσ : ContinuousAt σ 0 := by
    refine continuousAt_const.mul ((continuous_const.sub
      (Real.smoothTransition.continuous.comp ?_)).continuousAt)
    have hline := (continuous_apply (radialCoord k i)).comp
      (continuous_fst.comp (continuous_lineMap z))
    simp only [Function.comp_def] at hline
    fun_prop
  have hT : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hsub : ∀ c, HasDerivAt (fun t => iso ej t c - iso (fun t => off t + es t) t c) 0 0 :=
    hasDerivAt_isotopy_sub (W / 8)
      ((show Continuous (spreadWeight (A z.1.2.2.1)) by
        unfold spreadWeight; fun_prop).continuousAt.comp hσ)
      ((show Continuous stepWeight by unfold stepWeight; fun_prop).continuousAt.comp hσ)
      he0 fun c => (hcorner c).2
  have hmz : ∀ t, mz t = (lineMap z t).1 - freePart k i (lineMap z t).1 + iso ej t := fun t => rfl
  have hkey : ∀ c, deriv (fun t => mz t c) 0 = deriv (fun t => off t c + ms t c) 0 := fun c => by
    rw [← deriv_add_of_zero (f := fun t => off t c + ms t c) (hsub c)]
    refine Filter.EventuallyEq.deriv_eq (hexact.mono fun t ht => ?_)
    have := congrFun ht c
    simp only [hmz, Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith
  have hstart : mz 0 = off 0 + ms 0 := by
    rw [hmz, ← hexact.self_of_nhds]
    simp only [iso, he0]
  refine Prod.ext ?_ (funext fun c => ?_)
  · show mz 0 = _
    rw [hstart]
    simp [off, ms, curveVector]
  show deriv (fun t => mz t c) 0 = cornerOffset k i' b e.2 c + deriv (fun t => ms t c) 0
  rw [hkey c]
  by_cases hc : c ∈ stratumCoords k ((i' : ℕ) + 1)
  · simp [off, cornerOffset_apply_eq_zero i' _ _ (Or.inl hc)]
  · have hz0 : ∀ᶠ t in 𝓝 (0 : ℝ), ms t c = 0 := by
      filter_upwards [hOS] with t ht
      obtain ⟨w, hw, hwe⟩ := retract_mem_linkDouble (R := R) ht
      refine (movedPoint_apply_of_zero (fun d hd => hc ?_) ?_ ?_).trans
        (hz.line_apply_eq_zero t hc)
      · exact hd ▸ (blockCoord_mem_coords (i := i) i'.isLt d).2
      · rw [freePart_eq_indicator i.isLt.le]
        by_cases hr : c ∈ range (linkCoord k i)
        · rw [indicator_of_mem hr, hz.line_apply_eq_zero t hc]
        · exact indicator_of_notMem hr _
      · rw [hwe]
        exact apply_eq_zero_of_mem_linkDouble hX hw (Or.inr hc)
    have h1 : (fun t => off t c + ms t c) =ᶠ[𝓝 0]
        fun t => cornerOffset k i' a e.1 c + t * cornerOffset k i' b e.2 c :=
      hz0.mono fun t ht => by simp [off, cornerOffset_line, ht]
    rw [h1.deriv_eq, (show (fun t => ms t c) =ᶠ[𝓝 0] fun _ => (0 : ℝ) from hz0).deriv_eq]
    simp

omit hz in
include h hX hk in
/-- **The moved vectors are products at the corners.** -/
theorem IsStage.moveVector_corner (hs : s ∈ Prod.fst '' p.strata
      (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (he : (s, e) ∈ wallSource p (i'.castLE i.isLt.le) j β) (ha : 0 ≤ a) (ha' : a < W / 16) :
    moveVector X i R W τ A C G p (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
        (setCoord (radialCoord k i') a b (productVector k i' s e)) =
      setCoord (radialCoord k i') a b
        (productVector k i' (moveVector X i R W τ A C G p i'.succ β s) e) := by
  have hW := h.pos
  have hik := i'.isLt.trans i.isLt
  have hri : radialCoord k i ∈ stratumCoords k ((i' : ℕ) + 1) :=
    radialCoord_mem_stratumCoords i'.isLt i.isLt
  have hne : radialCoord k i ≠ radialCoord k i' := fun e =>
    radialCoord_notMem_stratumCoords hik (e ▸ hri)
  have hzero : ∀ c ∉ stratumCoords k ((i' : ℕ) + 1), s.1.1 c = 0 ∧ s.2.1 c = 0 := by
    obtain ⟨z₀, hz₀, rfl⟩ := hs
    exact fun c hc => p.2.2.1 _ β z₀ hz₀ c hc
  set z := setCoord (radialCoord k i') a b (productVector k i' s e)
  have hzr : z.1.1 (radialCoord k i) = s.1.1 (radialCoord k i) := by
    simp [z, setCoord, productVector, productPoint, hne,
      linkEmb_eq_zero (fun d hd => ((mem_range_linkCoord hik).1 ⟨d, hd⟩).1 hri) e.1]
  rcases h.le_or_exists_band hs with hle | ⟨qS, hqS, zS, hS, a₀, b₀, hzS, ha₀, ha₀', hse, hst⟩
  · rw [moveVector_eq_self_of_le hW hle, moveVector_eq_self_of_le hW (hzr ▸ hle)]
  have hwall : ∀ t u, setCoord (radialCoord k i') t u (productVector k i' s e) =
      bandVector p (i'.castLE i.isLt.le) j β (s, e) t u := fun t u => by
    simp [bandVector, wallImage, h.straight.wallFun_eq i'.isLt he, productVector]
  have he' : (bandVector p i i'.succ β qS a₀ b₀, e) ∈ wallSource p (i'.castLE i.isLt.le) j β := by
    rw [← hse]
    exact he
  obtain ⟨p', ⟨zw, -, -, hw⟩, hall⟩ := exists_bandVector_corner h.flat hqS ha₀ ha₀' he'
    (exists_linkWall_of_isLinkFibre (SingularityShape.isLinkFibre_toStructured hX i))
  obtain ⟨-, -, -, -, -, -, hp'⟩ := hw
  obtain rfl : p' = productPoint i i' qS.2 e := hp'
  obtain ⟨hq, hzq⟩ := hall a b ha (by linarith)
  rw [← hse, ← hwall] at hzq
  have hline : IsCornerLine k i' a b e s z := by
    refine ⟨fun t => ?_, fun t => rfl, hzero⟩
    obtain ⟨h1, h2⟩ := hzero _ (radialCoord_notMem_stratumCoords hik)
    funext c
    simp only [lineMap, z, setCoord, productVector, productPoint, cornerOffset,
      linkEmb_add hik.le, linkEmb_smul hik.le, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne c (radialCoord k i') with rfl | hc
    · simp [linkEmb_eq_zero (linkCoord_ne_radialCoord hik), h1, h2]
    · simp [hc]
      ring
  have hstz : zS.1 = stratumPart k i z := by
    rw [show z = _ from hzq, stratumPart_bandVector hq, hzS]
  have hcv := h.curveVector_corner (τ := τ) hX hk hline (eS := qS.2) hq hqS rfl hzq hse hS hzS
    ha ha'
  rw [moveVector_of_label hS hstz, moveVector_of_label hS hst, hcv]
  have hkeep : ∀ c ∉ stratumCoords k ((i' : ℕ) + 1),
      (moveVector X i R W τ A C G p i'.succ β s).1.1 c = 0 ∧
        (moveVector X i R W τ A C G p i'.succ β s).2.1 c = 0 :=
    (h.moveVector_coord (τ := τ) hX hk hs).2
  obtain ⟨g1, g2⟩ := hkeep _ (radialCoord_notMem_stratumCoords hik)
  rw [moveVector_of_label hS hst] at g1 g2
  refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) (Prod.ext (funext fun c => ?_) rfl) <;>
  · simp only [setCoord, productVector, productPoint, cornerOffset, Pi.add_apply]
    rcases eq_or_ne c (radialCoord k i') with rfl | hc
    · simp only [update_self, Pi.single_eq_same,
        linkEmb_eq_zero (linkCoord_ne_radialCoord hik)] at g1 g2 ⊢
      linarith
    · simp [hc]

end CobordismSingularities.Extend
