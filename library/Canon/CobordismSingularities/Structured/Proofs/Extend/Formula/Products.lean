import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Vectors
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Band

/-!
# The new link vectors in the bands of other walls

The new link vectors are invariant along the bands of the deeper walls, and near the corners of
the link they are products: they differ from those of the deeper stratum as the old ones do.

## Main results

* `CobordismSingularities.Extend.IsStage.reLink_slide`: the invariance.
* `CobordismSingularities.Extend.IsStage.eventually_approxValue_band`: the approximation along a
  vector is a product in a band.
* `CobordismSingularities.Extend.IsStage.exists_reLink_band`, `reLink_cornerPoint`: the products.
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
  {q : FamilyVector n l × PointVector}

/-- Well inside a deeper band the approximation does not see that coordinate. -/
theorem approxValue_update_deep (hW : 0 < W) {i' : Fin k} (hi : i < i') (v : ℕ → ℝ)
    (t : (Fin n → ℝ) × ExtSimplex l) {c : ℝ} (hv : |v (radialCoord k i')| ≤ W / 2)
    (hc : |c| ≤ W / 2) :
    approxValue i W G j β (update v (radialCoord k i') c, t) =
      approxValue i W G j β (v, t) := by
  have hmem := radialCoord_mem_stratumCoords (k := k) (show (i : ℕ) < i' from hi) i'.isLt
  have h1 := freePart_update (i := i) (r := radialCoord k i')
    (fun ⟨d, hd⟩ => ((mem_range_linkCoord i.isLt).1 ⟨d, hd⟩).1 hmem) v c
  have hlt : radialCoord k i' < k - ((i : ℕ) + 1) := by
    have : (i : ℕ) < i' := hi
    have := i'.isLt
    unfold radialCoord
    omega
  simp only [approxValue, h1]
  refine congrArg (G j β _) (Prod.ext (funext fun d => ?_) rfl)
  simp only [squashPoint, stratumPoint]
  rcases eq_or_ne d (radialCoord k i') with rfl | hd
  · simp [hlt, indicator_of_mem hmem, squashCoord_eq_zero hW hv, squashCoord_eq_zero hW hc]
  · have : (stratumCoords k ((i : ℕ) + 1)).indicator (update v (radialCoord k i') c) d =
        (stratumCoords k ((i : ℕ) + 1)).indicator v d := by
      by_cases hds : d ∈ stratumCoords k ((i : ℕ) + 1)
      · rw [indicator_of_mem hds, indicator_of_mem hds, Function.update_of_ne hd]
      · rw [indicator_of_notMem hds, indicator_of_notMem hds]
    simp only [this]

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  (hq : q ∈ wallSource p i j β)

include h hX hk hq in
/-- **The new link vectors are invariant along the deeper bands.** -/
theorem IsStage.reLink_slide {i' : Fin k} (hi : i < i')
    (hlt : q.1.1.1 (radialCoord k i') < W / 4) {a' : ℝ} (b' : ℝ) (ha' : 0 ≤ a')
    (ha'' : a' < W / 4) (a b : ℝ) :
    reLink X i R W τ G p j β
        (bandVector p i j β (setCoord (radialCoord k i') a' b' q.1, q.2) a b) =
      reLink X i R W τ G p j β (bandVector p i j β q a b) := by
  have hW := h.pos
  let i₀ : Fin (i' : ℕ) := ⟨i, hi⟩
  have hreg := fun i j => isRegularLink_toStructured hk hX i j
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  have hlt' : q.1.1.1 (radialCoord k i') < W := by linarith
  have hnn : 0 ≤ q.1.1.1 (radialCoord k i') := by
    rw [← hzS]
    exact radialCoord_nonneg h.flat hi hS (by rw [hzS]; exact hlt')
  obtain ⟨hq', hval⟩ := wallFun_setCoord p i' i₀ j β (hreg i' i₀.succ)
    (exists_linkWall_of_isLinkFibre (SingularityShape.isLinkFibre_toStructured hX i'))
    (h.flat.collared i' i₀.succ β) (h.flat.nested i' i₀ j β) (fun _ _ => hW) hq
    (lt_min hlt' hlt') a' b' ha' (lt_min (by linarith) (by linarith))
  change (setCoord (radialCoord k i') a' b' q.1, q.2) ∈ wallSource p i j β at hq'
  change wallFun p i j β (setCoord (radialCoord k i') a' b' q.1, q.2) =
    (update (wallFun p i j β q).1 (radialCoord k i') a',
      update (wallFun p i j β q).2 (radialCoord k i') b') at hval
  obtain ⟨zS', hS', hzS', hproj⟩ := exists_mem_setCoord p i' i₀ β (hreg i' i₀.succ)
    (h.flat.collared i' i₀.succ β) hS (by rw [hzS]; exact hlt') a' b' ha' (by linarith)
  rw [reLink_bandVector hq hS hzS,
    reLink_bandVector hq' hS' (hzS'.trans (congrArg _ hzS))]
  rw [hproj]
  refine curveVector_congr ?_
  have hmem := radialCoord_mem_stratumCoords (k := k) (show (i : ℕ) < i' from hi) i'.isLt
  obtain ⟨hp1, hp2, -, -⟩ := wallFun_proj hq
  have e1 : (wallFun p i j β q).1 (radialCoord k i') = q.1.1.1 (radialCoord k i') := by
    rw [← hp1, indicator_of_mem hmem]
  have e2 : (wallFun p i j β q).2 (radialCoord k i') = q.1.2.1 (radialCoord k i') := by
    rw [← hp2, indicator_of_mem hmem]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |a' + t * b'| < W / 2 ∧
      |q.1.1.1 (radialCoord k i') + t * q.1.2.1 (radialCoord k i')| < W / 2 := by
    refine ((by fun_prop : Continuous fun t : ℝ => |a' + t * b'|).continuousAt.eventually
      (gt_mem_nhds ?_)).and ((by fun_prop : Continuous fun t : ℝ =>
        |q.1.1.1 (radialCoord k i') + t * q.1.2.1 (radialCoord k i')|).continuousAt.eventually
      (gt_mem_nhds ?_))
    · simp only [zero_mul, add_zero, abs_of_nonneg ha']
      linarith
    · simp only [zero_mul, add_zero, abs_of_nonneg hnn]
      linarith
  filter_upwards [hev] with t ht
  have hupd : update (wallFun p i j β q).1 (radialCoord k i') a' +
      t • update (wallFun p i j β q).2 (radialCoord k i') b' =
      update ((wallFun p i j β q).1 + t • (wallFun p i j β q).2) (radialCoord k i')
        (a' + t * b') := by
    funext d
    rcases eq_or_ne d (radialCoord k i') with rfl | hd <;> simp [*]
  simp only [reCurve, reSegment, lineMap_bandVector, approxValue_update, Function.update_self,
    hval, hupd]
  rw [approxValue_update_deep hW hi _ _ (by simpa [e1, e2] using ht.2.le) ht.1.le]
  rfl

include h hX hk hq in
/-- **Along a vector the approximation is a product in a band.** -/
theorem IsStage.eventually_approxValue_band {m' : Fin (i : ℕ)} (hj : j ≤ m'.castSucc)
    (hlt : (wallFun p i j β q).1 (radialCoord k m') < W / 2) (a b : ℝ) :
    ∃ eS, (q.1, eS) ∈ wallSource p i m'.succ β ∧
      (linkSlots k i m').indicator (linkEmb k i q.2.1) = linkEmb k i eS.1 ∧
      (linkSlots k i m').indicator (linkEmb k i q.2.2) = linkEmb k i eS.2 ∧
      ∀ᶠ t : ℝ in 𝓝 0,
        let xS := approxValue i W G m'.succ β (lineMap (bandVector p i m'.succ β (q.1, eS) a b) t)
        approxValue i W G j β (lineMap (bandVector p i j β q a b) t) - xS =
            linkEmb k i (q.2.1 + t • q.2.2) - linkEmb k i (eS.1 + t • eS.2) ∧
          (linkSlots k i m').indicator xS = xS := by
  obtain ⟨eS, hqS, ⟨hE1, hE2⟩, ⟨hi1, hi2⟩, ⟨hd1, hd2⟩, hr⟩ :=
    h.exists_source_band hX hk hq hj (by linarith [h.pos])
  refine ⟨eS, hqS, hE1, hE2, ?_⟩
  have hq1 := (wallFun_proj hq).1
  have hq2 := (wallFun_proj hq).2.1
  have hS1 := (wallFun_proj hqS).1
  have hS2 := (wallFun_proj hqS).2.1
  dsimp only at hS1 hS2
  obtain ⟨N, O, F, hF⟩ := h.approx β
  obtain ⟨y, y', u, v, hy, hv, -, hu, hO, -⟩ := hF.source j q hq
  set pt : ℝ → TotalInf n l := fun t => squashPoint k i W
    ((q.1.1.1 + t • q.1.2.1, (q.1.1.2.1 + t • q.1.2.2, q.1.1.2.2)) : TotalInf n l) with hpt
  have hval : ∀ (j' : Fin ((i : ℕ) + 1)) (q' : FamilyVector n l × PointVector), q'.1 = q.1 →
      (stratumCoords k ((i : ℕ) + 1)).indicator (wallFun p i j' β q').1 = q.1.1.1 →
      (stratumCoords k ((i : ℕ) + 1)).indicator (wallFun p i j' β q').2 = q.1.2.1 → ∀ t : ℝ,
      approxValue i W G j' β (lineMap (bandVector p i j' β q' a b) t) =
        G j' β (freePart k i (wallFun p i j' β q').1 +
          t • freePart k i (wallFun p i j' β q').2) (pt t) := by
    intro j' q' hq' h1 h2 t
    rw [lineMap_bandVector, approxValue_update, approxValue, stratumPoint, hq']
    simp only [freePart_add i.isLt.le, freePart_smul i.isLt.le, indicator_add',
      show (stratumCoords k ((i : ℕ) + 1)).indicator (t • (wallFun p i j' β q').2) =
        t • (stratumCoords k ((i : ℕ) + 1)).indicator (wallFun p i j' β q').2 from
        funext fun d => congrFun (indicator_const_smul _ t _) d, h1, h2, hpt]
  set α : ℝ → ℕ → ℝ := fun t =>
    freePart k i (wallFun p i j β q).1 + t • freePart k i (wallFun p i j β q).2 with hα
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (restrictSeq N (α t), restrictPoint N (pt t)) ∈ O j ∧
      |(linkBandCoords N i.isLt).radial m' (restrictSeq N (α t))| < W / 2 := by
    have hcα : Continuous fun t : ℝ => restrictSeq N (α t) := continuous_pi fun c => by
      simp only [hα, restrictSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hcp : Continuous fun t : ℝ => restrictPoint N (pt t) := by
      have h1 : Continuous pt := (continuous_squashPoint W).comp (by fun_prop)
      refine Continuous.prodMk (continuous_pi fun c : Fin N => (continuous_apply (c : ℕ)).comp
        (continuous_fst.comp h1)) (Continuous.prodMk ?_ ?_)
      · exact continuous_fst.comp (continuous_snd.comp h1)
      · exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp h1))
    have h0 : restrictSeq N (α 0) = y := by
      simp only [hα, zero_smul, add_zero, ← hy, restrictSeq_extendZero]
    have h0' : restrictPoint N (pt 0) = u.toAmbient := by
      simp only [hpt, zero_smul, add_zero]
      rw [hu]
      exact congrArg (fun v => (v, _)) (restrictSeq_extendZero N u.1)
    refine ((hcα.prodMk hcp).continuousAt.eventually_mem ((hF.isOpen j).mem_nhds ?_)).and
      ((((linkBandCoords N i.isLt).radial m').continuous.comp hcα).abs.continuousAt.eventually
        (gt_mem_nhds ?_))
    · rw [h0, h0']
      exact hO
    · simp only [Function.comp_apply, h0]
      show |radialFunctional N k m' y| < W / 2
      rw [radialFunctional_apply, hy, freePart_radialCoord]
      have hr' : 0 ≤ (wallFun p i j β q).1 (radialCoord k m') := by
        obtain ⟨zS, -, -, hlk⟩ := mem_wallSource_iff.1 hq
        rw [← hr, ← Collar.linkCoord_radialCoord m'.isLt i.isLt.le,
          linkEmb_apply_linkCoord i.isLt.le]
        exact StrataSmoothing.radial_nonneg_of_mem_linkVectors
          (SingularityShape.isLinkFibre_toStructured hX i) hlk (by
            have := m'.isLt
            have : (j : ℕ) ≤ m' := hj
            unfold radialCoord
            omega)
      rwa [abs_of_nonneg hr']
  filter_upwards [hev] with t ⟨htO, htr⟩
  obtain ⟨hPO, hFb⟩ := hF.band m' j hj (restrictSeq N (α t), restrictPoint N (pt t)) htO htr
  dsimp only at hPO hFb
  have hsupp := hF.support m' ((linkBandCoords N i.isLt).proj m' (restrictSeq N (α t)),
    restrictPoint N (pt t)) hPO ((linkBandCoords N i.isLt).proj_proj le_rfl _).1
  have hαS : freePart k i (wallFun p i m'.succ β (q.1, eS)).1 +
      t • freePart k i (wallFun p i m'.succ β (q.1, eS)).2 =
        (linkSlots k i m').indicator (α t) := by
    rw [← hi1, ← hi2, hα, indicator_add']
    exact congrArg _ (funext fun d => (congrFun (indicator_const_smul _ t _) d).symm)
  have hrest : restrictSeq N ((linkSlots k i m').indicator (α t)) =
      (linkBandCoords N i.isLt).proj m' (restrictSeq N (α t)) :=
    (keepCoords_restrictSeq N _ _).symm
  rw [hval j q rfl hq1 hq2, hval m'.succ (q.1, eS) rfl hS1 hS2, hαS]
  intro xS
  have hxS : xS = extendMap N (F m'.succ) ((linkSlots k i m').indicator (α t)) (pt t) :=
    hF.eq m'.succ _ _ (by rw [hrest]; exact hPO)
  refine ⟨?_, ?_⟩
  · rw [hxS, hF.eq j _ _ htO]
    simp only [linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le]
    funext d
    have h1 := congrFun hd1 d
    have h2 := congrFun hd2 d
    have h3 := congrFun hαS d
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    have key : linkEmb k i q.2.1 d + t * linkEmb k i q.2.2 d -
        (linkEmb k i eS.1 d + t * linkEmb k i eS.2 d) =
        α t d - (linkSlots k i m').indicator (α t) d := by
      rw [← h3]
      simp only [hα, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h1 + t * h2
    rw [key]
    simp only [extendMap, hrest]
    split_ifs with hdN
    · rw [hFb]
      simp only [BandCoords.replace, Pi.add_apply, Pi.sub_apply]
      rw [show (linkBandCoords N i.isLt).proj m' (restrictSeq N (α t)) ⟨d, hdN⟩ =
        (linkSlots k i m').indicator (α t) d from by rw [← hrest]; rfl]
      simp only [restrictSeq]
      ring
    · rfl
  · rw [hxS]
    funext d
    by_cases hd : d ∈ linkSlots k i m'
    · rw [indicator_of_mem hd]
    · rw [indicator_of_notMem hd]
      simp only [extendMap, hrest, indicator_of_notMem hd]
      split_ifs with hdN
      · have := congrFun hsupp ⟨d, hdN⟩
        simp only [linkBandCoords, keepCoords_apply, if_neg hd] at this
        exact this
      · rfl

include h hX hk hq in
/-- **In a band the new link vector differs from that of the deeper stratum as the old does.** -/
theorem IsStage.exists_reLink_band {m' : Fin (i : ℕ)} (hj : j ≤ m'.castSucc)
    (hlt : (wallFun p i j β q).1 (radialCoord k m') < W / 2) (a b : ℝ) :
    ∃ eS : PointVector, (q.1, eS) ∈ wallSource p i m'.succ β ∧
      (linkSlots k i m').indicator (linkEmb k i q.2.1) = linkEmb k i eS.1 ∧
      (linkSlots k i m').indicator (linkEmb k i q.2.2) = linkEmb k i eS.2 ∧
      reLink X i R W τ G p j β (bandVector p i j β q a b) =
        q.2 - eS + reLink X i R W τ G p m'.succ β (bandVector p i m'.succ β (q.1, eS) a b) := by
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨eS, hqS, hE1, hE2, hev⟩ := h.eventually_approxValue_band hX hk hq hj hlt a b
  obtain ⟨eS', -, hE1', hE2', hy, hc, -, hz, hzO, hsplit, lab, hby, hbz⟩ :=
    h.exists_segment_band hX hk hq hS hzS hj hlt (h.segTime_mem q a)
  obtain rfl : eS' = eS := Prod.ext (linkEmb_injective i.isLt.le (hE1'.symm.trans hE1))
    (linkEmb_injective i.isLt.le (hE2'.symm.trans hE2))
  refine ⟨eS', hqS, hE1, hE2, ?_⟩
  obtain ⟨d, hd, hval⟩ := h.exists_hasDerivAt_segCurve hX hk hq hS hzS a b
  obtain ⟨dS, hdS, hvalS⟩ := h.exists_hasDerivAt_segCurve hX hk hqS hS hzS a b
  let r := R zS.2.proj
  have hlk := mem_linkVectors_of_mem_wallSource hq hS hzS
  have hlkS := mem_linkVectors_of_mem_wallSource hqS hS hzS
  obtain ⟨hfix1, hfix2⟩ := indicator_linkSlots_of_mem_linkVectors hX hlkS
  have hev' : ∀ᶠ t : ℝ in 𝓝 0,
      segCurve R W τ G j β zS.2.proj (bandVector p i j β q a b) q.2 t =
        segCurve R W τ G m'.succ β zS.2.proj (bandVector p i m'.succ β (q.1, eS') a b) eS' t +
          ((restrictSeq r.N (linkEmb k i q.2.1) - restrictSeq r.N (linkEmb k i eS'.1)) +
            t • (restrictSeq r.N (linkEmb k i q.2.2) - restrictSeq r.N (linkEmb k i eS'.2))) ∧
      (linkBandCoords r.N i.isLt).proj m'
          (segCurve R W τ G m'.succ β zS.2.proj (bandVector p i m'.succ β (q.1, eS') a b) eS' t) =
        segCurve R W τ G m'.succ β zS.2.proj (bandVector p i m'.succ β (q.1, eS') a b) eS' t := by
    filter_upwards [hev] with t ⟨ht1, ht2⟩
    constructor
    · funext c
      have h1 := congrFun ht1 c
      simp only [segCurve, reSegment, lineMap_bandVector, Function.update_self, restrictSeq,
        linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination (τ q.1.1.2.2.1 * bandProfile W (a + t * b)) * h1
    · show keepCoords r.N _ (restrictSeq r.N _) = restrictSeq r.N _
      rw [keepCoords_restrictSeq]
      refine congrArg _ (funext fun c => ?_)
      have h1 := congrFun ht2 c
      have h2 := congrFun hfix1 c
      have h3 := congrFun hfix2 c
      by_cases hcs : c ∈ linkSlots k i m'
      · simp [hcs]
      · simp only [indicator_of_notMem hcs] at h1 h2 h3 ⊢
        simp [reSegment, linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le, ← h1, ← h2, ← h3]
  -- the velocities
  have hPy : (linkBandCoords r.N i.isLt).proj m' (restrictSeq r.N (linkEmb k i q.2.1)) =
      restrictSeq r.N (linkEmb k i eS'.1) :=
    (keepCoords_restrictSeq _ _ _).trans (congrArg _ hE1)
  have hPu : (linkBandCoords r.N i.isLt).proj m' (restrictSeq r.N (linkEmb k i q.2.2)) =
      restrictSeq r.N (linkEmb k i eS'.2) :=
    (keepCoords_restrictSeq _ _ _).trans (congrArg _ hE2)
  have hdd : d = (linkBandCoords r.N i.isLt).replace m' (restrictSeq r.N (linkEmb k i q.2.2))
      dS := by
    have h1 := (hdS.add ((((hasDerivAt_id (0 : ℝ)).smul_const
      (restrictSeq r.N (linkEmb k i q.2.2) - restrictSeq r.N (linkEmb k i eS'.2))).const_add
      (restrictSeq r.N (linkEmb k i q.2.1) - restrictSeq r.N (linkEmb k i eS'.1)))))
      |>.congr_of_eventuallyEq (hev'.mono fun t ht => ht.1)
    rw [hd.unique h1, BandCoords.replace, hPu]
    simp only [one_smul]
    abel
  have hdSp : (linkBandCoords r.N i.isLt).proj m' dS = dS :=
    (((linkBandCoords r.N i.isLt).proj m').hasFDerivAt.comp_hasDerivAt 0 hdS).unique
      (hdS.congr_of_eventuallyEq (hev'.mono fun t ht => ht.2))
  have hT : restrictSeq r.N (linkEmb k i q.2.2) ∈ Submodule.span ℝ (tangentConeAt ℝ
      (linkDouble X.toStructured i zS.2.proj r.N j) (restrictSeq r.N (linkEmb k i q.2.1))) :=
    (mem_span_tangentConeAt_linkDouble (SingularityShape.isLinkFibre_toStructured hX i)
      (i.isLt.trans_le hk) r.room (extendZero_restrictSeq_linkVectors hlk).1 hy
      (fun _ hp => StrataSmoothing.radial_nonneg_of_mem_linkVectors
        (SingularityShape.isLinkFibre_toStructured hX i) hlk hp) _).2
      ⟨q.2.2, (extendZero_restrictSeq_linkVectors hlk).2, hlk⟩
  have hO : ((linkBandCoords r.N i.isLt).replace m' (restrictSeq r.N (linkEmb k i q.2.1))
      (segPoint R W G p m'.succ β zS.2.proj (q.1, eS') (segTime τ W q a)), 0) ∈ r.O j := by
    rw [hsplit]
    exact (h.segPoint_mem hq hS hzS (h.segTime_mem q a)).1
  obtain ⟨hv1, hv2⟩ := r.replace hX (i.isLt.trans_le hk) hj hy hc hz hzO hO hby hbz
  have hv2' := hv2 _ dS hT hdSp
  rw [hsplit] at hv1 hv2'
  have hts : segTime τ W ((q.1, eS') : FamilyVector n l × PointVector) a = segTime τ W q a := rfl
  rw [hts] at hvalS
  rw [hval, hvalS, hdd, hv1, hv2', BandCoords.replace, BandCoords.replace, hPy, hPu]
  obtain ⟨he1, he2⟩ := extendZero_restrictSeq_linkVectors (R := R) hlk
  obtain ⟨he1', he2'⟩ := extendZero_restrictSeq_linkVectors (R := R) hlkS
  dsimp only at he1' he2'
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · have g1 := congrFun he1 (linkCoord k i c)
    have g2 := congrFun he1' (linkCoord k i c)
    rw [linkEmb_apply_linkCoord i.isLt.le] at g1 g2
    simp only [linkProj, extendZero, Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply,
      r] at g1 g2 ⊢
    split_ifs at g1 g2 ⊢ <;> linarith
  · have g1 := congrFun he2 (linkCoord k i c)
    have g2 := congrFun he2' (linkCoord k i c)
    rw [linkEmb_apply_linkCoord i.isLt.le] at g1 g2
    simp only [linkProj, extendZero, Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply,
      r] at g1 g2 ⊢
    split_ifs at g1 g2 ⊢ <;> linarith

omit hq in
include h hX hk in
/-- **At a corner of the link the new link vector is a product.** -/
theorem IsStage.reLink_cornerPoint (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1))
    (s : FamilyVector n l) (eS e : PointVector) {a' : ℝ} (b' : ℝ) (ha' : 0 ≤ a')
    (ha'' : a' < W / 4) (hqS : (s, eS) ∈ wallSource p i i'.succ β)
    (he : (wallImage p i i'.succ β (s, eS), e) ∈ wallSource p (i'.castLE i.isLt.le) j β) (a b : ℝ) :
    reLink X i R W τ G p (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
        (bandVector p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
          (s, cornerPoint i i' a' b' eS e) a b) =
      cornerPoint i i' a' b'
        (reLink X i R W τ G p i'.succ β (bandVector p i i'.succ β (s, eS) a b)) e := by
  have hW := h.pos
  have hm := i'.isLt
  have hi := i.isLt
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hqS
  obtain ⟨hfix1, hfix2⟩ := indicator_linkSlots_of_mem_linkVectors hX
    (mem_linkVectors_of_mem_wallSource hqS hS hzS)
  obtain ⟨hq, hw⟩ := IsFlat.wallFun_cornerPoint hX h.flat h.straight hqS he ha' (by linarith) b'
  have hzero : linkEmb k i' e.1 (radialCoord k i') = 0 :=
    linkEmb_eq_zero (fun d => linkCoord_ne_radialCoord (hm.trans hi) d) _
  have hrad : (wallFun p i i'.succ β (s, eS)).1 (radialCoord k i') = 0 := by
    have := congrFun (show (stratumCoords k ((i' : ℕ) + 1)).indicator
        (wallFun p i i'.succ β (s, eS)).1 = (wallFun p i i'.succ β (s, eS)).1 from ?_)
      (radialCoord k i')
    · rwa [indicator_of_notMem (radialCoord_notMem_stratumCoords (hm.trans hi)), eq_comm] at this
    · refine indicator_eq_self.2 fun c hc => by_contra fun hn => hc ?_
      obtain ⟨z, hz, hz1⟩ : wallImage p i i'.succ β (s, eS) ∈ Prod.fst '' p.strata
          (i'.succ.castLE (Nat.succ_le_succ hi.le)) β := by
        rw [← bandVector_zero hqS]
        exact bandVector_mem h.flat (isRegularLink_toStructured hk hX i _) hqS le_rfl hW 0
      have := (p.2.2.1 _ β z hz c (by simpa using hn)).1
      rwa [hz1] at this
  have hlt : (wallFun p i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β
      (s, cornerPoint i i' a' b' eS e)).1 (radialCoord k i') < W / 2 := by
    rw [hw]
    simp [productPoint, hzero, hrad]
    linarith
  obtain ⟨eS', -, hE1, hE2, hval⟩ := h.exists_reLink_band hX hk hq (m' := i')
    (Fin.le_def.2 (Nat.le_of_lt_succ j.isLt)) hlt a b
  have hind : ∀ (t : ℝ) (v w : ℕ → ℝ),
      (linkSlots k i i').indicator (linkEmb k i w) = linkEmb k i w →
      (linkSlots k i i').indicator
          (linkEmb k i (Pi.single (radialCoord i i') t + (linkEmb i i' v + w))) =
        linkEmb k i w := by
    intro t v w hfix
    rw [linkEmb_add hi.le, linkEmb_add hi.le, linkEmb_single hi.le, linkEmb_linkEmb hm hi.le,
      indicator_add', indicator_add', hfix, Collar.linkCoord_radialCoord hm hi.le]
    funext c
    by_cases hc : c ∈ linkSlots k i i'
    · have h1 : c ≠ radialCoord k i' := fun he =>
        radialCoord_notMem_stratumCoords (hm.trans hi) (he ▸ hc.1)
      have h2 : linkEmb k i' v c = 0 := linkEmb_eq_zero
        (fun d hd => ((mem_range_linkCoord (hm.trans hi)).1 ⟨d, hd⟩).1 hc.1) _
      simp [indicator_of_mem hc, h1, h2]
    · have h0 : linkEmb k i w c = 0 := by rw [← hfix, indicator_of_notMem hc]
      simp [indicator_of_notMem hc, h0]
  obtain rfl : eS' = eS := by
    simp only [cornerPoint, productPoint, hind _ _ _ hfix1, hind _ _ _ hfix2] at hE1 hE2
    exact Prod.ext (linkEmb_injective hi.le hE1.symm) (linkEmb_injective hi.le hE2.symm)
  rw [hval]
  simp only [cornerPoint, productPoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  constructor <;> abel

end CobordismSingularities.Extend
