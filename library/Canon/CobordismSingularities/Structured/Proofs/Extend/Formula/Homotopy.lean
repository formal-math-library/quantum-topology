import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.DoubleMaps
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Products

/-!
# The new link vectors along the link of one point

Over one point of the stratum the new link points are smooth in the old ones and the radial
coordinate of the band, with the new vectors as derivatives, injective on the vectors of the link;
near a corner of the link the wall is in its band, so they are products there.

## Main results

* `CobordismSingularities.Extend.IsStage.exists_smooth_reLink`: the smooth maps.
* `CobordismSingularities.Extend.IsStage.reLink_snd_ne_zero`: the immersion.
* `CobordismSingularities.Extend.IsStage.exists_band_width`: the widths at the corners.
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
  {q : FamilyVector n l × PointVector} {zS : X.toStructured.Graph i.succ l}

/-- A vector of a link over a point of the stratum gives a source with no vector of the stratum. -/
theorem mem_wallSource_zero (hS : zS ∈ p.strata i.succ β) {e : PointVector}
    (he : (zS.2.proj, e) ∈ X.toStructured.linkVectors i j) :
    ((zS.1.1, (0 : (ℕ → ℝ) × (Fin n → ℝ))), e) ∈ wallSource p i j β :=
  mem_wallSource_iff.2 ⟨_, exists_zero_vector (p.2.1 i.succ) β hS, rfl, he⟩

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

include h hX hk in
/-- **Over one point the new link points are smooth**, with the new vectors as derivatives. -/
theorem IsStage.exists_smooth_reLink (hS : zS ∈ p.strata i.succ β) (N : ℕ)
    (j : Fin ((i : ℕ) + 1)) :
    ∃ (O : Set ((Fin N → ℝ) × ℝ)) (P : (Fin N → ℝ) × ℝ → Fin N → ℝ),
      IsOpen O ∧ ContDiffOn ℝ ∞ P O ∧
      (∀ m' : Fin (i : ℕ), m'.succ = j → ∀ z ∈ O,
        (linkBandCoords N i.isLt).proj m' (P z) = P z) ∧
      ∀ (M : ℕ), IsLinkRoom X.toStructured i zS.2.proj M N →
        ∀ v w : ℕ → ℝ, (zS.2.proj, (v, w)) ∈ X.toStructured.linkVectors i j → ∀ a : ℝ,
          let e := reLink X i R W τ G p j β (bandVector p i j β ((zS.1.1, 0), (v, w)) a 0)
          (restrictSeq N (linkEmb k i v), a) ∈ O ∧
            P (restrictSeq N (linkEmb k i v), a) = restrictSeq N (linkEmb k i e.1) ∧
            fderiv ℝ P (restrictSeq N (linkEmb k i v), a) (restrictSeq N (linkEmb k i w), 0) =
              restrictSeq N (linkEmb k i e.2) := by
  classical
  by_cases hne : ∃ e, (zS.2.proj, e) ∈ X.toStructured.linkVectors i j
  swap
  · exact ⟨∅, fun _ => 0, isOpen_empty, contDiffOn_empty, fun _ _ _ hz => hz.elim,
      fun M _ v w hvw => absurd ⟨_, hvw⟩ hne⟩
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨r, r', Ψ, hΨ, hr⟩ := exists_smooth_left (isRegularLink_toStructured hk hX i j)
    (mem_wallSource_zero hS he₀)
  obtain ⟨N₁, U, Θ, -, hU, hΘ, hform⟩ := h.exists_segFormula hX hk j β
  set x := zS.2.proj with hx
  let read : (Fin N → ℝ) → Fin r → ℝ := fun y c => extendZero N y (linkCoord k i c)
  let Aff : (Fin N → ℝ) × ℝ → Ambient N₁ n l × (Fin N₁ → ℝ) := fun z =>
    ((fun c => if (c : ℕ) = radialCoord k i then z.2 else extendZero r' (Ψ (read z.1)) c,
      zS.1.1.2.1, zS.1.1.2.2.1), fun c => extendZero N z.1 c)
  have hpad : ∀ c : ℕ, ContDiff ℝ ∞ fun y : Fin N → ℝ => extendZero N y c := fun c => by
    unfold extendZero
    split_ifs with hc
    · exact contDiff_apply ℝ ℝ (⟨c, hc⟩ : Fin N)
    · exact contDiff_const
  have hread : ContDiff ℝ ∞ fun z : (Fin N → ℝ) × ℝ => Ψ (read z.1) :=
    hΨ.comp ((contDiff_pi.2 fun c : Fin r => hpad (linkCoord k i c)).comp contDiff_fst)
  have hAff : ContDiff ℝ ∞ Aff := by
    refine ((contDiff_pi.2 fun c => ?_).prodMk contDiff_const).prodMk
      (contDiff_pi.2 fun c => (hpad _).comp contDiff_fst)
    split_ifs with hc
    · exact contDiff_snd
    · unfold extendZero
      split_ifs with hc'
      · exact (contDiff_apply ℝ ℝ (⟨c, hc'⟩ : Fin r')).comp hread
      · exact contDiff_const
  let Rj : (Fin (R x).N → ℝ) → Fin (R x).N → ℝ := fun e => (R x).R j (e, 0)
  let L : (Fin (R x).N → ℝ) →L[ℝ] (Fin N → ℝ) := (keepCoords N (range (linkCoord k i))).comp
    (ContinuousLinearMap.pi fun c : Fin N => if hc : (c : ℕ) < (R x).N then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (R x).N => ℝ) ⟨c, hc⟩ else 0)
  have hL : ∀ y, L y = restrictSeq N (linkEmb k i (linkProj k i (extendZero (R x).N y))) := by
    intro y
    refine Eq.trans ?_ (restrictSeq_freePart (k := k) (i := i) N (extendZero (R x).N y)).symm
    show keepCoords N _ _ = keepCoords N _ _
    refine congrArg _ (funext fun c => ?_)
    simp only [ContinuousLinearMap.coe_pi', ContinuousLinearMap.coe_coe, restrictSeq, extendZero]
    split_ifs <;> simp
  have hSeg : ContDiffOn ℝ ∞ (fun z => Θ x (Aff z)) (Aff ⁻¹' U) :=
    (hΘ x).comp hAff.contDiffOn fun _ hz => hz
  have hO' : IsOpen {e : Fin (R x).N → ℝ | (e, 0) ∈ (R x).O j} :=
    ((R x).isBandedRetraction.isOpen j).preimage (continuous_id.prodMk continuous_const)
  have hRj : ContDiffOn ℝ ∞ Rj {e | (e, 0) ∈ (R x).O j} :=
    ((R x).isBandedRetraction.contDiffOn j).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ he => he
  let O : Set ((Fin N → ℝ) × ℝ) := Aff ⁻¹' U ∩ (fun z => Θ x (Aff z)) ⁻¹' {e | (e, 0) ∈ (R x).O j}
  have hO : IsOpen O := hSeg.continuousOn.isOpen_inter_preimage (hU.preimage hAff.continuous) hO'
  have hRP : ContDiffOn ℝ ∞ (fun z => L (Rj (Θ x (Aff z)))) O :=
    L.contDiff.comp_contDiffOn (hRj.comp (hSeg.mono inter_subset_left) fun _ hz => hz.2)
  refine ⟨O, fun z => L (Rj (Θ x (Aff z))), hO, hRP, fun m' hm' z hz => ?_,
    fun M hroom v w hvw a => ?_⟩
  · subst hm'
    have hzO : (Θ x (Aff z), 0) ∈ (R x).O m'.succ := hz.2
    obtain ⟨v, hv, -⟩ := (R x).isBandedRetraction.mem m'.succ _ hzO
    dsimp only at hv
    have hfix := congrArg (extendZero (R x).N) ((R x).proj_apply m' hzO)
    rw [show (linkBandCoords (R x).N i.isLt).proj m' = keepCoords (R x).N (linkSlots k i m')
      from rfl, extendZero_keepCoords, hv] at hfix
    show keepCoords N _ (L _) = L _
    rw [hL, show Rj (Θ x (Aff z)) = (R x).R m'.succ (Θ x (Aff z), 0) from rfl, hv,
      show linkProj k i (linkEmb k i v) = v from funext (linkEmb_apply_linkCoord i.isLt.le v),
      keepCoords_restrictSeq, hfix]
  intro e
  set q : FamilyVector n l × PointVector := ((zS.1.1, 0), (v, w)) with hq'
  have hq : q ∈ wallSource p i j β := mem_wallSource_zero hS hvw
  set zS₀ : X.toStructured.Graph i.succ l := ((zS.1.1, 0), TotalSpace.mk zS.2.proj 0) with hzS₀
  have hS₀ : zS₀ ∈ p.strata i.succ β := exists_zero_vector (p.2.1 i.succ) β hS
  obtain ⟨e₁, u₁, he, hval1, hval, -⟩ := hr q hq rfl
  change wallFun p i j β q = _ at hval
  obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
  obtain ⟨hev, hew⟩ := hroom.extendZero_linkEmb hvw
  dsimp only [q] at he1 he2 hev hew
  obtain ⟨hz, -, hevc⟩ := hform q hq a 0
  set E := restrictSeq N (linkEmb k i v)
  set Eu := restrictSeq N (linkEmb k i w)
  have hreadv : ∀ t : ℝ, read (E + t • Eu) = e₁ + t • u₁ := fun t => funext fun c => by
    have h1 := congrFun he1 c
    have h2 := congrFun he2 c
    have hsum : extendZero N (E + t • Eu) = extendZero N E + t • extendZero N Eu := by
      funext d
      simp only [extendZero, Pi.add_apply, Pi.smul_apply]
      split_ifs <;> simp
    simp only [read, hsum, hev, hew, Pi.add_apply, Pi.smul_apply,
      linkEmb_apply_linkCoord i.isLt.le, h1, h2]
    simp [extendZero]
  have hA0 : Aff (E, a) = reArg k i N₁ (bandVector p i j β q a 0) q.2 := by
    have h0 := hreadv 0
    simp only [zero_smul, add_zero] at h0
    refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) (funext fun c => ?_)
    · by_cases hc : (c : ℕ) = radialCoord k i
      · simp [Aff, reArg, restrictSeq, bandVector, setCoord, hc]
      · simp [Aff, reArg, restrictSeq, bandVector, setCoord, wallImage, hc, h0, hval1]
    · simp [Aff, reArg, restrictSeq, hev, q]
  have hline : HasDerivAt (fun t : ℝ => ((E, a) : (Fin N → ℝ) × ℝ) + t • (Eu, (0 : ℝ)))
      (Eu, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((Eu, (0 : ℝ)) : (Fin N → ℝ) × ℝ)).const_add
      ((E, a) : (Fin N → ℝ) × ℝ)
  have hΨd : HasDerivAt (fun t : ℝ => Ψ (e₁ + t • u₁)) (fderiv ℝ Ψ e₁ u₁) 0 :=
    (hΨ.differentiable (by simp) e₁).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u₁).const_add e₁) (by simp)
  have hAd : HasDerivAt (fun t : ℝ => Aff ((E, a) + t • (Eu, (0 : ℝ))))
      (reDir k i N₁ (bandVector p i j β q a 0) q.2) 0 := by
    refine HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_pi.2 fun c => ?_)
      (hasDerivAt_const _ _)) (hasDerivAt_pi.2 fun c => ?_)
    · by_cases hc : (c : ℕ) = radialCoord k i
      · simp [restrictSeq, bandVector, setCoord, hc, hasDerivAt_const]
      · simp only [hc, if_false, Prod.fst_add, Prod.smul_fst, hreadv, restrictSeq, bandVector,
          setCoord, wallImage, Function.update_of_ne hc, hval, extendZero]
        split_ifs with hc'
        · exact hasDerivAt_pi.1 hΨd ⟨c, hc'⟩
        · exact hasDerivAt_const _ _
    · have hw : linkEmb k i q.2.2 c = extendZero N Eu c := by rw [hew]
      simp only [restrictSeq, Prod.fst_add, Prod.smul_fst, hw]
      unfold extendZero
      split_ifs with hc'
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Eu ⟨c, hc'⟩)).const_add (E ⟨c, hc'⟩)
      · exact hasDerivAt_const _ _
  obtain ⟨d, hd, hre⟩ := h.exists_hasDerivAt_segCurve hX hk hq hS₀ rfl a 0
  have hzU : Aff (E, a) ∈ U := hA0 ▸ hz
  have h0 : Θ x (Aff (E, a)) = segPoint R W G p j β x q (segTime τ W q a) := by
    rw [hA0, ← segCurve_zero hq x a 0, (hevc x).eq_of_nhds]
    simp
  have hmem : (E, a) ∈ O := ⟨hzU, show (Θ x (Aff (E, a)), 0) ∈ (R x).O j by
    rw [h0]
    exact (h.segPoint_mem hq hS₀ rfl (h.segTime_mem q a)).1⟩
  have hdd : d = fderiv ℝ (Θ x) (Aff (E, a)) (reDir k i N₁ (bandVector p i j β q a 0) q.2) := by
    rw [hA0]
    exact hd.unique (hasDerivAt_segCurve_formula hU (hΘ x) hz (hevc x))
  have hchain : HasDerivAt (fun t : ℝ => L (Rj (Θ x (Aff ((E, a) + t • (Eu, (0 : ℝ)))))))
      (L (fderiv ℝ Rj (Θ x (Aff (E, a))) d)) 0 := by
    refine L.hasFDerivAt.comp_hasDerivAt 0 (HasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hRj.contDiffAt (hO'.mem_nhds hmem.2)).differentiableAt (by simp)).hasFDerivAt ?_ (by simp))
    rw [hdd]
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hΘ x).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt hAd (by simp)
  have hfd := (((hRP.contDiffAt (hO.mem_nhds hmem)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique hchain
  refine ⟨hmem, ?_, ?_⟩
  · show L (Rj (Θ x (Aff (E, a)))) = _
    rw [hL, h0]
    show _ = restrictSeq N (linkEmb k i (reLink X i R W τ G p j β (bandVector p i j β q a 0)).1)
    rw [hre]
  · rw [hfd, hL, h0]
    show _ = restrictSeq N (linkEmb k i (reLink X i R W τ G p j β (bandVector p i j β q a 0)).2)
    rw [hre]

include h hX hk in
/-- **The new link vectors are injective** on the vectors of the link. -/
theorem IsStage.reLink_snd_ne_zero (hq : q ∈ wallSource p i j β) (h0 : q.1.2 = 0)
    (hw : q.2.2 ≠ 0) (a : ℝ) :
    (reLink X i R W τ G p j β (bandVector p i j β q a 0)).2 ≠ 0 := by
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  obtain ⟨d, hd, hre⟩ := h.exists_hasDerivAt_segCurve hX hk hq hS hzS a 0
  set r := R zS.2.proj
  set σ := segTime τ W q a with hσdef
  have hσ := h.segTime_mem q a
  obtain ⟨N, O, F, hF⟩ := h.approx β
  obtain ⟨y, y', u, v, hy, hv, hy', hu, hO, hseg⟩ := hF.source j q hq
  obtain ⟨-, -, hne⟩ := hseg zS.2.proj ⟨zS, hS, hzS, rfl⟩ σ hσ
  have hne' := hne h0 hw
  have hwall : ∀ t : ℝ, approxValue i W G j β (lineMap (bandVector p i j β q a 0) t) =
      G j β (extendZero N (y + t • v)) u.toInf := fun t => by
    obtain ⟨hp1, hp2, -, -⟩ := wallFun_proj hq
    rw [lineMap_bandVector, approxValue_update, approxValue, ← hu]
    refine congrArg₂ (G j β) ?_ (congrArg (squashPoint k i W) ?_)
    · have hsum : extendZero N (y + t • v) = extendZero N y + t • extendZero N v := by
        funext c
        simp only [extendZero, Pi.add_apply, Pi.smul_apply]
        split_ifs <;> simp
      rw [hsum, hy, hv]
      simp only [freePart_add i.isLt.le, freePart_smul i.isLt.le]
    · simp only [stratumPoint, indicator_add',
        show (stratumCoords k ((i : ℕ) + 1)).indicator (t • (wallFun p i j β q).2) =
          t • (stratumCoords k ((i : ℕ) + 1)).indicator (wallFun p i j β q).2 from
          funext fun c => congrFun (indicator_const_smul _ t _) c, hp1, hp2, h0]
      simp
  have hamb : restrictPoint N (u.toInf : TotalInf n l) = u.toAmbient :=
    congrArg (fun v => (v, _)) (restrictSeq_extendZero N u.1)
  have hγ : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (y + t • v, u.toAmbient) ∈ O j :=
    (hγ.continuousAt.prodMk continuousAt_const).eventually_mem
      ((hF.isOpen j).mem_nhds (by simpa using hO))
  have hFd : HasDerivAt (fun t : ℝ => F j (y + t • v, u.toAmbient))
      (fderiv ℝ (F j) (y, u.toAmbient) (v, 0)) 0 :=
    (((hF.contDiffOn j).contDiffAt ((hF.isOpen j).mem_nhds hO)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hγ.prodMk (hasDerivAt_const 0 u.toAmbient)) (by simp)
  have hd' : HasDerivAt (segCurve R W τ G j β zS.2.proj (bandVector p i j β q a 0) q.2)
      (fun c : Fin r.N => (1 - σ) * linkEmb k i q.2.2 c +
        σ * extendZero N (fderiv ℝ (F j) (y, u.toAmbient) (v, 0)) c) 0 := by
    refine hasDerivAt_pi.2 fun c => ?_
    have h1 : (fun t => segCurve R W τ G j β zS.2.proj (bandVector p i j β q a 0) q.2 t c)
        =ᶠ[𝓝 0] fun t => (1 - σ) * (linkEmb k i q.2.1 c + t * linkEmb k i q.2.2 c) +
          σ * extendZero N (F j (y + t • v, u.toAmbient)) c := by
      filter_upwards [hev] with t ht
      have hG : G j β (extendZero N (y + t • v)) u.toInf =
          extendZero N (F j (y + t • v, u.toAmbient)) := hF.apply_extendZero ht
      simp only [segCurve, restrictSeq, reSegment, hwall, hG]
      simp only [lineMap_bandVector, Function.update_self, linkEmb_add i.isLt.le,
        linkEmb_smul i.isLt.le, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hσdef, segTime,
        mul_zero, add_zero]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    refine HasDerivAt.add (HasDerivAt.const_mul _ ?_) (HasDerivAt.const_mul _ ?_)
    · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (linkEmb k i q.2.2 c)).const_add
        (linkEmb k i q.2.1 c)
    · unfold extendZero
      split_ifs with hc
      · exact hasDerivAt_pi.1 hFd ⟨c, hc⟩
      · exact hasDerivAt_const _ _
  have hp : segPoint R W G p j β zS.2.proj q σ =
      fun c : Fin r.N => extendZero N ((1 - σ) • y' + σ • F j (y, u.toAmbient)) c := by
    have hval : sourceApprox i W G p j β q = extendZero N (F j (y, u.toAmbient)) := by
      rw [sourceApprox, hu, ← hy, hF.apply_extendZero hO]
    funext c
    simp only [segPoint, hval, ← hy', restrictSeq, extendZero, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  rw [hd.unique hd', hp] at hre
  rw [hre]
  intro hz
  refine hne' ?_
  have hO' := (h.segPoint_mem hq hS hzS hσ).1
  rw [hp] at hO'
  have hT := r.fderiv_mem hO' (fun c : Fin r.N => (1 - σ) * linkEmb k i q.2.2 c +
    σ * extendZero N (fderiv ℝ (F j) (y, u.toAmbient) (v, 0)) c)
  have hmem := r.isBandedRetraction.mem j _ hO'
  obtain ⟨v₀, hv₀, -⟩ := id hmem
  dsimp only at hv₀
  have hpos := fun p' hp' => h.retract_segPoint_nonneg hX hk hq hS hzS hσ (p' := p') hp'
  rw [hp, hv₀, show linkProj k i (linkEmb k i v₀) = v₀ from
    funext (linkEmb_apply_linkCoord i.isLt.le v₀)] at hpos
  obtain ⟨w', hw', -⟩ := (mem_span_tangentConeAt_linkDouble
    (SingularityShape.isLinkFibre_toStructured hX i) (i.isLt.trans_le hk) r.room hv₀ hmem hpos
    _).1 hT
  dsimp only at hz
  rw [hw', show linkProj k i (linkEmb k i w') = w' from
    funext (linkEmb_apply_linkCoord i.isLt.le w')] at hz
  refine extendZero_injective r.N ?_
  rw [hw', hz]
  funext c
  simp [linkEmb_zero i.isLt.le, extendZero]

include h hX hk in
/-- **Near the corners of the link the wall is in its band.** -/
theorem IsStage.exists_band_width (hS : zS ∈ p.strata i.succ β) :
    ∃ b > (0 : ℝ), ∀ (m' : Fin (i : ℕ)) (j : Fin ((i : ℕ) + 1)), j ≤ m'.castSucc →
      ∀ v : ℕ → ℝ, (zS.2.proj, (v, (0 : ℕ → ℝ))) ∈ X.toStructured.linkVectors i j →
        v (radialCoord i m') < b →
          (wallFun p i j β ((zS.1.1, 0), (v, 0))).1 (radialCoord k m') < W / 2 := by
  classical
  have hXf := SingularityShape.isLinkFibre_toStructured hX i
  have hW := h.pos
  set x := zS.2.proj
  suffices hev : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ (m' : Fin (i : ℕ)) (j : Fin ((i : ℕ) + 1)),
      j ≤ m'.castSucc → ∀ v : ℕ → ℝ, (x, (v, (0 : ℕ → ℝ))) ∈ X.toStructured.linkVectors i j →
        v (radialCoord i m') < b →
          (wallFun p i j β ((zS.1.1, 0), (v, 0))).1 (radialCoord k m') < W / 2 by
    obtain ⟨b, hb, hb'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨b, hb', hb⟩
  refine eventually_all.2 fun m' => eventually_all.2 fun j => ?_
  by_cases hne : j ≤ m'.castSucc ∧
      ∃ v, (x, (v, (0 : ℕ → ℝ))) ∈ X.toStructured.linkVectors i j
  swap
  · exact Eventually.of_forall fun b hj v hv => absurd ⟨hj, v, hv⟩ hne
  obtain ⟨hj, v₀, hv₀⟩ := hne
  obtain ⟨r, r', Ψ, hΨ, hr⟩ := exists_smooth_left (isRegularLink_toStructured hk hX i j)
    (mem_wallSource_zero hS hv₀)
  let rS := R x
  let φ : (Fin rS.N → ℝ) → ℝ := fun y =>
    extendZero r' (Ψ fun c => extendZero rS.N y (linkCoord k i c)) (radialCoord k m')
  have hφ : Continuous φ := by
    have hc : Continuous fun y : Fin rS.N → ℝ =>
        Ψ fun c : Fin r => extendZero rS.N y (linkCoord k i c) :=
      hΨ.continuous.comp (continuous_pi fun c => by
        unfold extendZero
        split_ifs
        · exact continuous_apply _
        · exact continuous_const)
    simp only [φ]
    unfold extendZero at *
    split_ifs
    · exact (continuous_apply _).comp hc
    · exact continuous_const
  have hval : ∀ v, (x, (v, (0 : ℕ → ℝ))) ∈ X.toStructured.linkVectors i j →
      φ (restrictSeq rS.N (linkEmb k i v)) =
        (wallFun p i j β ((zS.1.1, 0), (v, 0))).1 (radialCoord k m') := fun v hv => by
    obtain ⟨e, u, he, h1, -⟩ := hr _ (mem_wallSource_zero hS hv) rfl
    rw [h1]
    simp only [φ, (rS.room.extendZero_linkEmb hv).1, linkEmb_apply_linkCoord i.isLt.le]
    refine congrArg (fun e => extendZero r' (Ψ e) _) (funext fun c => ?_)
    have := congrFun (congrArg Prod.fst he) c
    simpa [extendZero] using this
  let B := linkBandCoords rS.N i.isLt
  let Kset := linkDouble X.toStructured i x rS.N j ∩ B.nonneg j ∩ φ ⁻¹' Ici (W / 2)
  have hclosed : IsClosed (B.nonneg j) := by
    simp only [BandCoords.nonneg, ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_le continuous_const (B.radial m).continuous
  have hK : IsCompact Kset :=
    ((isCompact_linkDouble hXf (i.isLt.trans_le hk) rS.room j).inter_right hclosed).inter_right
      (isClosed_Ici.preimage hφ)
  have hpos : ∀ y ∈ Kset, 0 < B.radial m' y := by
    rintro y ⟨hy, hyW⟩
    obtain ⟨v, hv, rfl⟩ := (rS.room.mem_nonneg_iff hX).1 hy
    have hq := mem_wallSource_zero hS hv
    have h2 := (h.segPoint_mem hq (exists_zero_vector (p.2.1 i.succ) β hS) rfl
      (σ := 0) (left_mem_Icc.2 zero_le_one)).2 m' hj (by
        rw [mem_preimage, mem_Ici, hval v hv] at hyW
        linarith)
    have hseg : segPoint R W G p j β x ((zS.1.1, 0), (v, 0)) 0 =
        restrictSeq rS.N (linkEmb k i v) := by
      simp [segPoint, rS]
    simp only at h2
    rwa [hseg, show (R x).R j (restrictSeq rS.N (linkEmb k i v), 0) =
      restrictSeq rS.N (linkEmb k i v) from rS.isBandedRetraction.eq_self j (_, 0) hy.1] at h2
  obtain ⟨b₀, hb₀, hle⟩ : ∃ b₀ > (0 : ℝ), ∀ y ∈ Kset, b₀ ≤ B.radial m' y :=
    hK.exists_forall_le' (B.radial m').continuous.continuousOn hpos
  filter_upwards [Ioo_mem_nhdsGT hb₀] with b hb _ v hv hvb
  refine lt_of_not_ge fun hge => ?_
  have := hle (restrictSeq rS.N (linkEmb k i v))
    ⟨(rS.room.mem_nonneg_iff hX).2 ⟨v, hv, rfl⟩, show W / 2 ≤ φ _ from hval v hv ▸ hge⟩
  rw [rS.room.radial_linkEmb hv] at this
  linarith [hb.2]

end CobordismSingularities.Extend
