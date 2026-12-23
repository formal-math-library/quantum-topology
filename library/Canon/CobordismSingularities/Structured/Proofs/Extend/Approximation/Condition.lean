import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Jet
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.CornerCoord

/-!
# What an approximation of the inverse of a wall keeps

Where the retraction onto the link is defined at the value, keeps the radial coordinates positive
outside the narrower bands, and after the derivative kills no free vector of the wall is an open
condition on a point and a jet, true for the old inverse.

## Main definitions

* `CobordismSingularities.Extend.IsGoodJet`: the condition at a source.

## Main results

* `CobordismSingularities.Extend.linkEmb_radial_pos`: the corners of the links lie on the corners.
* `CobordismSingularities.Extend.exists_jetCondition`: the condition.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

open StrataSmoothing (padTo padTo_apply)

variable {n k m l : ℕ} {K : Fin n → ℕ} {N : ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {i : Fin k} {W : ℝ} {β : Fin m}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}

/-- **A positive radial coordinate of the wall is positive at the point of the link.** -/
theorem linkEmb_radial_pos (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) {m' : Fin (i : ℕ)}
    {j : Fin ((i : ℕ) + 1)} (hj : j ≤ m'.castSucc) {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i j β) (h : 0 < (wallFun p i j β q).1 (radialCoord k m')) :
    0 < linkEmb k i q.2.1 (radialCoord k m') := by
  classical
  have := discreteTopology_label (X := X) i
  have hfin := finite_labels (p.2.1 i.succ) β
  choose c hc hwide using fun x : (X.toStructured.bundle i.succ).Base =>
    exists_isWideLink (X := X) (hX i x.ofTopology)
  obtain ⟨zS, hS, -⟩ := mem_wallSource_iff.1 hq
  let W' := hfin.toFinset.inf' ⟨_, hfin.mem_toFinset.2 ⟨zS, hS, rfl⟩⟩ c
  let i₀ : Fin k := m'.castLE i.isLt.le
  have hi : i₀ < i := m'.isLt
  obtain ⟨j', rfl⟩ : ∃ j' : Fin ((i₀ : ℕ) + 1),
      j'.castLE (Nat.succ_le_succ (Fin.le_def.1 hi.le)) = j :=
    ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  obtain ⟨δ, -, hδ, hval⟩ := exists_cornerTranslate (p := p) (β := β) hkn hX hi (W := W')
    ((Finset.lt_inf'_iff _).2 fun x _ => hc x) (fun z hz => (hwide z.2.proj).mono X
      (Finset.inf'_le c (hfin.mem_toFinset.2 ⟨z, hz, rfl⟩))) j'
  have hcoord : linkEmb k i q.2.1 (radialCoord k m') = q.2.1 (radialCoord i m') := by
    rw [← Collar.linkCoord_radialCoord m'.isLt i.isLt.le, linkEmb_apply_linkCoord i.isLt.le]
  rw [hcoord]
  rcases lt_or_ge (q.2.1 (radialCoord i m')) (δ q.1.1.2) with hlt | hge
  · obtain ⟨-, heq, -⟩ := hval q hq hlt
    exact h.trans_eq heq
  · refine (hδ _ ?_).1.trans_le hge
    obtain ⟨z, hz, hz1, -⟩ := mem_wallSource_iff.1 hq
    rw [← hz1]
    exact p.subset_box i.succ β hz

variable (X R W) in
/-- A value and derivative at a source at which the retraction is defined, keeps the radial
coordinates positive outside the narrower bands and kills no vector of the wall. -/
def IsGoodJet (p : X.toStructured.Tuple m K l) (β : Fin m) (N : ℕ) (j : Fin ((i : ℕ) + 1))
    (s : TotalInf n l × (ℕ → ℝ))
    (g : (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))) : Prop :=
  ∀ zS ∈ p.strata i.succ β, zS.1.1 = s.1 →
    (padTo N (R zS.2.proj).N g.1, 0) ∈ (R zS.2.proj).O j ∧
    (∀ m' : Fin (i : ℕ), j ≤ m'.castSucc →
      W / 4 ≤ (linkBandCoords N i.isLt).radial m' (memberPoint p i W β N j s).1 →
        0 < (linkBandCoords (R zS.2.proj).N i.isLt).radial m'
          ((R zS.2.proj).R j (padTo N (R zS.2.proj).N g.1, 0))) ∧
    ∀ v, v ≠ 0 → (g.2 v).2 = 0 →
      fderiv ℝ (fun y => (R zS.2.proj).R j (y, 0)) (padTo N (R zS.2.proj).N g.1)
        (padTo N (R zS.2.proj).N (g.2 v).1) ≠ 0

/-- **The condition on the jets**: an open set of points and jets, containing the old ones, in
which the retraction is defined, positive outside the bands and immersive along the wall. -/
theorem exists_jetCondition (hflat : IsFlat W p) (hW : 0 < W) (hX : ∀ i x, X.IsLink i x)
    (hkn : k ≤ n) (hroom : IsWallRoom X p i β R N)
    {Pr : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → (Fin N → ℝ) →L[ℝ] Fin N → ℝ}
    {J : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l →
      (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))}
    (hJ : IsWallJet p i W β N Pr J) (j : Fin ((i : ℕ) + 1)) :
    ∃ Ω : Set (((Fin N → ℝ) × Ambient N n l) ×
        ((Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ)))),
      IsOpen Ω ∧ (∀ q ∈ memberSet p i W β N j, (q, J j q) ∈ Ω) ∧
      ∀ s ∈ srcPoints p i β j, ∀ g,
        (memberPoint p i W β N j s, g) ∈ Ω ↔ IsGoodJet X W R p β N j s g := by
  classical
  rcases (srcPoints p i β j).eq_empty_or_nonempty with he | ⟨s₀, hs₀⟩
  · exact ⟨univ, isOpen_univ, fun _ _ => trivial, fun s hs => by simp [he] at hs⟩
  let F := Fin N → ℝ
  obtain ⟨z₀, hz₀, -⟩ := mem_wallSource_iff.1 hs₀
  have : Nonempty (X.toStructured.bundle i.succ).Base := ⟨z₀.2.proj⟩
  have := discreteTopology_label (X := X) i
  obtain ⟨c, hc, hcz⟩ := exists_continuousOn_label (p := p) (i := i) (β := β)
  -- the label of a point of the families
  let lab : F × Ambient N n l → (X.toStructured.bundle i.succ).Base := fun z =>
    if h : ∃ s ∈ srcPoints p i β j, memberPoint p i W β N j s = z then c h.choose.1 else z₀.2.proj
  have hlab : ∀ s ∈ srcPoints p i β j, ∀ zS ∈ p.strata i.succ β, zS.1.1 = s.1 →
      lab (memberPoint p i W β N j s) = zS.2.proj := by
    intro s hs zS hS h1
    have h : ∃ s' ∈ srcPoints p i β j, memberPoint p i W β N j s' = memberPoint p i W β N j s :=
      ⟨s, hs, rfl⟩
    simp only [lab, dif_pos h]
    obtain ⟨z, hz, hz1, -⟩ := mem_wallSource_iff.1 h.choose_spec.1
    rw [show h.choose.1 = z.1.1 from (congrArg Prod.fst hz1).symm, hcz z hz]
    exact (eq_of_memberPoint_eq hflat hW hX hkn hroom hs h.choose_spec.1
      h.choose_spec.2.symm).2.1 zS hS z hz h1 (congrArg Prod.fst hz1)
  have hlabc : ContinuousOn lab (memberSet p i W β N j) := by
    refine continuousOn_of_comp_memberPoint hX hkn ((hc.comp continuous_fst.continuousOn
      fun s hs => ?_).congr fun s hs => ?_)
    · obtain ⟨z, hz, hz1, -⟩ := mem_wallSource_iff.1 hs
      exact ⟨z, hz, congrArg Prod.fst hz1⟩
    · obtain ⟨z, hz, hz1, -⟩ := mem_wallSource_iff.1 hs
      show lab _ = c s.1
      rw [hlab s hs z hz (congrArg Prod.fst hz1),
        show s.1 = z.1.1 from (congrArg Prod.fst hz1).symm, hcz z hz]
  -- the condition at a label
  let cut : ∀ x, F →L[ℝ] Fin (R x).N → ℝ := fun x => padTo N (R x).N
  let A : ∀ _ : (X.toStructured.bundle i.succ).Base,
      Set ((F × Ambient N n l) × (F × (F →L[ℝ] F × F))) :=
    fun x => {z | (cut x z.2.1, 0) ∈ (R x).O j}
  have hA : ∀ x, IsOpen (A x) := fun x => ((R x).isBandedRetraction.isOpen j).preimage
    (((cut x).continuous.comp (continuous_fst.comp continuous_snd)).prodMk continuous_const)
  let D : ∀ x, (F × Ambient N n l) × (F × (F →L[ℝ] F × F)) →
      F →L[ℝ] (Fin (R x).N → ℝ) × F := fun x z =>
    ((fderiv ℝ (fun y => (R x).R j (y, 0)) (cut x z.2.1)).comp
      ((cut x).comp ((ContinuousLinearMap.fst ℝ F F).comp z.2.2))).prod
        ((ContinuousLinearMap.snd ℝ F F).comp z.2.2)
  have hRc : ∀ x, ContinuousOn (fun z : (F × Ambient N n l) × (F × (F →L[ℝ] F × F)) =>
      (R x).R j (cut x z.2.1, 0)) (A x) := fun x =>
    ((R x).isBandedRetraction.contDiffOn j).continuousOn.comp
      (((cut x).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        continuous_const).continuousOn fun z hz => hz
  have hDc : ∀ x, ContinuousOn (D x) (A x) := by
    intro x
    let U : Set (Fin (R x).N → ℝ) := (fun y => (y, (0 : Fin 0 → ℝ))) ⁻¹' (R x).O j
    have hU : IsOpen U :=
      ((R x).isBandedRetraction.isOpen j).preimage (continuous_id.prodMk continuous_const)
    have hd : ContinuousOn (fderiv ℝ fun y => (R x).R j (y, 0)) U :=
      ContDiffOn.continuousOn_fderiv_of_isOpen (((R x).isBandedRetraction.contDiffOn j).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy => hy) hU (by simp)
    have hd' : ContinuousOn (fun z : (F × Ambient N n l) × (F × (F →L[ℝ] F × F)) =>
        fderiv ℝ (fun y => (R x).R j (y, 0)) (cut x z.2.1)) (A x) :=
      hd.comp ((cut x).continuous.comp (continuous_fst.comp continuous_snd)).continuousOn
        fun z hz => hz
    have hL : Continuous fun y : (F →L[ℝ] Fin (R x).N → ℝ) × (F →L[ℝ] F) => y.1.prod y.2 :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous
    have hj : Continuous fun z : (F × Ambient N n l) × (F × (F →L[ℝ] F × F)) => z.2.2 :=
      continuous_snd.comp continuous_snd
    exact hL.comp_continuousOn ((hd'.clm_comp (continuous_const.clm_comp
      (continuous_const.clm_comp hj)).continuousOn).prodMk
        (continuous_const.clm_comp hj).continuousOn)
  let Cond : ∀ _ : (X.toStructured.bundle i.succ).Base,
      Set ((F × Ambient N n l) × (F × (F →L[ℝ] F × F))) :=
    fun x => (A x ∩ D x ⁻¹' {L | Function.Injective L}) ∩
      ⋂ m' : Fin (i : ℕ), if j ≤ m'.castSucc then
        {z | (linkBandCoords N i.isLt).radial m' z.1.1 < W / 4} ∪
          (A x ∩ {z | 0 < (linkBandCoords (R x).N i.isLt).radial m' ((R x).R j (cut x z.2.1, 0))})
      else univ
  have hCond : ∀ x, IsOpen (Cond x) := fun x =>
    ((hDc x).isOpen_inter_preimage (hA x) ContinuousLinearMap.isOpen_injective).inter
      (isOpen_iInter_of_finite fun m' => by
        split_ifs
        · exact (isOpen_lt ((linkBandCoords N i.isLt).radial m' |>.continuous.comp
            (continuous_fst.comp continuous_fst)) continuous_const).union
            ((((linkBandCoords (R x).N i.isLt).radial m').continuous.comp_continuousOn
              (hRc x)).isOpen_inter_preimage (hA x) isOpen_Ioi)
        · exact isOpen_univ)
  let Cl : ∀ _ : (X.toStructured.bundle i.succ).Base, Set (F × Ambient N n l) :=
    fun x => closure (memberSet p i W β N j ∩ lab ⁻¹' {x})
  have hfin := finite_labels (p.2.1 i.succ) β
  let Ω : Set ((F × Ambient N n l) × (F × (F →L[ℝ] F × F))) :=
    ⋂ x ∈ hfin.toFinset, (Prod.fst ⁻¹' (Cl x)ᶜ ∪ Cond x)
  have hgood : ∀ s ∈ srcPoints p i β j, ∀ g,
      (memberPoint p i W β N j s, g) ∈ Ω ↔ IsGoodJet X W R p β N j s g := by
    intro s hs g
    refine ⟨fun hg zS hS h1 => ?_, fun hg => mem_iInter₂.2 fun x _ => ?_⟩
    · obtain ⟨⟨hA', hinj⟩, hrad⟩ :=
        (mem_iInter₂.1 hg zS.2.proj (hfin.mem_toFinset.2 ⟨zS, hS, rfl⟩)).resolve_left
          fun h => h (subset_closure ⟨⟨s, hs, rfl⟩, hlab s hs zS hS h1⟩)
      refine ⟨hA', fun m' hj hge => ?_, fun v hv h2 hd => hv ?_⟩
      · have := mem_iInter.1 hrad m'
        rw [if_pos hj] at this
        exact (this.resolve_left (not_lt.2 hge)).2
      · refine hinj (a₁ := v) (a₂ := 0) ?_
        rw [map_zero]
        exact Prod.ext hd h2
    · refine (em (memberPoint p i W β N j s ∈ Cl x)).symm.imp id fun hx => ?_
      obtain ⟨zS, hS, h1, -⟩ := mem_wallSource_iff.1 hs
      obtain rfl : zS.2.proj = x := by
        have h2 : lab (memberPoint p i W β N j s) ∈ closure ({x} : Set _) :=
          closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
            (((hlabc _ ⟨s, hs, rfl⟩).mono inter_subset_left).mem_closure_image hx)
        rw [closure_discrete, mem_singleton_iff, hlab s hs zS hS (congrArg Prod.fst h1)] at h2
        exact h2
      obtain ⟨hA', hrad, hinj⟩ := hg zS hS (congrArg Prod.fst h1)
      refine ⟨⟨hA', (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩, mem_iInter.2 fun m' => ?_⟩
      · by_contra hne
        exact hinj v hne (Prod.ext_iff.1 hv).2 (Prod.ext_iff.1 hv).1
      · split_ifs with hj
        · exact (lt_or_ge ((linkBandCoords N i.isLt).radial m' (memberPoint p i W β N j s).1)
            (W / 4)).imp id fun hge => ⟨hA', hrad m' hj hge⟩
        · trivial
  refine ⟨Ω, isOpen_biInter_finset fun x _ =>
    (isClosed_closure.isOpen_compl.preimage continuous_fst).union (hCond x), fun q hq => ?_,
    hgood⟩
  · -- the old jet
    obtain ⟨s, hs, rfl⟩ := hq
    refine (hgood s hs _).2 fun zS hS h1 => ?_
    obtain ⟨z₁, hz₁, hz₁1, hv⟩ := mem_wallSource_iff.1 hs
    rw [proj_eq (p.2.1 i.succ) β hz₁ hS ((congrArg Prod.fst hz₁1).trans h1.symm)] at hv
    set r := R zS.2.proj
    have hN := hroom.width zS hS
    have hn := i.isLt.trans_le hkn
    obtain ⟨⟨z1, -⟩, hmemD, -⟩ := linkPoint_spec (SingularityShape.isLinkFibre_toStructured hX i)
      hn r.room hv
    have hcut : ∀ w : ℕ → ℝ,
        cut zS.2.proj (restrictSeq N w) = restrictSeq r.N w := fun w => funext fun d => by
      show padTo N r.N _ d = _
      rw [padTo_apply]
      exact dif_pos (d.isLt.trans_le hN)
    have hA0 : (cut zS.2.proj (J j (memberPoint p i W β N j s)).1, 0) ∈ r.O j := by
      rw [hJ.fst j s hs, hcut]
      exact r.isBandedRetraction.subset j hmemD
    refine ⟨hA0, fun m' hj hge => ?_, fun v hv0 hv1 hd0 => hv0 ?_⟩
    swap
    · obtain ⟨u, hu, hpr, hJv⟩ := hJ.exists_vector j s hs v
      change fderiv ℝ (fun y => r.R j (y, 0)) (cut zS.2.proj (J j _).1)
        (cut zS.2.proj ((J j _).2 v).1) = 0 at hd0
      rw [hJv] at hd0 hv1
      obtain ⟨z, hz, hz1, hv'⟩ := mem_wallSource_iff.1 hu
      rw [proj_eq (p.2.1 i.succ) β hz hS ((congrArg Prod.fst hz1).trans h1.symm)] at hv'
      obtain ⟨⟨-, z2⟩, hmemu, hspan⟩ := linkPoint_spec
        (SingularityShape.isLinkFibre_toStructured hX i) hn r.room hv'
      rw [hJ.fst j s hs, hcut, hcut, r.fderiv_eq_self hmemu ((hspan _).2 ⟨u, z2, hv'⟩)] at hd0
      have hu0 : u = 0 := linkEmb_injective i.isLt.le (by
        rw [← z2, linkEmb_zero i.isLt.le]
        show extendZero r.N (restrictSeq r.N (linkEmb k i u)) = 0
        rw [hd0]
        funext d
        unfold extendZero
        split_ifs <;> rfl)
      subst hu0
      have hfree : freeVector p i β N j s 0 = 0 := by
        have h2 := (wallFun_smul_add (isRegularLink_toStructured hkn hX i j) hs hs rfl rfl 0 0).2
        simp only [zero_smul, add_zero] at h2
        funext d
        rw [freeVector, show (wallFun p i j β ((s.1, 0), (s.2, 0))).2 = 0 from
          congrArg Prod.snd h2]
        simp [restrictSeq, freePart_eq_indicator i.isLt.le]
      rw [sub_eq_zero.1 hv1, hpr, hfree]
    · show 0 < radialFunctional r.N k m' (r.R j (cut zS.2.proj (J j _).1, 0))
      rw [hJ.fst j s hs, hcut, show r.R j (restrictSeq r.N (linkEmb k i s.2), 0) = _ from
        r.isBandedRetraction.eq_self j (_, 0) hmemD, radialFunctional_apply]
      refine lt_of_lt_of_eq ?_ (congrFun z1 _).symm
      refine linkEmb_radial_pos hX hkn hj hs (lt_of_lt_of_le (by linarith) (hge.trans_eq ?_))
      show radialFunctional N k m' _ = _
      rw [radialFunctional_apply]
      show extendZero N (restrictSeq N (freePart k i _)) _ = _
      rw [(extendZero_restrictSeq_free hroom hs).1, freePart,
        ← Collar.linkCoord_radialCoord m'.isLt i.isLt.le, linkEmb_apply_linkCoord i.isLt.le]
      rfl

end CobordismSingularities.Extend
