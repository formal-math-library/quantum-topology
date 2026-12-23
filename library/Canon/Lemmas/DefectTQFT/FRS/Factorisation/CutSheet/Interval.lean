/-
World sheets cut along intervals exist.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Decoration
import Canon.Lemmas.DefectTQFT.FRS.FlatDisc

/-!
# A world sheet cut along an interval

## Main results

* `DefectTQFT.FRS.nonempty_intervalCut`: along every collar of an interval a world sheet can be
  cut, with any two fields at the new ends.
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace BordismB
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A}

/-- The band of a collar is embedded in the sheet. -/
theorem IsIntervalCollar.spec {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}
    (hf : IsIntervalCollar X f r M N) {x : Carrier} (hx : |(flatCoord x).2| < r) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ flatCoord) x ∧
      planarDisc.orientation.PreservesAt X.orientation (f ∘ flatCoord) x := by
  let B : Opens Carrier := ⟨{z | |(flatCoord z).2| < r}, isOpen_lt (continuous_abs.comp
    (continuous_snd.comp contMDiff_flatCoord.continuous)) continuous_const⟩
  have hmaps : MapsTo flatCoord (B : Set Carrier) (discStrip r) :=
    fun z hz => ⟨flatCoord_mem z, hz⟩
  have hs : ∀ z ∈ B, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ flatCoord) z := fun z hz =>
    (hf.contMDiffOn.comp contMDiff_flatCoord.contMDiffOn hmaps).contMDiffAt
      (B.isOpen.mem_nhds hz)
  have ho : ∀ z ∈ B, planarDisc.orientation.PreservesAt X.orientation (f ∘ flatCoord) z :=
    fun z hz => by
    obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair planarDisc.orientation z
    obtain ⟨u, v, huv⟩ : ∃ u v : TangentSpace (𝓡∂ 2) z,
        IsPositivePair planarDisc.orientation z u v :=
      ⟨show TangentSpace (𝓡∂ 2) z from EuclideanSpace.single 0 σ,
        show TangentSpace (𝓡∂ 2) z from EuclideanSpace.single 1 1, (hσ _ _).2 (by
          simpa [area, tangentCoord] using mul_self_pos.2 hσ0)⟩
    refine preservesAt_of_isPositivePair huv ?_
    have hd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (f ∘ flatCoord) z
        ((mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (discStrip r) (flatCoord z)).comp
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord z)) :=
      ((((hf.contMDiffOn _ (hmaps hz)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).comp z
        (contMDiff_flatCoord.mdifferentiable (by simp) z).hasMFDerivAt.hasMFDerivWithinAt
          hmaps).hasMFDerivAt (B.isOpen.mem_nhds hz)
    rw [hd.mfderiv]
    exact hf.positive (flatCoord z) (hmaps hz) (flatDeriv u) (flatDeriv v)
      ((isPositivePair_iff u v).1 huv)
  refine ⟨isLocalDiffeomorphAt_of_preservesAt (B := B) hs (fun z hz hzb => ?_) hx (ho x hx),
    ho x hx⟩
  exact (hf.boundary (flatCoord z) (hmaps hz)).2 ((mem_boundary_iff z).1 hzb)

theorem image_chord_eq {V : Type} (f : ℝ × ℝ → V) :
    (f ∘ flatCoord) '' {x : Carrier | (flatCoord x).2 = 0} = f '' chord := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨flatCoord x, ⟨flatCoord_mem x, hx⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨flatPt p, ?_, congrArg f (flatCoord_flatPt hp.1)⟩
    show (flatCoord (flatPt p)).2 = 0
    rw [flatCoord_flatPt hp.1]
    exact hp.2

/-- **World sheets cut along intervals exist.** -/
theorem nonempty_intervalCut {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}
    (hf : IsIntervalCollar X f r M N) {U U' : C} (ψ : boundaryFields k M N U)
    (ψ' : boundaryFields k N M U') : Nonempty (IntervalCut X f r M N U U' ψ ψ') := by
  classical
  have hr := hf.width.1
  set hgt : Carrier → ℝ := fun x => (flatCoord x).2 with hhgt
  have hhc : Continuous hgt := continuous_snd.comp contMDiff_flatCoord.continuous
  have hcoordp : ∀ {p}, p ∈ unitDisc → hgt (flatPt p) = p.2 := fun hp =>
    congrArg Prod.snd (flatCoord_flatPt hp)
  obtain ⟨Y⟩ := nonempty_cutSurface X.orientation planarDisc.orientation (F := f ∘ flatCoord)
    hr hhc (fun x hx => hf.spec hx)
    (fun x hx y hy e =>
      flatCoord_injective (hf.injOn ⟨flatCoord_mem x, hx⟩ ⟨flatCoord_mem y, hy⟩ e))
    ⟨flatPt (0, -(r / 2)), by
      have hm : ((0 : ℝ), -(r / 2)) ∈ unitDisc := by
        show (0 : ℝ) ^ 2 + (-(r / 2)) ^ 2 ≤ 1
        nlinarith [hf.width.2]
      rw [hcoordp hm]
      constructor <;> simp only <;> linarith⟩
  have hZ : (f ∘ flatCoord) '' {x : Carrier | hgt x = 0} = f '' chord := image_chord_eq f
  have hbulk : ∀ b, X.bulkPt b ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0} := fun b => by
    rw [hZ]
    exact hf.bulk_notMem b
  have hbdry : ∀ b, X.bdryPt b ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0} := fun b => by
    rw [hZ]
    exact hf.bdry_notMem b
  -- the new insertions
  let e : Bool → Carrier := fun b => flatPt (0, side b)
  have hside : ∀ b, ((0 : ℝ), side b) ∈ unitDisc := fun b => by
    cases b <;> simp [unitDisc, side]
  have hecoord : ∀ b, flatCoord (e b) = (0, side b) := fun b => flatCoord_flatPt (hside b)
  have hebd : ∀ b, e b ∈ (𝓡∂ 2).boundary Carrier := fun b => by
    rw [mem_boundary_iff, hecoord]
    cases b <;> simp [side]
  have hpole : ∀ b, side b * hgt (e b) = 1 := fun b => by
    show side b * (flatCoord (e b)).2 = 1
    rw [hecoord]
    cases b <;> simp [side]
  have hpoleA : ∀ b, -r < side b * hgt (e b) := fun b => by
    rw [hpole b]
    linarith
  have hne : ∀ b x, x ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0} →
      Y.rest x ≠ Y.cap b (e b) := fun b x hx h => by
    have := ((Y.overlap x hx b _ (hpoleA b)).1 h).1
    linarith [hpole b]
  have hpos : ∀ b, ∃ v : TangentSpace (𝓡∂ 2) (e b),
      IsBoundaryPositive planarDisc.orientation (e b) v := fun b => exists_isBoundaryPositive _ _
  choose u hu using hpos
  have huY : ∀ b, IsBoundaryPositive Y.orientation (Y.cap b (e b))
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.cap b) (e b) (u b)) := fun b =>
    (isBoundaryPositive_mfderiv_iff (Y.cap_spec b _ (hpoleA b)).1 (Y.cap_spec b _ (hpoleA b)).2
      (hebd b)).2 (hu b)
  let pt : X.Bdry ⊕ Bool → Y.carrier :=
    Sum.elim (fun b => Y.rest (X.bdryPt b)) fun b => Y.cap b (e b)
  have hpt : ∀ b, Y.rest (X.bdryPt b) ∈ range pt := fun b => ⟨Sum.inl b, rfl⟩
  -- the modules on the segments
  let mn : Carrier → Mod C A := fun q => if (flatCoord q).1 < 0 then M else N
  have hold : ∀ x, x ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0} →
      ∀ y : ↥((𝓡∂ 2).boundary Y.carrier \ range pt), Y.rest x = y.1 →
        x ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := fun x hx y h =>
    ⟨(Y.rest_mem_boundary_iff hx).1 (h ▸ y.2.1), by
      rintro ⟨b, rfl⟩
      exact y.2.2 (h ▸ hpt b)⟩
  have hcapfrom : ∀ y : ↥((𝓡∂ 2).boundary Y.carrier \ range pt),
      (¬ ∃ x ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0}, Y.rest x = y.1) →
        ∃ b q, -r < side b * hgt q ∧ Y.cap b q = y.1 := fun y h =>
    (Y.cover y.1).resolve_left h
  choose capSide capPt hcapPt using hcapfrom
  let label : ↥((𝓡∂ 2).boundary Y.carrier \ range pt) → Mod C A := fun y =>
    if h : ∃ x ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0}, Y.rest x = y.1 then
      X.segmentLabel ⟨h.choose, hold _ h.choose_spec.1 y h.choose_spec.2⟩
    else mn (capPt y h)
  have hlabel : ∀ x y, x.1 ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0} →
      Y.rest x.1 = y.1 → label y = X.segmentLabel x := fun x y hx h => by
    have hex : ∃ z ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0}, Y.rest z = y.1 := ⟨_, hx, h⟩
    simp only [label, dif_pos hex]
    exact congrArg X.segmentLabel (Subtype.ext
      (Y.rest_injOn hex.choose_spec.1 hx (hex.choose_spec.2.trans h.symm)))
  have hcaplabel : ∀ b q (y : ↥((𝓡∂ 2).boundary Y.carrier \ range pt)), -r < side b * hgt q →
      Y.cap b q = y.1 →
      (∀ a : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), a.1 = f (flatCoord q) →
        side b * hgt q < 0 → X.segmentLabel a = mn q) →
      label y = mn q := fun b q y hq h hold' => by
    by_cases hex : ∃ x ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0}, Y.rest x = y.1
    · obtain ⟨x, hx, hxy⟩ := hex
      obtain ⟨hlt, hxq⟩ := (Y.overlap x hx b q hq).1 (hxy.trans h.symm)
      rw [hlabel ⟨x, hold x hx y hxy⟩ y hx hxy]
      exact hold' _ hxq hlt
    · simp only [label, dif_neg hex]
      rw [(Y.cap_injective _ _ _ _ (hcapPt y hex).1 hq ((hcapPt y hex).2.trans h.symm)).2]
  -- near a cap point outside the rest
  have hnear : ∀ b p, 0 ≤ side b * hgt p → p ∈ (𝓡∂ 2).boundary Carrier →
      ∀ᶠ q in 𝓝 p, -r < side b * hgt q ∧
        ∀ a : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), a.1 = f (flatCoord q) →
          side b * hgt q < 0 → X.segmentLabel a = mn q := by
    intro b p hp hpb
    have hev : ∀ᶠ q in 𝓝 p, -r < side b * hgt q :=
      ((continuous_const.mul hhc).tendsto p).eventually
        (lt_mem_nhds (show -r < side b * hgt p by linarith))
    rcases hp.lt_or_eq with hp' | hp'
    · filter_upwards [hev, ((continuous_const.mul hhc).tendsto p).eventually (lt_mem_nhds hp')]
        with q h1 h2
      exact ⟨h1, fun a _ h => absurd h h2.le.not_gt⟩
    have h0 : hgt p = 0 := by
      rcases mul_eq_zero.1 hp'.symm with h | h
      · exact absurd h (by cases b <;> simp [side])
      · exact h
    have hb := (mem_boundary_iff p).1 hpb
    rw [show (flatCoord p).2 = 0 from h0, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at hb
    have hband : |hgt p| < r := by rwa [h0, abs_zero]
    have hmemp : f (flatCoord p) ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt :=
      ⟨(hf.boundary _ ⟨flatCoord_mem p, hband⟩).2 ((mem_boundary_iff p).1 hpb), by
        rintro ⟨c, hc⟩
        exact hf.bdry_notMem c ⟨_, ⟨flatCoord_mem p, h0⟩, hc.symm⟩⟩
    have hlab : ∀ᶠ q in 𝓝 p,
        (flatCoord q).1 < 0 ↔ (flatCoord p).1 < 0 := by
      have hc : Continuous fun q : Carrier => (flatCoord q).1 :=
        continuous_fst.comp contMDiff_flatCoord.continuous
      rcases hb with hb | hb
      · filter_upwards [(hc.tendsto p).eventually (lt_mem_nhds (show 0 < (flatCoord p).1 by
          rw [hb]; exact one_pos))] with q hq
        exact iff_of_false hq.not_gt (by rw [hb]; norm_num)
      · filter_upwards [(hc.tendsto p).eventually (gt_mem_nhds (show (flatCoord p).1 < 0 by
          rw [hb]; norm_num))] with q hq
        exact iff_of_true hq (by rw [hb]; norm_num)
    have hX : X.segmentLabel ⟨_, hmemp⟩ = mn p := by
      have hpe : flatCoord p = ((flatCoord p).1, 0) := Prod.ext rfl h0
      rcases hb with hb | hb
      · exact (hf.right_label _ (congrArg f (hpe.trans (by rw [hb])))).trans (by simp [mn, hb])
      · exact (hf.left_label _ (congrArg f (hpe.trans (by rw [hb])))).trans (by simp [mn, hb])
    have hold' := X.isLocallyConstant_segmentLabel.eventually_eq ⟨_, hmemp⟩
    rw [nhds_subtype, eventually_comap] at hold'
    have hFc : ContinuousAt (f ∘ flatCoord) p := (hf.spec hband).1.contMDiffAt.continuousAt
    filter_upwards [hev, hlab, hFc.eventually hold'] with q h1 h2 h3
    refine ⟨h1, fun a ha _ => (h3 a ha).trans (hX.trans ?_)⟩
    simp only [mn, h2]
  have hconst : IsLocallyConstant label := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    by_cases hex : ∃ x ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0}, Y.rest x = y.1
    · obtain ⟨x, hx, hxy⟩ := hex
      exact Y.eventually_label_rest label hpt hlabel hx hxy
    obtain ⟨b, p, hp, hpy⟩ := (Y.cover y.1).resolve_left hex
    have hp0 : 0 ≤ side b * hgt p := by
      by_contra hlt
      have hx : f (flatCoord p) ∉ (f ∘ flatCoord) '' {x : Carrier | hgt x = 0} := by
        have hb' : |hgt p| < r := by
          have : |side b * hgt p| < r := abs_lt.2 ⟨hp, by linarith [not_le.1 hlt]⟩
          cases b <;> simpa [side] using this
        rintro ⟨z, hz, hze⟩
        have hzb : |hgt z| < r := by rwa [show hgt z = 0 from hz, abs_zero]
        have := flatCoord_injective
          (hf.injOn ⟨flatCoord_mem z, hzb⟩ ⟨flatCoord_mem p, hb'⟩ hze)
        exact hlt (by rw [← this, show hgt z = 0 from hz, mul_zero])
      exact hex ⟨_, hx, ((Y.overlap _ hx b p hp).2 ⟨not_le.1 hlt, rfl⟩).trans hpy⟩
    have hpb : p ∈ (𝓡∂ 2).boundary Carrier := (Y.cap_mem_boundary_iff hp).1 (hpy ▸ y.2.1)
    have hp1 : (flatCoord p).1 ≠ 0 := fun h => by
      have hb := (mem_boundary_iff p).1 hpb
      rw [h, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at hb
      refine y.2.2 ⟨Sum.inr b, (congrArg (Y.cap b) (flatCoord_injective ?_)).trans hpy⟩
      rw [hecoord]
      refine Prod.ext h.symm ?_
      have h2 : 0 ≤ side b * (flatCoord p).2 := hp0
      cases b <;> rcases hb with hb | hb <;> simp [side, hb] at h2 ⊢ <;> linarith
    have hsgn : ∀ᶠ q in 𝓝 p, (flatCoord q).1 < 0 ↔ (flatCoord p).1 < 0 := by
      have hc : Continuous fun q : Carrier => (flatCoord q).1 :=
        continuous_fst.comp contMDiff_flatCoord.continuous
      rcases hp1.lt_or_gt with h | h
      · filter_upwards [(hc.tendsto p).eventually (gt_mem_nhds h)] with q hq
        exact iff_of_true hq h
      · filter_upwards [(hc.tendsto p).eventually (lt_mem_nhds h)] with q hq
        exact iff_of_false hq.not_gt h.not_gt
    obtain ⟨Φ, hpΦ, hΦ⟩ := (Y.cap_spec b p hp).1
    have hS := Filter.inter_mem (Filter.inter_mem (hnear b p hp0 hpb) hsgn)
      (Φ.open_source.mem_nhds hpΦ)
    have himg := Φ.toOpenPartialHomeomorph.image_mem_nhds (x := p) hpΦ hS
    have he : Φ.toOpenPartialHomeomorph p = y.1 := (hΦ hpΦ).symm.trans hpy
    rw [he] at himg
    have hy : label y = mn p :=
      hcaplabel b p y hp hpy fun a _ h => absurd h hp0.not_gt
    rw [hy, nhds_subtype]
    refine eventually_comap.2 (mem_of_superset himg ?_)
    rintro _ ⟨q, ⟨⟨⟨hq, hqold⟩, hqs⟩, hqΦ⟩, rfl⟩ y' hy'
    rw [hcaplabel b q y' hq ((hΦ hqΦ).trans hy'.symm) hqold]
    simp only [mn, show (flatCoord q).1 < 0 ↔ (flatCoord p).1 < 0 from hqs]
  let col : X.Bdry ⊕ Bool → C := Sum.elim X.bdryColour fun b => if b then U else U'
  let src : X.Bdry ⊕ Bool → Mod C A := Sum.elim X.bdrySource fun b => if b then M else N
  let tgt : X.Bdry ⊕ Bool → Mod C A := Sum.elim X.bdryTarget fun b => if b then N else M
  let fld : ∀ s, (src s).X ⊗ col s ⟶ (tgt s).X
    | Sum.inl b => X.bdryField b
    | Sum.inr true => ψ.1
    | Sum.inr false => ψ'.1
  have hfld : ∀ s, fld s ∈ boundaryFields k (src s) (tgt s) (col s)
    | Sum.inl b => X.bdryField_mem b
    | Sum.inr true => ψ.2
    | Sum.inr false => ψ'.2
  have hnew : ∀ b, ∀ v : TangentSpace (𝓡∂ 2) (Y.cap b (e b)),
      IsBoundaryPositive Y.orientation (Y.cap b (e b)) v →
      ∃ O ∈ 𝓝 (Y.cap b (e b)), ∀ y : ↥((𝓡∂ 2).boundary Y.carrier \ range pt), y.1 ∈ O →
        (0 < (extChartAt (𝓡∂ 2) (Y.cap b (e b)) y.1 1 -
            extChartAt (𝓡∂ 2) (Y.cap b (e b)) (Y.cap b (e b)) 1) * tangentCoord v 1 →
          label y = if b then M else N) ∧
        ((extChartAt (𝓡∂ 2) (Y.cap b (e b)) y.1 1 -
            extChartAt (𝓡∂ 2) (Y.cap b (e b)) (Y.cap b (e b)) 1) * tangentCoord v 1 < 0 →
          label y = if b then N else M) := by
    intro b v hv
    obtain ⟨hld, ho⟩ := Y.cap_spec b _ (hpoleA b)
    obtain ⟨v₀, rfl⟩ := (IsLocalDiffeomorphAt.bijective_mfderiv hld (by simp)).2 v
    rw [isBoundaryPositive_mfderiv_iff hld ho (hebd b)] at hv
    have hd := (isBoundaryPositive_iff (hebd b) hv.1).1 hv
    rw [hecoord] at hd
    simp only [zero_mul, zero_sub, neg_pos] at hd
    have hv0 : v₀ ≠ 0 := by
      obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive planarDisc.orientation (e b)
      rintro rfl
      simpa [tangentCoord_zero] using ((hσ _).1 hv).2
    obtain ⟨-, -, -, hside'⟩ := exists_coord_mfderiv_of_isLocalDiffeomorphAt hld (hebd b)
    have hG : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun q => (flatCoord q).1) (e b)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord (e b))) :=
      HasMFDerivAt.comp (g := fun p : ℝ × ℝ => p.1) (f := flatCoord) (e b)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt
        (contMDiff_flatCoord.mdifferentiable (by simp) (e b)).hasMFDerivAt
    have hsign := eventually_sign_along_boundary hG (hebd b) hv.1 (by
      show (flatDeriv v₀).1 ≠ 0
      intro h
      simp [h] at hd)
    obtain ⟨Φ, hpΦ, hΦ⟩ := id hld
    have hgood : ∀ᶠ q in 𝓝 (e b), 0 < side b * hgt q :=
      ((continuous_const.mul hhc).tendsto _).eventually
        (lt_mem_nhds (show 0 < side b * hgt (e b) by rw [hpole b]; exact one_pos))
    obtain ⟨T, hT, hTmem⟩ := Filter.eventually_iff_exists_mem.1
      ((hgood.and (hsign.and (hside' v₀ hv.1 hv0))).and (Φ.open_source.mem_nhds hpΦ))
    refine ⟨Y.cap b '' T, ?_, fun y hy => ?_⟩
    · have himg := Φ.toOpenPartialHomeomorph.image_mem_nhds (x := e b) hpΦ hT
      rw [hΦ hpΦ]
      refine mem_of_superset himg ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq, hΦ (hTmem q hq).2⟩
    obtain ⟨q, hq, hqy⟩ := hy
    obtain ⟨⟨hq0, hqs, hqside⟩, -⟩ := hTmem q hq
    have hq0' : 0 < side b * hgt q := hq0
    have hqb : q ∈ (𝓡∂ 2).boundary Carrier :=
      (Y.cap_mem_boundary_iff (by linarith)).1 (hqy ▸ y.2.1)
    have hlab : label y = mn q :=
      hcaplabel b q y (by linarith) hqy fun a _ h => absurd h hq0'.le.not_gt
    have h1 := (hqside hqb).trans (hqs hqb).symm
    rw [hecoord] at h1
    simp only [sub_zero] at h1
    rw [hqy] at h1
    rw [hlab]
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · rw [sign_pos hp] at h1
      have h2 : 0 < (flatCoord q).1 * (flatDeriv v₀).1 := sign_eq_one_iff.1 h1.symm
      cases b <;> simp [mn, side] at hd ⊢
      · intro h; nlinarith
      · intro h; nlinarith
    · rw [sign_neg hn] at h1
      have h2 : (flatCoord q).1 * (flatDeriv v₀).1 < 0 := sign_eq_neg_one_iff.1 h1.symm
      cases b <;> simp [mn, side] at hd ⊢
      · intro h; nlinarith
      · intro h; nlinarith
  let bvec : ∀ s, TangentSpace (𝓡∂ 2) (pt s)
    | Sum.inl b => mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest (X.bdryPt b) (X.bdryVec b)
    | Sum.inr b => mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.cap b) (e b) (u b)
  let S : WorldSheet k A :=
    { carrier := Y.carrier
      orientation := Y.orientation
      Bulk := X.Bulk
      bulkPt := fun b => Y.rest (X.bulkPt b)
      bulkPt_interior := fun b => by
        rw [← ModelWithCorners.compl_boundary, mem_compl_iff, Y.rest_mem_boundary_iff (hbulk b)]
        exact fun h => (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2)).le_bot
          ⟨X.bulkPt_interior b, h⟩
      bulkPt_injective := fun b c h => X.bulkPt_injective (Y.rest_injOn (hbulk b) (hbulk c) h)
      bulkVec := fun b => mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest (X.bulkPt b) (X.bulkVec b)
      bulkVec_ne_zero := fun b h => X.bulkVec_ne_zero b ((IsLocalDiffeomorphAt.bijective_mfderiv
            (Y.rest_spec _ (hbulk b)).1 (by simp)).1 (h.trans (map_zero _).symm))
      bulkLeft := X.bulkLeft
      bulkRight := X.bulkRight
      bulkField := X.bulkField
      bulkField_mem := X.bulkField_mem
      Bdry := X.Bdry ⊕ Bool
      bdryPt := pt
      bdryPt_boundary := by
        rintro (b | b)
        · exact (Y.rest_mem_boundary_iff (hbdry b)).2 (X.bdryPt_boundary b)
        · exact (Y.cap_mem_boundary_iff (hpoleA b)).2 (hebd b)
      bdryPt_injective := by
        rintro (b | b) (c | c) h
        · exact congrArg Sum.inl (X.bdryPt_injective (Y.rest_injOn (hbdry b) (hbdry c) h))
        · exact absurd h (hne c _ (hbdry b))
        · exact absurd h.symm (hne b _ (hbdry c))
        · exact congrArg Sum.inr (Y.cap_injective b c _ _ (hpoleA b) (hpoleA c) h).1
      bdryVec := bvec
      bdryVec_ne_zero := by
        rintro (b | b) h
        · exact X.bdryVec_ne_zero b ((IsLocalDiffeomorphAt.bijective_mfderiv
            (Y.rest_spec _ (hbdry b)).1 (by simp)).1 (h.trans (map_zero _).symm))
        · obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive Y.orientation (Y.cap b (e b))
          have h2 := ((hσ _).1 (huY b)).2
          rw [show mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.cap b) (e b) (u b) = 0 from h] at h2
          simp [tangentCoord_zero] at h2
      bdryVec_tangent := by
        rintro (b | b)
        · obtain ⟨c, -, hc, -⟩ := exists_coord_mfderiv_of_isLocalDiffeomorphAt
            (Y.rest_spec _ (hbdry b)).1 (X.bdryPt_boundary b)
          refine (hc _).trans ?_
          rw [X.bdryVec_tangent b, mul_zero]
        · exact (huY b).1
      bdryColour := col
      bdrySource := src
      bdryTarget := tgt
      bdryField := fld
      bdryField_mem := hfld
      segmentLabel := label
      isLocallyConstant_segmentLabel := hconst
      segmentLabel_near := by
        rintro (b | b) v hv
        · exact Y.exists_near_rest label hpt hlabel (hbdry b) v hv
        · exact hnew b v hv }
  have hdiscCap : ∀ {b p}, p ∈ discCap r b → -r < side b * hgt (flatPt p) := fun {b p} hp => by
    rw [hcoordp hp.1]
    exact hp.2
  refine ⟨{
    collar := hf
    sheet := S
    rest := Y.rest
    cap := fun b p => Y.cap b (flatPt p)
    rest_smooth := fun x hx => ?_
    rest_injOn := hZ ▸ Y.rest_injOn
    cap_smooth := fun b p hp => ?_
    cap_positive := fun b p hp => ?_
    cap_injective := fun b c p q hp hq h => ?_
    overlap := fun x hx b p hp => ?_
    cover := fun y => ?_
    bulkEquiv := Equiv.refl _
    bdryEquiv := Equiv.refl _
    bulk_old := fun b => ⟨rfl, ⟨1, one_pos, (one_smul ℝ _).symm⟩, rfl, rfl, rfl⟩
    bdry_old := fun b => ⟨rfl, ⟨1, one_pos, (one_smul ℝ _).symm⟩, rfl, rfl, rfl, rfl⟩
    bdry_new := fun b => ⟨rfl, huY b⟩
    upper_field := ⟨rfl, rfl, rfl, rfl⟩
    lower_field := ⟨rfl, rfl, rfl, rfl⟩
    segment_old := fun x y hx h => hlabel x y (hZ ▸ hx) h }⟩
  · rw [← hZ] at hx
    exact ⟨(Y.rest_spec x hx).1.contMDiffAt, (Y.rest_spec x hx).2, Y.rest_mem_boundary_iff hx⟩
  · exact (Y.cap_spec b _ (hdiscCap hp)).1.contMDiffAt.comp_contMDiffWithinAt p
      ((contMDiffOn_flatPt p hp.1).mono fun q hq => hq.1)
  · refine ⟨(Y.cap_mem_boundary_iff (hdiscCap hp)).trans ?_, fun v w h => ?_⟩
    · rw [mem_boundary_iff, flatCoord_flatPt hp.1]
    · have hO : IsOpen {q : ℝ × ℝ | -r < side b * q.2} :=
        isOpen_lt continuous_const (continuous_const.mul continuous_snd)
      have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (discCap r b) p :=
        ((contMDiffOn_flatPt p hp.1).mono fun q hq => hq.1).mdifferentiableWithinAt (by simp)
      have hc := mfderiv_comp_mfderivWithin p (g := Y.cap b)
        ((Y.cap_spec b _ (hdiscCap hp)).1.mdifferentiableAt (by simp)) hd
        (uniqueMDiffWithinAt_disc hp.1 hO hp.2)
      refine (congrArg₂ (IsPositivePair Y.orientation _) (DFunLike.congr_fun hc v)
        (DFunLike.congr_fun hc w)).mpr ?_
      exact (isPositivePair_mfderiv_iff (Y.cap_spec b _ (hdiscCap hp)).2).2
        (isPositivePair_flatPt hp.1 hO hp.2 h)
  · obtain ⟨h1, h2⟩ := Y.cap_injective b c _ _ (hdiscCap hp) (hdiscCap hq) h
    refine ⟨h1, ?_⟩
    rw [← flatCoord_flatPt hp.1, h2, flatCoord_flatPt hq.1]
  · rw [← hZ] at hx
    rw [Y.overlap x hx b _ (hdiscCap hp), hcoordp hp.1, Function.comp_apply,
      flatCoord_flatPt hp.1]
  · rcases Y.cover y with ⟨x, hx, h⟩ | ⟨b, x, hx, h⟩
    · exact Or.inl ⟨x, hZ ▸ hx, h⟩
    · exact Or.inr ⟨b, flatCoord x, ⟨flatCoord_mem x, hx⟩,
        (congrArg (Y.cap b) (flatPt_flatCoord x)).trans h⟩

end DefectTQFT.FRS

end
