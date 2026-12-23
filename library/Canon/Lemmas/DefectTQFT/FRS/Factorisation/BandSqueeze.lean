/-
The outside of a thin band squeezed onto the outside of small discs at the poles of a cut.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleBand
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutCapCoord
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SqueezeHeight
import Canon.Lemmas.DefectTQFT.FRS.Net.Transport

/-!
# A band squeezed onto caps

What is outside a band around a circle of a world sheet is diffeomorphic to the cut sheet less
closed discs at the poles, so that the circles beside the band go to round circles around the
poles in the coordinates of the caps and points far from the band stay where the rest puts them.

## Main definitions

* `DefectTQFT.FRS.CircleCut.squeezeMap Y r ρ (φ, a)`: the image of a point of the band.

## Main results

* `DefectTQFT.FRS.CircleCut.exists_bandSqueeze`: the diffeomorphism.
-/

open CategoryTheory Set Real
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- Angle and height are coordinates of the sphere. -/
theorem isLocalDiffeomorphAt_ofSpace_annulusPoint {q : ℝ × ℝ} (hq : |q.2| < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p => ofSpace (annulusPoint p.1 p.2)) q := by
  have hA : ∀ {p : ℝ × ℝ}, |p.2| < 1 →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => annulusPoint p.1 p.2) p := fun {p} hp => by
    have hne : (1 : ℝ) - p.2 ^ 2 ≠ 0 := (one_sub_sq_pos hp).ne'
    have hS : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => √(1 - p.2 ^ 2)) p :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 - p.2 ^ 2) p).sqrt hne
    exact (hS.mul (contDiff_cos.comp contDiff_fst).contDiffAt).prodMk
      ((hS.mul (contDiff_sin.comp contDiff_fst).contDiffAt).prodMk contDiff_snd.contDiffAt)
  have hs : ∀ {p : ℝ × ℝ}, |p.2| < 1 → sqLength (annulusPoint p.1 p.2) = 1 := fun hp =>
    annulusPoint_mem_roundSphere hp.le
  have hc : ∀ {p : ℝ × ℝ}, |p.2| < 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (fun p => ofSpace (annulusPoint p.1 p.2)) p := fun hp =>
    (contMDiffAt_ofSpace ((hs hp).symm ▸ one_pos)).comp _ (hA hp).contMDiffAt
  have ho : IsOpen {p : ℝ × ℝ | |p.2| < 1} := isOpen_lt (by fun_prop) continuous_const
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ((ho.eventually_mem hq).mono fun y hy => hc hy) ?_
  obtain ⟨φ, z⟩ := q
  replace hq : |z| < 1 := hq
  obtain ⟨M, hM, hMv⟩ := hasFDerivAt_annulusPoint (φ := φ) hq
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ => ofSpace (annulusPoint p.1 p.2)) (φ, z) with hL
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have heq : spacePoint ∘ (fun p : ℝ × ℝ => ofSpace (annulusPoint p.1 p.2)) =ᶠ[𝓝 (φ, z)]
        fun p => annulusPoint p.1 p.2 :=
      (ho.eventually_mem hq).mono fun y hy => spacePoint_ofSpace (hs hy)
    have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (spacePoint ∘ fun p : ℝ × ℝ => ofSpace (annulusPoint p.1 p.2)) (φ, z) v = 0 := by
      refine (mfderiv_comp_apply (φ, z) (contMDiff_spacePoint.mdifferentiable (by simp) _)
        ((hc hq).mdifferentiableAt (by simp)) v).trans ?_
      exact (congrArg _ hv).trans (map_zero _)
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv, hM.fderiv] at h
    obtain ⟨a, b⟩ := v
    have h' := h.symm.trans (hMv a b)
    have hb : b = 0 := (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h').symm
    have h0 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h'
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h'
    simp only [hb, zero_mul, add_zero] at h0 h1
    replace h0 : (0 : ℝ) = a * -(√(1 - z ^ 2) * sin φ) := h0
    replace h1 : (0 : ℝ) = a * (√(1 - z ^ 2) * cos φ) := h1
    have hsp := sqrt_pos.2 (one_sub_sq_pos hq)
    have ha : a * √(1 - z ^ 2) = 0 := by
      linear_combination sin φ * h0 - cos φ * h1 - (a * √(1 - z ^ 2)) * sin_sq_add_cos_sq φ
    exact Prod.ext ((mul_eq_zero.1 ha).resolve_right hsp.ne') hb
  exact ⟨hinj, (L.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).1 hinj⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r : ℝ} {ρ : Bool → ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ')

/-- The image in a cap of the point of the band at the angle `q.1` and the height `q.2`. -/
def squeezeMap (r : ℝ) (ρ : Bool → ℝ) (q : ℝ × ℝ) : Y.sheet.carrier :=
  Y.cap (decide (q.2 < 0)) (annulusPoint q.1 (squeezeHeight r ρ q.2))

theorem squeezeHeight_bounds (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2)) {a : ℝ} (ha : 1 / 2 < |a|) (ha' : |a| < 3) :
    |squeezeHeight r ρ a| < 1 ∧ -ε < side (decide (a < 0)) * squeezeHeight r ρ a := by
  have hε := hf.width
  have key : ∀ (b : Bool) (t : ℝ), 1 / 2 < t → t < 3 →
      -1 < squeezeHalf r (ρ b) t ∧ squeezeHalf r (ρ b) t < ε := by
    intro b t ht ht'
    refine ⟨neg_one_lt_squeezeHalf hr (hρ b).1 (hρ b).2 ht,
      (squeezeHalf_le_max (hρ b).1 (hρ b).2).trans_lt ?_⟩
    exact max_lt hε.1 (by nlinarith)
  rcases lt_or_ge 0 a with h | h
  · obtain ⟨h1, h2⟩ := key false a (abs_of_pos h ▸ ha) (abs_of_pos h ▸ ha')
    rw [squeezeHeight_of_pos h, decide_eq_false h.le.not_gt]
    refine ⟨abs_lt.2 ⟨h1, h2.trans hε.2⟩, ?_⟩
    simp [side]
    linarith
  · have h0 : a < 0 := lt_of_le_of_ne h fun e => by simp [e] at ha; linarith
    obtain ⟨h1, h2⟩ := key true (-a) (abs_of_neg h0 ▸ ha) (abs_of_neg h0 ▸ ha')
    rw [squeezeHeight_of_nonpos h, decide_eq_true h0]
    refine ⟨abs_lt.2 ⟨by linarith [h2.trans hε.2], by linarith⟩, ?_⟩
    simp [side]
    linarith

theorem squeezeMap_mem (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2)) {q : ℝ × ℝ} (ha : 1 / 2 < |q.2|) (ha' : |q.2| < 3) :
    annulusPoint q.1 (squeezeHeight r ρ q.2) ∈ sphereCap ε (decide (q.2 < 0)) :=
  ⟨annulusPoint_mem_roundSphere (squeezeHeight_bounds hf hr hr3 hρ ha ha').1.le,
    (squeezeHeight_bounds hf hr hr3 hρ ha ha').2⟩

/-- Away from the circle the images of the band are those of the rest. -/
theorem squeezeMap_eq_rest (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {q : ℝ × ℝ} (ha : 2 ≤ |q.2|) (ha' : |q.2| < 3) :
    Y.squeezeMap r ρ q = Y.rest (bandMap f r q) := by
  have hz : |r / 2 * q.2| < ε :=
    IsCircleCollar.abs_height_lt hr (by nlinarith [abs_nonneg q.2])
  have h0 : q.2 ≠ 0 := fun e => by simp [e] at ha; linarith
  have hmem : annulusPoint q.1 (r / 2 * q.2) ∈ equatorialAnnulus ε :=
    annulusPoint_mem hz hf.width.2.le
  have hne : bandMap f r q ∉ f '' equator := by
    rintro ⟨p, hp, e⟩
    have := hf.injOn ⟨hp.1, by rw [hp.2, abs_zero]; exact hf.width.1⟩ hmem e
    have hz0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) this
    exact mul_ne_zero (half_pos hr).ne' h0 (hz0.symm.trans hp.2)
  symm
  unfold squeezeMap
  rw [squeezeHeight_of_two_le ha]
  refine (Y.overlap _ hne _ _ ⟨hmem.1, ?_⟩).2 ⟨?_, rfl⟩ <;>
    show _ < _ <;> rw [annulusPoint]
  · rcases h0.lt_or_gt with h | h
    · simp [h, side]
      linarith [(abs_lt.1 hz).1]
    · simp [h.le.not_gt, side]
      linarith [(abs_lt.1 hz).2]
  · rcases h0.lt_or_gt with h | h
    · simp [h, side]
      nlinarith
    · simp [h.le.not_gt, side]
      nlinarith

theorem squeezeMap_eq_iff (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2)) {q q' : ℝ × ℝ} (ha : 1 / 2 < |q.2|) (ha' : |q.2| < 3)
    (hb : 1 / 2 < |q'.2|) (hb' : |q'.2| < 3) :
    Y.squeezeMap r ρ q = Y.squeezeMap r ρ q' ↔ bandMap f r q = bandMap f r q' := by
  rw [hf.bandMap_eq_iff hr (by nlinarith [abs_nonneg q.2]) (by nlinarith [abs_nonneg q'.2])]
  constructor
  · intro e
    obtain ⟨hbe, hpe⟩ := Y.cap_injective _ _ _ _ (squeezeMap_mem hf hr hr3 hρ ha ha')
      (squeezeMap_mem hf hr hr3 hρ hb hb') e
    obtain ⟨hz, hφ⟩ :=
      (annulusPoint_eq_iff (squeezeHeight_bounds hf hr hr3 hρ ha ha').1).1 hpe
    refine ⟨?_, hφ⟩
    have hmono := fun b => strictMonoOn_squeezeHalf hr (hρ b).1 (hρ b).2
    rcases lt_or_ge q.2 0 with h | h
    · have h' : q'.2 < 0 := of_decide_eq_true (hbe ▸ decide_eq_true h)
      rw [squeezeHeight_of_nonpos h.le, squeezeHeight_of_nonpos h'.le, neg_inj] at hz
      rw [abs_of_neg h] at ha
      rw [abs_of_neg h'] at hb
      exact neg_inj.1 ((hmono true).injOn ha hb hz)
    · have h0 : 0 < q.2 := lt_of_le_of_ne h fun e => by simp [← e] at ha; linarith
      have hn : ¬q'.2 < 0 := of_decide_eq_false (hbe ▸ decide_eq_false h.not_gt)
      have h' : 0 < q'.2 := lt_of_le_of_ne (not_lt.1 hn) fun e => by simp [← e] at hb; linarith
      rw [squeezeHeight_of_pos h0, squeezeHeight_of_pos h'] at hz
      rw [abs_of_pos h0] at ha
      rw [abs_of_pos h'] at hb
      exact (hmono false).injOn ha hb hz
  · rintro ⟨e, hc, hs⟩
    unfold squeezeMap
    rw [e, (annulusPoint_eq_iff (squeezeHeight_bounds hf hr hr3 hρ hb hb').1).2 ⟨rfl, hc, hs⟩]

/-- The images of the band have these coordinates. -/
theorem isLocalDiffeomorphAt_squeezeMap (hf : IsCircleCollar X f ε) (hr : 0 < r)
    (hr3 : r * 3 < 2 * ε) (hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2)) {q : ℝ × ℝ} (ha : 1 / 2 < |q.2|)
    (ha' : |q.2| < 3) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (Y.squeezeMap r ρ) q := by
  obtain ⟨φ, a⟩ := q
  have h0 : a ≠ 0 := fun e => by simp [e] at ha; linarith
  have hd := deriv_squeezeHeight_pos hr hρ ha
  set h : ℝ → ℝ := squeezeHeight r ρ
  have hd1 : HasDerivAt h (deriv h a) a :=
    ((contDiffAt_squeezeHeight h0).differentiableAt (by simp)).hasDerivAt
  have ho : IsOpen {p : ℝ × ℝ | p.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (p.1, h p.2)) (φ, a) := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ((ho.eventually_mem h0).mono fun p hp =>
        (contDiffAt_fst.prodMk ((contDiffAt_squeezeHeight hp).comp p
          contDiffAt_snd)).contMDiffAt) ?_
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (φ, a) :=
      hasFDerivAt_snd
    have h12 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, h p.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv h a • ContinuousLinearMap.snd ℝ ℝ ℝ)) (φ, a) :=
      hasFDerivAt_fst.prodMk (HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.2) (φ, a)
        hd1 h2)
    rw [mfderiv_eq_fderiv]
    erw [h12.fderiv]
    refine ⟨fun (u v : ℝ × ℝ) e => ?_, fun (u : ℝ × ℝ) => ⟨(u.1, u.2 / deriv h a), ?_⟩⟩
    · obtain ⟨e1, e2⟩ : u.1 = v.1 ∧ deriv h a * u.2 = deriv h a * v.2 :=
        Prod.mk.inj (e : ((u.1 : ℝ), deriv h a * u.2) = (v.1, deriv h a * v.2))
      exact Prod.ext e1 (mul_left_cancel₀ hd.ne' e2)
    · exact Prod.ext rfl (mul_div_cancel₀ _ hd.ne')
  have hb := squeezeHeight_bounds hf hr hr3 hρ ha ha'
  have hmem := squeezeMap_mem hf hr hr3 hρ (q := (φ, a)) ha ha'
  have hA := IsLocalDiffeomorphAt.comp _ _ hg
    (isLocalDiffeomorphAt_ofSpace_annulusPoint (q := (φ, h a)) hb.1)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp _ _ hA (Y.isLocalDiffeomorphAt_cap _ hmem)) ?_
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (φ, a), |h p.2| < 1 ∧ decide (p.2 < 0) = decide (a < 0) := by
    refine ((((contDiffAt_squeezeHeight h0).continuousAt.comp_of_eq continuousAt_snd rfl).abs
      ).eventually_lt continuousAt_const hb.1).and ?_
    rcases h0.lt_or_gt with hl | hl
    · exact ((continuousAt_snd (p := (φ, a))).eventually (eventually_lt_nhds hl)).mono
        fun p hp => by simp [hp, hl]
    · exact ((continuousAt_snd (p := (φ, a))).eventually (eventually_gt_nhds hl)).mono
        fun p hp => by simp [hp.le.not_gt, hl.le.not_gt]
  filter_upwards [hev] with p ⟨hp, hpd⟩
  simp only [Function.comp_apply, squeezeMap, hpd]
  exact congrArg (Y.cap _) (spacePoint_ofSpace (annulusPoint_mem_roundSphere hp.le))

/-- **The outside of the band squeezed onto the caps.** -/
theorem exists_bandSqueeze (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hρ : ∀ b, ρ b ∈ Ioc 0 (1 / 2)) :
    ∃ ψ : OpenPartialHomeomorph X.carrier Y.sheet.carrier,
      Net.IsSmoothPart ψ ∧ ψ.source = (bandSet f r (1 / 2))ᶜ ∧
      (∀ x ∉ bandSet f r 2, ψ x = Y.rest x) ∧
      (∀ q : ℝ × ℝ, 1 / 2 < |q.2| → |q.2| < 3 → ψ (bandMap f r q) = Y.squeezeMap r ρ q) ∧
      ∀ y, (∀ b, y ∉ Y.capDisc b '' Metric.ball 0 (ρ b)) → y ∈ ψ.target := by
  classical
  have hball : ∀ {s q : ℝ}, |q| ≤ s → r * s < 2 * ε → r * |q| < 2 * ε := fun hq hs =>
    (mul_le_mul_of_nonneg_left hq hr.le).trans_lt hs
  have hinj : ∀ {q q' : ℝ × ℝ}, |q.2| < 3 → |q'.2| < 3 → bandMap f r q = bandMap f r q' →
      q.2 = q'.2 := fun hq hq' e =>
    ((hf.bandMap_eq_iff hr (hball hq.le hr3) (hball hq'.le hr3)).1 e).1
  have hout : ∀ {q : ℝ × ℝ} {s : ℝ}, |q.2| < 3 → bandMap f r q ∈ bandSet f r s → s < 3 →
      |q.2| ≤ s := by
    rintro q s hq ⟨q', ⟨-, hq'⟩, e⟩ hs
    rw [← hinj (hq'.trans_lt hs) hq e]
    exact hq'
  set U := (bandSet f r (1 / 2))ᶜ with hUdef
  -- the map
  set sec : X.carrier → ℝ × ℝ :=
    Function.invFunOn (bandMap f r) {q | q.1 ∈ Icc 0 (2 * π) ∧ |q.2| ≤ 2} with hsec
  set g : X.carrier → Y.sheet.carrier := fun x =>
    if x ∈ bandSet f r 2 then Y.squeezeMap r ρ (sec x) else Y.rest x with hg
  have hgrest : ∀ x ∉ bandSet f r 2, g x = Y.rest x := fun x hx => if_neg hx
  have hgband : ∀ q : ℝ × ℝ, 1 / 2 < |q.2| → |q.2| < 3 →
      g (bandMap f r q) = Y.squeezeMap r ρ q := by
    intro q hq hq'
    by_cases h : bandMap f r q ∈ bandSet f r 2
    · have hmem := Function.invFunOn_mem h
      have heq := Function.invFunOn_eq h
      have ha : (sec (bandMap f r q)).2 = q.2 :=
        hinj (hmem.2.trans_lt (by norm_num)) hq' heq
      rw [hg]
      simp only [h, if_true]
      exact (Y.squeezeMap_eq_iff hf hr hr3 hρ (ha.symm ▸ hq) (ha.symm ▸ hq') hq hq').2 heq
    · rw [hgrest _ h]
      refine (Y.squeezeMap_eq_rest hf hr hr3 ?_ hq').symm
      exact le_of_not_ge fun hle => h (bandMap_mem_bandSet f r hle)
  have hUo : IsOpen U :=
    (hf.isCompact_bandSet hr (by linarith)).isClosed.isOpen_compl
  have heq2 : ∀ x ∈ U, x ∈ bandSet f r 2 →
      ∃ q : ℝ × ℝ, 1 / 2 < |q.2| ∧ |q.2| ≤ 2 ∧ bandMap f r q = x := by
    rintro x hx ⟨q, ⟨-, hq⟩, rfl⟩
    exact ⟨q, not_le.1 fun h => hx (bandMap_mem_bandSet f r h), hq, rfl⟩
  have heqsub : f '' equator ⊆ bandSet f r 2 := IsCircleCollar.equator_subset_bandSet (by norm_num)
  -- it is a local diffeomorphism
  have hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g x := by
    intro x hx
    by_cases h : x ∈ bandSet f r 2
    · obtain ⟨q, hq1, hq2, rfl⟩ := heq2 x hx h
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (hf.isLocalDiffeomorphAt_bandMap hr (hball hq2 (by linarith)))
        (Y.isLocalDiffeomorphAt_squeezeMap hf hr hr3 hρ hq1 (by linarith)) ?_
      have hc : Continuous fun p : ℝ × ℝ => |p.2| := by fun_prop
      have ho : IsOpen {p : ℝ × ℝ | 1 / 2 < |p.2| ∧ |p.2| < 3} :=
        (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
      exact (ho.eventually_mem ⟨hq1, by linarith⟩).mono fun p hp => hgband p hp.1 hp.2
    · have ho := (hf.isCompact_bandSet hr (s := 2) (by linarith)).isClosed.isOpen_compl
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Y.isLocalDiffeomorphAt_rest hf fun he => h (heqsub he))
        ((ho.eventually_mem h).mono fun y hy => (hgrest y hy).symm)
  -- it is injective
  have hmix : ∀ x ∉ bandSet f r 2, ∀ q : ℝ × ℝ, 1 / 2 < |q.2| → |q.2| ≤ 2 →
      Y.rest x ≠ Y.squeezeMap r ρ q := by
    intro x hx q hq hq' e
    obtain ⟨hs, hxf⟩ := (Y.overlap x (fun he => hx (heqsub he)) _ _
      (squeezeMap_mem hf hr hr3 hρ hq (by linarith))).1 e
    refine hx ?_
    rw [hxf]
    set z := squeezeHeight r ρ q.2 with hz
    have hzr : |z| ≤ r := by
      rcases lt_or_ge q.2 0 with h | h
      · rw [decide_eq_true h] at hs
        have hs' : z < 0 := by simpa [side, annulusPoint] using hs
        have hle := squeezeHalf_le_max (r := r) (a := -q.2) (hρ true).1 (hρ true).2
        rw [abs_of_neg h] at hq'
        rw [abs_of_neg hs', hz, squeezeHeight_of_nonpos h.le, neg_neg]
        exact hle.trans (max_le hr.le (by nlinarith))
      · rw [decide_eq_false h.not_gt] at hs
        have hs' : 0 < z := by simpa [side, annulusPoint] using hs
        have hle := squeezeHalf_le_max (r := r) (a := q.2) (hρ false).1 (hρ false).2
        have h0 : 0 < q.2 := lt_of_le_of_ne h fun e => by simp [← e] at hq; linarith
        rw [abs_of_pos h0] at hq'
        rw [abs_of_pos hs', hz, squeezeHeight_of_pos h0]
        exact hle.trans (max_le hr.le (by nlinarith))
    have e' : f (annulusPoint q.1 z) = bandMap f r (q.1, 2 * z / r) := by
      rw [bandMap]
      congr 2
      field_simp
    rw [e']
    refine bandMap_mem_bandSet f r ?_
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_mul, abs_two]
    linarith
  have hinjOn : InjOn g U := by
    intro x hx y hy e
    by_cases h : x ∈ bandSet f r 2 <;> by_cases h' : y ∈ bandSet f r 2
    · obtain ⟨q, hq1, hq2, rfl⟩ := heq2 x hx h
      obtain ⟨q', hq1', hq2', rfl⟩ := heq2 y hy h'
      rw [hgband q hq1 (by linarith), hgband q' hq1' (by linarith)] at e
      exact (Y.squeezeMap_eq_iff hf hr hr3 hρ hq1 (by linarith) hq1' (by linarith)).1 e
    · obtain ⟨q, hq1, hq2, rfl⟩ := heq2 x hx h
      rw [hgband q hq1 (by linarith), hgrest y h'] at e
      exact absurd e.symm (hmix y h' q hq1 hq2)
    · obtain ⟨q, hq1, hq2, rfl⟩ := heq2 y hy h'
      rw [hgband q hq1 (by linarith), hgrest x h] at e
      exact absurd e (hmix x h q hq1 hq2)
    · rw [hgrest x h, hgrest y h'] at e
      exact Y.rest_injOn (fun he => h (heqsub he)) (fun he => h' (heqsub he)) e
  have : Nonempty X.carrier := ⟨f (annulusPoint 0 0)⟩
  obtain ⟨ψ, hsrc, htgt, hψ, hsm, hsm'⟩ :=
    DefectTQFT.exists_openPartialHomeomorph_of_injOn hUo hloc hinjOn
  refine ⟨ψ, ⟨hsm, hsm'⟩, hsrc, fun x hx => hψ ▸ hgrest x hx,
    fun q hq hq' => hψ ▸ hgband q hq hq', fun y hy => ?_⟩
  rw [htgt]
  -- the image
  have hsub : bandSet f r (1 / 2) ⊆ bandSet f r 2 := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨q, ⟨hq1, by linarith⟩, rfl⟩
  have hcapT : ∀ (φ : ℝ) (b : Bool) (z : ℝ), |z| < 1 → -r ≤ side b * z →
      side b * z ≤ √(1 - ρ b ^ 2) → Y.cap b (annulusPoint φ z) ∈ g '' U := by
    intro φ b z _ hzlo hzhi
    have hhalf : ∃ t ∈ Icc (1 : ℝ) 2, squeezeHalf r (ρ b) t = -(side b * z) := by
      refine intermediate_value_Icc (by norm_num) contDiff_squeezeHalf.continuous.continuousOn
        ⟨?_, ?_⟩
      · rw [squeezeHalf_one]
        linarith
      · rw [squeezeHalf_of_two_le le_rfl]
        linarith
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hhalf
    cases b with
    | true =>
      have hq : |(φ, -t).2| = t := by simp [abs_of_pos (show (0 : ℝ) < t by linarith)]
      refine ⟨bandMap f r (φ, -t), fun hm => ?_, ?_⟩
      · linarith [hq ▸ hout (by linarith [hq]) hm (by norm_num)]
      · rw [hgband _ (by linarith [hq]) (by linarith [hq])]
        unfold squeezeMap
        rw [squeezeHeight_of_nonpos (by simp; linarith)]
        simp [ht, side, show 0 < t by linarith]
    | false =>
      have hq : |(φ, t).2| = t := by simp [abs_of_pos (show (0 : ℝ) < t by linarith)]
      refine ⟨bandMap f r (φ, t), fun hm => ?_, ?_⟩
      · linarith [hq ▸ hout (by linarith [hq]) hm (by norm_num)]
      · rw [hgband _ (by linarith [hq]) (by linarith [hq])]
        unfold squeezeMap
        rw [squeezeHeight_of_pos (by simp; linarith)]
        simp [ht, side, show ¬t < 0 by linarith]
  have hrest : ∀ x ∉ f '' equator, Y.rest x ∈ g '' U := by
    intro x hx
    by_cases h : x ∈ bandSet f r 2
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := h
      obtain ⟨φ, a⟩ := q
      have hz := IsCircleCollar.abs_height_lt hr (hball hq (show r * 2 < 2 * ε by linarith))
      have hmem : annulusPoint φ (r / 2 * a) ∈ equatorialAnnulus ε :=
        annulusPoint_mem hz hf.width.2.le
      have ha0 : a ≠ 0 := fun e => hx ⟨annulusPoint φ 0, annulusPoint_zero_mem φ, by
        simp [bandMap, e]⟩
      have ha2 := abs_le.1 hq
      simp only at ha2
      obtain ⟨b, hb1, hb2⟩ : ∃ b, side b * (r / 2 * a) < 0 ∧ -r ≤ side b * (r / 2 * a) := by
        rcases ha0.lt_or_gt with ha | ha
        · exact ⟨true, by simp [side]; nlinarith, by simp [side]; nlinarith⟩
        · exact ⟨false, by simp [side]; nlinarith, by simp [side]; nlinarith⟩
      rw [(Y.overlap _ hx b _ ⟨hmem.1, by
        show -ε < side b * (r / 2 * a)
        linarith⟩).2 ⟨hb1, rfl⟩]
      exact hcapT φ b _ (hz.trans hf.width.2) hb2 (by linarith [sqrt_nonneg (1 - ρ b ^ 2)])
    · exact ⟨x, fun hm => h (hsub hm), hgrest x h⟩
  rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
  · exact hrest x hx
  by_cases hlow : -r ≤ side b * p.2.2
  · by_cases hhigh : side b * p.2.2 ≤ √(1 - ρ b ^ 2)
    · have hp1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
      have hlt : |p.2.2| < 1 := by
        have habs : |p.2.2| = |side b * p.2.2| := by cases b <;> simp [side]
        rw [habs, abs_lt]
        constructor
        · linarith [hf.width.2]
        · linarith [(sqrt_one_sub_sq_bounds (hρ b).1 (hρ b).2).2]
      obtain ⟨φ, hφ⟩ := exists_annulusPoint_eq hp.1 hlt
      rw [← hφ]
      exact hcapT φ b _ hlt hlow hhigh
    · -- a point inside the small disc
      refine absurd ?_ (hy b)
      have hp1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
      have hpos : 0 < side b * p.2.2 := by linarith [sqrt_nonneg (1 - ρ b ^ 2)]
      obtain ⟨w, hw, rfl⟩ := exists_capPoint_eq (b := b) (p := p) ⟨hp.1, hpos.le⟩
        (fun e => by simp [e] at hpos)
      refine ⟨w, ?_, rfl⟩
      have h1 := sq_add_sq_lt_one hw
      have e2 : side b * (capPoint b w).2.2 = √(1 - (w 0 ^ 2 + w 1 ^ 2)) := by
        show side b * (side b * _) = _
        rw [← _root_.mul_assoc, side_mul_self, _root_.one_mul]
      rw [e2, not_le] at hhigh
      have hlt := (Real.sqrt_lt_sqrt_iff (by nlinarith [(hρ b).1, (hρ b).2])).1 hhigh
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' (hρ b).1,
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
  · have hz : |p.2.2| < ε := by
      have habs : |p.2.2| = |side b * p.2.2| := by cases b <;> simp [side]
      rw [habs, abs_lt]
      exact ⟨hp.2, by linarith [hf.width.1]⟩
    have hx : f p ∉ f '' equator := by
      rintro ⟨p', hp', e⟩
      have := hf.injOn ⟨hp'.1, by rw [hp'.2, abs_zero]; exact hf.width.1⟩ ⟨hp.1, hz⟩ e
      have hs : side b * p.2.2 ≠ 0 := fun e => hlow (by linarith)
      exact hs (by rw [← this, hp'.2, mul_zero])
    rw [← (Y.overlap _ hx b p hp).2 ⟨by linarith, rfl⟩]
    exact hrest _ hx

end CircleCut

end DefectTQFT.FRS

end
