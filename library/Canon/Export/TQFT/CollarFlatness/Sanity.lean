/-
Tests of vertical framing over a region and of the signs of links of a collar.
-/
import Canon.Export.TQFT.CollarFlatness
import Canon.Export.TQFT.CollarSign
import Canon.Lemmas.Export.TQFT.CollarSignExamples
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.CircleBandPair
import Canon.Lemmas.Skein.FlatBand
import Canon.Skein.VerticalFraming

/-!
# Tests for `Export.IsVerticallyFramedOver` and `Export.linkCollarSign`

* Vertical bands are vertically framed over every region, and a link with its vertical framing
  has such bands over the whole surface; the annulus of the plane at height `0` is not vertically
  framed over the circle of radius `3/2`.
* Over such a region the link has the shadow of the cores of its bands.
* Turning a band upside down changes neither the link nor this condition, and bands vertically
  framed over the whole surface can so be turned to point upwards at every point.
* The sign is multiplicative, sees maps and bands up to homotopy, and is `1` for no band.
* Two parametrisations of one link give one sign.
* For vertical bands over a system of curves it is `Export.collarSign`; on the Clifford torus the
  band over the longitude has the sign `-1` at some map, over the meridian `1`.
-/

noncomputable section

namespace Export.CollarFlatnessSanity

open scoped Manifold ContDiff Real
open Set

section Vertical

variable {F : Type*} {n : ℕ}

/-- Vertical bands are vertically framed over every region. -/
theorem isVerticallyFramedOver_verticalBand (γ : Fin n → ℝ → F) (h : Fin n → ℝ → ℝ)
    (r : Fin n → ℝ) (U : Set F) :
    IsVerticallyFramedOver (fun i => Skein.verticalBand (γ i) (h i) (r i)) U :=
  fun _ _ _ _ _ => rfl

/-- Every family of bands is vertically framed over the empty region. -/
theorem isVerticallyFramedOver_empty (b : Fin n → ℝ × ℝ → F × ℝ) :
    IsVerticallyFramedOver b ∅ :=
  fun _ _ _ _ h => h.elim False.elim False.elim

/-- Vertical framing over a region passes to smaller regions. -/
theorem isVerticallyFramedOver_mono {b : Fin n → ℝ × ℝ → F × ℝ} {U V : Set F} (hUV : U ⊆ V)
    (h : IsVerticallyFramedOver b V) : IsVerticallyFramedOver b U :=
  fun i t r hr hU => h i t r hr (hU.imp (fun x => hUV x) fun x => hUV x)

/-- Over the region the shadow of the link is the shadow of the cores. -/
theorem fst_image_bandSet_inter {b : Fin n → ℝ × ℝ → F × ℝ} {U : Set F}
    (h : IsVerticallyFramedOver b U) :
    Prod.fst '' Skein.bandSet b ∩ U = (⋃ i, range fun t => (b i (t, 0)).1) ∩ U := by
  ext x
  constructor
  · rintro ⟨⟨p, ⟨i, t, r, hr, rfl⟩, rfl⟩, hU⟩
    exact ⟨mem_iUnion.2 ⟨i, t, (h i t r hr (Or.inr hU)).symm⟩, hU⟩
  · rintro ⟨hx, hU⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨⟨b i (t, 0), ⟨i, t, 0, by norm_num, rfl⟩, rfl⟩, hU⟩

/-- A link with its vertical framing has bands vertically framed over the whole surface. -/
theorem exists_isVerticallyFramedOver_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*}
    [TopologicalSpace F] [ChartedSpace H F]
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {K : Set (F × ℝ)}
    (hL : L.IsVerticalFramingOf K) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ), Skein.IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧
      (L : Set (F × ℝ)) = Skein.bandSet b ∧ IsVerticallyFramedOver b univ := by
  obtain ⟨n, γ, h, r, -, hb, hL, -⟩ := hL
  exact ⟨n, _, hb, hL, fun _ _ _ _ _ => rfl⟩

/-- Turning some bands upside down changes neither the set swept out nor the condition. -/
theorem bandSet_reverse {b : Fin n → ℝ × ℝ → F × ℝ} {U : Set F} {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Skein.bandSet (fun i p => b i (p.1, ε i * p.2)) = Skein.bandSet b ∧
      (IsVerticallyFramedOver b U →
        IsVerticallyFramedOver (fun i p => b i (p.1, ε i * p.2)) U) := by
  refine ⟨?_, fun h i t r hr hU => ?_⟩
  · ext x
    constructor
    · rintro ⟨i, s, r, hr, rfl⟩
      refine ⟨i, s, ε i * r, ?_, rfl⟩
      rcases hε i with e | e <;> simpa [e] using hr
    · rintro ⟨i, s, r, hr, rfl⟩
      refine ⟨i, s, ε i * r, ?_, ?_⟩
      · rcases hε i with e | e <;> simpa [e] using hr
      · rcases hε i with e | e <;> simp [e]
  · have hr' : |ε i * r| ≤ 1 := by rcases hε i with e | e <;> simpa [e] using hr
    simp only [mul_zero] at hU ⊢
    exact h i t (ε i * r) hr' hU

/-- **Framing towards `1`.**  Bands vertically framed over the whole surface can be turned so
that, at every point of every band, the height increases along the band parameter. -/
theorem exists_forall_strictMonoOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*}
    [TopologicalSpace F] [ChartedSpace H F] {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : Skein.IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (h : IsVerticallyFramedOver b univ) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i t, StrictMonoOn (fun r => (b i (t, ε i * r)).2) (Icc (-1) 1) := by
  have hc : ∀ i, Continuous fun p : ℝ × ℝ => (b i p).2 := fun i =>
    continuous_snd.comp (hb.1 i).continuous
  have hinj : ∀ i t, InjOn (fun r => (b i (t, r)).2) (Icc (-1) 1) := fun i t r hr r' hr' e => by
    have hv : ∀ u ∈ Icc (-1 : ℝ) 1, (b i (t, u)).1 = (b i (t, 0)).1 := fun u hu =>
      h i t u (abs_le.2 hu) (Or.inl trivial)
    exact (hb.2.2.2.1 i i t r t r' (abs_le.2 hr) (abs_le.2 hr')
      (Prod.ext ((hv r hr).trans (hv r' hr').symm) e)).2.1
  have hne : ∀ i t, (b i (t, -1)).2 ≠ (b i (t, 1)).2 := fun i t e => by
    have := hinj i t (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) e
    norm_num at this
  have hsign : ∀ i, (∀ t, (b i (t, -1)).2 < (b i (t, 1)).2) ∨
      ∀ t, (b i (t, 1)).2 < (b i (t, -1)).2 := fun i => by
    by_contra hcon
    obtain ⟨hcon₁, hcon₂⟩ := not_or.1 hcon
    obtain ⟨t₀, h₀⟩ := not_forall.1 hcon₁
    obtain ⟨t₁, h₁⟩ := not_forall.1 hcon₂
    have hd : Continuous fun t => (b i (t, 1)).2 - (b i (t, -1)).2 :=
      ((hc i).comp (continuous_id.prodMk continuous_const)).sub
        ((hc i).comp (continuous_id.prodMk continuous_const))
    obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ t₀) (mem_univ t₁)
      hd.continuousOn continuousOn_const (a := t₀) (b := t₁) (g := fun _ => (0 : ℝ))
      (by linarith [not_lt.1 h₀]) (by linarith [not_lt.1 h₁])
    exact hne i t (by linarith)
  classical
  refine ⟨fun i => if ∀ t, (b i (t, -1)).2 < (b i (t, 1)).2 then 1 else -1,
    fun i => (em _).imp (fun hp => if_pos hp) fun hp => if_neg hp, fun i t => ?_⟩
  beta_reduce
  split_ifs with hp
  · simp only [one_mul]
    exact ((hc i).comp (continuous_const.prodMk continuous_id)).continuousOn.strictMonoOn_of_injOn_Icc
      (by norm_num) (hp t).le (hinj i t)
  · have hp' := (hsign i).resolve_left hp t
    refine ((hc i).comp (continuous_const.prodMk
      (continuous_const.mul continuous_id))).continuousOn.strictMonoOn_of_injOn_Icc
      (by norm_num) (by simpa using hp'.le) fun r hr r' hr' e => ?_
    have hm : ∀ u ∈ Icc (-1 : ℝ) 1, (-1 : ℝ) * u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    linarith [hinj i t (hm r hr) (hm r' hr') e]

open Skein.CircleBand in
/-- The annulus of the plane at height `0` is a band family that is not vertically framed over
the circle of radius `3/2`, over which none of its core lies. -/
theorem not_isVerticallyFramedOver_level :
    Skein.IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => Skein.tilt flat 0) ∧
      ¬ IsVerticallyFramedOver (fun _ : Fin 1 => Skein.tilt flat 0)
        {z : ℂ | ‖z‖ = 3 / 2} := by
  refine ⟨Skein.isBandFamily_tilt isBandFamily_flat 0, fun h => ?_⟩
  have h1 : ‖flat (0, 1)‖ = 3 / 2 := by rw [norm_flat (by norm_num)]; norm_num
  have h2 := congrArg norm (h 0 0 1 (by norm_num) (Or.inr (by simpa [Skein.tilt] using h1)))
  simp only [Skein.tilt, Real.cos_zero, mul_one, h1] at h2
  rw [norm_flat (by norm_num)] at h2
  norm_num at h2

end Vertical

section Sign

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g n : ℕ}
  (s : WRT.HeegaardSplitting oF g) {b : Fin n → ℝ × ℝ → F × ℝ}
  {L : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}

/-- No band has the sign `1`. -/
theorem linkCollarSign_of_isEmpty [IsEmpty (Fin n)]
    (hb : IsBandParametrisation L b) (f : C(s.lower, Circle)) :
    linkCollarSign s hb f = 1 := by
  simp [linkCollarSign]

/-- Every link has the sign `1` at a constant map. -/
theorem linkCollarSign_const (hb : IsBandParametrisation L b) (c : Circle) :
    linkCollarSign s hb (ContinuousMap.const _ c) = 1 := by
  rw [linkCollarSign, Finset.sum_eq_zero fun i _ => ?_, zpow_zero]
  rw [ContinuousMap.const_comp, Circle.degree_const]

/-- The sign is multiplicative in the map. -/
theorem linkCollarSign_mul (hb : IsBandParametrisation L b)
    (f f' : C(s.lower, Circle)) :
    linkCollarSign s hb (f * f') = linkCollarSign s hb f * linkCollarSign s hb f' := by
  rw [linkCollarSign, linkCollarSign, linkCollarSign, ← zpow_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have h := Circle.degree_zpow_mul_zpow (f.comp (collarCoreLoop s hb.1 i))
    (f'.comp (collarCoreLoop s hb.1 i)) 1 1
  rw [one_mul, one_mul] at h
  rw [← h]
  congr 1
  ext z
  simp

/-- The sign sees the map only up to homotopy. -/
theorem linkCollarSign_eq_of_homotopic (hb : IsBandParametrisation L b)
    {f f' : C(s.lower, Circle)} (h : f.Homotopic f') :
    linkCollarSign s hb f = linkCollarSign s hb f' := by
  rw [linkCollarSign, linkCollarSign]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact Circle.degree_eq_of_homotopic (h.comp (ContinuousMap.Homotopic.refl _))

/-- An isotopy of bands does not change the sign. -/
theorem linkCollarSign_eq_of_isotopy {L₀ L₁ : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (Φ : ℝ → Fin n → ℝ × ℝ → F × ℝ)
    (hΦ : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (Φ u))
    (h₀ : IsBandParametrisation L₀ (Φ 0)) (h₁ : IsBandParametrisation L₁ (Φ 1))
    (f : C(s.lower, Circle)) : linkCollarSign s h₀ f = linkCollarSign s h₁ f := by
  rw [linkCollarSign, linkCollarSign]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  refine Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp ?_)
  let φ : C(ℝ, C(ℝ, s.lower)) :=
    (ContinuousMap.mk (fun q : ℝ × ℝ => s.collar (Φ q.1 i (q.2 / (2 * π), 0)))
      ((continuous_splittingCollar s).comp ((hΦ i).comp
        (continuous_fst.prodMk ((continuous_snd.div_const _).prodMk continuous_const))))).curry
  have hper : ∀ u : unitInterval,
      Function.Periodic (fun t => s.collar (Φ u i (t / (2 * π), 0))) (2 * π) := fun u t => by
    simp only [add_div, div_self Real.two_pi_pos.ne', (hb u u.2).2.1]
  let G : unitInterval × Circle → s.lower := fun q =>
    Knot.curveLoop (fun t => s.collar (Φ q.1 i (t / (2 * π), 0))) (φ q.1).continuous (hper q.1) q.2
  have hG : Continuous G := by
    have hq : IsOpenQuotientMap (Prod.map id Circle.exp : unitInterval × ℝ → unitInterval × Circle) :=
      IsOpenQuotientMap.id.prodMap
        ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have hp : Continuous fun q : unitInterval × ℝ => φ q.1 q.2 :=
      (continuous_splittingCollar s).comp ((hΦ i).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_snd.div_const _).prodMk continuous_const)))
    refine hp.congr fun q => ?_
    exact (Knot.curveLoop_exp _ _ _ q.2).symm
  refine ⟨{ toFun := G, continuous_toFun := hG, map_zero_left := fun z => ?_,
            map_one_left := fun z => ?_ }⟩ <;> rfl

/-- The sign depends on the link only: any two parametrisations give the same. -/
theorem linkCollarSign_eq_of_parametrisations {m : ℕ} {b' : Fin m → ℝ × ℝ → F × ℝ} [T2Space F]
    (hb : IsBandParametrisation L b) (hb' : IsBandParametrisation L b') (f : C(s.lower, Circle)) :
    linkCollarSign s hb f = linkCollarSign s hb' f := by
  obtain ⟨e, he⟩ := hb.1.exists_equiv_coreLoop_homotopic hb'.1 (hb.2.symm.trans hb'.2)
  have hrep : ∀ {k : ℕ} {c : Fin k → ℝ × ℝ → F × ℝ}
      (hc : Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ)) c) (i : Fin k),
      collarCoreLoop s hc i =
        (⟨s.collar, continuous_splittingCollar s⟩ : C(F × ℝ, s.lower)).comp (hc.coreLoop i) := by
    intro k c hc i
    ext1 z
    obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    have ht := hc.coreLoop_exp i (t / (2 * π))
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at ht
    exact (Knot.curveLoop_exp _ _ _ t).trans (congrArg s.collar ht.symm)
  rw [linkCollarSign, linkCollarSign, ← Equiv.sum_comp e]
  rw [← sub_add_cancel (∑ i, Circle.degree (f.comp (collarCoreLoop s hb.1 i)))
    (∑ i, Circle.degree (f.comp (collarCoreLoop s hb'.1 (e i)))), zpow_add,
    ← Finset.sum_sub_distrib, Even.neg_one_zpow (Finset.even_sum _ fun i _ => ?_), one_mul]
  simp only [hrep]
  rcases he i with h | h
  · exact ⟨0, by rw [Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp
      ((ContinuousMap.Homotopic.refl _).comp h))]; ring⟩
  · rw [Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp
      ((ContinuousMap.Homotopic.refl _).comp h)), ← ContinuousMap.comp_assoc,
      ← ContinuousMap.comp_assoc, Circle.degree_comp]
    have hinv : Circle.degree Circle.invMap = -1 := by
      rw [← ContinuousMap.comp_id Circle.invMap, Circle.degree_invMap_comp, Circle.degree_id]
    rw [hinv, ContinuousMap.comp_assoc]
    exact ⟨-Circle.degree (f.comp ((⟨s.collar, continuous_splittingCollar s⟩ :
      C(F × ℝ, s.lower)).comp (hb'.1.coreLoop (e i)))), by ring⟩

/-- For vertical bands over a system of curves the sign is that of the curves. -/
theorem linkCollarSign_verticalBand (C : Knot.Link J F n) (c : ℝ) (r : Fin n → ℝ)
    (hb : IsBandParametrisation L
      fun i => Skein.verticalBand (fun t => C i (2 * π * t)) (fun _ => c) (r i))
    (f : C(s.lower, Circle)) : linkCollarSign s hb f = collarSign s C f := by
  refine (collarSign_eq_of_height s C f (τ := -1 / (1 + Real.exp c))
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (collarCoreLoop s hb.1) fun i t => ?_).symm
  refine (congrArg Subtype.val (Knot.curveLoop_exp _ _ _ t)).trans ?_
  simp [WRT.HeegaardSplitting.collar, Skein.verticalBand, field]
  congr 3
  field_simp

end Sign

/-- The vertical band over a knot of the torus is a band family. -/
theorem isBandFamily_verticalBand_knot
    (C : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1) :
    Skein.IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun i => Skein.verticalBand (fun t => C i (2 * π * t)) (fun _ => 0) 1 := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 2 * π * t :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  refine Skein.isBandFamily_verticalBand_const (fun _ => one_pos)
    (fun i => (C.contMDiff i).comp hφ) (fun i t => ?_) (fun i t h => ?_) (fun i t t' h => ?_)
    (fun i j hij _ => absurd (Subsingleton.elim i j) hij) fun _ _ => BoundarylessManifold.isInteriorPoint
  · simp only [mul_add, mul_one]
    exact C.periodic i _
  · refine C.mfderiv_ne_zero i (2 * π * t) (ContinuousLinearMap.ext fun v => ?_)
    have e := mfderiv_comp t (((C.contMDiff i).mdifferentiable (by simp)) _)
      ((hφ.mdifferentiable (by simp)) t)
    simp only [Function.comp_def] at e
    let w : ℝ := (show ℝ from v) / (2 * π)
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * π * t) t w = v := by
      rw [mfderiv_eq_fderiv, fderiv_const_mul differentiableAt_id, fderiv_fun_id]
      show (2 * π) * w = (show ℝ from v)
      exact mul_div_cancel₀ _ Real.two_pi_pos.ne'
    rw [← hd]
    exact (DFunLike.congr_fun e _).symm.trans (DFunLike.congr_fun h _)
  · obtain ⟨-, k, hk⟩ := C.injective h
    refine ⟨-k, ?_⟩
    push_cast
    nlinarith [Real.two_pi_pos]

/-- On the Clifford torus the vertical band over the longitude has the sign `-1` at some map of
the first solid torus, and the one over the meridian has the sign `1` there. -/
theorem exists_linkCollarSign_longitude_meridian :
    ∃ (s : WRT.HeegaardSplitting Surface.torusOrientation 1) (f : C(s.lower, Circle))
      (L L' : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
      (b b' : Fin 1 → ℝ × ℝ → (Circle × Circle) × ℝ)
      (hb : IsBandParametrisation L b) (hb' : IsBandParametrisation L' b'),
      (∀ t r, b 0 (t, r) = ((Circle.exp (2 * π * t), 1), r)) ∧
      (∀ t r, b' 0 (t, r) = ((1, Circle.exp (2 * π * t)), r)) ∧
      linkCollarSign s hb f = -1 ∧ linkCollarSign s hb' f = 1 := by
  obtain ⟨s, Lo, Me, f, hLo, hMe, h1, h2⟩ := exists_collarSign_longitude_meridian
  refine ⟨s, f, ⟨_, 1, _, isBandFamily_verticalBand_knot Lo, rfl⟩,
    ⟨_, 1, _, isBandFamily_verticalBand_knot Me, rfl⟩, _, _,
    ⟨isBandFamily_verticalBand_knot Lo, rfl⟩, ⟨isBandFamily_verticalBand_knot Me, rfl⟩,
    fun t r => ?_, fun t r => ?_, ?_, ?_⟩
  · simp [Skein.verticalBand, hLo]
  · simp [Skein.verticalBand, hMe]
  · exact (linkCollarSign_verticalBand s Lo 0 (fun _ => 1) ⟨isBandFamily_verticalBand_knot Lo, rfl⟩ f).trans h1
  · exact (linkCollarSign_verticalBand s Me 0 (fun _ => 1) ⟨isBandFamily_verticalBand_knot Me, rfl⟩ f).trans h2

end Export.CollarFlatnessSanity

end
