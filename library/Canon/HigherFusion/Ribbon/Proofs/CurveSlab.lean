import Canon.Lemmas.HigherFusion.Ribbon.CurveSlab
import Canon.Other.Proofs.Lemmas.Manifold.UnitSpeedCurve
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Curves of constant speed in a slab

Let `S` be a closed one-dimensional submanifold of a finite-dimensional inner product space, `h` a
linear function, proper on `S` and regular on `S` outside the open slab `a < h < b`, and `v` a
continuous nowhere vanishing tangent field.  The arcs and the closed curves of which the part of
`S` in the closed slab consists can be chosen as parts of disjoint curves of constant speed.

## Main definitions

* `HigherFusion.Ribbon.SlabCurves.IsSteady`: such parametrisations.

## Main results

* `HigherFusion.Ribbon.isSubmanifold_of_localEquations`: submanifolds by local equations have
  charts with retractions.
* `HigherFusion.Ribbon.exists_slabCurves`: the parametrisations exist.
-/

open Set Filter Topology Function Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {S : Set E}

/-- A submanifold given by local equations is parametrised near each point by an open set of
`ℝ^d`, with a smooth retraction. -/
theorem isSubmanifold_of_localEquations (hS : HigherBord.IsSubmanifold d S) :
    Canon.IsSubmanifold d S := by
  intro x hx
  obtain ⟨c, F, hcd, hF, hsurj, U, hU, hxU, hSU⟩ := hS x hx
  set A := fderiv ℝ F x
  have hker : finrank ℝ (LinearMap.ker A.toLinearMap) = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fin_fun] at h1
    omega
  obtain ⟨P, hP⟩ := (LinearMap.ker A.toLinearMap).exists_isCompl
  let L : E →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap
    (((finBasisOfFinrankEq ℝ _ hker).equivFun : _ →ₗ[ℝ] (Fin d → ℝ)).comp
      (Submodule.projectionOnto _ P hP))
  have hinj : Injective (A.prod L) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have h1 : A y = 0 := congrArg Prod.fst hy
    have h2 : L y = 0 := congrArg Prod.snd hy
    have h3 : Submodule.projectionOnto _ P hP y = 0 := by
      simpa [L] using h2
    rw [show y = ((⟨y, h1⟩ : LinearMap.ker A.toLinearMap) : E) from rfl,
      Submodule.projectionOnto_apply_left] at h3
    exact congrArg Subtype.val h3
  let G : E → (Fin c → ℝ) × (Fin d → ℝ) := fun y => (F y, L y)
  have hG : ContDiff ℝ ∞ G := hF.prodMk L.contDiff
  have hGd : HasFDerivAt G (A.prod L) x :=
    (hF.differentiable (by simp) x).hasFDerivAt.prodMk L.hasFDerivAt
  let e₀ : E ≃L[ℝ] (Fin c → ℝ) × (Fin d → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (A.prod L).toLinearMap hinj
      (by simp [finrank_prod, hcd])).toContinuousLinearEquiv
  have he₀ : (e₀ : E →L[ℝ] (Fin c → ℝ) × (Fin d → ℝ)) = A.prod L := rfl
  have hf : HasFDerivAt G (e₀ : E →L[ℝ] _) x := he₀.symm ▸ hGd
  set e := hG.contDiffAt.toOpenPartialHomeomorph G hf (by simp)
  have he : ⇑e = G := hG.contDiffAt.toOpenPartialHomeomorph_coe hf (by simp)
  have hxe : x ∈ e.source := hG.contDiffAt.mem_toOpenPartialHomeomorph_source hf (by simp)
  set W : Set E := U ∩ fderiv ℝ G ⁻¹' range ((↑) : (E ≃L[ℝ] (Fin c → ℝ) × (Fin d → ℝ)) →
    E →L[ℝ] (Fin c → ℝ) × (Fin d → ℝ))
  have hW : IsOpen W := hU.inter ((ContinuousLinearEquiv.isOpen).preimage
    (hG.continuous_fderiv (by simp)))
  have hxW : x ∈ W := ⟨hxU, e₀, hf.fderiv.symm⟩
  let ι : (Fin d → ℝ) → (Fin c → ℝ) × (Fin d → ℝ) := fun t => (0, t)
  set D : Set (Fin d → ℝ) := ι ⁻¹' (e.target ∩ e.symm ⁻¹' W)
  have hιd : ContDiff ℝ ∞ ι := contDiff_const.prodMk contDiff_id
  have hD : IsOpen D := (e.isOpen_inter_preimage_symm hW).preimage hιd.continuous
  have hzero : ∀ q ∈ U, (q ∈ S ↔ F q = 0) := fun q hq =>
    ⟨fun h => ((Set.ext_iff.1 hSU q).1 ⟨h, hq⟩).1,
      fun h => ((Set.ext_iff.1 hSU q).2 ⟨h, hq⟩).1⟩
  have hright : ∀ t ∈ D, F (e.symm (ι t)) = 0 ∧ L (e.symm (ι t)) = t := fun t ht => by
    have h := e.right_inv ht.1
    rw [he] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨⟨D, (e.source ∩ W) ∩ L ⁻¹' D, fun t => e.symm (ι t), L, hD,
      (e.open_source.inter hW).inter (hD.preimage L.continuous), ?_, L.contDiff.contDiffOn,
      fun t ht => ⟨(hzero _ ht.2.1).2 (hright t ht).1,
        ⟨e.map_target ht.1, ht.2⟩, mem_preimage.2 ((hright t ht).2.symm ▸ ht)⟩,
      fun p hp => hp.2, fun t ht => (hright t ht).2, fun p hp => ?_⟩,
    ⟨hxe, hxW⟩, ?_⟩
  · intro t ht
    obtain ⟨e₁, he₁⟩ := ht.2.2
    have hd : HasFDerivAt (⇑e) (e₁ : E →L[ℝ] _) (e.symm (ι t)) := by
      rw [he, he₁]
      exact (hG.differentiable (by simp) _).hasFDerivAt
    exact ((e.contDiffAt_symm ht.1 hd (he.symm ▸ hG.contDiffAt)).comp t
      hιd.contDiffAt).contDiffWithinAt
  · obtain ⟨hpS, ⟨hpe, hpW⟩, -⟩ := hp
    have h : e p = ι (L p) := by
      rw [he]
      exact Prod.ext ((hzero _ hpW.1).1 hpS) rfl
    exact (congrArg e.symm h.symm).trans (e.left_inv hpe)
  · have h : ι (L x) = e x := by
      rw [he]
      exact Prod.ext ((hzero _ hxU).1 hx).symm rfl
    exact ⟨h ▸ e.map_source hxe, by rw [mem_preimage, h, e.left_inv hxe]; exact hxW⟩

end Chart

section Slab

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {h : E →L[ℝ] ℝ} {a b : ℝ} {v : E → E} {γ : ℝ → E}

/-- The arcs are parts of disjoint curves of constant speed. -/
structure SlabCurves.IsSteady (P : SlabCurves S h a b v) : Prop where
  exists_isUnitCurve i : ∃ (γ : ℝ → E) (p T : ℝ), Canon.IsUnitCurve S γ univ ∧ 0 < T ∧
    P.arc i = fun t => γ (p + T * t)
  arc_forward i t : 0 < ⟪deriv (P.arc i) t, v (P.arc i t)⟫
  arc_injective i i' t t' : P.arc i t = P.arc i' t' → i = i' ∧ t = t'
  arc_ne_circle i j t t' : P.arc i t ≠ P.circle j t'

omit [FiniteDimensional ℝ E] in
/-- The velocity of a curve in a submanifold is killed by a local equation. -/
theorem fderiv_deriv_eq_zero (hγ : Canon.IsUnitCurve S γ univ) (t : ℝ) {c : ℕ}
    {F : E → Fin c → ℝ} (hF : HigherBord.IsLocalEquation S (γ t) F) :
    fderiv ℝ F (γ t) (deriv γ t) = 0 := by
  obtain ⟨hFc, -, U, hU, hxU, hSU⟩ := hF
  have hd := ((hFc.differentiable (by simp)) (γ t)).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiableAt isOpen_univ (mem_univ t)).hasDerivAt
  have hev : F ∘ γ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(hγ.differentiableAt isOpen_univ (mem_univ t)).continuousAt (hU.mem_nhds hxU)]
      with u hu
    exact ((Set.ext_iff.1 hSU (γ u)).1 ⟨hγ.mapsTo (mem_univ u), hu⟩).1
  exact hd.unique ((hasDerivAt_const t (0 : Fin c → ℝ)).congr_of_eventuallyEq hev)

/-- A vector tangent to a curve by a local equation is a multiple of the velocity. -/
theorem exists_smul_deriv (hγ : Canon.IsUnitCurve S γ univ) (t : ℝ) {c : ℕ}
    {F : E → Fin c → ℝ} (hc : c + 1 = finrank ℝ E)
    (hF : HigherBord.IsLocalEquation S (γ t) F) {w : E} (hw : fderiv ℝ F (γ t) w = 0) :
    ∃ r : ℝ, r • deriv γ t = w := by
  refine exists_smul_eq_of_finrank_eq hc hF.2.1 (fun h => ?_) (fderiv_deriv_eq_zero hγ t hF) hw
  have h1 := hγ.norm_deriv t (mem_univ t)
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- The height along the curve is regular where it is outside the open slab. -/
theorem height_deriv_ne_zero
    (htr : ∀ x ∈ S, h x ∉ Ioo a b → HigherBord.IsSubmersiveOnAt 1 S h.toLinearMap ⊤ x)
    (hγ : Canon.IsUnitCurve S γ univ) (t : ℝ) (ht : h (γ t) ∉ Ioo a b) :
    h (deriv γ t) ≠ 0 := by
  obtain ⟨-, c, F, hc, hF, -, honto⟩ := htr _ (hγ.mapsTo (mem_univ t)) ht
  obtain ⟨w, hw, hw1⟩ := honto 1 trivial
  obtain ⟨r, rfl⟩ := exists_smul_deriv hγ t hc hF hw
  intro h0
  simp [h0] at hw1

/-- Through each point runs a curve of unit speed forward along the field. -/
theorem exists_forward_curve (hS : Canon.IsSubmanifold 1 S) (hcl : IsClosed S)
    (hv : IsTangentField S v) {x : E} (hx : x ∈ S) :
    ∃ γ : ℝ → E, Canon.IsUnitCurve S γ univ ∧ γ 0 = x ∧
      ∀ t, 0 < ⟪deriv γ t, v (γ t)⟫ := by
  obtain ⟨γ, hγ, h0⟩ := hS.exists_isUnitCurve hcl hx
  have hne : ∀ t, ⟪deriv γ t, v (γ t)⟫ ≠ 0 := fun t h => by
    obtain ⟨hv0, c, F, hc, hF, hw⟩ := hv.2 _ (hγ.mapsTo (mem_univ t))
    obtain ⟨r, hr⟩ := exists_smul_deriv hγ t hc hF hw
    rw [← hr, inner_smul_right, real_inner_self_eq_norm_sq, hγ.norm_deriv t (mem_univ t)] at h
    exact hv0 (by rw [← hr]; simp_all)
  have hcd : Continuous (deriv γ) :=
    (contDiffOn_univ.1 hγ.contDiffOn).continuous_deriv (by simp)
  have hcont : Continuous fun t => ⟪deriv γ t, v (γ t)⟫ :=
    hcd.inner (hv.1.comp_continuous (hγ.continuous) fun t => hγ.mapsTo (mem_univ t))
  by_cases hp : 0 < ⟪deriv γ 0, v (γ 0)⟫
  · refine ⟨γ, hγ, h0, fun t => ?_⟩
    by_contra hle
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ t) (mem_univ 0)
      hcont.continuousOn continuous_const.continuousOn (not_lt.1 hle) hp.le
    exact hne u hu
  · have hn := hγ.comp_neg isOpen_univ
    rw [preimage_univ] at hn
    refine ⟨_, hn, by simpa using h0, fun t => ?_⟩
    rw [deriv_comp_neg (f := γ) t, inner_neg_left, neg_pos]
    by_contra hle
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ 0) (mem_univ (-t))
      hcont.continuousOn continuous_const.continuousOn (not_lt.1 hp) (not_lt.1 hle)
    exact hne u hu

omit [FiniteDimensional ℝ E] in
/-- An affine change of time with positive slope keeps the direction. -/
theorem forward_comp_affine (hγ : Canon.IsUnitCurve S γ univ)
    (hf : ∀ t, 0 < ⟪deriv γ t, v (γ t)⟫) {p T : ℝ} (hT : 0 < T) (t : ℝ) :
    0 < ⟪deriv (fun u => γ (p + T * u)) t, v (γ (p + T * t))⟫ := by
  have hd : HasDerivAt (fun u => γ (p + T * u)) (T • deriv γ (p + T * t)) t :=
    (hγ.differentiableAt isOpen_univ (mem_univ _)).hasDerivAt.scomp t
      (by simpa using ((hasDerivAt_id t).const_mul T).const_add p)
  rw [hd.deriv, real_inner_smul_left]
  exact mul_pos hT (hf _)

/-- An injective curve that meets the slab does so in one interval of times, with ends on the
faces. -/
theorem exists_arc_times (hS : Canon.IsSubmanifold 1 S) (hcl : IsClosed S) (hab : a < b)
    (hpr : IsCompact (S ∩ h ⁻¹' Icc a b))
    (htr : ∀ x ∈ S, h x ∉ Ioo a b → HigherBord.IsSubmersiveOnAt 1 S h.toLinearMap ⊤ x)
    (hγ : Canon.IsUnitCurve S γ univ) (hi : Injective γ) (h0 : h (γ 0) ∈ Icc a b) :
    ∃ p q, p < q ∧ {t | h (γ t) ∈ Icc a b} = Icc p q ∧ (h (γ p) = a ∨ h (γ p) = b) ∧
      (h (γ q) = a ∨ h (γ q) = b) ∧ ∀ t ∈ Ioo p q, h (γ t) ∈ Ioo a b := by
  set u : ℝ → ℝ := fun t => h (γ t)
  have huc : Continuous u := h.continuous.comp hγ.continuous
  have hud : ∀ t, HasDerivAt u (h (deriv γ t)) t := fun t =>
    h.hasFDerivAt.comp_hasDerivAt t (hγ.differentiableAt isOpen_univ (mem_univ t)).hasDerivAt
  have hcrit : ∀ t, u t ∉ Ioo a b → ¬ IsLocalExtr u t := fun t ht he =>
    height_deriv_ne_zero htr hγ t ht (IsLocalExtr.hasDerivAt_eq_zero he (hud t))
  set T : Set ℝ := {t | u t ∈ Icc a b}
  have hTc : IsClosed T := isClosed_Icc.preimage huc
  have hTk : IsCompact T := by
    obtain ⟨L, hL, hLs⟩ := mem_cocompact.1 (hγ.tendsto_cocompact hS hcl hi hpr.compl_mem_cocompact)
    exact hL.of_isClosed_subset hTc fun t ht => by
      by_contra htL
      exact hLs htL ⟨hγ.mapsTo (mem_univ t), ht⟩
  have hne : T.Nonempty := ⟨0, h0⟩
  have hconv : ∀ t₁ ∈ T, ∀ t₃ ∈ T, Icc t₁ t₃ ⊆ T := by
    intro t₁ h₁ t₃ h₃ t₂ h₂
    refine ⟨?_, ?_⟩
    · by_contra hlt
      obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t₂, h₂⟩ huc.continuousOn
      have hma : u m < a := (hmin h₂).trans_lt (not_le.1 hlt)
      have hm' : m ∈ Ioo t₁ t₃ := ⟨hm.1.lt_of_ne fun e => absurd h₁.1 (not_le.2 (e ▸ hma)),
        hm.2.lt_of_ne fun e => absurd h₃.1 (not_le.2 (e ▸ hma))⟩
      exact hcrit m (fun hh => lt_asymm hma hh.1)
        (.inl (hmin.isLocalMin (Icc_mem_nhds hm'.1 hm'.2)))
    · by_contra hlt
      obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₂, h₂⟩ huc.continuousOn
      have hmb : b < u m := (not_le.1 hlt).trans_le (hmax h₂)
      have hm' : m ∈ Ioo t₁ t₃ := ⟨hm.1.lt_of_ne fun e => absurd h₁.2 (not_le.2 (e ▸ hmb)),
        hm.2.lt_of_ne fun e => absurd h₃.2 (not_le.2 (e ▸ hmb))⟩
      exact hcrit m (fun hh => lt_asymm hmb hh.2)
        (.inr (hmax.isLocalMax (Icc_mem_nhds hm'.1 hm'.2)))
  obtain ⟨p, hpT, hp⟩ := hTk.exists_isLeast hne
  obtain ⟨q, hqT, hq⟩ := hTk.exists_isGreatest hne
  have hT : T = Icc p q :=
    Subset.antisymm (fun t ht => ⟨hp ht, hq ht⟩) (hconv p hpT q hqT)
  have hend : ∀ t, (t = p ∨ t = q) → u t = a ∨ u t = b := fun t ht => by
    by_contra hab'
    push Not at hab'
    have htT : t ∈ T := by rcases ht with rfl | rfl <;> assumption
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (huc.continuousAt.eventually
      (isOpen_Ioo.mem_nhds ⟨htT.1.lt_of_ne hab'.1.symm, htT.2.lt_of_ne hab'.2⟩))
    rcases ht with rfl | rfl
    · have := hp (show t - η / 2 ∈ T from Ioo_subset_Icc_self
        (hball _ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)))
      linarith
    · have := hq (show t + η / 2 ∈ T from Ioo_subset_Icc_self
        (hball _ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)))
      linarith
  have hpq : p < q := by
    refine (hp hqT).lt_of_ne fun e => ?_
    have hsing : T ⊆ {p} := fun t ht => le_antisymm ((hq ht).trans e.ge) (hp ht)
    rcases hend p (.inl rfl) with hpv | hpv
    · refine hcrit p (fun hh => hh.1.ne' hpv) (.inr ?_)
      filter_upwards [huc.continuousAt.eventually (Iio_mem_nhds (hpv.trans_lt hab))] with t ht
      by_contra hlt
      have htp : t = p := hsing (show u t ∈ Icc a b from
        ⟨hpv ▸ (not_le.1 hlt).le, (show u t < b from ht).le⟩)
      exact hlt (le_of_eq (congrArg u htp))
    · refine hcrit p (fun hh => hh.2.ne hpv) (.inl ?_)
      filter_upwards [huc.continuousAt.eventually (Ioi_mem_nhds (hab.trans_eq hpv.symm))] with t ht
      by_contra hlt
      have htp : t = p := hsing (show u t ∈ Icc a b from
        ⟨(show a < u t from ht).le, hpv ▸ (not_le.1 hlt).le⟩)
      exact hlt (le_of_eq (congrArg u htp.symm))
  refine ⟨p, q, hpq, hT, hend p (.inl rfl), hend q (.inr rfl), fun t ht => ?_⟩
  have hnear : ∀ᶠ s in 𝓝 t, u s ∈ Icc a b := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (Set.ext_iff.1 hT s).2 (Ioo_subset_Icc_self hs)
  have htT : u t ∈ Icc a b := hnear.self_of_nhds
  refine ⟨htT.1.lt_of_ne fun e => hcrit t (fun hh => hh.1.ne e) (.inl ?_),
    htT.2.lt_of_ne fun e => hcrit t (fun hh => hh.2.ne e) (.inr ?_)⟩
  · exact hnear.mono fun s hs => e ▸ hs.1
  · exact hnear.mono fun s hs => e.symm ▸ hs.2

/-- A closed curve stays inside the open slab: its highest and lowest points are not regular. -/
theorem periodic_inside
    (htr : ∀ x ∈ S, h x ∉ Ioo a b → HigherBord.IsSubmersiveOnAt 1 S h.toLinearMap ⊤ x)
    (hγ : Canon.IsUnitCurve S γ univ) {T : ℝ} (hT : 0 < T) (hp : Periodic γ T)
    (t : ℝ) : h (γ t) ∈ Ioo a b := by
  set u : ℝ → ℝ := fun t => h (γ t)
  have huc : Continuous u := h.continuous.comp hγ.continuous
  have hud : ∀ t, HasDerivAt u (h (deriv γ t)) t := fun t =>
    h.hasFDerivAt.comp_hasDerivAt t (hγ.differentiableAt isOpen_univ (mem_univ t)).hasDerivAt
  have hcrit : ∀ t, u t ∉ Ioo a b → ¬ IsLocalExtr u t := fun t ht he =>
    height_deriv_ne_zero htr hγ t ht (IsLocalExtr.hasDerivAt_eq_zero he (hud t))
  have hup : Periodic u T := fun x => congrArg h (hp x)
  have hrange : IsCompact (range u) := hup.compact_of_continuous hT.ne' huc
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hrange.exists_isGreatest (range_nonempty u)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hrange.exists_isLeast (range_nonempty u)
  have hmb : u m < b := by
    by_contra hge
    exact hcrit m (fun hh => hge hh.2) (.inr (Eventually.of_forall fun s => hm ⟨s, rfl⟩))
  have han : a < u n := by
    by_contra hge
    exact hcrit n (fun hh => hge hh.1) (.inl (Eventually.of_forall fun s => hn ⟨s, rfl⟩))
  exact ⟨han.trans_le (hn ⟨t, rfl⟩), (hm ⟨t, rfl⟩).trans_lt hmb⟩

/-- **Curves in a slab are finitely many oriented arcs and circles.** -/
theorem exists_slabCurves (hS : HigherBord.IsSubmanifold 1 S) (hcl : IsClosed S) (hab : a < b)
    (hpr : IsCompact (S ∩ h ⁻¹' Icc a b))
    (htr : ∀ x ∈ S, h x ∉ Ioo a b → HigherBord.IsSubmersiveOnAt 1 S h.toLinearMap ⊤ x)
    (hv : IsTangentField S v) : ∃ P : SlabCurves S h a b v, P.IsSteady := by
  classical
  have hS' := isSubmanifold_of_localEquations hS
  set K := S ∩ h ⁻¹' Icc a b
  choose γ hγ hγ0 hγf using fun x : K => exists_forward_curve hS' hcl hv x.2.1
  have hcomp : ∀ x : K, range (γ x) = connectedComponentIn S x := fun x => by
    rw [(hγ x).range_eq_connectedComponentIn hS' 0, hγ0]
  choose U hU hxU hUs using fun x : K =>
    (hγ x).exists_isOpen_inter_subset hS' 0 one_pos
  obtain ⟨F, hF⟩ := hpr.elim_finite_subcover U hU fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, by simpa [hγ0] using hxU ⟨x, hx⟩⟩
  have hsame : ∀ x y : K, (range (γ x) ∩ range (γ y)).Nonempty → range (γ x) = range (γ y) := by
    intro x y ⟨z, hzx, hzy⟩
    rw [hcomp] at hzx hzy ⊢
    rw [hcomp]
    exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
  set R : Set (Set E) := (fun x : K => range (γ x)) '' (F : Set K)
  have hR : R.Finite := F.finite_toSet.image _
  have hmem : ∀ x ∈ K, ∃ C ∈ R, x ∈ C := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hF hx)
    exact ⟨_, mem_image_of_mem _ (Finset.mem_coe.2 hy),
      image_subset_range _ _ (hUs y ⟨hx.1, hxy⟩)⟩
  have := hR.to_subtype
  choose rep hrepF hrep using fun C : R => C.2
  have hdisj : ∀ C C' : R, ∀ t t', γ (rep C) t = γ (rep C') t' → C = C' := fun C C' t t' e =>
    Subtype.ext <| by
      rw [← hrep C, ← hrep C']
      exact hsame _ _ ⟨_, mem_range_self t, e ▸ mem_range_self t'⟩
  let A := {C : R // Injective (γ (rep C))}
  let Z := {C : R // ¬ Injective (γ (rep C))}
  let eA := (Finite.equivFin A).symm
  let eZ := (Finite.equivFin Z).symm
  have h0K : ∀ x : K, h (γ x 0) ∈ Icc a b := fun x => (hγ0 x).symm ▸ x.2.2
  choose p q hpq hT hpa hqa hio using fun C : A =>
    exists_arc_times hS' hcl hab hpr htr (hγ (rep C.1)) C.2 (h0K _)
  choose T hT0 hTp hTi using fun C : Z =>
    ((hγ (rep C.1)).periodic_or_injective hS').resolve_left C.2
  have hqp : ∀ C : A, 0 < q C - p C := fun C => sub_pos.2 (hpq C)
  let arc : Fin (Nat.card A) → ℝ → E := fun i t =>
    γ (rep (eA i).1) (p (eA i) + (q (eA i) - p (eA i)) * t)
  let circle : Fin (Nat.card Z) → ℝ → E := fun j t => γ (rep (eZ j).1) (0 + T (eZ j) * t)
  have harc : ∀ i i' t t', arc i t = arc i' t' → i = i' ∧ t = t' := fun i i' t t' e => by
    have hi : i = i' := eA.injective (Subtype.ext (hdisj _ _ _ _ e))
    subst hi
    exact ⟨rfl, mul_left_cancel₀ (hqp _).ne' (add_left_cancel ((eA i).2 e))⟩
  have hne : ∀ i j t t', arc i t ≠ circle j t' := fun i j t t' e =>
    (eZ j).2 (hdisj _ _ _ _ e ▸ (eA i).2)
  have hfw : ∀ i t, 0 < ⟪deriv (arc i) t, v (arc i t)⟫ := fun i t =>
    forward_comp_affine (hγ _) (hγf _) (hqp _) t
  refine ⟨{
    numArcs := Nat.card A
    numCircles := Nat.card Z
    arc := arc
    circle := circle
    isParam := {
    arc_contDiff := fun i => (contDiffOn_univ.1 (hγ _).contDiffOn).comp (by fun_prop)
    circle_contDiff := fun j => (contDiffOn_univ.1 (hγ _).contDiffOn).comp (by fun_prop)
    circle_periodic := fun j t => by
      simp only [circle]
      rw [show 0 + T (eZ j) * (t + 1) = 0 + T (eZ j) * t + T (eZ j) by ring]
      exact hTp _ _
    arc_forward := fun i t _ => hfw i t
    circle_forward := fun j t => forward_comp_affine (hγ _) (hγf _) (hT0 _) t
    arc_injective := fun i i' t _ t' _ => harc i i' t t'
    circle_injective := fun j j' t ht t' ht' e => by
      have hj : j = j' := eZ.injective (Subtype.ext (hdisj _ _ _ _ e))
      subst hj
      have hm : ∀ s ∈ Ico (0 : ℝ) 1, 0 + T (eZ j) * s ∈ Ico 0 (T (eZ j)) := fun s hs =>
        ⟨by nlinarith [hs.1, hT0 (eZ j)], by nlinarith [hs.2, hT0 (eZ j)]⟩
      exact ⟨rfl, mul_left_cancel₀ (hT0 _).ne'
        (add_left_cancel (hTi _ (hm t ht) (hm t' ht') e))⟩
    arc_ne_circle := fun i j t _ => hne i j t
    arc_inside := fun i t ht => hio _ _
      ⟨by nlinarith [ht.1, hqp (eA i)], by nlinarith [ht.2, hqp (eA i)]⟩
    arc_zero := fun i => by simpa [arc] using hpa (eA i)
    arc_one := fun i => by simpa [arc] using hqa (eA i)
    arc_mem := fun i t => (hγ _).mapsTo (mem_univ _)
    circle_inside := fun j t => periodic_inside htr (hγ _) (hT0 _) (hTp _) _
    union_eq := ?_ } }, fun i => ⟨_, _, _, hγ _, hqp _, rfl⟩, hfw, harc, hne⟩
  refine Subset.antisymm ?_ fun x hx => ?_
  · refine union_subset (iUnion_subset fun i => image_subset_iff.2 fun t ht => ?_)
      (iUnion_subset fun j => range_subset_iff.2 fun t => ?_)
    · refine ⟨(hγ _).mapsTo (mem_univ _), (Set.ext_iff.1 (hT (eA i)) _).2 ?_⟩
      exact ⟨by nlinarith [ht.1, hqp (eA i)], by nlinarith [ht.2, hqp (eA i)]⟩
    · exact ⟨(hγ _).mapsTo (mem_univ _),
        Ioo_subset_Icc_self (periodic_inside htr (hγ _) (hT0 _) (hTp _) _)⟩
  · obtain ⟨C, hC, hxC⟩ := hmem x hx
    obtain ⟨s, hs⟩ : x ∈ range (γ (rep ⟨C, hC⟩)) :=
      (show range (γ (rep ⟨C, hC⟩)) = C from hrep ⟨C, hC⟩).symm ▸ hxC
    by_cases hi : Injective (γ (rep ⟨C, hC⟩))
    · obtain ⟨i, hi'⟩ := eA.surjective ⟨⟨C, hC⟩, hi⟩
      refine .inl (mem_iUnion.2 ⟨i, ?_⟩)
      have hs' : s ∈ Icc (p ⟨⟨C, hC⟩, hi⟩) (q ⟨⟨C, hC⟩, hi⟩) :=
        (Set.ext_iff.1 (hT ⟨⟨C, hC⟩, hi⟩) s).1 (by rw [mem_ofPred_eq, hs]; exact hx.2)
      have hpos := hqp ⟨⟨C, hC⟩, hi⟩
      refine ⟨(s - p ⟨⟨C, hC⟩, hi⟩) / (q ⟨⟨C, hC⟩, hi⟩ - p ⟨⟨C, hC⟩, hi⟩),
        ⟨div_nonneg (by linarith [hs'.1]) hpos.le,
          (div_le_one hpos).2 (by linarith [hs'.2])⟩, ?_⟩
      simp only [arc, hi']
      rw [← hs, mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
    · obtain ⟨j, hj⟩ := eZ.surjective ⟨⟨C, hC⟩, hi⟩
      refine .inr (mem_iUnion.2 ⟨j, s / T ⟨⟨C, hC⟩, hi⟩, ?_⟩)
      simp only [circle, hj]
      rw [zero_add, mul_div_cancel₀ _ (hT0 ⟨⟨C, hC⟩, hi⟩).ne']
      exact hs

end Slab

end HigherFusion.Ribbon
