/-
The genera of the two summands of a reducing cut.
-/
import Canon.Bridge.Proofs.Waldhausen.ReducingCut
import Canon.Bridge.Proofs.Waldhausen.SurfaceGenus
import Canon.Bridge.Proofs.Waldhausen.CapDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PairCapping
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerPieces

/-!
# The genera of the summands

The cut along an essential curve that separates the surface gives two surfaces whose genera add
up to that of the surface, and neither is a sphere.

## Main results

* `WaldhausenSphere.hasEulerChar_add_two`: cut and capped surfaces.
* `WaldhausenSphere.ReducingCut.one_le_genus`: no summand has genus zero.
* `WaldhausenSphere.ReducingCut.genus_add`: the genera add up.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- A surface that is, off two points, another one off a circle has Euler characteristic larger
by two. -/
theorem hasEulerChar_add_two {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [T2Space Y] (hY : ∀ y : Y, y ∈ manifoldInterior 2 Y) {c : C(Circle × ℝ, X)}
    (hco : IsOpenEmbedding c) {j : C(Collar.rest c, Y)} (hjo : IsOpenEmbedding j) {p q : Y}
    (hpq : p ≠ q) (hr : range j = {p, q}ᶜ) {χ χ' : ℤ} (hX : HasEulerChar X χ)
    (hY' : HasEulerChar Y χ') : χ' = χ + 2 := by
  classical
  choose e he using hY
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have hrest : IsOpen (Collar.rest c) := (isClosed_wall c).isOpen_compl
  have hrestχ : HasEulerChar (Collar.rest c) (χ' - 2) :=
    (hY'.compl_pair hpq).of_homeomorph
      ((Homeomorph.setCongr hr.symm).trans hjo.isEmbedding.toHomeomorph.symm)
  let side : ℝ → Circle × ℝ → X := fun ε z => c (z.1, ε * Real.exp z.2)
  have hside : ∀ ε : ℝ, ε ≠ 0 → IsOpenEmbedding (side ε) := fun ε hε =>
    hco.comp (IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ ε hε).isOpenEmbedding.comp
      Real.isOpenEmbedding_exp))
  have hI : Collar.rest c ∩ range c = range (side 1) ∪ range (side (-1)) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨u, s⟩, rfl⟩
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact .inr ⟨(u, Real.log (-s)),
          congrArg (fun r => c (u, r)) (by rw [Real.exp_log (neg_pos.2 h)]; ring)⟩
      · exact absurd ⟨(u, 0), ⟨trivial, rfl⟩, rfl⟩ hx
      · exact .inl ⟨(u, Real.log s), by simp [side, Real.exp_log h]⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;>
      · refine ⟨fun h => ?_, _, rfl⟩
        obtain ⟨w, ⟨-, hw : w.2 = 0⟩, hw'⟩ := h
        exact absurd (congrArg Prod.snd (hco.injective hw')) (by simp [hw, (Real.exp_pos _).ne])
  have hd : Disjoint (range (side 1)) (range (side (-1))) := by
    refine Set.disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => ?_
    have := congrArg Prod.snd (hco.injective (hz.trans hw.symm))
    simp at this
    linarith [Real.exp_pos z.2, Real.exp_pos w.2]
  have hIχ : HasEulerChar ↥(Collar.rest c ∩ range c) 0 := by
    rw [hI]
    simpa using (hasEulerChar_range_annulus (hside 1 one_ne_zero).isEmbedding).union
      (hside 1 one_ne_zero).isOpen_range (hside (-1) (by norm_num)).isOpen_range hd
      (hasEulerChar_range_annulus (hside (-1) (by norm_num)).isEmbedding)
  have hcov : Collar.rest c ∪ range c = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ Collar.rest c
    · exact .inl hx
    · obtain ⟨z, -, hz⟩ := not_not.1 hx
      exact .inr ⟨z, hz⟩
  have := hX.unique (hrestχ.of_cover hrest hco.isOpen_range hcov
    (hasEulerChar_range_annulus hco.isEmbedding) hIχ)
  linarith

namespace ReducingCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {h : N → ℝ} {R : ReducingCut h} {f : N → ℝ}

/-- A summand along an essential curve is not a sphere. -/
theorem one_le_genus (hs : R.IsSummand f) (hdisj : Disjoint R.side R.flip.side) (a : Band h)
    (hess : a.IsEssential) (hrim : (fun z : ℂ => R.chart (z, (0 : ℝ))) '' sphere 0 1 = a.core)
    {g : ℕ} (hg : HasGenus f g) : 1 ≤ g := by
  classical
  by_contra hlt
  obtain rfl : g = 0 := by omega
  obtain ⟨σ, hσ, hσ0, -, hσu⟩ := R.exists_centre
  have hT := R.T_pos
  set O : Set N := R.chart '' (ball 0 (1 + R.T) ×ˢ Ioo 0 R.T)
  have hOsrc : ball (0 : ℂ) (1 + R.T) ×ˢ Ioo 0 R.T ⊆ R.chart.source := fun p hp =>
    R.mem_source (mem_ball_zero_iff.1 hp.1).le (by rw [abs_of_pos hp.2.1]; exact hp.2.2.le)
  have hO : IsOpen O := R.chart.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hOsrc
  have hc0 : f (R.chart ((0 : ℂ), σ)) = 0 :=
    R.cap_subset hs le_rfl ⟨(0, σ), ⟨hσ.1, hσ.2.trans R.lt, hσ0⟩, rfl⟩
  let p : {x // f x = 0} := ⟨R.chart ((0 : ℂ), σ), hc0⟩
  set X : Set {x // f x = 0} := {p}ᶜ
  let k : N → N := fun x => if x ∈ O then
    R.chart (‖(R.chart.symm x).1‖⁻¹ • (R.chart.symm x).1, (R.chart.symm x).2) else x
  have hcut : ∀ x : X, R.cut x.1 = 0 := fun x => (hs.zeros_eq.le x.1.2).2
  -- zeros of the summand in the box are off the axis
  have hbox : ∀ x : X, (x.1 : N) ∈ O → R.chart.symm x.1 ∈ ball 0 (1 + R.T) ×ˢ Ioo 0 R.T ∧
      R.chart (R.chart.symm x.1) = x.1 ∧ handleModel R.τ (R.chart.symm x.1) = 0 ∧
      (R.chart.symm x.1).1 ≠ 0 := by
    rintro x ⟨w, hw, hwx⟩
    rw [← hwx, R.chart.left_inv (hOsrc hw)]
    have hm : handleModel R.τ w = 0 :=
      (R.isHandleCut.eq_zero_iff_chart w (hOsrc hw)).1 (hwx ▸ hcut x)
    refine ⟨hw, rfl, hm, fun h0 => x.2 (Subtype.ext ?_)⟩
    rw [← hwx, hσu w h0 hw.2.1 hw.2.2 hm]
  -- off the box they are off the slab
  have hoff : ∀ x : X, (x.1 : N) ∉ O → (x.1 : N) ∉ R.chart '' slab R.τ := by
    rintro x hx ⟨w, hw, hwx⟩
    have hws := R.isHandleCut.slab_subset hw
    have hm : handleModel R.τ w = 0 :=
      (R.isHandleCut.eq_zero_iff_chart w hws).1 (hwx ▸ hcut x)
    rcases lt_trichotomy w.2 0 with h0 | h0 | h0
    · refine disjoint_left.1 hdisj (hs.zeros_eq.le x.1.2).1 ?_
      have h1 := R.flip.mem_side (p := (w.1, -w.2)) (neg_pos.2 h0)
        (show -w.2 ≤ R.T by linarith [hw.2.1, R.lt]) ((handleModel_neg_snd R.τ w).trans hm).ge
      rwa [flip_chart, show ((w.1, -w.2).1, -(w.1, -w.2).2) = w by simp, hwx] at h1
    · refine (handleModel_neg (τ := R.τ) w.1).ne ?_
      rwa [show (w.1, (0 : ℝ)) = w from Prod.ext rfl h0.symm]
    · exact hx ⟨w, ⟨mem_ball_zero_iff.2 ((R.norm_le_one hm.ge).trans_lt (by linarith)), h0,
        hw.2.2.trans_lt R.lt⟩, hwx⟩
  have hkid : ∀ x : X, (x.1 : N) ∉ R.chart '' slab R.τ → k x.1 = x.1 := fun x hx => by
    by_cases hxO : (x.1 : N) ∈ O
    · obtain ⟨hw, hwe, hm, -⟩ := hbox x hxO
      have hns : R.chart.symm x.1 ∉ slab R.τ := fun hs' => hx ⟨_, hs', hwe⟩
      have h1 := (handleModel_iff_of_notMem R.τ_pos hns).2.1 hm
      show k x.1 = _
      simp only [k, if_pos hxO, h1, inv_one, one_smul]
      exact hwe
    · exact if_neg hxO
  have hkh : ∀ x : X, h (k x.1) = 0 := fun x => by
    by_cases hxO : (x.1 : N) ∈ O
    · obtain ⟨hw, -, -, hne⟩ := hbox x hxO
      simp only [k, if_pos hxO]
      have hn : ‖‖(R.chart.symm x.1).1‖⁻¹ • (R.chart.symm x.1).1‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
      exact (R.isMeridianChart.eq_zero_iff _ (R.mem_source (hn.le.trans (by linarith))
        (by rw [abs_of_pos hw.2.1]; exact hw.2.2.le))).2 hn
    · rw [hkid x (hoff x hxO)]
      exact (R.isHandleCut.eq_zero_iff _ (hoff x hxO)).1 (hcut x)
  have hkc : Continuous fun x : X => k x.1 := continuous_iff_continuousAt.2 fun x => by
    have hv : Continuous fun y : X => (y.1 : N) :=
      continuous_subtype_val.comp continuous_subtype_val
    by_cases hxO : (x.1 : N) ∈ O
    · obtain ⟨hw, -, -, hne⟩ := hbox x hxO
      have hsymm : ContinuousAt (fun y : X => R.chart.symm y.1) x :=
        (R.chart.continuousAt_symm (by
          obtain ⟨w, hw', hwx⟩ := hxO
          exact hwx ▸ R.chart.map_source (hOsrc hw'))).comp hv.continuousAt
      have hinner : ContinuousAt (fun y : X => ((‖(R.chart.symm y.1).1‖⁻¹ • (R.chart.symm y.1).1,
          (R.chart.symm y.1).2) : ℂ × ℝ)) x :=
        ((hsymm.fst.norm.inv₀ (norm_ne_zero_iff.2 hne)).smul hsymm.fst).prodMk hsymm.snd
      refine ((R.chart.continuousAt (R.mem_source ?_ ?_)).comp hinner).congr
        (eventually_of_mem ((hO.preimage hv).mem_nhds hxO) fun y hy => (if_pos hy).symm)
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
        linarith
      · rw [abs_of_pos hw.2.1]
        exact hw.2.2.le
    · exact hv.continuousAt.congr (eventually_of_mem
        ((((isCompact_slab _).image_of_continuousOn (R.chart.continuousOn.mono
          R.isHandleCut.slab_subset)).isClosed.isOpen_compl.preimage hv).mem_nhds (hoff x hxO))
        fun y hy => (hkid y hy).symm)
  let ρ : C(X, {x // h x = 0}) := ⟨fun x => ⟨k x.1, hkh x⟩, hkc.subtype_mk _⟩
  -- the parallel is null off the centre
  set t := (R.τ + R.T) / 2 with ht
  have hτ := R.τ_pos
  have htτ : R.τ ≤ t := by linarith [R.lt]
  have htT : t < R.T := by linarith [R.lt]
  have ht0 : 0 < t := by linarith [R.lt]
  have hsrc : ∀ (z : Circle) (s : ℝ), |s| ≤ R.T → ((z : ℂ), s) ∈ R.chart.source := fun z s hs' =>
    R.mem_source (by simp [Circle.norm_coe, hT.le]) hs'
  have hts : |t| ≤ R.T := by rw [abs_of_pos ht0]; exact htT.le
  let γf : C(Circle, X) := ⟨fun z => ⟨⟨R.chart (z, t),
      (R.eq_zero_of_rim hs (p := ((z : ℂ), t)) (Circle.norm_coe z) htτ htT.le).1⟩, fun he => by
        have := congrArg Prod.fst (R.chart.injOn (hsrc z t hts)
          (R.mem_source_of_eq_zero (by rw [abs_of_pos hσ.1]; exact (hσ.2.trans R.lt).le) hσ0)
          (congrArg Subtype.val he))
        exact Circle.coe_ne_zero z this⟩,
    ((R.chart.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun z : Circle => hsrc z t hts).subtype_mk _).subtype_mk _⟩
  obtain ⟨x₀, hx₀⟩ := (hg.nullhomotopic_compl p γf).comp_right ρ
  have hle : ∀ s : unitInterval, |(s : ℝ) * t| ≤ R.T := fun s => by
    rw [abs_mul, abs_of_nonneg s.2.1, abs_of_pos ht0]
    exact (mul_le_of_le_one_left ht0.le s.2.2).trans htT.le
  have hzero : ∀ (z : Circle) (s : ℝ), |s| ≤ R.T → h (R.chart (z, s)) = 0 := fun z s hs' =>
    (R.isMeridianChart.eq_zero_iff _ (hsrc z s hs')).2 (Circle.norm_coe z)
  let γ₀ : C(Circle, {x // h x = 0}) := ⟨fun z => ⟨R.chart (z, 0), hzero z 0 (by simp [hT.le])⟩,
    (R.chart.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun z : Circle => hsrc z 0 (by simp [hT.le])).subtype_mk _⟩
  have hhom : γ₀.Homotopic (ρ.comp γf) := ⟨{
    toFun := fun q => ⟨R.chart (q.2, (q.1 : ℝ) * t), hzero q.2 _ (hle q.1)⟩
    continuous_toFun := (R.chart.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
      fun q : unitInterval × Circle => hsrc q.2 _ (hle q.1)).subtype_mk _
    map_zero_left := fun z => Subtype.ext
      (show R.chart ((z : ℂ), ((0 : unitInterval) : ℝ) * t) = R.chart (z, 0) by simp)
    map_one_left := fun z => Subtype.ext (by
      have hO' : R.chart ((z : ℂ), t) ∈ O :=
        ⟨_, ⟨mem_ball_zero_iff.2 (by rw [Circle.norm_coe]; linarith), ht0, htT⟩, rfl⟩
      show R.chart ((z : ℂ), ((1 : unitInterval) : ℝ) * t) = k (R.chart (z, t))
      simp only [k, if_pos hO', R.chart.left_inv (hsrc z t hts), Circle.norm_coe, inv_one,
        one_smul]
      simp) }⟩
  refine hess (Circle.nullhomotopic_of_range_eq (γ₀.continuous.isClosedEmbedding fun z w he =>
    Circle.ext (congrArg Prod.fst (R.chart.injOn (hsrc z 0 (by simp [hT.le]))
      (hsrc w 0 (by simp [hT.le])) (congrArg Subtype.val he)))).isEmbedding
    (a.loop.continuous.isClosedEmbedding fun z w he => Circle.ext (a.injOn
      (Band.norm_mem (Circle.norm_coe z)) (Band.norm_mem (Circle.norm_coe w))
      (congrArg Subtype.val he))).isEmbedding ?_ ⟨x₀, hhom.trans hx₀⟩)
  refine image_injective.2 Subtype.val_injective ?_
  rw [← range_comp, ← range_comp]
  have h1 : ∀ g : ℂ → N, g '' sphere 0 1 = range fun z : Circle => g z := fun g =>
    Set.ext fun x => ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, e⟩, fun ⟨z, e⟩ => ⟨z, z.2, e⟩⟩
  refine (h1 fun z => R.chart (z, (0 : ℝ))).symm.trans (hrim.trans ?_)
  exact h1 a.toFun

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [SimplyConnectedSpace N]

/-- The genera of the two summands add up to that of the surface. -/
theorem genus_add (hf : IsFreeSplitting h) (hdisj : Disjoint R.side R.flip.side)
    (hs : R.IsSummand f) {f' : N → ℝ} (hs' : R.flip.IsSummand f') {g g₁ g₂ : ℕ}
    (hg : HasGenus h g) (hg₁ : HasGenus f g₁) (hg₂ : HasGenus f' g₂) : g = g₁ + g₂ := by
  set Y := {x // R.cut x = 0}
  set U : Set Y := Subtype.val ⁻¹' {x | f x = 0}
  set V : Set Y := Subtype.val ⁻¹' {x | f' x = 0}
  have hUV : Disjoint U V := disjoint_left.2 fun y hy hy' =>
    disjoint_left.1 hdisj (hs.zeros_eq.le hy).1 (hs'.zeros_eq.le hy').1
  have hcov : U ∪ V = univ := eq_univ_of_forall fun y =>
    (R.eq_side_or hf y.2.ge).imp (fun h' => hs.zeros_eq.ge ⟨h', y.2⟩)
      fun h' => hs'.zeros_eq.ge ⟨h', y.2⟩
  have hUc : IsClosed U := (isClosed_eq hs.isCompactSide.contMDiff.continuous
    continuous_const).preimage continuous_subtype_val
  have hVc : IsClosed V := (isClosed_eq hs'.isCompactSide.contMDiff.continuous
    continuous_const).preimage continuous_subtype_val
  have hUo : IsOpen U := by
    rw [show U = Vᶜ from Subset.antisymm hUV.subset_compl_right fun y hy =>
      (hcov.ge (mem_univ y)).resolve_right hy]
    exact hVc.isOpen_compl
  have hVo : IsOpen V := by
    rw [show V = Uᶜ from Subset.antisymm hUV.symm.subset_compl_right fun y hy =>
      (hcov.ge (mem_univ y)).resolve_left hy]
    exact hUc.isOpen_compl
  let piece : ∀ {u : N → ℝ}, (∀ x, u x = 0 → R.cut x = 0) →
      {x // u x = 0} ≃ₜ ↥(Subtype.val ⁻¹' {x | u x = 0} : Set Y) := fun {u} hu =>
    { toFun := fun x => ⟨⟨x, hu x x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hYχ := ((hg₁.hasEulerChar.of_homeomorph
      (piece fun x hx => (hs.zeros_eq.le hx).2)).union hUo hVo hUV
    (hg₂.hasEulerChar.of_homeomorph
      (piece fun x hx => (hs'.zeros_eq.le hx).2 : {x // f' x = 0} ≃ₜ V))).of_homeomorph
    ((Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Y))
  obtain ⟨c, hco, j, p, q, hjo, hne, hr, -⟩ := R.isHandleCut.exists_cutCap R.isMeridianChart
  have key := hasEulerChar_add_two (fun y : Y => (compl_empty_iff.1
    (manifoldBoundary_zeros_eq_empty R.isHandleCut.contMDiff R.isHandleCut.regular)).symm ▸
      mem_univ y) hco hjo hne hr hg.hasEulerChar hYχ
  omega

end ReducingCut

end WaldhausenSphere
