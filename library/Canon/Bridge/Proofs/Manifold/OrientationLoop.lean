/-
An oriented manifold has no loop of embedded spaces that reverses the orientation.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.LocalDegreeConj
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# No orientation-reversing loop in an oriented manifold

A continuous family `F t`, `t ∈ [0, 1]`, of injective maps from `ℝⁿ` to an oriented manifold of
dimension `n` cannot have `F 1 = F 0 ∘ R` for a linear map `R` of negative determinant.

Route: in a chart at `F (t, 0)`, followed by a linear map that carries the orientation there to
the one at `F (0, 0)`, the germ of `F t` composed with the inverse of the germ of `F 0` has a
local degree.  It does not depend on the chart, since changes of coordinates respect the
orientation, so it is locally constant in `t`.  It is one at `t = 0`, and the degree of a
conjugate of `R` at `t = 1`.

## Main result

* `Manifold.Orientation.false_of_reflected_loop`
-/

open Set Filter Topology Metric Module Function
open scoped Manifold

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

/-- The orientation at a point, as an orientation of the model space. -/
private abbrev modelOri (o : Orientation (𝓡 n) M) (x : M) :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  o.toFun x

/-- The action of linear automorphisms on orientations of the model space respects composition. -/
private theorem map_trans_apply (f g : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    _root_.Orientation.map _ (f.trans g) x =
      _root_.Orientation.map _ g (_root_.Orientation.map _ f x) := by
  induction x using Module.Ray.ind with
  | h v hv => rfl

/-- A map near `0` read in the chart at `y`, centred and composed with a linear map. -/
private def germIn (y : M) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → M) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  L (extChartAt (𝓡 n) y (f z) - extChartAt (𝓡 n) y (f 0))

/-- Changing the chart and the linear map by the derivative of the coordinate change keeps the
local degree one. -/
private theorem germIn_change {y y' : M}
    {L L' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → M} (hf : ContinuousAt f 0)
    (hy : f 0 ∈ (extChartAt (𝓡 n) y).source) (hy' : f 0 ∈ (extChartAt (𝓡 n) y').source)
    (hD : ∀ v, L' (tangentCoordChange (𝓡 n) y y' (f 0) v) = L v)
    (h : IsOrientationPreservingAt (germIn y L f) 0) :
    IsOrientationPreservingAt (germIn y' L' f) 0 := by
  set e := extChartAt (𝓡 n) y
  set e' := extChartAt (𝓡 n) y'
  set ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w =>
    L' (e' (e.symm (L.symm w + e (f 0))) - e' (f 0))
  have hd : HasFDerivAt (e' ∘ e.symm) (tangentCoordChange (𝓡 n) y y' (f 0)) (e (f 0)) := by
    have := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) (x := y) (y := y') (z := f 0) ⟨hy, hy'⟩
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at this
  have hψd : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
    have h1 : HasFDerivAt (fun w => L.symm w + e (f 0))
        (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) 0 :=
      L.symm.hasFDerivAt.add_const _
    have h2 : HasFDerivAt (fun w => (e' ∘ e.symm) (L.symm w + e (f 0)))
        ((tangentCoordChange (𝓡 n) y y' (f 0)).comp
          (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) 0 :=
      HasFDerivAt.comp 0 (by rwa [map_zero, zero_add]) h1
    have h3 := L'.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin n)) (h2.sub_const (e' (f 0)))
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change L' (tangentCoordChange (𝓡 n) y y' (f 0) (L.symm v)) = v
    rw [hD, L.apply_symm_apply]
  have hψc : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ContinuousAt ψ w := by
    have hsrc : e.symm (e (f 0)) ∈ e'.source := by rwa [e.left_inv hy]
    have hU : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
      (continuousOn_extChartAt_symm y).isOpen_inter_preimage
        (isOpen_extChartAt_target y) (isOpen_extChartAt_source y')
    have ht : Tendsto (fun w => L.symm w + e (f 0)) (𝓝 0) (𝓝 (e (f 0))) :=
      (L.symm.continuous.add continuous_const).tendsto' _ _ (by simp)
    filter_upwards [ht (hU.mem_nhds ⟨e.map_source hy, hsrc⟩)] with w hw
    refine L'.continuous.continuousAt.comp (ContinuousAt.sub ?_ continuousAt_const)
    have hcc : ContinuousOn (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) :=
      (continuousOn_extChartAt y').comp
        ((continuousOn_extChartAt_symm y).mono inter_subset_left) fun u hu => hu.2
    exact (hcc.continuousAt (hU.mem_nhds hw)).comp (f := fun w => L.symm w + e (f 0))
      (L.symm.continuous.add continuous_const).continuousAt
  have hψ : IsOrientationPreservingAt ψ 0 :=
    isOrientationPreservingAt_of_hasFDerivAt hψd hψc (by simp [ContinuousLinearMap.det])
  have h0 : germIn y L f 0 = 0 := by simp [germIn]
  refine (IsOrientationPreservingAt.comp (k := ψ) (by rwa [h0]) h).congr ?_
  filter_upwards [hf.preimage_mem_nhds (extChartAt_source_mem_nhds' hy)] with z hz
  change ψ (germIn y L f z) = germIn y' L' f z
  simp only [ψ, germIn, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    sub_add_cancel, e, e']
  rw [(extChartAt (𝓡 n) y).left_inv hz]

/-- Along a family of germs without further zeros the local degree one persists. -/
private theorem isOrientationPreservingAt_of_family
    {G : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {a b δ : ℝ} (hδ : 0 < δ)
    (hG : ContinuousOn G (uIcc a b ×ˢ ball 0 δ)) (h0 : ∀ s ∈ uIcc a b, G (s, 0) = 0)
    (hne : ∀ s ∈ uIcc a b, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, G (s, z) = 0 → z = 0)
    (ha : IsOrientationPreservingAt (fun z => G (a, z)) 0) :
    IsOrientationPreservingAt (fun z => G (b, z)) 0 := by
  have hsl : ∀ s ∈ uIcc a b, ContinuousOn (fun z => G (s, z)) (ball 0 δ) := fun s hs =>
    hG.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hs, hz⟩
  obtain ⟨-, ε, hε, φ, ψ, hφ, hψ, hhom⟩ := ha
  obtain ⟨φ', ψ', hφ', hψ', hhom'⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le (g := fun z => G (a, z)) hφ hψ hhom
      (min_le_left ε δ)
  have hmem : ∀ y : {y : EuclideanSpace ℝ (Fin n) // y ∈ ball 0 (min ε δ) \ {0}},
      (y : EuclideanSpace ℝ (Fin n)) ∈ ball 0 δ := fun y =>
    ball_subset_ball (min_le_right ε δ) y.2.1
  have hcv : ∀ t : unitInterval, a + (t : ℝ) * (b - a) ∈ uIcc a b := fun t => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨t, t.2, by simp⟩
  have hnz : ∀ s ∈ uIcc a b, ∀ y : {y : EuclideanSpace ℝ (Fin n) //
      y ∈ ball 0 (min ε δ) \ {0}}, G (s, y) ≠ 0 := fun s hs y hz => y.2.2 (hne s hs y (hmem y) hz)
  let φb : C({y : EuclideanSpace ℝ (Fin n) // y ∈ ball 0 (min ε δ) \ {0}},
      {z : EuclideanSpace ℝ (Fin n) // z ≠ 0}) :=
    ⟨fun y => ⟨G (b, y), hnz b right_mem_uIcc y⟩,
      ((hsl b right_mem_uIcc).comp_continuous continuous_subtype_val hmem).subtype_mk _⟩
  have hH : φ'.Homotopic φb := ⟨
    { toFun := fun p => ⟨G (a + (p.1 : ℝ) * (b - a), p.2), hnz _ (hcv p.1) p.2⟩
      continuous_toFun := by
        refine (hG.comp_continuous ((continuous_const.add ((continuous_subtype_val.comp
          continuous_fst).mul continuous_const)).prodMk
          (continuous_subtype_val.comp continuous_snd))
          fun p => ⟨hcv p.1, hmem p.2⟩).subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simp [hφ', h0 a left_mem_uIcc])
      map_one_left := fun y => Subtype.ext (by simp [φb]) }⟩
  refine ⟨(hsl b right_mem_uIcc).continuousAt (ball_mem_nhds _ hδ), min ε δ, lt_min hε hδ, φb, ψ',
    fun y => by simp [φb, h0 b right_mem_uIcc], hψ', hH.symm.trans hhom'⟩

/-- **An oriented manifold has no orientation-reversing loop.**  A continuous family of injective
maps of `ℝⁿ` into an oriented manifold of dimension `n` over the interval does not end with its
first map composed with a linear map of negative determinant. -/
theorem Orientation.false_of_reflected_loop (o : Orientation (𝓡 n) M)
    (F : unitInterval × EuclideanSpace ℝ (Fin n) → M) (hF : Continuous F)
    (hinj : ∀ t, Injective fun x => F (t, x))
    (R : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (hR : R.det < 0)
    (hloop : ∀ x, F (1, x) = F (0, R x)) : False := by
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin n)) := Fintype.card_fin _
  set c : ℝ → M := fun s => F (projIcc 0 1 zero_le_one s, 0) with hcdef
  have hc : Continuous c := hF.comp (continuous_projIcc.prodMk continuous_const)
  set e₀ := extChartAt (𝓡 n) (c 0)
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
    e₀ (F (0, x)) - e₀ (c 0)
  have hF0 : Continuous fun x => F (0, x) := hF.comp (continuous_const.prodMk continuous_id)
  have hc0 : c 0 = F (0, 0) := by simp [c]
  have hh0 : h 0 = 0 := by simp [h, hc0]
  -- the first germ is a local homeomorphism
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hF0.continuousAt.preimage_mem_nhds (x := (0 : EuclideanSpace ℝ (Fin n)))
      (t := e₀.source) (by rw [← hc0]; exact extChartAt_source_mem_nhds (c 0)))
  have hhc : ContinuousOn h (ball 0 δ) :=
    ((continuousOn_extChartAt (c 0)).comp hF0.continuousOn fun x hx => hball hx).sub
      continuousOn_const
  have hhi : InjOn h (ball 0 δ) := fun x hx y hy hxy =>
    hinj 0 (e₀.injOn (hball hx) (hball hy) (sub_left_injective hxy))
  let Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hhi.toPartialEquiv h (ball 0 δ))
      hhc (by
        intro U hU
        have e : (ball (0 : EuclideanSpace ℝ (Fin n)) δ).domRestrict h '' U =
            h '' (Subtype.val '' U) := by rw [image_image]; rfl
        change IsOpen ((ball (0 : EuclideanSpace ℝ (Fin n)) δ).domRestrict h '' U)
        rw [e]
        exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
          (isOpen_ball.isOpenMap_subtype_val U hU) (hhc.mono image_val_subset)
          (hhi.mono image_val_subset)) isOpen_ball
  have hsrc : (0 : EuclideanSpace ℝ (Fin n)) ∈ Φ.source := mem_ball_self hδ
  have htgt : (0 : EuclideanSpace ℝ (Fin n)) ∈ Φ.target := hh0 ▸ Φ.map_source hsrc
  have hsymm : Φ.symm 0 = 0 := by
    conv_lhs => rw [← hh0]
    exact Φ.left_inv hsrc
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 Φ.open_target 0 htgt
  set k : ℝ → EuclideanSpace ℝ (Fin n) → M := fun s z =>
    F (projIcc 0 1 zero_le_one s, Φ.symm z) with hkdef
  have hkc : ContinuousOn (uncurry k) (univ ×ˢ ball 0 ε) :=
    hF.comp_continuousOn (((continuous_projIcc.comp continuous_fst).continuousOn).prodMk
      (Φ.continuousOn_symm.comp continuousOn_snd fun p hp => hεt hp.2))
  have hk0 : ∀ s, k s 0 = c s := fun s => by simp [k, c, hsymm]
  have hkca : ∀ s, ContinuousAt (k s) 0 := fun s =>
    (hkc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz =>
      (⟨mem_univ s, hz⟩ : (s, z) ∈ univ ×ˢ ball 0 ε)).continuousAt (ball_mem_nhds _ hε)
  set σ := modelOri o with hσ
  -- the degree at the time `s`
  let P : ℝ → Prop := fun s => ∀ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
    _root_.Orientation.map _ L.toLinearEquiv (σ (c s)) = σ (c 0) →
      IsOrientationPreservingAt (germIn (c s) L (k s)) 0
  have hP_iff : ∀ s (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      _root_.Orientation.map _ L.toLinearEquiv (σ (c s)) = σ (c 0) →
        (P s ↔ IsOrientationPreservingAt (germIn (c s) L (k s)) 0) := by
    intro s L hL
    refine ⟨fun hP => hP L hL, fun hP L' hL' => ?_⟩
    have hdet : 0 < LinearMap.det ((L.toLinearEquiv.symm.trans L'.toLinearEquiv :
        EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      refine (_root_.Orientation.map_eq_iff_det_pos (σ (c 0)) _ hcard).1 ?_
      have hinv : _root_.Orientation.map _ L.toLinearEquiv.symm (σ (c 0)) = σ (c s) := by
        rw [← hL, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
      rw [map_trans_apply, hinv, hL']
    have h1 := ((L.symm.trans L' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).isOrientationPreservingAt_of_det_pos
      hdet (germIn (c s) L (k s) 0)
    refine (IsOrientationPreservingAt.comp h1 hP).congr (Eventually.of_forall fun z => ?_)
    simp [germIn]
  have hrefl_map : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))), _root_.Orientation.map _
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).toLinearEquiv x = x := fun x => by
    rw [show (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).toLinearEquiv =
      LinearEquiv.refl ℝ _ from rfl, _root_.Orientation.map_refl]
    rfl
  have hmapL : ∀ s, ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      _root_.Orientation.map _ L.toLinearEquiv (σ (c s)) = σ (c 0) := by
    intro s
    rcases _root_.Orientation.eq_or_eq_neg (σ (c 0)) (σ (c s)) hcard with he | he
    · exact ⟨ContinuousLinearEquiv.refl ℝ _, (hrefl_map _).trans he.symm⟩
    · refine ⟨(R.toContinuousLinearEquivOfDetNeZero hR.ne), ?_⟩
      rw [he]
      exact (_root_.Orientation.map_eq_neg_iff_det_neg (σ (c s)) _ hcard).2 hR
  -- it is locally constant
  have hloc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨L₀, hL₀⟩ := hmapL t₀
    set e := extChartAt (𝓡 n) (c t₀)
    have hks : ContinuousAt (uncurry k) (t₀, 0) :=
      hkc.continuousAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, mem_ball_self hε⟩)
    have hmem : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₀, 0), uncurry k p ∈ e.source :=
      hks.preimage_mem_nhds (by
        change e.source ∈ 𝓝 (k t₀ 0)
        rw [hk0]
        exact extChartAt_source_mem_nhds (c t₀))
    obtain ⟨η, hη, hηe⟩ := Metric.eventually_nhds_iff_ball.1
      (hmem.and (((hc.tendsto t₀).eventually (o.locally_const (c t₀))).prod_inl_nhds
        (0 : EuclideanSpace ℝ (Fin n))))
    filter_upwards [ball_mem_nhds t₀ (lt_min hη hε)] with s hs
    have hsub : uIcc t₀ s ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (min η ε) ⊆ ball (t₀, 0) η := by
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      rw [← ball_prod_same]
      refine ⟨lt_of_le_of_lt ?_ (lt_of_lt_of_le hs (min_le_left η ε)),
        ball_subset_ball (min_le_left η ε) hz⟩
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc hu
    set G : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p =>
      germIn (c t₀) L₀ (k p.1) p.2
    have hin : ∀ u ∈ uIcc t₀ s, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (min η ε),
        k u z ∈ e.source := fun u hu z hz => (hηe (u, z) (hsub ⟨hu, hz⟩)).1
    have hb : ∀ u ∈ uIcc t₀ s, ∀ v ∈ uIcc t₀ s,
        IsOrientationPreservingAt (fun z => G (u, z)) 0 →
          IsOrientationPreservingAt (fun z => G (v, z)) 0 := by
      intro u hu v hv
      have huv : uIcc u v ⊆ uIcc t₀ s := uIcc_subset_uIcc hu hv
      refine isOrientationPreservingAt_of_family (lt_min hη hε) ?_ (fun w _ => by simp [G, germIn])
        fun w hw z hz hG => ?_
      · refine L₀.continuous.comp_continuousOn (ContinuousOn.sub ?_ ?_)
        · exact (continuousOn_extChartAt (c t₀)).comp
            (hkc.mono fun p hp => ⟨trivial, ball_subset_ball (min_le_right η ε) hp.2⟩)
            fun p hp => hin _ (huv hp.1) _ hp.2
        · exact (continuousOn_extChartAt (c t₀)).comp
            ((hkc.comp (continuousOn_fst.prodMk continuousOn_const) fun p _ =>
              (⟨trivial, mem_ball_self hε⟩ : (p.1, (0 : EuclideanSpace ℝ (Fin n))) ∈
                univ ×ˢ ball 0 ε)))
            fun p hp => hin _ (huv hp.1) 0 (mem_ball_self (lt_min hη hε))
      · have he := e.injOn (hin w (huv hw) z hz) (hin w (huv hw) 0 (mem_ball_self (lt_min hη hε)))
          (sub_eq_zero.1 (L₀.map_eq_zero_iff.1 hG))
        have h1 : Φ.symm z = Φ.symm 0 := hinj _ he
        exact Φ.symm.injOn (hεt (ball_subset_ball (min_le_right η ε) hz)) htgt h1
    have hcs : c s ∈ e.source := by
      rw [← hk0]
      exact hin s right_mem_uIcc 0 (mem_ball_self (lt_min hη hε))
    obtain ⟨A, hA, hAo⟩ := (hηe (s, 0) (hsub ⟨right_mem_uIcc, mem_ball_self (lt_min hη hε)⟩)).2
    let A' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearEquiv.toContinuousLinearEquiv
        (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) from A)
    have hA' : ∀ v, A' v = tangentCoordChange (𝓡 n) (c s) (c t₀) (c s) v := hA
    have hLs : _root_.Orientation.map _ (A'.trans L₀).toLinearEquiv (σ (c s)) = σ (c 0) := by
      have : _root_.Orientation.map _ A'.toLinearEquiv (σ (c s)) = σ (c t₀) := hAo
      rw [show (A'.trans L₀).toLinearEquiv = A'.toLinearEquiv.trans L₀.toLinearEquiv from rfl,
        map_trans_apply, this, hL₀]
    have hiff : IsOrientationPreservingAt (germIn (c s) (A'.trans L₀) (k s)) 0 ↔
        IsOrientationPreservingAt (germIn (c t₀) L₀ (k s)) 0 := by
      refine ⟨germIn_change (hkca s) (by rw [hk0]; exact mem_extChartAt_source _)
        (by rw [hk0]; exact hcs) fun v => ?_,
        germIn_change (hkca s) (by rw [hk0]; exact hcs)
          (by rw [hk0]; exact mem_extChartAt_source _) fun v => ?_⟩
      · rw [hk0]
        simp [hA']
      · rw [hk0]
        change L₀ (A' (tangentCoordChange (𝓡 n) (c t₀) (c s) (c s) v)) = L₀ v
        rw [hA', tangentCoordChange_comp ⟨⟨hcs, mem_extChartAt_source _⟩, hcs⟩,
          tangentCoordChange_self hcs]
    refine propext ?_
    rw [hP_iff s _ hLs, hP_iff t₀ _ hL₀, hiff]
    exact ⟨hb s right_mem_uIcc t₀ left_mem_uIcc, hb t₀ left_mem_uIcc s right_mem_uIcc⟩
  have hrefl : _root_.Orientation.map _
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).toLinearEquiv (σ (c 0)) =
        σ (c 0) := hrefl_map _
  have hc1 : c 1 = c 0 := by simp [c, hloop]
  have h0 : P 0 := (hP_iff 0 _ hrefl).2 <| by
    refine (isOrientationPreservingAt_id 0).congr ?_
    filter_upwards [Φ.open_target.mem_nhds htgt] with z hz
    have e : h (Φ.symm z) = z := Φ.right_inv hz
    simp only [h, e₀] at e
    change z = e₀ (k 0 z) - e₀ (k 0 0)
    rw [hk0]
    simp only [hkdef, projIcc_left]
    exact e.symm
  have h1 : P 1 := (hloc.apply_eq_of_preconnectedSpace 0 1).mp h0
  have hrefl1 : _root_.Orientation.map _
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).toLinearEquiv (σ (c 1)) =
        σ (c 0) := by rw [hc1]; exact hrefl_map _
  have hop : IsOrientationPreservingAt (h ∘ R ∘ Φ.symm) 0 := by
    refine ((hP_iff 1 _ hrefl1).1 h1).congr (Eventually.of_forall fun z => ?_)
    simp [germIn, hkdef, hc1, hsymm, hloop, h, e₀, hc0]
  -- read in the old coordinates it is `R`
  have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ContinuousAt h y := by
    filter_upwards [Φ.open_source.mem_nhds hsrc] with y hy
    exact hhc.continuousAt (Φ.open_source.mem_nhds hy)
  have hconj : IsOrientationPreservingAt (Φ.symm ∘ (h ∘ R ∘ Φ.symm) ∘ h) (Φ.symm 0) := by
    refine hop.conj_of_leftInverse (h' := h) ?_ ?_ ?_ ?_ ?_
    · change h (R (Φ.symm 0)) = 0
      rw [hsymm, map_zero, hh0]
    · exact eventually_of_mem (Φ.open_target.mem_nhds htgt) fun y hy => Φ.right_inv hy
    · rw [hsymm]
      exact eventually_of_mem (Φ.open_source.mem_nhds hsrc) fun y hy => Φ.left_inv hy
    · exact eventually_of_mem (Φ.open_target.mem_nhds htgt) fun y hy =>
        Φ.continuousOn_symm.continuousAt (Φ.open_target.mem_nhds hy)
    · rw [hsymm]; exact hev
  rw [hsymm] at hconj
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg R.hasFDerivAt hR
    (hconj.congr ?_)
  filter_upwards [Φ.open_source.mem_nhds hsrc,
    (R.continuous.tendsto' 0 0 (map_zero R)).eventually (Φ.open_source.mem_nhds hsrc)] with y hy hRy
  change Φ.symm (h (R (Φ.symm (h y)))) = R y
  rw [show Φ.symm (h y) = y from Φ.left_inv hy]
  exact Φ.left_inv hRy

end Manifold
