/-
Planes and discs in a connected region of a chart.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.ChartFamilies
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.ChartShadow

/-!
# Planes and discs in a region of a chart

In a region of a chart the planes are moved into round ones, so the shadow of their discs is a
homotopy equivalence with the framed points. When the region is connected the shadow of all discs
is an equivalence of fundamental groupoids, so taking discs is one.

## Main definitions

* `FactorizationHomology.Bridge.planesShadow`, `FactorizationHomology.Bridge.roundSection`.

## Main results

* `FactorizationHomology.Bridge.overFunctor_discsIn_of_connected`
-/

open Set CategoryTheory Topology ContinuousMap
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M : Surface.{u} false} (χ : Surface.plane.{u} false ⟶ M) {V : Set M}
  (hV : V ⊆ range (embeddedPlane χ)) (hVo : IsOpen V)

theorem continuous_developPoint (i : Fin 1) :
    Continuous fun c : Canon.FramedPoints V 1 => chartDevelop χ hV (c.1 i).1 :=
  (chartDevelop χ hV).continuous.comp (Canon.FramedPoints.continuous_fst i)

variable (ε : C(ℂ, ℝ))
  (hε : ∀ z ∈ embeddedPlane χ ⁻¹' V, 0 < ε z ∧ Metric.ball z (ε z) ⊆ embeddedPlane χ ⁻¹' V)

/-- The framing cut down to fit into the margin. -/
def fitFraming (c : Canon.FramedPoints V 1) : ℂ :=
  ((ε (chartDevelop χ hV (c.1 0).1) /
    (ε (chartDevelop χ hV (c.1 0).1) + ‖(c.1 0).2‖) : ℝ) : ℂ) * (c.1 0).2

theorem chartDevelop_mem (x : V) : chartDevelop χ hV x ∈ embeddedPlane χ ⁻¹' V := by
  rw [mem_preimage, embeddedPlane_chartDevelop]
  exact x.2

include hε

theorem margin_add_pos (c : Canon.FramedPoints V 1) :
    0 < ε (chartDevelop χ hV (c.1 0).1) + ‖(c.1 0).2‖ :=
  add_pos_of_pos_of_nonneg (hε _ (chartDevelop_mem χ hV _)).1 (norm_nonneg _)

theorem fitFraming_ne_zero (c : Canon.FramedPoints V 1) : fitFraming χ hV ε c ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (div_pos (hε _ (chartDevelop_mem χ hV _)).1
    (margin_add_pos χ hV ε hε c)).ne') (c.2.2 0)

theorem norm_fitFraming_le (c : Canon.FramedPoints V 1) :
    ‖fitFraming χ hV ε c‖ ≤ ε (chartDevelop χ hV (c.1 0).1) := by
  have h := margin_add_pos χ hV ε hε c
  have h' := (hε _ (chartDevelop_mem χ hV (c.1 0).1)).1
  rw [fitFraming, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos h' h).le,
    div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h'.le) h'.le

theorem continuous_fitFraming : Continuous (fitFraming χ hV ε) := by
  have h1 : Continuous fun c : Canon.FramedPoints V 1 => ε (chartDevelop χ hV (c.1 0).1) :=
    ε.continuous.comp (continuous_developPoint χ hV 0)
  have h2 : Continuous fun c : Canon.FramedPoints V 1 => (c.1 0).2 :=
    Canon.FramedPoints.continuous_snd 0
  exact (Complex.continuous_ofReal.comp
    (h1.div (h1.add h2.norm) fun c => (margin_add_pos χ hV ε hε c).ne')).mul h2

theorem isTameInto_round :
    IsTameInto (embeddedPlane χ ⁻¹' V) fun (c : Canon.FramedPoints V 1) v =>
      chartDevelop χ hV (c.1 0).1 + fitFraming χ hV ε c * squeeze 1 v where
  embedding c := ((isPlaneEmbedding_mul (fitFraming_ne_zero χ hV ε hε c)).comp
    isPlaneEmbedding_squeeze_one).const_add _
  mem c v := by
    refine (hε _ (chartDevelop_mem χ hV (c.1 0).1)).2 (mem_ball_iff_norm.2 ?_)
    simp only [add_sub_cancel_left, norm_mul]
    exact (mul_lt_mul_of_pos_left (norm_squeeze_one_lt v)
      (norm_pos_iff.2 (fitFraming_ne_zero χ hV ε hε c))).trans_le
        ((mul_one _).trans_le (norm_fitFraming_le χ hV ε hε c))
  continuous := ((continuous_developPoint χ hV 0).comp continuous_fst).add
    (((continuous_fitFraming χ hV ε hε).comp continuous_fst).mul
      (isPlaneEmbedding_squeeze_one.contDiff.continuous.comp continuous_snd))
  continuous_fderiv := by
    simp only [fun q : Canon.FramedPoints V 1 × ℂ => (fderiv_const_add
      (f := fun v => fitFraming χ hV ε q.1 * squeeze 1 v) (x := q.2)
        (chartDevelop χ hV (q.1.1 0).1)).trans
          (fderiv_const_mul (isPlaneEmbedding_squeeze_one.differentiable q.2) _)]
    exact ((continuous_fitFraming χ hV ε hε).comp continuous_fst).smul
      ((isPlaneEmbedding_squeeze_one.contDiff.continuous_fderiv (by simp)).comp continuous_snd)

/-- Points and small framings are fitted framed points. -/
theorem exists_fit {T : Type u} [TopologicalSpace T] {z a : T → ℂ} (hz : Continuous z)
    (ha : Continuous a) (hzV : ∀ t, z t ∈ embeddedPlane χ ⁻¹' V) (ha0 : ∀ t, a t ≠ 0)
    (hlt : ∀ t, ‖a t‖ < ε (z t)) :
    ∃ ψ : C(T, Canon.FramedPoints V 1), ∀ t,
      chartDevelop χ hV ((ψ t).1 0).1 = z t ∧ fitFraming χ hV ε (ψ t) = a t := by
  let den : T → ℝ := fun t => ε (z t) - ‖a t‖
  have hden : ∀ t, 0 < den t := fun t => sub_pos.2 (hlt t)
  let pt : T → V := fun t => ⟨embeddedPlane χ (z t), hzV t⟩
  have hpt : Continuous pt := ((isOpenEmbedding_embeddedPlane χ).continuous.comp hz).subtype_mk _
  let fr : T → ℂ := fun t => ((ε (z t) / den t : ℝ) : ℂ) * a t
  have hfr : Continuous fr := (Complex.continuous_ofReal.comp ((ε.continuous.comp hz).div
    ((ε.continuous.comp hz).sub ha.norm) fun t => (hden t).ne')).mul ha
  refine ⟨⟨fun t => ⟨fun _ => (pt t, fr t), fun i j _ => Subsingleton.elim i j, fun _ =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (div_pos (hε _ (hzV t)).1 (hden t)).ne') (ha0 t)⟩,
      (continuous_pi fun _ => hpt.prodMk hfr).subtype_mk _⟩, fun t => ?_⟩
  have hd : chartDevelop χ hV (pt t) = z t := embeddedPlaneChart_apply χ _
  refine ⟨hd, ?_⟩
  have e0 : 0 < ε (z t) := (hε _ (hzV t)).1
  have e2 := hden t
  show ((ε (chartDevelop χ hV (pt t)) / (ε (chartDevelop χ hV (pt t)) + ‖fr t‖) : ℝ) : ℂ) * fr t =
    a t
  rw [hd]
  simp only [fr]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos e0 e2).le, ← mul_assoc,
    ← Complex.ofReal_mul, show ε (z t) / (ε (z t) + ε (z t) / den t * ‖a t‖) *
      (ε (z t) / den t) = 1 by
        field_simp
        simp [den], Complex.ofReal_one, one_mul]

omit hε

variable [BoundarylessManifold M.corners M]

/-- The shadow of the discs of planes in a region of a chart. -/
def planesShadow : C(planesIn M V, Canon.FramedPoints V 1) :=
  (chartShadow χ hV hVo).comp
    ((ContinuousMap.comp (regionHomeomorph (o := surfaceOrientation M) (r := 1) hVo : C(_, _)))
    (((DiscSystem.smoothMap M).toMap 1).restrictPreimage
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => V)))

theorem planesShadow_point (g : planesIn M V) :
    (((planesShadow χ hV hVo g).1 0).1 : M) =
      embeddedPlane (g.1.planes.1 0) (spreadDisc Canon.planeDiscCentre) :=
  rfl

theorem planesShadow_framing (g : planesIn M V) :
    ((planesShadow χ hV hVo g).1 0).2 =
      embeddedPlaneChart χ (embeddedPlane (g.1.planes.1 0) (spreadDisc halfDisc)) -
        embeddedPlaneChart χ (embeddedPlane (g.1.planes.1 0) (spreadDisc Canon.planeDiscCentre)) :=
  rfl

include hε

/-- Small round planes at framed points. -/
def roundSection : C(Canon.FramedPoints V 1, planesIn M V) :=
  intoRegion χ (isTameInto_round χ hV ε hε)

/-- The shadow of the round planes frames on the same rays. -/
theorem planesShadow_roundSection (c : Canon.FramedPoints V 1) :
    ((planesShadow χ hV hVo (roundSection χ hV ε hε c)).1 0).1 = (c.1 0).1 ∧
      ((planesShadow χ hV hVo (roundSection χ hV ε hε c)).1 0).2 =
        (((ε (chartDevelop χ hV (c.1 0).1)) /
          (ε (chartDevelop χ hV (c.1 0).1) + ‖(c.1 0).2‖) / 2 : ℝ) : ℂ) * (c.1 0).2 := by
  refine ⟨Subtype.ext ?_, ?_⟩
  · rw [planesShadow_point, roundSection, embeddedPlane_intoRegion, squeeze_spreadDisc]
    simp [Canon.planeDiscCentre, embeddedPlane_chartDevelop]
  · rw [planesShadow_framing, roundSection, embeddedPlane_intoRegion, embeddedPlane_intoRegion,
      embeddedPlaneChart_apply, embeddedPlaneChart_apply, squeeze_spreadDisc, squeeze_spreadDisc]
    simp [Canon.planeDiscCentre, halfDisc, fitFraming]
    ring

theorem homotopic_planesShadow_roundSection :
    ((planesShadow χ hV hVo).comp (roundSection χ hV ε hε)).Homotopic (.id _) := by
  let k : Canon.FramedPoints V 1 → ℝ := fun c => ε (chartDevelop χ hV (c.1 0).1) /
    (ε (chartDevelop χ hV (c.1 0).1) + ‖(c.1 0).2‖) / 2
  have hk : ∀ c, 0 < k c := fun c =>
    half_pos (div_pos (hε _ (chartDevelop_mem χ hV _)).1 (margin_add_pos χ hV ε hε c))
  have hkc : Continuous k := by
    have h1 : Continuous fun c : Canon.FramedPoints V 1 => ε (chartDevelop χ hV (c.1 0).1) :=
      ε.continuous.comp (continuous_developPoint χ hV 0)
    exact (h1.div (h1.add (Canon.FramedPoints.continuous_snd 0).norm)
      fun c => (margin_add_pos χ hV ε hε c).ne').div_const 2
  have hpos : ∀ (t : I) c, 0 < (1 - (t : ℝ)) * k c + t := fun t c => by
    rcases t.2.1.eq_or_lt with h | h
    · simp [← h, hk c]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) (hk c).le) h
  refine ⟨{
    toFun := fun q => ⟨fun i => ((q.2.1 i).1,
        (((1 - (q.1 : ℝ)) * k q.2 + q.1 : ℝ) : ℂ) * (q.2.1 i).2), q.2.2.1,
      fun i => mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos _ _).ne') (q.2.2.2 i)⟩
    continuous_toFun := ?_
    map_zero_left := fun c => Subtype.ext (funext fun i => ?_)
    map_one_left := fun c => Subtype.ext (funext fun i => by simp) }⟩
  · refine (continuous_pi fun i => ?_).subtype_mk _
    exact ((Canon.FramedPoints.continuous_fst i).comp continuous_snd).prodMk
      (((Complex.continuous_ofReal.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul (hkc.comp continuous_snd)).add
          (continuous_subtype_val.comp continuous_fst)))).mul
            ((Canon.FramedPoints.continuous_snd i).comp continuous_snd))
  · obtain rfl := Subsingleton.elim i 0
    obtain ⟨h1, h2⟩ := planesShadow_roundSection χ hV hVo ε hε c
    refine Prod.ext h1.symm ?_
    rw [ContinuousMap.comp_apply, h2]
    simp [k]

omit hε in
/-- A tame homotopy of maps gives a homotopy of planes. -/
theorem homotopic_intoRegion {T : Type u} [TopologicalSpace T] {g : T × I → ℂ → ℂ}
    (hg : IsTameInto (embeddedPlane χ ⁻¹' V) g) :
    ((intoRegion χ hg).comp ((ContinuousMap.id T).prodMk (.const T 0))).Homotopic
      ((intoRegion χ hg).comp ((ContinuousMap.id T).prodMk (.const T 1))) := by
  let G : C(I × T, T × I) := ⟨fun q => (q.2, q.1), continuous_swap⟩
  exact ⟨{ toContinuousMap := (intoRegion χ hg).comp G
           map_zero_left := fun _ => rfl
           map_one_left := fun _ => rfl }⟩

/-- The planes in a region of a chart are moved into the round ones at framed points. -/
theorem exists_roundRetract : ∃ ψ : C(planesIn M V, Canon.FramedPoints V 1),
    (ContinuousMap.id (planesIn M V)).Homotopic ((roundSection χ hV ε hε).comp ψ) := by
  have hf := isTameInto_planeRead χ hV
  obtain ⟨a, g, h, hg, hh, hg0, hgh, h1⟩ := exists_roundDeformation hf hε
  obtain ⟨ψ, hψ⟩ := exists_fit χ hV ε hε
    (z := fun p : planesIn M V => planeRead χ (p.1.planes.1 0) 0)
    (hf.continuous.comp (f := fun p => (p, (0 : ℂ))) (continuous_id.prodMk continuous_const))
    a.continuous (fun p => hf.mem p 0) (fun p => (h1 p).2.1) (fun p => (h1 p).2.2)
  refine ⟨ψ, ?_⟩
  have e0 : (intoRegion χ hg).comp ((ContinuousMap.id _).prodMk (.const _ 0)) =
      ContinuousMap.id (planesIn M V) := by
    refine ContinuousMap.ext fun p => planesIn_ext fun v => ?_
    simp only [ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.id_apply,
      ContinuousMap.const_apply]
    rw [embeddedPlane_intoRegion, hg0,
      embeddedPlane_planeRead (hV (embeddedPlane_mem_of_planesIn p.2 v))]
  have e1 : (intoRegion χ hh).comp ((ContinuousMap.id _).prodMk (.const _ 0)) =
      (intoRegion χ hg).comp ((ContinuousMap.id _).prodMk (.const _ 1)) := by
    refine ContinuousMap.ext fun p => planesIn_ext fun v => ?_
    simp only [ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.id_apply,
      ContinuousMap.const_apply]
    rw [embeddedPlane_intoRegion, embeddedPlane_intoRegion, hgh]
  have e2 : (intoRegion χ hh).comp ((ContinuousMap.id _).prodMk (.const _ 1)) =
      (roundSection χ hV ε hε).comp ψ := by
    refine ContinuousMap.ext fun p => planesIn_ext fun v => ?_
    simp only [ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.id_apply,
      ContinuousMap.const_apply, roundSection]
    rw [embeddedPlane_intoRegion, embeddedPlane_intoRegion, (h1 p).1]
    simp only [(hψ p).1, (hψ p).2]
  exact e0 ▸ (homotopic_intoRegion χ hg).trans (e1 ▸ e2 ▸ homotopic_intoRegion χ hh)

omit hε

/-- The shadow of planes in a region of a chart is an equivalence of fundamental groupoids. -/
theorem isEquivalence_planesShadow :
    (FundamentalGroupoid.map (planesShadow χ hV hVo)).IsEquivalence := by
  obtain ⟨ε, hε⟩ := exists_margin (hVo.preimage (isOpenEmbedding_embeddedPlane χ).continuous)
  obtain ⟨ψ, hψ⟩ := exists_roundRetract χ hV ε hε
  exact isEquivalence_map_of_section
    (homotopic_planesShadow_roundSection χ hV hVo ε hε) hψ

include hV hVo in
/-- Over the discs in a connected region of a chart, taking discs is an equivalence of fundamental
groupoids. -/
theorem overFunctor_discsIn_of_connected (hc : IsConnected V) :
    (overFunctor ((DiscSystem.smoothMap M).toMap 1)
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => V)).IsEquivalence := by
  have := isConnected_iff_connectedSpace.1 hc
  exact (isEquivalence_map_iff_of_square (ContinuousMap.id _)
    ((chartShadow χ hV hVo).comp
      (regionHomeomorph (o := surfaceOrientation M) (r := 1) hVo : C(_, _)))
    (f := ((DiscSystem.smoothMap M).toMap 1).restrictPreimage
      (discsIn (surfaceOrientation M) fun _ : Fin 1 => V))
    (f' := planesShadow χ hV hVo) rfl (isEquivalence_map_homeomorph (Homeomorph.refl _))
    (by
      rw [FundamentalGroupoid.map_comp]
      have := isEquivalence_map_homeomorph (regionHomeomorph (r := 1)
        (o := surfaceOrientation M) hVo)
      have := isEquivalence_chartShadow χ hV hVo (r := 1)
      exact Functor.isEquivalence_trans _ _)).2 (isEquivalence_planesShadow χ hV hVo)

end FactorizationHomology.Bridge

end
