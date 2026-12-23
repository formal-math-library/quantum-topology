/-
Tubes about a link in slanted frame coordinates along its curves.
-/
import Canon.Knot.StateSurface.Proofs.Model.Frames
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.UpperExits

/-!
# Tubes from slanted frames

Along a component a frame `(A, B)` gives the lateral distance and the height of the point with the
coordinates `w`, and a slant `K` moves it along the component in proportion to the lateral
distance.  If a closed set has one point in each small section of these coordinates, it has
adapted exteriors for all small radii; where it contains the radius `0 ≤ w` itself, their tubes
are the round discs in these coordinates.  If, where such a section reaches above the projection
plane, the frame leads down and the closed set either has no height along the sections or is not
above the plane there, the region above the plane off the closed set stays connected without the
tubes.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.skewPoint`
* `SkeinStructure.StateSurface.BoxSystem.HasSkewPoints`

## Main results

* `SkeinStructure.StateSurface.BoxSystem.exists_round_exteriors_of_skewPoints`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)
  (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
  (A B K : Fin n → ℝ → ℝ)

/-- The lateral distance of the point with the coordinates `w` at the parameter `t`. -/
def skewWidth (i : Fin n) (t : ℝ) (w : ℂ) : ℝ :=
  X.unit / 2 * (B i t * w.re + A i t * w.im)

/-- The point with the coordinates `w` at the parameter `t` of a component. -/
def skewPoint (i : Fin n) (t : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  lift (X.lateral i (t - K i t * X.skewWidth A B i t w) (X.skewWidth A B i t w))
    (L i t 2 + (A i t * w.re - B i t * w.im))

/-- Near the parameter `t₀` of a component a set has **one point in each section**: it lies in
`0 ≤ w.re`, meets each short line `w.re = r` once at most and, for small `r ≥ 0`, near the
link. -/
def HasSkewPoints (F : Set (EuclideanSpace ℝ (Fin 3))) (i : Fin n) (t₀ : ℝ) : Prop :=
  (∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0, 0),
    X.skewPoint L A B K i p.1 ⟨p.2.1, p.2.2.1⟩ ∈ F → 0 ≤ p.2.1 ∧
      (X.skewPoint L A B K i p.1 ⟨p.2.1, p.2.2.2⟩ ∈ F → p.2.2.1 = p.2.2.2)) ∧
    ∀ ρ > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, 0),
      0 ≤ p.2 → ∃ s, |s| ≤ ρ ∧ X.skewPoint L A B K i p.1 ⟨p.2, s⟩ ∈ F

variable {X L A B K}

/-- The coordinates of a slanted frame are injective near the link. -/
theorem exists_injOn_skewPoint (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hK : ∀ i, ∃ c, LipschitzWith c (K i)) (hAB : ∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0)
    (i : Fin n) (t₀ : ℝ) :
    ∃ W ∈ 𝓝 ((t₀, 0) : ℝ × ℂ), InjOn (fun p : ℝ × ℂ => X.skewPoint L A B K i p.1 p.2) W := by
  obtain ⟨e, he, hev⟩ := X.exists_lateral_chart i t₀
  obtain ⟨c, hc⟩ := hK i
  have hKc := hc.continuous
  have hA' := hA i
  have hB' := hB i
  have hw : Continuous fun p : ℝ × ℂ => X.skewWidth A B i p.1 p.2 := by
    unfold skewWidth
    fun_prop
  have hmap : Continuous fun p : ℝ × ℂ =>
      ((p.1 - K i p.1 * X.skewWidth A B i p.1 p.2, X.skewWidth A B i p.1 p.2) : ℝ × ℝ) := by
    fun_prop
  have hev₀ : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, 0),
      (p.1 - K i p.1 * X.skewWidth A B i p.1 p.2, X.skewWidth A B i p.1 p.2) ∈ e.source ∧
        (c : ℝ) * |X.skewWidth A B i p.1 p.2| < 1 := by
    refine (hmap.continuousAt.eventually (e.open_source.mem_nhds ?_)).and
      ((continuous_const.mul hw.abs).continuousAt.eventually_lt continuousAt_const ?_)
    · simpa [skewWidth] using he
    · simp [skewWidth]
  refine ⟨_, hev₀, fun p hp q hq h => ?_⟩
  obtain ⟨h1, h2⟩ := lift_inj.1 h
  rw [← hev (_, _), ← hev (_, _)] at h1
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (e.injOn hp.1 hq.1 h1)
  simp only at e1 e2
  have ht : p.1 = q.1 := by
    have hd : p.1 - q.1 = (K i p.1 - K i q.1) * X.skewWidth A B i p.1 p.2 := by
      rw [← e2] at e1
      linarith [sub_mul (K i p.1) (K i q.1) (X.skewWidth A B i p.1 p.2)]
    have hb := hc.dist_le_mul p.1 q.1
    rw [Real.dist_eq, Real.dist_eq] at hb
    by_contra hne
    have hpos : 0 < |p.1 - q.1| := abs_pos.2 (sub_ne_zero.2 hne)
    have := congrArg (|·|) hd
    simp only [abs_mul] at this
    nlinarith [abs_nonneg (X.skewWidth A B i p.1 p.2), abs_nonneg (K i p.1 - K i q.1), hp.2]
  simp only [skewWidth, ← ht] at e2 h2
  have e3 : B i p.1 * p.2.re + A i p.1 * p.2.im = B i p.1 * q.2.re + A i p.1 * q.2.im :=
    mul_left_cancel₀ (div_pos X.unit_pos two_pos).ne' e2
  refine Prod.ext ht (Complex.ext (mul_left_cancel₀ (hAB i p.1) ?_)
    (mul_left_cancel₀ (hAB i p.1) ?_))
  · linear_combination B i p.1 * e3 + A i p.1 * h2
  · linear_combination A i p.1 * e3 - B i p.1 * h2

/-- **Exteriors from slanted frames.** With one point in each section a closed set has adapted
exteriors inside any neighbourhood of the link for all small radii `ρ`; at the parameters of `M`,
where it contains the radius, their tubes are exactly `‖w‖ < ρ` within a radius `η'` which does
not depend on the neighbourhood, and the connected region above the plane off the closed set stays
connected off the tubes. -/
theorem exists_round_exteriors_of_skewPoints (hL : D.IsProjectionOf L)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hK : ∀ i, ∃ c, LipschitzWith c (K i))
    (hAper : ∀ i, Function.Periodic (A i) (2 * Real.pi))
    (hBper : ∀ i, Function.Periodic (B i) (2 * Real.pi))
    (hKper : ∀ i, Function.Periodic (K i) (2 * Real.pi))
    (hAB : ∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (h : ∀ i t₀, X.HasSkewPoints L A B K F i t₀)
    (M : Fin n → Set ℝ) {η : ℝ} (hη : 0 < η)
    (hM : ∀ i, ∀ t ∈ M i, ∀ r ∈ Icc 0 η, X.skewPoint L A B K i t (r : ℂ) ∈ F)
    (hexit : ∀ i t₀, ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, 0), 0 < X.skewPoint L A B K i p.1 p.2 2 →
      A i p.1 < 0 ∧ (B i p.1 = 0 ∨ X.skewPoint L A B K i p.1 p.2 ∉ F))
    (hupper : IsPreconnected ({P : EuclideanSpace ℝ (Fin 3) | 0 < P 2} \ F)) :
    ∃ η' > 0, ∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen U →
      L.toSphere.carrier ⊆ U → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ E,
      L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E ∧ Eᶜ ⊆ U ∧
      IsPreconnected (Knot.stereoInv '' ({P | 0 < P 2} \ F) ∩ interior E) ∧
      ∀ i, ∀ t ∈ M i, ∀ w, ‖w‖ < η' →
        (Knot.stereoInv (X.skewPoint L A B K i t w) ∈ E ↔ ρ ≤ ‖w‖) := by
  have hlift : ∀ i t, L i t = lift (D i t) (L i t 2) := fun i t => by
    rw [hL.1 i t]
    exact (liftHomeo.apply_symm_apply (L i t)).symm
  let f : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i p => X.skewPoint L A B K i p.1 p.2
  have hfc : ∀ i, Continuous (f i) := fun i => by
    have h1 := hA i
    have h2 := hB i
    obtain ⟨c, hc⟩ := hK i
    have h3 := hc.continuous
    have hw : Continuous fun p : ℝ × ℂ => X.skewWidth A B i p.1 p.2 := by
      unfold skewWidth
      fun_prop
    have h4 : Continuous fun p : ℝ × ℂ => L i p.1 2 + (A i p.1 * p.2.re - B i p.1 * p.2.im) :=
      (((PiLp.continuous_apply 2 _ 2).comp (L.contMDiff i).continuous).comp continuous_fst).add
        (by fun_prop)
    exact liftHomeo.continuous.comp (((X.contDiff_lateral i).continuous.comp
      (((continuous_fst.sub ((h3.comp continuous_fst).mul hw))).prodMk hw)).prodMk h4)
  have hper : ∀ i r w, f i (r + 2 * Real.pi, w) = f i (r, w) := fun i r w => by
    simp only [f, skewPoint, skewWidth, hAper i r, hBper i r, hKper i r, L.periodic i r]
    rw [add_sub_right_comm]
    exact congrArg (fun q => lift q _) (X.lateral_periodic i _ _)
  have hloc : ∀ i r, ∃ W ∈ 𝓝 ((r, 0) : ℝ × ℂ), ContinuousOn (f i) W ∧ InjOn (f i) W :=
    fun i r => let ⟨W, hW, hi⟩ := exists_injOn_skewPoint hA hB hK hAB i r
      ⟨W, hW, (hfc i).continuousOn, hi⟩
  have hcore : ∀ i r, f i (r, 0) = L i r := fun i r => by
    simp only [f, skewPoint, skewWidth, Complex.zero_re, Complex.zero_im, mul_zero, add_zero,
      sub_zero, X.lateral_zero]
    exact (hlift i r).symm
  have hμex : ∀ i, ∃ μ : Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding μ ∧
      ∀ᶠ w : ℂ in 𝓝 0, ∀ r, μ (Circle.exp r, w) = f i (r, w) := by
    intro i
    obtain ⟨ρ, hρ, μ, hμ, hμf⟩ := exists_tube_of_local (hper i) (hloc i) fun r s h => by
      rw [hcore, hcore] at h
      obtain ⟨-, k, hk⟩ := L.injective h
      exact ⟨-k, by push_cast; linarith⟩
    obtain ⟨u, hu⟩ := exists_unsqueeze hρ
    refine ⟨μ ∘ Prod.map id u, hμ.comp (IsOpenEmbedding.id.prodMap u.isOpenEmbedding), ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (half_pos hρ)] with w hw r
    rw [mem_closedBall_zero_iff] at hw
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hμf, hu w hw]
  choose μ hμ hμf using hμex
  have hmap : ∀ (t₀ : ℝ) {Y : Type} [TopologicalSpace Y] (y : Y),
      map (fun p : ℝ × Y => (Circle.exp p.1, p.2)) (𝓝 (t₀, y)) = 𝓝 (Circle.exp t₀, y) := by
    intro t₀ Y _ y
    rw [nhds_prod_eq, nhds_prod_eq (X := Circle), ← isLocalHomeomorph_circleExp.map_nhds_eq t₀]
    exact (prod_map_map_eq' _ id _ _).symm.trans (by rw [map_id])
  have hgex : ∀ i, ∃ g : C(Circle × ℝ, ℝ), (∀ z, g (z, 0) = 0) ∧
      ∀ᶠ w : ℂ in 𝓝 0, ∀ z, μ i (z, w) ∈ F ↔ 0 ≤ w.re ∧ w.im = g (z, w.re) := by
    intro i
    refine exists_graph_of_sections (hμ i).continuous hF (fun z₀ => ?_) fun z₀ ρ hρ => ?_
    · obtain ⟨t₀, rfl⟩ : ∃ t₀, Circle.exp t₀ = z₀ := ⟨_, Circle.exp_arg z₀⟩
      rw [← hmap, eventually_map]
      have hc1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (⟨p.2.1, p.2.2.1⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_snd.fst.prodMk continuous_snd.snd.fst)
      have hc2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (⟨p.2.1, p.2.2.2⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_snd.fst.prodMk continuous_snd.snd.snd)
      filter_upwards [(h i t₀).1, (hc1.tendsto' (t₀, 0, 0, 0) 0 rfl).eventually (hμf i),
        (hc2.tendsto' (t₀, 0, 0, 0) 0 rfl).eventually (hμf i)] with p hp hq hq'
      simp only [hq, hq']
      exact hp
    · obtain ⟨t₀, rfl⟩ : ∃ t₀, Circle.exp t₀ = z₀ := ⟨_, Circle.exp_arg z₀⟩
      rw [← hmap, eventually_map]
      obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 (hμf i)
      filter_upwards [(h i t₀).2 (min ρ (ε / 3)) (lt_min hρ (by linarith)),
        Metric.ball_mem_nhds (t₀, (0 : ℝ)) (show (0 : ℝ) < ε / 3 by linarith)] with p hp hb h0
      obtain ⟨s, hs, hm⟩ := hp h0
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hb
      refine ⟨s, hs.trans (min_le_left _ _), ?_⟩
      rw [hsub (y := (⟨p.2, s⟩ : ℂ)) ?_]
      · exact hm
      · rw [dist_zero_right]
        refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
        simp only
        linarith [hs.trans (min_le_right _ _)]
  choose g hg0 hgF using hgex
  set ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i p => Knot.stereoInv (μ i p)
  have hν : ∀ i, IsOpenEmbedding (ν i) := fun i => Knot.isOpenEmbedding_stereoInv.comp (hμ i)
  have hνcore : ∀ i, ν i '' {p | p.2 = 0} = range (L.toSphere i) := fun i => by
    have h0 : ∀ r, μ i (Circle.exp r, 0) = L i r := fun r =>
      ((hμf i).self_of_nhds r).trans (hcore i r)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, w⟩, (rfl : w = 0), rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      exact ⟨t, by simp only [ν, h0, Knot.Link.toSphere_apply]⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(Circle.exp t, 0), rfl, by simp only [ν, h0, Knot.Link.toSphere_apply]⟩
  have hgraph : ∀ i, ∀ᶠ w : ℂ in 𝓝 0, ∀ z : Circle,
      ν i (z, w) ∈ Knot.stereoInv '' F ↔ 0 ≤ w.re ∧ w.im = g i (z, w.re) := by
    simpa only [ν, Knot.stereoInv_injective.mem_set_image] using hgF
  have hgood := eventually_isExteriorAdaptedTo_of_graph ν hν hνcore g hg0 hgraph
  -- small coordinates: the given ones, injective among all components, radial on `M`
  have hdis : ∀ i j, ∀ᶠ p : ℂ × ℂ in 𝓝 0, i ≠ j →
      ∀ z z' : Circle, ν i (z, p.1) ≠ ν j (z', p.2) := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun p h => absurd hij h
    · exact (eventually_tubes_ne (hν i).continuous (hν j).continuous
        (by rw [hνcore, hνcore]; exact L.toSphere.pairwise_disjoint_range hij)).mono
          fun p hp _ => hp
  obtain ⟨a, ha, hadis⟩ := Metric.eventually_nhds_iff.1 <|
    eventually_all.2 fun i => eventually_all.2 fun j => hdis i j
  obtain ⟨b, hb, hbμ⟩ := Metric.eventually_nhds_iff.1 <|
    (eventually_all.2 hμf).and (eventually_all.2 hgF)
  have hgM : ∀ i, ∀ t ∈ M i, ∀ r, 0 ≤ r → r < min b η → g i (Circle.exp t, r) = 0 := by
    intro i t ht r hr hrb
    have hd : dist (r : ℂ) 0 < b := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr]
      exact hrb.trans_le (min_le_left _ _)
    have := ((hbμ hd).2 i (Circle.exp t)).1 (by
      rw [(hbμ hd).1 i t]
      exact hM i t ht r ⟨hr, hrb.le.trans (min_le_right _ _)⟩)
    simpa using this.2.symm
  obtain ⟨d, hd, hdexit⟩ := Metric.eventually_nhds_iff.1 <| eventually_all.2 fun i =>
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℂ)) (P := fun w t => 0 < X.skewPoint L A B K i t w 2 →
        A i t < 0 ∧ (B i t = 0 ∨ X.skewPoint L A B K i t w ∉ F)) fun t _ =>
      (continuous_swap.tendsto' ((0, t) : ℂ × ℝ) (t, 0) rfl).eventually (hexit i t)
  have hoff := eventually_isPreconnected_diff_tubes (f := fun P => P 2) (by fun_prop) hF hupper μ
    hμ g hg0 (κ := min a (min b d)) (lt_min ha (lt_min hb hd))
    (fun i j hij p q hp hq h => hadis (y := (p.2, q.2)) (by
        rw [dist_zero_right, Prod.norm_def]
        exact max_lt (hp.trans_le (min_le_left _ _)) (hq.trans_le (min_le_left _ _)))
      i j hij p.1 q.1 (congrArg Knot.stereoInv h))
    (fun i z w hw => (hbμ (by
      rw [dist_zero_right]
      exact hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2 i z)
    fun i z => ⟨A i (Complex.arg z), B i (Complex.arg z), L i (Complex.arg z) 2, fun w hw => by
      have heq : μ i (z, w) = X.skewPoint L A B K i (Complex.arg z) w := by
        have h := (hbμ (y := w) (by
          rw [dist_zero_right]
          exact hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1 i (Complex.arg z)
        rwa [Circle.exp_arg] at h
      rw [heq]
      exact ⟨by simp [skewPoint, lift], hdexit (by
        rw [dist_zero_right]
        exact hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))) i _
        ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩⟩
  refine ⟨min a (min b η), lt_min ha (lt_min hb hη), fun U hU hLU => ?_⟩
  -- small radii give small tubes
  have hsmall : ∀ᶠ v : ℂ in 𝓝 0, ∀ i, ∀ z : Circle,
      ν i (z, v + (g i (z, max v.re 0) : ℝ) * Complex.I) ∈ U ∧
        v + (g i (z, max v.re 0) : ℝ) * Complex.I ∈ ball (0 : ℂ) a := by
    refine eventually_all.2 fun i => ?_
    refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
      (P := fun v z => ν i (z, v + (g i (z, max v.re 0) : ℝ) * Complex.I) ∈ U ∧
        v + (g i (z, max v.re 0) : ℝ) * Complex.I ∈ ball (0 : ℂ) a)
      fun z _ => ?_).mono fun v hv z => hv z (mem_univ z)
    have hc : Continuous fun p : ℂ × Circle =>
        ((p.2, p.1 + (g i (p.2, max p.1.re 0) : ℝ) * Complex.I) : Circle × ℂ) := by fun_prop
    have h0 : ν i (z, 0) ∈ U :=
      hLU (mem_iUnion.2 ⟨i, (hνcore i).subset ⟨(z, 0), rfl, rfl⟩⟩)
    refine ((hc.tendsto' (0, z) (z, 0) (by simp [hg0])).eventually
      (((hν i).continuous.continuousAt.eventually (hU.mem_nhds h0)).and
        (continuous_snd.continuousAt.eventually (ball_mem_nhds (0 : ℂ) ha)))).mono fun p hp => hp
  obtain ⟨R, hR, hRsmall⟩ := Metric.eventually_nhds_iff.1 hsmall
  filter_upwards [hgood, hoff, Ioo_mem_nhdsGT hR] with ρ hρad hρoff hρ
  have hsheared : ∀ i (p : Circle × ℂ), ‖p.2 - (g i (p.1, max p.2.re 0) : ℝ) * Complex.I‖ < ρ →
      ν i p ∈ U ∧ ‖p.2‖ < a := by
    intro i p hp
    have h1 := hRsmall (y := p.2 - (g i (p.1, max p.2.re 0) : ℝ) * Complex.I)
      (by rw [dist_zero_right]; exact hp.trans hρ.2) i p.1
    simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero,
      sub_add_cancel] at h1
    exact ⟨h1.1, mem_ball_zero_iff.1 h1.2⟩
  refine ⟨_, hρad, ?_, ?_, fun i t ht w hw => ?_⟩
  · rw [compl_compl]
    exact iUnion_subset fun i => image_subset_iff.2 fun p hp => (hsheared i p hp).1
  · convert hρoff.image Knot.stereoInv Knot.continuous_stereoInv.continuousOn using 1
    rw [interior_compl, closure_iUnion_of_finite, ← sdiff_eq,
      image_sdiff Knot.stereoInv_injective (({P | 0 < P 2} \ F)), image_iUnion]
    simp only [closure_image_shearedTube (hν _).continuous (g _) hρ.1, ν, image_image]
  · obtain ⟨hwa, hwb, hwη⟩ : ‖w‖ < a ∧ ‖w‖ < b ∧ ‖w‖ < η :=
      ⟨hw.trans_le (min_le_left _ _), hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have heq : ν i (Circle.exp t, w) = Knot.stereoInv (X.skewPoint L A B K i t w) :=
      congrArg Knot.stereoInv ((hbμ (by rwa [dist_zero_right])).1 i t)
    have hg00 : g i (Circle.exp t, max w.re 0) = 0 := by
      rcases le_total w.re 0 with h' | h'
      · rw [max_eq_right h']; exact hg0 i _
      · rw [max_eq_left h']
        exact hgM i t ht _ h' (lt_min ((Complex.re_le_norm w).trans_lt hwb)
          ((Complex.re_le_norm w).trans_lt hwη))
    rw [← heq, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hn => not_lt.1 fun hlt => hn i ⟨(Circle.exp t, w), ?_, rfl⟩, fun hρw j => ?_⟩
    · show ‖w - (g i (Circle.exp t, max w.re 0) : ℝ) * Complex.I‖ < ρ
      simpa [hg00] using hlt
    · rintro ⟨q, hq, hqe⟩
      by_cases hji : j = i
      · subst hji
        replace hq : ‖q.2 - (g j (q.1, max q.2.re 0) : ℝ) * Complex.I‖ < ρ := hq
        rw [(hν j).injective hqe] at hq
        simp only [hg00, Complex.ofReal_zero, zero_mul, sub_zero] at hq
        linarith
      · exact hadis (y := (q.2, w)) (by
          rw [dist_zero_right, Prod.norm_def]
          exact max_lt (hsheared j q hq).2 hwa) j i hji q.1 (Circle.exp t) hqe

end BoxSystem

end SkeinStructure.StateSurface

end
