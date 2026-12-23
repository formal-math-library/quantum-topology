/-
Push-offs of the closed surface made of a pushed surface and of a surface in the sphere.
-/
import Canon.Lemmas.Checks.Knot.SelfIntersection.Corner
import Canon.Lemmas.Lasagna.Transport.TangentCone

/-!
# Push-offs of a closed surface with a corner

A pushed surface and a surface of the link in the sphere make up a closed surface with a corner
along the link.  The limits of its secants are sums of tangent vectors, also at the corner.  So a
short push along a field that is tangent to the surface only in its transverse zeros carries the
surface to one that meets it in these zeros alone.

## Main results

* `Checks.SelfIntersection.mem_span_tangentConeAt_of_tendsto_secant`: limits of secants.
* `Checks.SelfIntersection.ne_link_of_isLocalIndex`: the corner is not smooth.
* `Checks.SelfIntersection.eventually_inter_pushOff_eq`: the intersection with a push-off.
-/

open Filter Knot Set
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

noncomputable section

namespace Checks.SelfIntersection

/-- A strictly differentiable map carries limits of multiples of secants to such limits. -/
theorem tendsto_smul_sub_of_hasStrictFDerivAt {E G ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {g' : E →L[ℝ] G} {x : E}
    (hg : HasStrictFDerivAt g g' x) {l : Filter ι} {a b : ι → E} {c : ι → ℝ} {y : E}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x))
    (h : Tendsto (fun i => c i • (b i - a i)) l (𝓝 y)) :
    Tendsto (fun i => c i • (g (b i) - g (a i))) l (𝓝 (g' y)) := by
  have h1 := (Asymptotics.isBigO_refl c l).smul_isLittleO
    (hg.isLittleO.comp_tendsto (hb.prodMk_nhds ha))
  have h2 := (Asymptotics.isLittleO_one_iff ℝ).1 (h1.trans_isBigO (h.isBigO_one ℝ))
  have h3 := h2.add ((g'.continuous.tendsto y).comp h)
  rw [zero_add] at h3
  refine h3.congr fun i => ?_
  simp [smul_sub]

/-- The tangent cone of a union. -/
theorem tangentConeAt_union_subset {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    [TopologicalSpace E] {A B : Set E} {x : E} :
    tangentConeAt R (A ∪ B) x ⊆ tangentConeAt R A x ∪ tangentConeAt R B x := by
  intro y hy
  obtain ⟨α, l, hl, c, d, hd, hs, hc⟩ := exists_fun_of_mem_tangentConeAt hy
  exact (frequently_or_distrib.1 hs.frequently).imp
    (fun h => mem_tangentConeAt_of_frequently l c d hd h hc)
    fun h => mem_tangentConeAt_of_frequently l c d hd h hc

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F S : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **Secants of a pushed surface** have limits that are tangent to it. -/
theorem mem_tangentConeAt_of_tendsto_secant (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hlt : ∀ y ∈ F, f y < 1) {ι : Type*} {l : Filter ι} [l.NeBot]
    {a b : ι → EuclideanSpace ℝ (Fin 4)} {c : ι → ℝ} {y p : EuclideanSpace ℝ (Fin 4)}
    (haF : ∀ᶠ i in l, a i ∈ pushPoint f '' F) (hbF : ∀ᶠ i in l, b i ∈ pushPoint f '' F)
    (hp : p ∈ pushPoint f '' F) (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 p))
    (h : Tendsto (fun i => c i • (b i - a i)) l (𝓝 y)) :
    y ∈ tangentConeAt ℝ (pushPoint f '' F) p := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨d, hd⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hx
  obtain ⟨hqd, hq0, hqp⟩ := d.coord_mem_dom hd hx
  have hpull := contDiffAt_pullPoint (hlt x hx)
  have hpx := pullPoint_pushPoint (hlt x hx)
  -- the coordinate of a point of the pushed surface and the way back
  have hcoord : ContDiffAt ℝ ∞ d.coord (pullPoint (pushPoint f x)) := by
    rw [hpx]
    exact d.contDiffOn_coord.contDiffAt (d.chart.open_source.mem_nhds hd)
  have hκ : ContDiffAt ℝ ∞ (d.coord ∘ pullPoint) (pushPoint f x) := hcoord.comp _ hpull
  have hκx : (d.coord ∘ pullPoint) (pushPoint f x) = d.coord x := congrArg d.coord hpx
  have hσ : ContDiffAt ℝ ∞ (pushPoint f ∘ d.param) (d.coord x) :=
    (contDiff_pushPoint hf).contDiffAt.comp _
      (d.contDiffOn_param.contDiffAt (d.isOpen_dom.mem_nhds hqd))
  have hback : ∀ {a : ι → EuclideanSpace ℝ (Fin 4)}, (∀ᶠ i in l, a i ∈ pushPoint f '' F) →
      Tendsto a l (𝓝 (pushPoint f x)) →
      ∀ᶠ i in l, (pushPoint f ∘ d.param) ((d.coord ∘ pullPoint) (a i)) = a i := by
    intro a haF ha
    have hev := (hpull.continuousAt.tendsto.comp ha).eventually
      (d.chart.open_source.mem_nhds (by rwa [hpx]))
    filter_upwards [haF, hev] with i hi hs
    obtain ⟨z, hz, hzi⟩ := hi
    have h1 : pullPoint (a i) = z := by rw [← hzi, pullPoint_pushPoint (hlt z hz)]
    simp only [Function.comp_apply, h1] at hs ⊢
    rw [(d.coord_mem_dom hs hz).2.2, hzi]
  have h1 := tendsto_smul_sub_of_hasStrictFDerivAt (hκ.hasStrictFDerivAt (by simp)) ha hb h
  have h2 := tendsto_smul_sub_of_hasStrictFDerivAt (hσ.hasStrictFDerivAt (by simp))
    (hκx ▸ hκ.continuousAt.tendsto.comp ha) (hκx ▸ hκ.continuousAt.tendsto.comp hb) h1
  have h3 := tendsto_nhds_unique (h2.congr' ?_) h
  · rw [← h3, mem_tangentConeAt_image_pushPoint_iff hf hlt hx]
    set η := fderiv ℝ (d.coord ∘ pullPoint) (pushPoint f x) y
    refine ⟨fderiv ℝ d.param (d.coord x) η, ?_, ?_⟩
    · have h4 := d.mem_tangentConeAt_iff hqd hq0 (w := fderiv ℝ d.param (d.coord x) η)
      rw [hqp] at h4
      exact h4.2 (mem_range_self η)
    · have h5 : HasFDerivAt (pushPoint f) (fderiv ℝ (pushPoint f) x) (d.param (d.coord x)) := by
        rw [hqp]
        exact ((contDiff_pushPoint hf).differentiable (by simp) x).hasFDerivAt
      rw [(h5.comp _ (d.hasFDerivAt_param hqd)).fderiv]
      rfl
  · filter_upwards [hback haF ha, hback hbF hb] with i h4 h5
    simp only [Function.comp_apply] at h4 h5 ⊢
    rw [h4, h5]

/-- The norm of a pushed point. -/
theorem norm_pushPoint {x : EuclideanSpace ℝ (Fin 3)} (hx : f x < 1) :
    ‖pushPoint f x‖ = 1 - f x := by
  rw [pushPoint, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 hx.le)]

/-- **Secants over the corner.**  A secant from a point of the pushed surface to a point of the
sphere is the sum of a secant of the pushed surface that ends on the link and of a secant of the
sphere, and of these multiples the limits exist too. -/
theorem exists_tendsto_secant_link (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    {j : Fin n} {t : ℝ} {ι : Type*} {l : Ultrafilter ι}
    {a b : ι → EuclideanSpace ℝ (Fin 4)} {c : ι → ℝ} {y : EuclideanSpace ℝ (Fin 4)}
    (haF : ∀ᶠ i in l, a i ∈ pushPoint f '' F) (hb : ∀ᶠ i in l, ‖b i‖ = 1)
    (ha : Tendsto a l (𝓝 (pushPoint f (L j t))))
    (h : Tendsto (fun i => c i • (b i - a i)) l (𝓝 y)) :
    ∃ (e : ι → EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 4)),
      (∀ᶠ i in l, e i ∈ pushPoint f '' L.carrier) ∧
      Tendsto e l (𝓝 (pushPoint f (L j t))) ∧
      Tendsto (fun i => c i • (e i - a i)) l (𝓝 u) := by
  set x := L j t with hx
  have hxF : x ∈ F := hF.apply_mem j t
  obtain ⟨d, hd⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hxF
  obtain ⟨r, hr, hq2, hqd, -, hT⟩ := hasDerivAt_coord_edge d hF.apply_mem hd
  obtain ⟨-, -, hqp⟩ := d.coord_mem_dom hd hxF
  rw [← hx] at hq2 hqd hT
  set q := d.coord x with hq
  have hpull := contDiffAt_pullPoint (hlt x hxF)
  have hpx := pullPoint_pushPoint (hlt x hxF)
  have hparam : ContDiffAt ℝ ∞ d.param q :=
    d.contDiffOn_param.contDiffAt (d.isOpen_dom.mem_nhds hqd)
  -- the depth grows with the second coordinate
  set g : ℝ × ℝ → ℝ := f ∘ d.param with hg
  have hgd : HasStrictFDerivAt g (fderiv ℝ g q) q :=
    (hf.contDiffAt.comp q hparam).hasStrictFDerivAt (by simp)
  have hκ : 0 < fderiv ℝ g q (0, 1) := by
    have h1 : HasFDerivAt f (fderiv ℝ f x) (d.param q) := by
      rw [hqp]
      exact (hf.differentiable (by simp) x).hasFDerivAt
    rw [(h1.comp q (d.hasFDerivAt_param hqd)).fderiv]
    have h2 := d.mem_posTangentConeAt_iff hqd (congrArg Prod.snd hq2)
      (w := fderiv ℝ d.param q (0, 1))
    rw [hqp] at h2
    refine hfd j t _ (h2.2 ⟨(0, 1), zero_le_one, rfl⟩) fun k hk => ?_
    rw [hT, smul_smul, ← map_smul] at hk
    simpa using congrArg Prod.snd (d.fderiv_param_injective hqd hk)
  set κ := fderiv ℝ g q (0, 1)
  -- the coordinates of the points of the pushed surface
  set z : ι → ℝ × ℝ := fun i => d.coord (pullPoint (a i)) with hz
  have hzq : Tendsto z l (𝓝 q) := by
    have h1 : Tendsto (fun i => pullPoint (a i)) l (𝓝 x) := by
      have := hpull.continuousAt.tendsto.comp ha
      rwa [hpx] at this
    exact (d.contDiffOn_coord.continuousOn.continuousAt
      (d.chart.open_source.mem_nhds hd)).tendsto.comp h1
  have hzF : ∀ᶠ i in l, 0 ≤ (z i).2 ∧ f (d.param (z i)) < 1 ∧
      pushPoint f (d.param (z i)) = a i := by
    have hev := (hpull.continuousAt.tendsto.comp ha).eventually
      (d.chart.open_source.mem_nhds (by rwa [hpx]))
    filter_upwards [haF, hev] with i hi hs
    obtain ⟨w, hw, hwi⟩ := hi
    have h1 : pullPoint (a i) = w := by rw [← hwi, pullPoint_pushPoint (hlt w hw)]
    simp only [Function.comp_apply, h1] at hs
    obtain ⟨-, h2, h3⟩ := d.coord_mem_dom hs hw
    simp only [hz, h1]
    rw [h3, hwi]
    exact ⟨h2, hlt w hw, rfl⟩
  -- their feet on the axis
  set o : ι → ℝ × ℝ := fun i => ((z i).1, 0) with ho
  have hoq : Tendsto o l (𝓝 q) := by
    rw [hq2]
    exact ((continuous_fst.tendsto q).comp hzq).prodMk_nhds tendsto_const_nhds
  have hoL : ∀ᶠ i in l, d.param (o i) ∈ L.carrier := by
    filter_upwards [hoq.eventually (d.isOpen_dom.mem_nhds hqd)] with i hi
    exact (d.param_mem_edge_iff hi).2 rfl
  -- the multiples of the second coordinate are bounded
  have hbdd : ∀ᶠ i in l, c i * (z i).2 ∈ Icc (-(2 / κ * (‖y‖ + 1))) (2 / κ * (‖y‖ + 1)) := by
    have h1 := (hzq.prodMk_nhds hoq).eventually (hgd.isLittleO.def (half_pos hκ))
    have h2 := h.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖))
    filter_upwards [h1, h2, hzF, hoL, hb] with i h1 h2 h3 h4 h5
    have h6 : z i - o i = (z i).2 • ((0, 1) : ℝ × ℝ) := by simp [ho, Prod.ext_iff]
    have h7 : g (o i) = 0 := hf0 _ h4
    rw [h6, h7, sub_zero, map_smul, norm_smul, Real.norm_of_nonneg h3.1] at h1
    have h8 : κ / 2 * (z i).2 ≤ f (d.param (z i)) := by
      have h9 := (abs_le.1 (Real.norm_eq_abs _ ▸ h1)).1
      have h10 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      rw [h10, mul_one] at h9
      simp only [smul_eq_mul, hg, Function.comp_apply] at h9
      nlinarith
    have h9 : ‖a i‖ = 1 - f (d.param (z i)) := by rw [← h3.2.2, norm_pushPoint h3.2.1]
    have h10 : |c i| * f (d.param (z i)) ≤ ‖y‖ + 1 := by
      refine le_trans ?_ h2.le
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := norm_sub_norm_le (b i) (a i)
      rw [h5, h9] at this
      linarith
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg h3.1, div_mul_eq_mul_div, le_div_iff₀ hκ]
    have := mul_le_mul_of_nonneg_left h8 (abs_nonneg (c i))
    nlinarith
  obtain ⟨ρ, -, hρ⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map fun i => c i * (z i).2) hbdd
  refine ⟨fun i => pushPoint f (d.param (o i)), fderiv ℝ (pushPoint f ∘ d.param) q (0, -ρ),
    hoL.mono fun i hi => mem_image_of_mem _ hi, ?_, ?_⟩
  · have h1 := ((contDiff_pushPoint hf).continuous.continuousAt.comp
      hparam.continuousAt).tendsto.comp hoq
    rw [Function.comp_apply, hqp] at h1
    exact h1
  · have hσ : HasStrictFDerivAt (pushPoint f ∘ d.param) (fderiv ℝ (pushPoint f ∘ d.param) q) q :=
      ((contDiff_pushPoint hf).contDiffAt.comp q hparam).hasStrictFDerivAt (by simp)
    have h1 : Tendsto (fun i => c i • (o i - z i)) l (𝓝 (0, -ρ)) := by
      have h2 : Tendsto (fun i => c i * (z i).2) l (𝓝 ρ) := hρ
      refine (tendsto_const_nhds.prodMk_nhds h2.neg).congr fun i => ?_
      simp [ho, Prod.ext_iff]
    refine (tendsto_smul_sub_of_hasStrictFDerivAt hσ hzq hoq h1).congr' ?_
    filter_upwards [hzF] with i hi
    simp only [Function.comp_apply, hi.2.2]

/-- The pushed surface meets the sphere in the link. -/
theorem exists_eq_link_of_norm_eq_one (hf01 : ∀ p ∈ F \ L.carrier, 0 < f p ∧ f p < 1)
    (hlt : ∀ y ∈ F, f y < 1) {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ pushPoint f '' F)
    (h1 : ‖p‖ = 1) : ∃ j t, p = pushPoint f (L j t) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [norm_pushPoint (hlt x hx)] at h1
  by_contra h
  refine (hf01 x ⟨hx, fun hxL => h ?_⟩).1.ne' (by linarith)
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxL
  exact ⟨j, t, rfl⟩

/-- **Secants of the closed surface** have limits that are sums of tangent vectors. -/
theorem mem_span_tangentConeAt_of_tendsto_secant (hF : L.IsSpanningSurface F)
    (hS : L.IsSpanningSurface S) (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p ∈ L.carrier, f p = 0)
    (hf01 : ∀ p ∈ F \ L.carrier, 0 < f p ∧ f p < 1) (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    {ι : Type*} {l : Ultrafilter ι} {a b : ι → EuclideanSpace ℝ (Fin 4)} {c : ι → ℝ}
    {y p : EuclideanSpace ℝ (Fin 4)}
    (haC : ∀ᶠ i in l, a i ∈ pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S)
    (hbC : ∀ᶠ i in l, b i ∈ pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S)
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 p))
    (h : Tendsto (fun i => c i • (b i - a i)) l (𝓝 y)) :
    y ∈ Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S) p) := by
  have h0 : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ) := contDiff_const
  have hF' : IsClosed (pushPoint f '' F) :=
    (hF.1.image (contDiff_pushPoint hf).continuous).isClosed
  have hS' : IsClosed (pushPoint (fun _ => 0) '' S) :=
    (hS.1.image (contDiff_pushPoint h0).continuous).isClosed
  have hS1 : ∀ q ∈ pushPoint (fun _ => 0) '' S, ‖q‖ = 1 := by
    rintro _ ⟨x, -, rfl⟩
    rw [norm_pushPoint one_pos, sub_zero]
  have hmonoF := tangentConeAt_mono (𝕜 := ℝ) (x := p)
    (subset_union_left (s := pushPoint f '' F) (t := pushPoint (fun _ => 0) '' S))
  have hmonoS := tangentConeAt_mono (𝕜 := ℝ) (x := p)
    (subset_union_right (s := pushPoint f '' F) (t := pushPoint (fun _ => 0) '' S))
  -- secants from the pushed surface to the surface in the sphere
  have hmix : ∀ {a b : ι → EuclideanSpace ℝ (Fin 4)} {c : ι → ℝ},
      (∀ᶠ i in l, a i ∈ pushPoint f '' F) → (∀ᶠ i in l, b i ∈ pushPoint (fun _ => 0) '' S) →
      Tendsto a l (𝓝 p) → Tendsto b l (𝓝 p) → Tendsto (fun i => c i • (b i - a i)) l (𝓝 y) →
      y ∈ Submodule.span ℝ
        (tangentConeAt ℝ (pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S) p) := by
    intro a b c haF hbS ha hb h
    have hpF := hF'.mem_of_tendsto ha haF
    have hpS := hS'.mem_of_tendsto hb hbS
    obtain ⟨j, t, rfl⟩ := exists_eq_link_of_norm_eq_one hf01 hlt hpF (hS1 _ hpS)
    obtain ⟨e, u, heL, he, hu⟩ := exists_tendsto_secant_link hF hf hf0 hlt hfd haF
      (hbS.mono fun i hi => hS1 _ hi) ha h
    have heF : ∀ᶠ i in l, e i ∈ pushPoint f '' F := heL.mono fun i hi => by
      obtain ⟨x, hx, hxi⟩ := hi
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact hxi ▸ mem_image_of_mem _ (hF.apply_mem j t)
    have heS : ∀ᶠ i in l, e i ∈ pushPoint (fun _ => 0) '' S := heL.mono fun i hi => by
      obtain ⟨x, hx, hxi⟩ := hi
      have h1 : pushPoint f x = pushPoint (fun _ => 0) x := by rw [pushPoint, pushPoint, hf0 x hx]
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact hxi ▸ h1 ▸ mem_image_of_mem _ (hS.apply_mem j t)
    rw [← add_sub_cancel u y]
    refine add_mem (Submodule.subset_span (hmonoF
        (mem_tangentConeAt_of_tendsto_secant hF hf hlt haF heF hpF ha he hu)))
      (Submodule.subset_span (hmonoS (mem_tangentConeAt_of_tendsto_secant (c := c) hS h0
        (fun _ _ => one_pos) heS hbS hpS he hb ((h.sub hu).congr fun i => ?_))))
    rw [← smul_sub, sub_sub_sub_cancel_right]
  rcases Ultrafilter.eventually_or.1 haC with haC | haC <;>
    rcases Ultrafilter.eventually_or.1 hbC with hbC | hbC
  · exact Submodule.subset_span (hmonoF (mem_tangentConeAt_of_tendsto_secant hF hf hlt haC hbC
      (hF'.mem_of_tendsto ha haC) ha hb h))
  · exact hmix haC hbC ha hb h
  · exact hmix (c := fun i => -c i) hbC haC hb ha
      (h.congr fun i => by rw [neg_smul, ← smul_neg, neg_sub])
  · exact Submodule.subset_span (hmonoS (mem_tangentConeAt_of_tendsto_secant hS h0
      (fun _ _ => one_pos) haC hbC (hS'.mem_of_tendsto ha haC) ha hb h))

/-- Vectors that point into the pushed surface come from vectors that point into the surface. -/
theorem exists_mem_posTangentConeAt_of_image (hf : ContDiff ℝ ∞ f) (hlt : ∀ y ∈ F, f y < 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ posTangentConeAt (pushPoint f '' F) (pushPoint f x)) :
    ∃ u ∈ posTangentConeAt F x, fderiv ℝ (pushPoint f) x u = y := by
  obtain ⟨u, -, rfl⟩ := (mem_tangentConeAt_image_pushPoint_iff hf hlt hx).1
    (tangentConeAt_mono_field hy)
  have hmaps : MapsTo pullPoint (pushPoint f '' F) F := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [pullPoint_pushPoint (hlt z hz)]
  have h := ((contDiffAt_pullPoint (hlt x hx)).differentiableAt
    (by simp)).hasFDerivAt.hasFDerivWithinAt.mapsTo_posTangentConeAt hmaps hy
  rw [pullPoint_pushPoint (hlt x hx), fderiv_pullPoint_fderiv_pushPoint hf (hlt x hx)] at h
  exact ⟨u, h, rfl⟩

/-- Vectors in one line have no volume. -/
theorem det_eq_zero_of_smul (a b : ℝ) (e c d : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.of ![(a • e).ofLp, (b • e).ofLp, c.ofLp, d.ofLp]).det = 0 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **The corner is not smooth**: no point of the link has a local index on the closed surface. -/
theorem ne_link_of_isLocalIndex (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν)
    {w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {p : EuclideanSpace ℝ (Fin 4)} {k : ℤ}
    (h : Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S) w p k)
    (j : Fin n) (t : ℝ) : p ≠ pushPoint f (L j t) := by
  rintro rfl
  obtain ⟨φ, hφ, hφ0, hφC, hD⟩ := h
  have h0 : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ) := contDiff_const
  set x := L j t with hx
  have hxL : x ∈ L.carrier := mem_iUnion.2 ⟨j, t, rfl⟩
  have hxF : x ∈ F := hF.apply_mem j t
  have hxS : x ∈ S := (hS.1.2.2.1 x hxL).mem hxL
  have hpush : pushPoint f x = pushPoint (fun _ => 0) x := by rw [pushPoint, pushPoint, hf0 x hxL]
  set J := fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) x with hJ
  set T := deriv (L j) t with hT
  have hfT : fderiv ℝ f x T = 0 := Link.fderiv_deriv_eq_zero hf hf0 j t
  have hDf : ∀ u, fderiv ℝ (pushPoint f) x u = J u - fderiv ℝ f x u •
      (stereoInv x : EuclideanSpace ℝ (Fin 4)) := fun u => by
    rw [fderiv_pushPoint hf, hf0 x hxL, sub_zero, one_smul]
  have hD0 : ∀ u, fderiv ℝ (pushPoint fun _ => 0) x u = J u := fun u => by
    rw [fderiv_pushPoint h0]
    simp [hJ]
  have hJι : ∀ u, ⟪J u, (stereoInv x : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 := fun u =>
    (real_inner_comm _ _).trans (inner_stereoInv_fderiv x u)
  set M := fderiv ℝ φ 0 with hM
  -- the plane consists of vectors that point into one of the two surfaces
  have hcone : ∀ ξ, (∃ u ∈ posTangentConeAt F x, M ξ = fderiv ℝ (pushPoint f) x u) ∨
      ∃ u ∈ posTangentConeAt S x, M ξ = J u := by
    intro ξ
    have hξ : ξ ∈ posTangentConeAt
        {q | φ q ∈ pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S} (0 : ℝ × ℝ) := by
      rw [posTangentConeAt, tangentConeAt_of_mem_nhds hφC]
      exact mem_univ ξ
    have h1 := (hφ.differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt.mapsTo_posTangentConeAt (fun q hq => hq) hξ
    rw [hφ0] at h1
    refine (tangentConeAt_union_subset h1).imp (fun h2 => ?_) fun h2 => ?_
    · obtain ⟨u, hu, h3⟩ := exists_mem_posTangentConeAt_of_image hf hlt hxF h2
      exact ⟨u, hu, h3.symm⟩
    · rw [hpush] at h2
      obtain ⟨u, hu, h3⟩ := exists_mem_posTangentConeAt_of_image h0 (fun _ _ => one_pos) hxS h2
      exact ⟨u, hu, by rw [← h3, hD0]⟩
  -- so it is tangent to the sphere
  have hle : ∀ ξ, ⟪M ξ, (stereoInv x : EuclideanSpace ℝ (Fin 4))⟫_ℝ ≤ 0 := by
    intro ξ
    rcases hcone ξ with ⟨u, hu, h1⟩ | ⟨u, -, h1⟩
    · rw [h1, hDf, inner_sub_left, hJι, inner_smul_left, inner_stereoInv_self, zero_sub, mul_one,
        neg_nonpos]
      by_cases hnt : ∀ c : ℝ, u ≠ c • T
      · exact (hfd j t u hu hnt).le
      · push Not at hnt
        obtain ⟨c, rfl⟩ := hnt
        simp [hfT]
    · rw [h1, hJι]
  have htan : ∀ ξ, (∃ c : ℝ, M ξ = c • J T) ∨ ∃ u ∈ posTangentConeAt S x, M ξ = J u := by
    intro ξ
    refine (hcone ξ).imp_left fun h1 => ?_
    obtain ⟨u, hu, h1⟩ := h1
    by_cases hnt : ∀ c : ℝ, u ≠ c • T
    · have h2 := hle (-ξ)
      rw [map_neg, inner_neg_left, h1, hDf, inner_sub_left, hJι, inner_smul_left,
        inner_stereoInv_self, zero_sub, mul_one, neg_neg] at h2
      exact absurd (hfd j t u hu hnt) (not_lt.2 h2)
    · push Not at hnt
      obtain ⟨c, rfl⟩ := hnt
      exact ⟨c, by rw [h1, hDf, map_smul, map_smul, hfT, smul_zero, zero_smul, sub_zero]⟩
  have hline : ∀ ξ, ∃ c : ℝ, M ξ = c • J T := by
    intro ξ
    rcases htan ξ with h1 | ⟨u, hu, h1⟩
    · exact h1
    rcases htan (-ξ) with ⟨c, h2⟩ | ⟨u', hu', h2⟩
    · exact ⟨-c, by rw [neg_smul, ← h2, map_neg, neg_neg]⟩
    have hneg : u' = -u := by
      refine fderiv_pushPoint_injective (f := fun _ => 0) h0 one_pos (x := x) ?_
      rw [hD0, hD0, ← h2, map_neg, map_neg, h1]
    by_cases hnt : ∀ c : ℝ, u ≠ c • T
    · have hpos := fun (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ posTangentConeAt S (L j t))
        (hvT : ∀ c : ℝ, v ≠ c • deriv (L j) t) =>
        inner_cross_pos_of_edge hS.1.2.1 hS.1.2.2.1 hS.2.2.1 hS.2.2.2 hv hvT
      have h3 := hpos u hu hnt
      have h4 := hpos u' hu' fun c hc => hnt (-c) (by rw [neg_smul, ← hc, hneg, neg_neg])
      have h5 : cross T u' = -cross T u := by
        rw [hneg]
        ext i
        fin_cases i <;> simp [cross] <;> ring
      rw [h5, inner_neg_right] at h4
      linarith
    · push Not at hnt
      obtain ⟨c, rfl⟩ := hnt
      exact ⟨c, by rw [h1, map_smul]⟩
  obtain ⟨a, ha⟩ := hline (1, 0)
  obtain ⟨b, hb⟩ := hline (0, 1)
  simp only [ha, hb, det_eq_zero_of_smul, lt_self_iff_false, false_and, or_self] at hD

/-- Four vectors with nonzero determinant, as the values of two linear maps of the plane. -/
theorem eq_zero_of_det_ne_zero {M B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (h : (Matrix.of ![(M (1, 0)).ofLp, (M (0, 1)).ofLp, (B (1, 0)).ofLp, (B (0, 1)).ofLp]).det ≠ 0)
    {ξ η : ℝ × ℝ} (he : B ξ = M η) : ξ = 0 ∧ η = 0 := by
  have hlin : ∀ (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (ζ : ℝ × ℝ),
      A ζ = ζ.1 • A (1, 0) + ζ.2 • A (0, 1) := fun A ζ => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h1 := Matrix.eq_zero_of_vecMul_eq_zero h (v := ![-η.1, -η.2, ξ.1, ξ.2]) (by
    rw [hlin B, hlin M] at he
    ext i
    have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) he
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    linarith)
  have h2 := congrFun h1 0
  have h3 := congrFun h1 1
  have h4 := congrFun h1 2
  have h5 := congrFun h1 3
  simp at h2 h3 h4 h5
  exact ⟨Prod.ext h4 h5, Prod.ext h2 h3⟩

/-- Off the link the tangent vectors of the closed surface lie in a plane. -/
theorem exists_injective_forall_mem_span (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hlt : ∀ y ∈ F, f y < 1) {B : Set (EuclideanSpace ℝ (Fin 4))} (hB : IsClosed B)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ pushPoint f '' F) (hpB : p ∉ B) :
    ∃ M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4), Function.Injective M ∧
      ∀ y ∈ Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F ∪ B) p), ∃ ξ, M ξ = y := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨d, hd⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hx
  obtain ⟨hqd, hq0, hqp⟩ := d.coord_mem_dom hd hx
  refine ⟨(fderiv ℝ (pushPoint f) x).comp (fderiv ℝ d.param (d.coord x)),
    (fderiv_pushPoint_injective hf (hlt x hx)).comp (d.fderiv_param_injective hqd), fun y hy => ?_⟩
  have hle : Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F ∪ B) (pushPoint f x)) ≤
      LinearMap.range ((fderiv ℝ (pushPoint f) x).comp
        (fderiv ℝ d.param (d.coord x))).toLinearMap := by
    refine Submodule.span_le.2 fun z hz => ?_
    rcases tangentConeAt_union_subset hz with h | h
    · obtain ⟨u, hu, rfl⟩ := (mem_tangentConeAt_image_pushPoint_iff hf hlt hx).1 h
      rw [← hqp] at hu
      obtain ⟨ξ, rfl⟩ := (d.mem_tangentConeAt_iff hqd hq0).1 hu
      exact ⟨ξ, rfl⟩
    · exact absurd (hB.closure_eq ▸ mem_closure_of_nonempty_tangentConeAt ⟨z, h⟩) hpB
  exact hle hy

/-- At a transverse zero the derivative of a field carries no tangent vector other than zero to a
tangent vector. -/
theorem eq_zero_of_isLocalIndex {A : Set (EuclideanSpace ℝ (Fin 4))}
    {p : EuclideanSpace ℝ (Fin 4)} {M₀ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hM₀ : Function.Injective M₀) (hA : ∀ y ∈ Submodule.span ℝ (tangentConeAt ℝ A p), ∃ ξ, M₀ ξ = y)
    {w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hw : ContDiff ℝ ∞ w) {k : ℤ}
    (h : Link.IsEulerNumber.IsLocalIndex A w p k) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ Submodule.span ℝ (tangentConeAt ℝ A p))
    (hwu : fderiv ℝ w p u ∈ Submodule.span ℝ (tangentConeAt ℝ A p)) : u = 0 := by
  obtain ⟨φ, hφ, hφ0, hφA, hD⟩ := h
  have hφd := (hφ.differentiableAt one_ne_zero).hasFDerivAt
  set M := fderiv ℝ φ 0 with hM
  have hcomp : fderiv ℝ (w ∘ φ) 0 = (fderiv ℝ w p).comp M := by
    rw [← hφ0]
    exact ((hw.differentiable (by simp) _).hasFDerivAt.comp 0 hφd).fderiv
  have hdet : (Matrix.of ![(M (1, 0)).ofLp, (M (0, 1)).ofLp,
      ((fderiv ℝ w p).comp M (1, 0)).ofLp, ((fderiv ℝ w p).comp M (0, 1)).ofLp]).det ≠ 0 := by
    rw [← hcomp]
    rcases hD with h | h
    · exact h.1.ne'
    · exact h.1.ne
  have hinj : Function.Injective M := (injective_iff_map_eq_zero M).2 fun ξ hξ =>
    (eq_zero_of_det_ne_zero hdet (ξ := 0) (η := ξ) (by rw [map_zero, hξ])).2
  -- the plane of the parametrisation is the tangent plane
  have hle : LinearMap.range M.toLinearMap ≤ LinearMap.range M₀.toLinearMap := by
    rintro _ ⟨ξ, rfl⟩
    have hξ : ξ ∈ tangentConeAt ℝ {q | φ q ∈ A} (0 : ℝ × ℝ) := by
      rw [tangentConeAt_of_mem_nhds hφA]
      exact mem_univ ξ
    have h1 := hφd.hasFDerivWithinAt.mapsTo_tangent_cone hξ
    rw [hφ0] at h1
    exact hA _ (Submodule.subset_span (tangentConeAt_mono (image_subset_iff.2 fun q hq => hq) h1))
  have heq : LinearMap.range M.toLinearMap = LinearMap.range M₀.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hle
      ((LinearMap.finrank_range_of_inj hinj).trans (LinearMap.finrank_range_of_inj hM₀).symm)
  have hmem : ∀ y ∈ Submodule.span ℝ (tangentConeAt ℝ A p), ∃ ξ, M ξ = y := fun y hy => by
    have h1 : y ∈ LinearMap.range M.toLinearMap := heq ▸ hA y hy
    exact h1
  obtain ⟨ξ, rfl⟩ := hmem u hu
  obtain ⟨η, hη⟩ := hmem _ hwu
  rw [(eq_zero_of_det_ne_zero hdet (ξ := ξ) (η := η) hη.symm).1, map_zero]

/-- **The push-off meets the closed surface in the zeros of the field.**  Here the field is tangent
to the closed surface in finitely many points only, which are transverse zeros. -/
theorem eventually_inter_pushOff_eq (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hf01 : ∀ p ∈ F \ L.carrier, 0 < f p ∧ f p < 1)
    (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν) {C : Set (EuclideanSpace ℝ (Fin 4))}
    (hC : C = pushPoint f '' F ∪ pushPoint (fun _ => 0) '' S)
    {w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hw : ContDiff ℝ ∞ w)
    {Z : Set (EuclideanSpace ℝ (Fin 4))} {k : EuclideanSpace ℝ (Fin 4) → ℤ}
    (hT : ∀ p ∈ C, w p ∈ Submodule.span ℝ (tangentConeAt ℝ C p) → p ∈ Z)
    (hZ : ∀ p ∈ Z, w p = 0 ∧ Link.IsEulerNumber.IsLocalIndex C w p (k p)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), C ∩ (fun q => q + ε • w q) '' C = Z := by
  have h0 : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ) := contDiff_const
  have hF' : IsCompact (pushPoint f '' F) := hF.1.image (contDiff_pushPoint hf).continuous
  have hS' : IsCompact (pushPoint (fun _ => 0) '' S) :=
    hS.1.1.image (contDiff_pushPoint h0).continuous
  have hCc : IsCompact C := hC ▸ hF'.union hS'
  have hSs := isSpanningSurface_of_isOrientedSurface hS
  have hZC : ∀ p ∈ Z, p ∈ C := fun p hp => by
    obtain ⟨φ, -, hφ0, hφC, -⟩ := (hZ p hp).2
    exact hφ0 ▸ hφC.self_of_nhds
  have hsec : ∀ {l : Ultrafilter ℝ} {a b : ℝ → EuclideanSpace ℝ (Fin 4)} {c : ℝ → ℝ}
      {y p : EuclideanSpace ℝ (Fin 4)}, (∀ᶠ i in l, a i ∈ C) → (∀ᶠ i in l, b i ∈ C) →
      Tendsto a l (𝓝 p) → Tendsto b l (𝓝 p) → Tendsto (fun i => c i • (b i - a i)) l (𝓝 y) →
      y ∈ Submodule.span ℝ (tangentConeAt ℝ C p) := by
    subst hC
    exact fun ha hb => mem_span_tangentConeAt_of_tendsto_secant hF hSs hf hf0 hf01 hlt hfd ha hb
  by_contra hne
  -- points off the zeros that the push carries into the surface, for arbitrarily short pushes
  have hex : ∀ ε : ℝ, C ∩ (fun q => q + ε • w q) '' C ≠ Z →
      ∃ q, q ∈ C ∧ q ∉ Z ∧ q + ε • w q ∈ C := by
    intro ε hε
    by_contra hq
    push Not at hq
    refine hε (Subset.antisymm ?_ fun p hp => ⟨hZC p hp, p, hZC p hp, ?_⟩)
    · rintro _ ⟨h1, q, hqC, rfl⟩
      have hqZ : q ∈ Z := by_contra fun h => hq q hqC h h1
      simpa [(hZ q hqZ).1] using hqZ
    · simp [(hZ p hp).1]
  choose! q hqC hqZ hqw using hex
  have hfreq := frequently_iff_neBot.1 (not_eventually.1 hne)
  obtain ⟨l, hle⟩ := Ultrafilter.exists_le
    (𝓝[>] (0 : ℝ) ⊓ 𝓟 {ε | C ∩ (fun q => q + ε • w q) '' C ≠ Z})
  have hbad : ∀ᶠ ε : ℝ in l, C ∩ (fun q => q + ε • w q) '' C ≠ Z :=
    hle (mem_inf_of_right (mem_principal_self _))
  have hpos : ∀ᶠ ε : ℝ in l, 0 < ε := hle (mem_inf_of_left self_mem_nhdsWithin)
  have hε0 : Tendsto (fun ε : ℝ => ε) l (𝓝 0) :=
    (tendsto_id'.2 nhdsWithin_le_nhds).mono_left (hle.trans inf_le_left)
  obtain ⟨p, hpC, hp⟩ := hCc.ultrafilter_le_nhds' (l.map q) (hbad.mono hqC)
  have hqp : Tendsto q l (𝓝 p) := hp
  have hwq : Tendsto (fun ε => w (q ε)) l (𝓝 (w p)) := (hw.continuous.tendsto p).comp hqp
  have hbp : Tendsto (fun ε => q ε + ε • w (q ε)) l (𝓝 p) := by
    simpa using hqp.add (hε0.smul hwq)
  have hpZ : p ∈ Z := by
    refine hT p hpC (hsec (c := fun ε => ε⁻¹) (hbad.mono hqC) (hbad.mono hqw) hqp hbp
      (hwq.congr' ?_))
    filter_upwards [hpos] with ε hε
    rw [add_sub_cancel_left, inv_smul_smul₀ hε.ne']
  obtain ⟨hwp, hidx⟩ := hZ p hpZ
  -- the direction from the zero to these points
  have hr : ∀ᶠ ε in l, ‖q ε - p‖ ≠ 0 := hbad.mono fun ε hε h =>
    hqZ ε hε (by rwa [sub_eq_zero.1 (norm_eq_zero.1 h)])
  obtain ⟨u, hu1, hu⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).ultrafilter_le_nhds'
    (l.map fun ε => ‖q ε - p‖⁻¹ • (q ε - p)) (hr.mono fun ε hε => by
      simp [norm_smul, hε])
  have hu' : Tendsto (fun ε => ‖q ε - p‖⁻¹ • (q ε - p)) l (𝓝 u) := hu
  have huT := hsec (a := fun _ => p) (Eventually.of_forall fun _ => hpC) (hbad.mono hqC)
    tendsto_const_nhds hqp hu'
  have hwu := tendsto_smul_sub_of_hasStrictFDerivAt (hw.contDiffAt.hasStrictFDerivAt (by simp))
    tendsto_const_nhds hqp hu'
  have hwuT := hsec (c := fun ε => ‖q ε - p‖⁻¹ * ε⁻¹) (hbad.mono hqC) (hbad.mono hqw) hqp hbp
    (hwu.congr' (by
      filter_upwards [hpos] with ε hε
      rw [add_sub_cancel_left, mul_smul, inv_smul_smul₀ hε.ne', hwp, sub_zero]))
  have hplane : ∃ M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4), Function.Injective M ∧
      ∀ y ∈ Submodule.span ℝ (tangentConeAt ℝ C p), ∃ ξ, M ξ = y := by
    subst hC
    have hoff := ne_link_of_isLocalIndex hF hf hf0 hlt hfd hS hidx
    have hnot : p ∈ pushPoint f '' F → p ∉ pushPoint (fun _ => 0) '' S := by
      rintro h1 ⟨x, -, rfl⟩
      obtain ⟨j, t, h2⟩ := exists_eq_link_of_norm_eq_one hf01 hlt h1
        (by rw [norm_pushPoint one_pos, sub_zero])
      exact hoff j t h2
    rcases hpC with h1 | h1
    · exact exists_injective_forall_mem_span hF hf hlt hS'.isClosed h1 (hnot h1)
    · rw [union_comm]
      exact exists_injective_forall_mem_span hSs h0 (fun _ _ => one_pos) hF'.isClosed h1
        fun h2 => hnot h2 h1
  obtain ⟨M, hM, hMC⟩ := hplane
  rw [eq_zero_of_isLocalIndex hM hMC hw hidx huT hwuT] at hu1
  simp at hu1

end Checks.SelfIntersection
