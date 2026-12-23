/-
Tests for knot cobordisms in the 3-sphere times an interval.
-/
import Canon.Knot.SphereCobordism
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Cobordism.LinkedTorus
import Canon.Lemmas.Knot.DippedAnnulus
import Canon.Lemmas.Knot.SphereCobordismHeight
import Canon.Lemmas.Knot.SphereCobordismNoCritical
import Canon.Lemmas.Knot.SphereCobordismOfLink
import Canon.Lemmas.Knot.SphereConcordanceSurface
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeGenus
import Canon.Surface.Basic.Sanity
import Canon.Knot.Stereographic
import Canon.Lemmas.Knot.Stereographic

/-!
# Tests for knot cobordisms in the 3-sphere times an interval

* Every concordance gives a knot cobordism of genus `0`; its height is Morse and its maxima are
  those of the height of the concordance.  So every knot has a product cobordism, without maxima.
* The product over a knot, read from the knot to its reverse, is no cobordism.
* A dipped annulus between two round circles is a cobordism with a Morse height, a maximum and a
  minimum; a product run through a degenerate dip has no Morse height.
* A Morse height has finitely many critical points, all strictly between the heights `0` and `1`.
* Morse functions other than the height: an increasing affine function of it is one, the height
  read downwards and constants are none.
* A link cobordism of knots in `ℝ³` gives a knot cobordism in the sphere; the cylinder over a
  circle with a torus far from it has no genus.
* Tangent vectors of the surface are tangent to the sphere times the line.
* The surface is connected and compact when it has a genus, and the genus is unique; a cylinder
  with a handle has genus `1`.  A cobordism without critical points has genus `0`.
-/

namespace Knot.SphereCobordismTest

open scoped Manifold ContDiff Topology
open Set Filter Metric

variable {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}

/-- The cobordism swept by a concordance. -/
noncomputable def ofConcordance (h : IsConcordance K₀ K₁ F) : SphereCobordism K₀ K₁ where
  carrier := range (coeSphereMap F)
  coframe := annulusCoframe (coeSphereMap F)
  norm_eq_one' _ hp := norm_of_mem_range_coeSphereMap hp
  exists_chart' _ hp := h.coeSphere.exists_isPositiveChart hp
  isCompact' := h.coeSphere.isCompact_slab
  bottom' := by
    obtain ⟨ε, hε, hb, -⟩ := h.coeSphere.exists_surface_ends
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, (hb t ht).2⟩⟩
    rw [← Link.carrier_coeSphere]
    exact (hb t ht).1 x
  top' := by
    obtain ⟨ε, hε, -, ht'⟩ := h.coeSphere.exists_surface_ends
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, (ht' t ht).2⟩⟩
    rw [← Link.carrier_coeSphere]
    exact (ht' t ht).1 x

theorem surface_ofConcordance (h : IsConcordance K₀ K₁ F) :
    (ofConcordance h).surface = range (coeSphereMap F) ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := rfl

/-- Example. The cobordism of a concordance has genus `0`. -/
theorem hasGenus_ofConcordance (h : IsConcordance K₀ K₁ F) : (ofConcordance h).HasGenus 0 := by
  obtain ⟨e⟩ := h.coeSphere.nonempty_homeomorph_slab
  exact Surface.isOfType_cylinder.of_homeomorph e

/-- Property. The height of the cobordism of a concordance is Morse when the height of the
concordance has only non-degenerate critical points. -/
theorem isMorse_ofConcordance (h : IsConcordance K₀ K₁ F)
    (hnd : ∀ r, fderiv ℝ (fun p => (F p).2) r = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) r)) :
    (ofConcordance h).IsMorse := by
  refine (SphereCobordism.isMorse_iff _).2 fun V φ hφ q hq hcrit => ?_
  refine h.coeSphere.injective_fderiv_fderiv_snd_comp hnd
    (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)) ?_ (hφ.injective_fderiv hq) hcrit
  filter_upwards [hφ.isOpen.mem_nhds hq] with x hx
  exact hφ.mapsTo hx

/-- Property. The maxima of the cobordism of a concordance are the images of the interior local
maxima of its height. -/
theorem maxima_ofConcordance (h : IsConcordance K₀ K₁ F) :
    (ofConcordance h).maxima = coeSphereMap F ''
      {r | 0 < (F r).2 ∧ (F r).2 < 1 ∧ IsLocalMax (fun p => (F p).2) r} := by
  ext p
  constructor
  · rintro ⟨⟨r, rfl⟩, h0, h1, hmax⟩
    exact ⟨r, ⟨h0, h1, (h.coeSphere.isLocalMaxOn_snd_range_iff r).1 hmax⟩, rfl⟩
  · rintro ⟨r, ⟨h0, h1, hmax⟩, rfl⟩
    exact ⟨⟨r, rfl⟩, h0, h1, (h.coeSphere.isLocalMaxOn_snd_range_iff r).2 hmax⟩

/-- Property. The height of a product annulus has no critical point. -/
theorem fderiv_snd_product_ne_zero (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (r : ℝ × ℝ) : fderiv ℝ (fun p : ℝ × ℝ => (((K 0 p.1, p.2) : _ × ℝ)).2) r ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))
  rw [show fderiv ℝ (fun p : ℝ × ℝ => (((K 0 p.1, p.2) : _ × ℝ)).2) r =
    ContinuousLinearMap.snd ℝ ℝ ℝ from hasFDerivAt_snd.fderiv] at h'
  simp at h'

/-- Example. Every knot has a cobordism to itself with carrier the cylinder over it, of genus
`0`, with Morse height and no maximum. -/
theorem exists_product (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ S : SphereCobordism K K, S.carrier = {p | p.1 ∈ Subtype.val '' K.carrier} ∧
      S.HasGenus 0 ∧ S.IsMorse ∧ S.maxima = ∅ := by
  refine ⟨ofConcordance (isConcordance_cylinder K), range_coeSphereMap_product K,
    hasGenus_ofConcordance _,
    isMorse_ofConcordance _ fun r hr => absurd hr (fderiv_snd_product_ne_zero K r), ?_⟩
  rw [maxima_ofConcordance, image_eq_empty, eq_empty_iff_forall_notMem]
  exact fun r hr => fderiv_snd_product_ne_zero K r hr.2.2.fderiv_eq_zero

/-- Non-example. The cylinder over a knot is no cobordism from the knot to its reverse: the two
ends would orient it in opposite ways. -/
theorem carrier_ne_product_reverse (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (S : SphereCobordism K K.reverse) :
    S.carrier ≠ {p | p.1 ∈ Subtype.val '' K.carrier} := by
  intro hS
  set k := K.coeSphere with hk
  set v := deriv (k 0) 0 with hv_def
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun q => (k 0 q.1, q.2) with hΦ
  have hvv : 0 < ‖v‖ ^ 2 := by
    have := k.deriv_ne_zero 0 0
    positivity
  have hΦS : ∀ q, Φ q ∈ S.carrier := fun q => by
    rw [hS]
    exact ⟨K 0 q.1, mem_iUnion.2 ⟨0, q.1, rfl⟩, rfl⟩
  set W : ℝ → ℝ := fun t => wedge (S.coframe (Φ (0, t))) (0, 1) (v, 0) with hW
  -- the sign of the coframe on (upward vector, velocity) is locally constant along the line
  have hloc : ∀ t₀, ∀ᶠ t in 𝓝 t₀, (0 < W t ↔ 0 < W t₀) := by
    intro t₀
    obtain ⟨V, ξ, hξ, r₀, hr₀, hξr⟩ := S.exists_chart' _ (hΦS (0, t₀))
    set ab : ((EuclideanSpace ℝ (Fin 4) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 4) × ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.snd ℝ _ ℝ, (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ _ ℝ)) with hab
    set g : ℝ × ℝ → ℝ := fun r =>
      wedge ab (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) with hg
    have habv : wedge ab (0, 1) (v, 0) = ‖v‖ ^ 2 := by simp [wedge, hab]
    -- both pairs of forms are compared through the chart
    have hrel : ∀ t, ∀ r ∈ V, ξ r = Φ (0, t) → ∃ m : ℝ,
        W t = m * wedge (S.coframe (ξ r)) (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) ∧
          ‖v‖ ^ 2 = m * g r := by
      intro t r hr he
      have hd : DifferentiableAt ℝ (Φ ∘ Prod.swap) ((t, 0) : ℝ × ℝ) :=
        (((k.contDiff_cylinderMap 0).comp (contDiff_snd.prodMk contDiff_fst)).differentiable
          (by simp)) _
      obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (Φ := Φ ∘ Prod.swap) (q := (t, 0)) hd
        (Eventually.of_forall fun x => hΦS _) hr he.symm
      have hf : ∀ a b : ℝ, fderiv ℝ (Φ ∘ Prod.swap) ((t, 0) : ℝ × ℝ) (a, b) =
          fderiv ℝ Φ (0, t) (b, a) := by
        intro a b
        have hs : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (t, 0) :=
          hasFDerivAt_snd.prodMk hasFDerivAt_fst
        have hc := ((k.contDiff_cylinderMap 0).differentiable (by simp)
          ((0 : ℝ), t)).hasFDerivAt.comp ((t, 0) : ℝ × ℝ) hs
        rw [show fderiv ℝ (Φ ∘ Prod.swap) ((t, 0) : ℝ × ℝ) = _ from hc.fderiv]
        rfl
      have f1 : fderiv ℝ (Φ ∘ Prod.swap) ((t, 0) : ℝ × ℝ) (1, 0) = (0, 1) := by
        rw [hf]
        exact k.fderiv_cylinderMap_snd 0 _
      have f2 : fderiv ℝ (Φ ∘ Prod.swap) ((t, 0) : ℝ × ℝ) (0, 1) = (v, 0) := by
        rw [hf]
        exact k.fderiv_cylinderMap_fst 0 _
      have hm1 := hm (S.coframe (ξ r))
      have hm2 := hm ab
      rw [f1, f2] at hm1 hm2
      rw [habv] at hm2
      refine ⟨m, ?_, hm2⟩
      rw [← hm1, he]
    have hgc : ContinuousAt g r₀ := by
      have h1 : ContinuousAt (fderiv ℝ ξ) r₀ :=
        (hξ.contDiffOn.contDiffAt (hξ.isOpen.mem_nhds hr₀)).continuousAt_fderiv (by simp)
      simp only [hg, wedge]
      fun_prop
    obtain ⟨m₀, hm₀, hm₀'⟩ := hrel t₀ r₀ hr₀ hξr
    have hg0 : g r₀ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hm₀'
      exact hvv.ne' hm₀'
    have hev : ∀ᶠ r in 𝓝 r₀, 0 < g r * g r₀ :=
      (hgc.mul continuousAt_const).eventually (isOpen_Ioi.mem_nhds (mul_self_pos.2 hg0))
    obtain ⟨N, hN, hNo, hrN⟩ := _root_.eventually_nhds_iff.1
      (hev.and (hξ.isOpen.mem_nhds hr₀))
    obtain ⟨U, hU, hUeq⟩ := hξ.exists_isOpen_image (fun r hr => (hN r hr).2) hNo
    have hΦU : Φ (0, t₀) ∈ U := by
      have hin : ξ r₀ ∈ ξ '' N := ⟨r₀, hrN, rfl⟩
      rw [hUeq, hξr] at hin
      exact hin.2
    have hcont : Continuous fun t : ℝ => Φ (0, t) :=
      (k.contDiff_cylinderMap 0).continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hΦU)] with t ht
    have hin : Φ (0, t) ∈ ξ '' N := by
      rw [hUeq]
      exact ⟨hΦS _, ht⟩
    obtain ⟨r, hr, he⟩ := hin
    obtain ⟨hgg, hrV⟩ := hN r hr
    obtain ⟨m, hm, hm'⟩ := hrel t r hrV he
    have hgg' : 0 < g r * g r₀ := hgg
    have hs : ∀ m c x : ℝ, 0 < c → ‖v‖ ^ 2 = m * x → (0 < m * c ↔ 0 < x) := fun m c x hc he => by
      constructor
      · intro hp
        exact pos_of_mul_pos_right (he ▸ hvv) (pos_of_mul_pos_left hp hc.le).le
      · intro hp
        exact mul_pos (pos_of_mul_pos_left (he ▸ hvv) hp.le) hc
    rw [hm, hm₀, hs m _ _ (hξ.wedge_pos hrV) hm', hs m₀ _ _ (hξ.wedge_pos hr₀) hm₀']
    constructor
    · exact fun hp => pos_of_mul_pos_right hgg' hp.le
    · exact fun hp => pos_of_mul_pos_left hgg' hp.le
  have hclopen : IsClopen {t | 0 < W t} := by
    refine ⟨⟨isOpen_iff_eventually.2 fun t ht => ?_⟩, isOpen_iff_eventually.2 fun t ht => ?_⟩
    · filter_upwards [hloc t] with s hs
      exact fun hp => ht (hs.1 hp)
    · filter_upwards [hloc t] with s hs
      exact hs.2 ht
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht'⟩ := S.top'
  have hneg : (-1 : ℝ) ∈ {t | 0 < W t} := (hb (-1) (by linarith)).2 0
  rcases isClopen_iff.1 hclopen with h | h
  · rw [h] at hneg
    exact hneg
  · have hp : (2 : ℝ) ∈ {t | 0 < W t} := by rw [h]; trivial
    have hn := (ht' 2 (by linarith)).2 0
    rw [show (fun r => (K.reverse 0 r : EuclideanSpace ℝ (Fin 4))) = K.reverse.coeSphere 0 from rfl,
      Link.deriv_coeSphere_reverse, neg_zero] at hn
    have e : (K.reverse 0 0 : EuclideanSpace ℝ (Fin 4)) = k 0 0 := by
      show (K 0 (-0) : EuclideanSpace ℝ (Fin 4)) = K 0 0
      rw [neg_zero]
    rw [e] at hn
    have hp' : 0 < wedge (S.coframe (k 0 0, 2)) (0, 1) (v, 0) := hp
    have hlin : wedge (S.coframe (k 0 0, 2)) (0, 1) (-v, 0) =
        -wedge (S.coframe (k 0 0, 2)) (0, 1) (v, 0) := by
      rw [show ((-v, (0 : ℝ)) : EuclideanSpace ℝ (Fin 4) × ℝ) = -(v, 0) from by simp]
      simp only [wedge, map_neg]
      ring
    rw [hlin] at hn
    linarith

/-- Property. The surface meets the height `0` in the first knot and the height `1` in the
second one. -/
theorem surface_ends (S : SphereCobordism K₀ K₁) (x : EuclideanSpace ℝ (Fin 4)) :
    ((x, (0 : ℝ)) ∈ S.surface ↔ x ∈ Subtype.val '' K₀.carrier) ∧
      ((x, (1 : ℝ)) ∈ S.surface ↔ x ∈ Subtype.val '' K₁.carrier) := by
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  constructor
  · rw [← (hb 0 hε₀).1 x]
    exact ⟨fun h => h.1, fun h => ⟨h, le_rfl, zero_le_one⟩⟩
  · rw [← (ht 1 (by linarith)).1 x]
    exact ⟨fun h => h.1, fun h => ⟨h, zero_le_one, le_rfl⟩⟩

/-- Property. The surface is compact. -/
theorem isCompact_surface (S : SphereCobordism K₀ K₁) : IsCompact S.surface := S.isCompact'

/-- Property. No point of the surface is isolated in it. -/
theorem carrier_not_isolated (S : SphereCobordism K₀ K₁)
    (p : EuclideanSpace ℝ (Fin 4) × ℝ) (hp : p ∈ S.carrier) :
    p ∈ closure (S.carrier \ {p}) := by
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
  have hc : ContinuousAt φ q :=
    (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)).continuousAt
  have hl : Tendsto (fun t : ℝ => q + t • ((1 : ℝ), (0 : ℝ))) (𝓝[≠] 0) (𝓝 q) := by
    have h0 := ((show Continuous fun t : ℝ => q + t • ((1 : ℝ), (0 : ℝ)) by fun_prop).tendsto 0)
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto (hc.tendsto.comp hl) ?_
  filter_upwards [hl.eventually (hφ.isOpen.mem_nhds hq), self_mem_nhdsWithin] with t htV ht0
  refine ⟨hφ.mapsTo htV, fun he => ht0 ?_⟩
  have := congrArg Prod.fst (hφ.injOn htV hq he)
  simpa using this

/-- Property. The surface is tangent to the sphere times the line: the spatial part of a tangent
vector at `(x, t)` is orthogonal to `x`. -/
theorem inner_fderiv_chart_eq_zero (S : SphereCobordism K₀ K₁) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ} (hφ : IsPositiveChart S.carrier S.coframe V φ)
    {q : ℝ × ℝ} (hq : q ∈ V) (v : ℝ × ℝ) :
    inner ℝ (φ q).1 (fderiv ℝ φ q v).1 = 0 := by
  have hsq := ((hφ.differentiableAt hq).hasFDerivAt.fst).norm_sq
  have hconst : (fun r => ‖(φ r).1‖ ^ 2) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    filter_upwards [hφ.isOpen.mem_nhds hq] with r hr
    rw [S.norm_eq_one' _ (hφ.mapsTo hr), one_pow]
  have h0 := DFunLike.congr_fun
    (hsq.unique ((hasFDerivAt_const (1 : ℝ) q).congr_of_eventuallyEq hconst)) v
  simpa [two_smul] using h0

/-- Property. A cobordism with a genus is connected, and the genus is unique. -/
theorem hasGenus_connected_unique {S : SphereCobordism K₀ K₁} {g : ℕ} (h : S.HasGenus g) :
    ConnectedSpace S.surface ∧ ∀ g', S.HasGenus g' → g' = g :=
  ⟨Surface.BasicSanity.connectedSpace_of_isOfType h, fun _ h' => h'.genus_unique h⟩

/-- Value. The product cobordism has no genus but `0`. -/
theorem exists_not_hasGenus (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ S : SphereCobordism K K, ∀ g, S.HasGenus g ↔ g = 0 := by
  obtain ⟨S, -, h0, -, -⟩ := exists_product K
  exact ⟨S, fun g => ⟨fun hg => hg.genus_unique h0, fun hg => hg ▸ h0⟩⟩

/-- Property. A critical point of the height of a concordance has height strictly between `0`
and `1`. -/
theorem snd_mem_of_critical (h : IsConcordance K₀ K₁ F) {r : ℝ × ℝ}
    (hr : fderiv ℝ (fun p => (F p).2) r = 0) : 0 < (F r).2 ∧ (F r).2 < 1 := by
  have hm := h.coeSphere.isAnnulusHeight.snd_mem_Ioo_of_fderiv_eq_zero hr
  exact h.2.2.2.2.1 r.1 r.2 hm.1 hm.2

/-- Property. At a local maximum the second derivative of a function of the plane is nowhere
positive. -/
theorem second_deriv_nonpos {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : ContDiffAt ℝ ∞ g p)
    (hmax : IsLocalMax g p) (e : ℝ × ℝ) : fderiv ℝ (fderiv ℝ g) p e e ≤ 0 := by
  by_contra hcon
  set f : ℝ → ℝ := fun t => g (p + t • e) with hf
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  have hlim : Tendsto (fun t : ℝ => p + t • e) (𝓝 0) (𝓝 p) := by
    have := (show Continuous fun t : ℝ => p + t • e by fun_prop).tendsto 0
    rwa [zero_smul, add_zero] at this
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (fderiv ℝ g (p + t • e) e) t := by
    have hev : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ g y :=
      ((hg.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun y hy =>
        hy.differentiableAt one_ne_zero
    filter_upwards [hlim.eventually hev] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hline t)
  have h2 : deriv (deriv f) 0 = fderiv ℝ (fderiv ℝ g) p e e := by
    have hd1 : deriv f =ᶠ[𝓝 0] fun t => fderiv ℝ g (p + t • e) e := h1.mono fun t ht => ht.deriv
    rw [hd1.deriv_eq]
    have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) (p + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        one_ne_zero).hasFDerivAt
    have h3 := (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ g) (f := fun t : ℝ => p + t • e)
      (0 : ℝ) hD (hline 0)).clm_apply (hasDerivAt_const (0 : ℝ) e)
    rw [map_zero, add_zero] at h3
    exact h3.deriv
  have hfmax : IsLocalMax f 0 := by
    filter_upwards [hlim.eventually hmax] with t ht
    simpa [hf] using ht
  have := DippedAnnulus.deriv_deriv_neg_of_isLocalMax h1.self_of_nhds.continuousAt hfmax
    (by linarith)
  linarith

/-- Property. A non-degenerate minimum of a smooth function of the plane is no local maximum. -/
theorem not_isLocalMax_of_isMinAt {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (hp : IsMinAt g p) : ¬ IsLocalMax g p := fun hmax =>
  absurd (hp.2 (1, 0) (by simp)) (not_lt.2 (second_deriv_nonpos hg.contDiffAt hmax (1, 0)))

/-- Property. An interior local maximum of the height of a concordance is a maximum of its
cobordism. -/
theorem exists_maximum_of_isMaxAt (h : IsConcordance K₀ K₁ F) {r : ℝ × ℝ}
    (hr : IsMaxAt (fun p => (F p).2) r) (hloc : IsLocalMax (fun p => (F p).2) r) :
    coeSphereMap F r ∈ (ofConcordance h).maxima := by
  rw [maxima_ofConcordance]
  have hm := snd_mem_of_critical h hr.1
  exact ⟨r, ⟨hm.1, hm.2, hloc⟩, rfl⟩

/-- Property. A point where the height has a minimum with positive second derivative is no
maximum. -/
theorem notMem_maxima_of_isMinAt (h : IsConcordance K₀ K₁ F) {r : ℝ × ℝ}
    (hr : IsMinAt (fun p => (F p).2) r) : coeSphereMap F r ∉ (ofConcordance h).maxima := by
  rintro ⟨-, -, -, hmax⟩
  exact not_isLocalMax_of_isMinAt (contDiff_snd.comp (isConcordance_iff_fderiv.1 h.coeSphere).1)
    hr ((h.coeSphere.isLocalMaxOn_snd_range_iff r).1 hmax)

/-- Example. The dipped annulus gives a cobordism of genus `0` between two knots, with a Morse
height, at least one maximum, and a point of the interior that is a minimum and not a maximum. -/
theorem exists_morse_with_maximum :
    ∃ S : SphereCobordism unknot.toSphere DippedAnnulus.wideUnknot.toSphere,
      S.HasGenus 0 ∧ S.IsMorse ∧ S.maxima.Nonempty ∧
        ∃ p ∈ S.carrier, 0 < p.2 ∧ p.2 < 1 ∧ p ∉ S.maxima := by
  obtain ⟨a, ha, hreg⟩ := DippedAnnulus.exists_depth
  have h : IsConcordance unknot.toSphere DippedAnnulus.wideUnknot.toSphere
      (Prod.map stereoInv id ∘ DippedAnnulus.annulus a 0 1) :=
    (DippedAnnulus.isConcordance ⟨by linarith [ha.1], ha.2.le⟩ (by norm_num)).map
      contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective
  obtain ⟨q, hq, hqloc⟩ := DippedAnnulus.exists_isMaxAt ha hreg
  obtain ⟨p, hp, -⟩ := DippedAnnulus.exists_isMinAt ha hreg
  refine ⟨ofConcordance h, hasGenus_ofConcordance h,
    isMorse_ofConcordance h fun r hr => DippedAnnulus.nondegenerate ha hreg (Or.inl ⟨rfl, rfl⟩) hr,
    ⟨_, exists_maximum_of_isMaxAt h hq hqloc⟩, _, ⟨p, rfl⟩, ?_, ?_,
    notMem_maxima_of_isMinAt h hp⟩
  · exact (snd_mem_of_critical h hp.1).1
  · exact (snd_mem_of_critical h hp.1).2

/-- Property. Any cobordism whose carrier is the cylinder over the knot has genus `0`, Morse
height and no maximum, whatever forms present its orientation. -/
theorem product_properties {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (S : SphereCobordism K K') (hS : S.carrier = {p | p.1 ∈ Subtype.val '' K.carrier}) :
    S.HasGenus 0 ∧ S.IsMorse ∧ S.maxima = ∅ := by
  have h := isConcordance_cylinder K
  have hr : range (coeSphereMap fun p => (K 0 p.1, p.2)) = S.carrier := by
    rw [hS, range_coeSphereMap_product]
  have hsurf : S.surface = (ofConcordance h).surface := by
    show S.carrier ∩ _ = range _ ∩ _
    rw [← hr]
  refine ⟨?_, ?_, ?_⟩
  · unfold SphereCobordism.HasGenus
    rw [hsurf]
    exact hasGenus_ofConcordance h
  · refine S.isMorse_iff.2 fun V φ hφ q hq hcrit => ?_
    refine h.coeSphere.injective_fderiv_fderiv_snd_comp
      (fun r hr' => absurd hr' (fderiv_snd_product_ne_zero K r))
      (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)) ?_ (hφ.injective_fderiv hq) hcrit
    rw [hr]
    filter_upwards [hφ.isOpen.mem_nhds hq] with x hx
    exact hφ.mapsTo hx
  · have hmax : S.maxima = (ofConcordance h).maxima := by
      show {p ∈ S.carrier | _} = {p ∈ range _ | _}
      rw [← hr]
      rfl
    rw [hmax, maxima_ofConcordance, image_eq_empty, eq_empty_iff_forall_notMem]
    exact fun r hr' => fderiv_snd_product_ne_zero K r hr'.2.2.fderiv_eq_zero

/-- Property. At a maximum the height is critical in every chart and its second derivative is
nowhere positive. -/
theorem maxima_critical (S : SphereCobordism K₀ K₁) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V)
    (hp : φ q ∈ S.maxima) :
    fderiv ℝ (fun r => (φ r).2) q = 0 ∧
      ∀ v, fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v ≤ 0 := by
  obtain ⟨-, -, -, hmax⟩ := hp
  have hc : ContDiffAt ℝ ∞ φ q := hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)
  have ht : Tendsto φ (𝓝 q) (𝓝[S.carrier] (φ q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt, ?_⟩
    filter_upwards [hφ.isOpen.mem_nhds hq] with x hx
    exact hφ.mapsTo hx
  have hloc : IsLocalMax (fun r => (φ r).2) q := ht.eventually hmax
  exact ⟨hloc.fderiv_eq_zero, fun v => second_deriv_nonpos (contDiffAt_snd.comp q hc) hloc v⟩

/-- Property. A smooth function of the plane has a local maximum at a critical point at which its
second derivative is negative definite. -/
theorem isLocalMax_of_second_deriv_neg {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hg : ContDiffAt ℝ ∞ g p)
    (h0 : fderiv ℝ g p = 0) (hneg : ∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ g) p v v < 0) :
    IsLocalMax g p := by
  set B : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ g)
  have hB : ContinuousAt B p :=
    ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
      (by simp)).continuousAt
  obtain ⟨e, he, hmax⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).exists_isMaxOn
    ⟨((1 : ℝ), (0 : ℝ)), by simp [Prod.norm_def]⟩
    (f := fun v => B p v v)
    ((B p).continuous.clm_apply continuous_id).continuousOn
  have he1 : ‖e‖ = 1 := by simpa using he
  have he0 : B p e e < 0 := hneg e (norm_pos_iff.1 (by rw [he1]; norm_num))
  have hclose : ∀ᶠ x in 𝓝 p, dist (B x) (B p) < -(B p e e) :=
    Metric.tendsto_nhds.1 hB.tendsto _ (neg_pos.2 he0)
  have hdiff : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 g x :=
    (hg.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hclose.and hdiff)
  have hnonpos : ∀ x ∈ ball p r, ∀ v, B x v v ≤ 0 := fun x hx v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    set u : ℝ × ℝ := ‖v‖⁻¹ • v with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hp : B p u u ≤ B p e e := hmax (show u ∈ sphere (0 : ℝ × ℝ) 1 by simpa using hu1)
    have hd : (B x - B p) u u ≤ dist (B x) (B p) := by
      refine (le_abs_self _).trans ?_
      rw [dist_eq_norm_sub (B x) (B p), ← Real.norm_eq_abs]
      simpa [hu1] using ((B x - B p).le_opNorm₂ u u)
    have hneg' : B x u u < 0 := by
      simp only [sub_apply] at hd
      linarith [(hball x hx).1]
    have hvu : v = ‖v‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hmul : B x v v = ‖v‖ * (‖v‖ * B x u u) := by
      conv_lhs => rw [hvu]
      simp
    rw [hmul]
    exact mul_nonpos_of_nonneg_of_nonpos hn.le
      (mul_nonpos_of_nonneg_of_nonpos hn.le hneg'.le)
  refine eventually_of_mem (ball_mem_nhds p hr) fun y hy => ?_
  set v := y - p with hv
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ ball p r := fun t ht =>
    (convex_ball p r).add_smul_mem (mem_ball_self hr) (by simpa [hv] using hy) ht
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => g (p + t • v)) (fderiv ℝ g (p + t • v) v) t := fun t ht =>
    ((hball _ (hseg t ht)).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => fderiv ℝ g (p + t • v) v) (B (p + t • v) v v) t := fun t ht => by
    have h := (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ g) (f := fun t : ℝ => p + t • v) t
      (((hball _ (hseg t ht)).2.fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).hasFDerivAt (hline t)).clm_apply (hasDerivAt_const t v)
    simpa [Function.comp_def] using h
  have hslope : AntitoneOn (fun t => fderiv ℝ g (p + t • v) v) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht => (h2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h2 t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hnonpos _ (hseg t (interior_subset ht)) v)
  have hval : AntitoneOn (fun t => g (p + t • v)) (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t (interior_subset ht)).hasDerivWithinAt) fun t ht => by
        have h := hslope ⟨le_rfl, zero_le_one⟩ (interior_subset ht) (interior_subset ht).1
        simpa [h0] using h
  simpa [hv] using hval ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

/-- Property. For a Morse height the maxima are exactly the critical points of index `2`: those at
which the second derivative is negative definite. -/
theorem mem_maxima_iff_of_isMorse (S : SphereCobordism K₀ K₁) (hS : S.IsMorse) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V) :
    φ q ∈ S.maxima ↔ fderiv ℝ (fun r => (φ r).2) q = 0 ∧
      ∀ v, v ≠ 0 → fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v < 0 := by
  have hc : ContDiffAt ℝ ∞ (fun r => (φ r).2) q :=
    contDiffAt_snd.comp q (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq))
  refine ⟨fun hp => ?_, fun ⟨h0, hneg⟩ => ?_⟩
  · obtain ⟨h0, hle⟩ := maxima_critical S hφ hq hp
    refine ⟨h0, fun v hv => lt_of_le_of_ne (hle v) fun hz => ?_⟩
    have hsym : IsSymmSndFDerivAt ℝ (fun r => (φ r).2) q :=
      hc.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)
    obtain ⟨-, w, hw⟩ := exists_neg_exists_pos_of_apply_self_eq_zero (fun v w => hsym v w)
      ((S.isMorse_iff.1 hS) V φ hφ q hq h0) hv hz
    exact absurd (hle w) (not_le.2 hw)
  · obtain ⟨hl, hu⟩ := S.snd_mem_Ioo_of_fderiv_eq_zero hφ hq h0
    refine ⟨hφ.mapsTo hq, hl, hu, ?_⟩
    obtain ⟨W, hW, hWo, hqW⟩ := _root_.eventually_nhds_iff.1 (isLocalMax_of_second_deriv_neg hc h0 hneg)
    obtain ⟨U, hUo, hU⟩ := hφ.2.2.2.1 (V ∩ W) inter_subset_left (hφ.isOpen.inter hWo)
    have hqU : φ q ∈ S.carrier ∩ U := hU ▸ mem_image_of_mem φ ⟨hq, hqW⟩
    refine eventually_nhdsWithin_iff.2 (eventually_of_mem (hUo.mem_nhds hqU.2) fun x hx hxS => ?_)
    obtain ⟨r, hr, rfl⟩ : x ∈ φ '' (V ∩ W) := hU ▸ ⟨hxS, hx⟩
    exact hW r hr.2

/-- Non-example. A dip that does not depend on the angle makes a cobordism whose height is not
Morse: its critical points form circles. -/
theorem exists_not_isMorse :
    ∃ S : SphereCobordism unknot.toSphere DippedAnnulus.wideUnknot.toSphere, ¬ S.IsMorse := by
  obtain ⟨a, ha, -⟩ := DippedAnnulus.exists_depth
  have h : IsConcordance unknot.toSphere DippedAnnulus.wideUnknot.toSphere
      (Prod.map stereoInv id ∘ DippedAnnulus.annulus a 1 0) :=
    (DippedAnnulus.isConcordance ⟨by linarith [ha.1], ha.2.le⟩ (by norm_num)).map
      contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective
  refine ⟨ofConcordance h, fun hM => ?_⟩
  -- the profile has a critical value
  set f : ℝ → ℝ := fun v => v + a * DippedAnnulus.bump v * 1 with hf
  obtain ⟨u, -, hu⟩ : ∃ u ∈ Ioo (3 / 8 : ℝ) (5 / 8), IsLocalMax f u := by
    have hfc : Continuous f := by
      have := DippedAnnulus.contDiff_bump.continuous
      fun_prop
    obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (show (3 / 8 : ℝ) ≤ 5 / 8 by norm_num)) hfc.continuousOn
    have h12 : f (1 / 2) ≤ f u := hmax (show (1 / 2 : ℝ) ∈ Icc (3 / 8 : ℝ) (5 / 8) by norm_num)
    have hhalf : f (1 / 2) = 1 / 2 + a := by simp only [hf, DippedAnnulus.bump_half]; ring
    have hI : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
      refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
      · rw [← e, hhalf] at h12
        simp only [hf, DippedAnnulus.bump_eq_zero (Or.inl le_rfl)] at h12
        linarith [ha.1]
      · rw [e, hhalf] at h12
        simp only [hf, DippedAnnulus.bump_eq_zero (Or.inr le_rfl)] at h12
        linarith [ha.1]
    exact ⟨u, hI, hmax.isLocalMax (Icc_mem_nhds hI.1 hI.2)⟩
  have hd := hu.deriv_eq_zero
  rw [DippedAnnulus.deriv_slice] at hd
  have hcrit : fderiv ℝ (DippedAnnulus.height a 1 0) ((0 : ℝ), u) = 0 := by
    rw [DippedAnnulus.fderiv_height_eq_zero_iff]
    simp
    linarith
  have hs : fderiv ℝ (fun r : ℝ × ℝ => DippedAnnulus.height a 1 0 r.swap) (u, 0) = 0 := by
    have hh := ((DippedAnnulus.contDiff_height a 1 0).differentiable (by simp)
      ((0 : ℝ), u)).hasFDerivAt.comp ((u, 0) : ℝ × ℝ)
      (f := fun r : ℝ × ℝ => r.swap)
      ((hasFDerivAt_snd (p := ((u, 0) : ℝ × ℝ))).prodMk hasFDerivAt_fst)
    exact hh.fderiv.trans (by rw [hcrit]; simp)
  have hinj := (SphereCobordism.isMorse_iff _).1 hM _ _
    (h.coeSphere.isPositiveChart_annulus 0) (u, 0)
    ⟨⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩, trivial⟩ hs
  have h01 : ((0 : ℝ), (1 : ℝ)) = 0 := by
    refine hinj ?_
    rw [map_zero]
    refine ContinuousLinearMap.ext fun w => ?_
    show fderiv ℝ (fderiv ℝ fun r : ℝ × ℝ => DippedAnnulus.height a 1 0 r.swap) (u, 0) _ w = 0
    rw [fderiv_fderiv_comp_swap (DippedAnnulus.contDiff_height a 1 0),
      DippedAnnulus.fderiv_fderiv_height]
    simp
  simp at h01

/-- Property. A Morse height is a Morse function on the bordism: its critical points are finitely
many, and their heights lie strictly between those of the two ends. -/
theorem isMorse_finite_critical (S : SphereCobordism K₀ K₁) (hS : S.IsMorse) :
    {p | ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧
        ∃ q ∈ V, φ q = p ∧ fderiv ℝ (fun r => (φ r).2) q = 0}.Finite ∧
      ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
        fderiv ℝ (fun r => (φ r).2) q = 0 → 0 < (φ q).2 ∧ (φ q).2 < 1 := by
  exact ⟨S.finite_critical_of_nondegenerate (S.isMorse_iff.1 hS),
    fun V φ hφ q hq hc => S.snd_mem_Ioo_of_fderiv_eq_zero hφ hq hc⟩

/-- Property. Raising and stretching a Morse height gives a Morse function on the same bordism,
whose two regular end values are no longer `0` and `1`. -/
theorem isMorse_affine (S : SphereCobordism K₀ K₁) (hS : S.IsMorse) :
    S.IsMorse fun p => 2 * p.2 + 3 := by
  obtain ⟨hsm, ⟨t₀, t₁, hlt, hmaps, h0, h1, hreg⟩, hfin, hnd⟩ := hS
  have hd : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
      fderiv ℝ (fun r => 2 * (φ r).2 + 3) q = (2 : ℝ) • fderiv ℝ (fun r => (φ r).2) q :=
    fun V φ hφ q hq => ((((hsm V φ hφ).differentiableOn (by simp)).differentiableAt
      (hφ.isOpen.mem_nhds hq)).hasFDerivAt.const_mul 2 |>.add_const 3).fderiv
  have hcrit : ∀ p, S.IsCriticalPoint (fun p => 2 * p.2 + 3) p ↔
      S.IsCriticalPoint Prod.snd p := fun p => by
    constructor <;> rintro ⟨V, φ, hφ, q, hq, rfl, hc⟩ <;>
      refine ⟨V, φ, hφ, q, hq, rfl, ?_⟩ <;>
      simpa [hd V φ hφ q hq] using hc
  have hlev : ∀ t : ℝ, (fun p : EuclideanSpace ℝ (Fin 4) × ℝ => 2 * p.2 + 3) ⁻¹' {2 * t + 3} =
      Prod.snd ⁻¹' {t} := fun t => by
    ext p
    simp
  refine ⟨fun V φ hφ => (contDiffOn_const.mul (hsm V φ hφ)).add contDiffOn_const,
    ⟨2 * t₀ + 3, 2 * t₁ + 3, by linarith, fun p hp => ?_, by rw [hlev]; exact h0,
      by rw [hlev]; exact h1, fun p hp hv => ?_⟩, hfin.subset fun p hp => ⟨hp.1, (hcrit p).1 hp.2⟩,
    fun V φ hφ q hq hqs hc => ?_⟩
  · obtain ⟨hl, hr⟩ := hmaps hp
    exact ⟨by linarith, by linarith⟩
  · rw [hcrit]
    refine hreg p hp ?_
    rcases hv with hv | hv
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have hc' : fderiv ℝ (fun r => (φ r).2) q = 0 := by simpa [hd V φ hφ q hq] using hc
    have hev : fderiv ℝ (fun r => 2 * (φ r).2 + 3) =ᶠ[𝓝 q]
        fun x => (2 : ℝ) • fderiv ℝ (fun r => (φ r).2) x := by
      filter_upwards [hφ.isOpen.mem_nhds hq] with x hx using hd V φ hφ x hx
    rw [hev.fderiv_eq, fderiv_fun_const_smul
      (((hsm V φ hφ).contDiffAt (hφ.isOpen.mem_nhds hq)).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top) |>.differentiableAt one_ne_zero)]
    intro v w hvw
    exact hnd V φ hφ q hq hqs hc'
      (smul_right_injective (ℝ × ℝ →L[ℝ] ℝ) (two_ne_zero : (2 : ℝ) ≠ 0) hvw)

/-- Non-example. The height read downwards is no Morse function on the bordism: it starts at the
wrong end. -/
theorem not_isMorse_neg (S : SphereCobordism K₀ K₁) : ¬ S.IsMorse fun p => -p.2 := by
  rintro ⟨-, ⟨t₀, t₁, hlt, -, h0, h1, -⟩, -, -⟩
  have hm0 : ((K₀ 0 0 : EuclideanSpace ℝ (Fin 4)), (0 : ℝ)) ∈
      S.surface ∩ (fun p => -p.2) ⁻¹' {t₀} := by
    rw [h0]
    exact ⟨⟨K₀ 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩, rfl⟩, rfl⟩
  have hm1 : ((K₁ 0 0 : EuclideanSpace ℝ (Fin 4)), (1 : ℝ)) ∈
      S.surface ∩ (fun p => -p.2) ⁻¹' {t₁} := by
    rw [h1]
    exact ⟨⟨K₁ 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩, rfl⟩, rfl⟩
  have e0 : -(0 : ℝ) = t₀ := hm0.2
  have e1 : -(1 : ℝ) = t₁ := hm1.2
  linarith

/-- Non-example. A constant function is no Morse function on a knot cobordism. -/
theorem not_isMorse_const (S : SphereCobordism K₀ K₁) (c : ℝ) : ¬ S.IsMorse fun _ => c := by
  rintro ⟨-, ⟨t₀, t₁, hlt, -, h0, h1, -⟩, -, -⟩
  have hm0 : ((K₀ 0 0 : EuclideanSpace ℝ (Fin 4)), (0 : ℝ)) ∈
      S.surface ∩ (fun _ => c) ⁻¹' {t₀} := by
    rw [h0]
    exact ⟨⟨K₀ 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩, rfl⟩, rfl⟩
  have hm1 : ((K₁ 0 0 : EuclideanSpace ℝ (Fin 4)), (1 : ℝ)) ∈
      S.surface ∩ (fun _ => c) ⁻¹' {t₁} := by
    rw [h1]
    exact ⟨⟨K₁ 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩, rfl⟩, rfl⟩
  have e0 : c = t₀ := hm0.2
  have e1 : c = t₁ := hm1.2
  linarith

/-- Non-example. A function of the height whose slope has a corner at height `1/2` is not smooth,
so it is no Morse function, although it has no critical point and runs from end to end. -/
theorem exists_not_isMorse_corner (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ S : SphereCobordism K K, S.carrier = {p | p.1 ∈ Subtype.val '' K.carrier} ∧
      ¬ S.IsMorse fun p => 2 * p.2 + (p.2 - 1 / 2) * |p.2 - 1 / 2| := by
  have h := isConcordance_cylinder K
  refine ⟨ofConcordance h, range_coeSphereMap_product K, fun hM => ?_⟩
  have hq : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Prod.swap ⁻¹'
      (Ioo ((0 : ℝ) - Real.pi) (0 + Real.pi) ×ˢ (univ : Set ℝ)) :=
    ⟨⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩, trivial⟩
  have hchart := h.coeSphere.isPositiveChart_annulus 0
  set g : ℝ → ℝ := fun u => 2 * u + (u - 1 / 2) * |u - 1 / 2| with hg
  have hsm : ContDiffAt ℝ ∞ g (1 / 2) :=
    ((hM.contDiffOn' _ _ hchart).contDiffAt (hchart.isOpen.mem_nhds hq)).comp (1 / 2 : ℝ)
      (contDiffAt_id.prodMk contDiffAt_const)
  have hsq : ∀ x : ℝ, HasDerivAt (fun y => y * |y|) (2 * |x|) x := fun x => by
    by_cases hx : x = 0
    · subst hx
      rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
      refine (((continuous_abs (G := ℝ)).tendsto' 0 0 abs_zero).mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field]
      field_simp [show y ≠ 0 from hy]
      simp
    · refine ((hasDerivAt_id x).mul (hasDerivAt_abs hx)).congr_deriv ?_
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [abs_of_neg hn, hn]
        ring
      · simp [abs_of_pos hp, hp]
        ring
  have hderiv : deriv g = fun u => 2 + 2 * |u - 1 / 2| := by
    funext u
    have h1 := (((hasDerivAt_id u).const_mul (2 : ℝ)).add ((hsq (u - 1 / 2)).comp u
      ((hasDerivAt_id u).sub_const (1 / 2)))).deriv
    simpa [hg, Function.comp_def, Pi.add_def] using h1
  have hd : DifferentiableAt ℝ (deriv g) (1 / 2) :=
    ((hsm.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ))
  rw [hderiv] at hd
  refine not_differentiableAt_abs_zero ?_
  have h2 : DifferentiableAt ℝ (fun v : ℝ => (2 + 2 * |(v + 1 / 2) - 1 / 2| - 2) / 2) 0 :=
    (((show DifferentiableAt ℝ (fun u : ℝ => 2 + 2 * |u - 1 / 2|) (id (0 : ℝ) + 1 / 2) by
      rw [id_eq, zero_add]; exact hd).comp (0 : ℝ) (differentiableAt_id.add_const (1 / 2 : ℝ))).sub_const
        2).div_const 2
  simpa [Function.comp_def] using h2

/-- Property. A link cobordism of knots of `ℝ³` gives a knot cobordism in the sphere, on the
image of its carrier. -/
theorem exists_of_linkCobordism
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (S : LinkCobordism L₀ L₁) :
    ∃ S' : SphereCobordism L₀.toSphere L₁.toSphere, S'.carrier =
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
        ((stereoInv p.1 : EuclideanSpace ℝ (Fin 4)), p.2)) '' S.carrier :=
  let ⟨S', hS', _⟩ := S.exists_sphereCobordism
  ⟨S', hS'⟩

/-- Example. The round unknot has a cobordism to itself of genus `1` and of no other genus, next
to one of genus `0` and of no other; their surfaces differ. -/
theorem exists_hasGenus_one_and_zero :
    ∃ S T : SphereCobordism unknot.toSphere unknot.toSphere,
      (∀ g, S.HasGenus g ↔ g = 1) ∧ (∀ g, T.HasGenus g ↔ g = 0) ∧ S.surface ≠ T.surface := by
  obtain ⟨S, hS⟩ := SphereCobordism.exists_hasGenus_one
  obtain ⟨T, hT⟩ := exists_not_hasGenus unknot.toSphere
  refine ⟨S, T, fun g => ⟨fun hg => hg.genus_unique hS, fun hg => hg ▸ hS⟩, hT, fun he => ?_⟩
  have h1 : T.HasGenus 1 := by
    unfold SphereCobordism.HasGenus
    rw [← he]
    exact hS
  exact one_ne_zero ((hT 1).1 h1)

/-- Non-example. The cylinder over a circle with a torus far from it is a knot cobordism without
a genus: its surface is not connected. -/
theorem exists_forall_not_hasGenus :
    ∃ S : SphereCobordism LinkedTorus.circle.toSphere LinkedTorus.circle.toSphere,
      ∀ g, ¬ S.HasGenus g := by
  obtain ⟨S, hS⟩ := exists_of_linkCobordism LinkedTorus.far
  refine ⟨S, fun g hg => ?_⟩
  set Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ :=
    fun p => ((stereoInv p.1 : EuclideanSpace ℝ (Fin 4)), p.2) with hΨ
  have hΨc : Continuous Ψ :=
    ((contDiff_coe_stereoInv.comp contDiff_fst).prodMk contDiff_snd).continuous
  have hΨi : Function.Injective Ψ := fun p q h =>
    Prod.ext (stereoInv_injective (Subtype.ext (congrArg Prod.fst h))) (congrArg Prod.snd h :)
  set T := torusCobordism.translateClosed LinkedTorus.shift
  have hA : IsClosed (Ψ '' (LinkCobordism.cylinder LinkedTorus.circle).surface) :=
    ((LinkCobordism.cylinder LinkedTorus.circle).isCompact'.image hΨc).isClosed
  have hB : IsClosed (Ψ '' T.carrier) := (T.isCompact_carrier_of_closed.image hΨc).isClosed
  have hpre : IsPreconnected S.surface :=
    (isConnected_iff_connectedSpace.2 (hasGenus_connected_unique hg).1).isPreconnected
  obtain ⟨y, -, ⟨a, ha, rfl⟩, b, hb, he⟩ := isPreconnected_closed_iff.1 hpre _ _ hA hB
    (by
      rintro _ ⟨hy, hslab⟩
      rw [hS] at hy
      obtain ⟨x, hx | hx, rfl⟩ := hy
      · exact Or.inl ⟨x, ⟨hx, hslab⟩, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩)
    (by
      refine ⟨Ψ (LinkedTorus.circle 0 0, 0), ⟨?_, ?_⟩, _, ⟨?_, ?_⟩, rfl⟩
      · rw [hS]
        exact ⟨_, Or.inl (mem_iUnion.2 ⟨0, 0, rfl⟩), rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact mem_iUnion.2 ⟨0, 0, rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩)
    (by
      obtain ⟨x, hx⟩ := torusCarrier_nonempty
      have hxT : LinkCobordism.spaceShift LinkedTorus.shift x ∈ T.carrier := ⟨x, hx, rfl⟩
      refine ⟨_, ⟨?_, ?_⟩, _, hxT, rfl⟩
      · rw [hS]
        exact ⟨_, Or.inr hxT, rfl⟩
      · have h := LinkCobordism.height_mem_Ioo_of_closed T hxT
        exact ⟨h.1.le, h.2.le⟩)
  exact disjoint_left.1 LinkedTorus.disjoint_far ha.1 (hΨi he ▸ hb)

/-- Property. The genus obstructs a height without critical points: the genus of a cobordism
whose height has none is `0`, and so the genus-one cobordism of the unknot has a critical
point. -/
theorem genus_and_critical :
    (∀ {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (S : SphereCobordism K K')
      (g : ℕ), S.HasGenus g → (∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
        fderiv ℝ (fun r => (φ r).2) q ≠ 0) → g = 0) ∧
      ∃ S : SphereCobordism unknot.toSphere unknot.toSphere, S.HasGenus 1 ∧
        ∃ V φ q, IsPositiveChart S.carrier S.coframe V φ ∧ q ∈ V ∧
          fderiv ℝ (fun r => (φ r).2) q = 0 := by
  refine ⟨fun S g hg h => S.genus_eq_zero_of_forall_fderiv_ne_zero hg h, ?_⟩
  obtain ⟨S, hS⟩ := SphereCobordism.exists_hasGenus_one
  refine ⟨S, hS, ?_⟩
  by_contra hcon
  push Not at hcon
  exact one_ne_zero
    (S.genus_eq_zero_of_forall_fderiv_ne_zero hS fun V φ hφ q hq => hcon V φ q hφ hq)

end Knot.SphereCobordismTest
