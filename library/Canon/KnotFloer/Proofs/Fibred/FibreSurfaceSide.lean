/-
The band of a surface exterior as a product that is the rotation on the boundary torus.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceBand
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceTurn

/-!
# The band of a surface exterior

Outside the open tube of radius one the sheet is turned to the levels over the ends of the arc
`[δ, 1 - δ]`.  If both levels carry the group of the band between them, the band is a product of
the sheet with the interval that rotates the boundary torus uniformly.

## Main results

* `FarFloer.FibredDetection.IsSheetTurning.bijOn_level`
* `FarFloer.FibredDetection.IsSheetTurning.exists_band_product`
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function

noncomputable section

namespace FarFloer.FibredDetection

/-- Two turns that differ by less than one and give the same point of the circle are equal. -/
theorem eq_of_exp_two_pi_eq {s t : ℝ} (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t))
    (h1 : |s - t| < 1) : s = t := by
  obtain ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.1 h
  rw [abs_lt] at h1
  have hn1 : (n : ℝ) < 1 := by linarith
  have hn2 : (-1 : ℝ) < n := by linarith
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast hn1
    have : -1 < n := by exact_mod_cast hn2
    omega
  subst hn0
  simpa using hn.symm

namespace IsSheetTurning

variable {σ : Circle × ℂ → Canon.SphereThree} {φ : Canon.SphereThree → ℂ}
  {Θ : ℝ → Canon.SphereThree → Canon.SphereThree} {ε : ℝ}

/-- Outside an invariant tube of radius between `3 / 4` and `3 / 2` the flow carries a level near
one onto a nearby level. -/
theorem bijOn_level (h : IsSheetTurning σ φ Θ ε) {ρ θ : ℝ} (hρ : 3 / 4 ≤ ρ) (hρ' : ρ ≤ 3 / 2)
    (hθ : |θ| ≤ ε) :
    BijOn (Θ θ) {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) ρ) ∧ φ x = 1}
      {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) ρ) ∧ φ x = Complex.exp (θ * Complex.I)} := by
  have hsub : ∀ {x}, x ∉ σ '' (univ ×ˢ ball (0 : ℂ) ρ) →
      x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) :=
    fun hx h' => hx (image_mono (prod_mono subset_rfl (ball_subset_ball hρ)) h')
  refine ⟨fun x hx => ⟨fun h' => hx.1 ((h.flow_mem_ball_iff hρ' θ x).1 h'), ?_⟩,
    fun x _ y _ hxy => ?_, fun y hy => ⟨Θ (-θ) y,
      ⟨fun h' => hy.1 ((h.flow_mem_ball_iff hρ' (-θ) y).1 h'), ?_⟩, h.flow_apply_neg θ y⟩⟩
  · rw [h.map_flow (hsub hx.1) (θ := 0) (by simpa using hx.2) (by simp [h.pos.le]) hθ, add_zero]
  · rw [← h.flow_neg_apply θ x, hxy, h.flow_neg_apply]
  · rw [h.map_flow (hsub hy.1) hy.2 hθ (by rwa [abs_neg]), neg_add_cancel]
    simp

variable {g : Canon.SphereThree → ℝ}

/-- **The band as a product.**  Let `g` be a compact side whose side is the outside of the tube
of radius one, irreducible, and let the levels over the ends of a short symmetric cut of the
circle be connected and carry the group of the band between them.  Then the band is the product
of the sheet with the interval, by a map that starts with the turn and is the uniform rotation on
the boundary torus. -/
theorem exists_band_product (h : IsSheetTurning σ φ Θ ε) (hg : Canon.Chartwise.IsCompactSide g)
    (hgside : ∀ x, 0 ≤ g x ↔ x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1))
    (hgzero : ∀ x, g x = 0 ↔ x ∈ σ '' (univ ×ˢ sphere (0 : ℂ) 1))
    (hirr : Manifold3.IsIrreducible {x // 0 ≤ g x}) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 4)
    (hδε : 2 * π * δ ≤ ε) {G : C({x // 0 ≤ g x}, Circle)} (hG : ∀ x, (G x : ℂ) = φ x)
    (hband : IsConnected (G ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc δ (1 - δ))))
    (hconn : ∀ c, c = δ ∨ c = 1 - δ → IsConnected (G ⁻¹' {Circle.exp (2 * π * c)}))
    (hbij : ∀ c, c = δ ∨ c = 1 - δ → ∀ (hc : G ⁻¹' {Circle.exp (2 * π * c)} ⊆
        G ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc δ (1 - δ))) x,
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion hc) x)) :
    ∃ H : C(↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧ φ x = 1} × unitInterval, Canon.SphereThree),
      Injective H ∧
      range H = {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧ ∃ t ∈ Icc δ (1 - δ),
        φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)} ∧
      (∀ y, H (y, 0) = Θ (2 * π * δ) y) ∧
      (∀ (y : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧ φ x = 1}) (u : unitInterval),
        (y : Canon.SphereThree) ∈ σ '' (univ ×ˢ sphere (0 : ℂ) 1) →
        H (y, u) = Θ (2 * π * (δ + u * (1 - 2 * δ))) y) ∧
      range (fun y => H (y, 1)) = {x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧
        φ x = Complex.exp ((-(2 * π * δ) : ℝ) * Complex.I)} := by
  obtain ⟨cs, hM, hval, hbdy, hinv⟩ := hg.exists_sideManifold
  have hball : ∀ x, 0 ≤ g x → x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (3 / 4)) := fun x hx h' =>
    (hgside x).1 hx (image_mono (prod_mono subset_rfl (ball_subset_ball (by norm_num))) h')
  have hflow : ∀ (t : ℝ) x, 0 ≤ g x → 0 ≤ g (Θ t x) := fun t x hx =>
    (hgside _).2 fun h' => (hgside x).1 hx ((h.flow_mem_ball_iff (by norm_num) t x).1 h')
  have : CompactSpace {x // 0 ≤ g x} := isCompact_iff_compactSpace.1 hg.isCompact
  have hGs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ) := by
    rw [funext hG]
    exact h.contMDiff_map.comp hval
  have hδc : |2 * π * δ| ≤ ε := by rwa [abs_of_pos (by positivity)]
  have hexp : Circle.exp (2 * π * (1 - δ)) = Circle.exp (-(2 * π * δ)) := by
    rw [show 2 * π * (1 - δ) = -(2 * π * δ) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi,
      mul_one]
  have hreg : ∀ c, c = δ ∨ c = 1 - δ → ∀ x, G x = Circle.exp (2 * π * c) →
      ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) G x X ≠ 0 := by
    rintro c (rfl | rfl) x hx
    · exact h.exists_tangent_vector hinv hball hflow hG hGs hδc x hx
    · exact h.exists_tangent_vector hinv hball hflow hG hGs (θ := -(2 * π * δ))
        (by rwa [abs_neg]) x (hx.trans hexp)
  have hB : ∀ x : {x // 0 ≤ g x}, x ∈ (𝓡∂ 3).boundary {x // 0 ≤ g x} ↔
      (x : Canon.SphereThree) ∈ σ '' (univ ×ˢ sphere (0 : ℂ) 1) := fun x => by
    rw [← Canon.manifoldBoundary_eq_boundary, hbdy]
    exact hgzero x
  -- the levels in terms of the sphere
  have hlev : ∀ (c : ℝ) (x : {x // 0 ≤ g x}), G x = Circle.exp c ↔
      φ x = Complex.exp (c * Complex.I) := fun c x =>
    ⟨fun hx => by rw [← hG, hx, Circle.coe_exp], fun hx => Circle.ext (by
      rw [hG, hx, Circle.coe_exp])⟩
  have hlev0 : ∀ x, φ x = 1 ↔ φ x = Complex.exp ((0 : ℝ) * Complex.I) := fun x => by simp
  let e : ↥{x | x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) ∧ φ x = 1} →
      ↥(G ⁻¹' {Circle.exp (2 * π * δ)}) := fun y =>
    ⟨⟨Θ (2 * π * δ) y, hflow _ _ ((hgside _).2 y.2.1)⟩,
      (hlev _ _).2 (((h.bijOn_level (by norm_num) (by norm_num) hδc).mapsTo y.2).2)⟩
  have he : Bijective e := by
    refine ⟨fun y y' hy => Subtype.ext ?_, fun x => ?_⟩
    · have h' : Θ (2 * π * δ) y = Θ (2 * π * δ) y' :=
        congrArg (fun z : ↥(G ⁻¹' {Circle.exp (2 * π * δ)}) => ((z : {x // 0 ≤ g x}) :
          Canon.SphereThree)) hy
      rw [← h.flow_neg_apply (2 * π * δ) y, h', h.flow_neg_apply]
    · obtain ⟨y, hy, hyx⟩ := (h.bijOn_level (by norm_num) (by norm_num) hδc).surjOn
        (show ((x : {x // 0 ≤ g x}) : Canon.SphereThree) ∈ _ from
          ⟨(hgside _).1 x.1.2, (hlev _ _).1 x.2⟩)
      exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext hyx)⟩
  have hec : Continuous e :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((h.contMDiff_flow_apply _).continuous.comp continuous_subtype_val) _) _
  -- the rotation of the boundary torus
  let side : C(↥((𝓡∂ 3).boundary {x // 0 ≤ g x} ∩ G ⁻¹' {Circle.exp (2 * π * δ)}) × unitInterval,
      {x // 0 ≤ g x}) :=
    ⟨fun q => ⟨Θ (2 * π * (q.2 * (1 - 2 * δ))) q.1.1, hflow _ _ q.1.1.2⟩,
      Continuous.subtype_mk (h.continuous_flow.comp
        ((continuous_const.mul ((continuous_subtype_val.comp continuous_snd).mul
          continuous_const)).prodMk (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_fst)))) _⟩
  have hside : ∀ q, ∃ z, ((q.1 : {x // 0 ≤ g x}) : Canon.SphereThree) =
        σ (z, Complex.exp ((2 * π * δ : ℝ) * Complex.I)) ∧
      ((side q : {x // 0 ≤ g x}) : Canon.SphereThree) =
        σ (z, Complex.exp ((2 * π * (δ + q.2 * (1 - 2 * δ)) : ℝ) * Complex.I)) ∧
      G (side q) = Circle.exp (2 * π * (δ + q.2 * (1 - 2 * δ))) := by
    rintro ⟨⟨x, hxb, hxa⟩, u⟩
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hzw⟩ := (hB x).1 hxb
    rw [mem_sphere_zero_iff_norm] at hw
    dsimp only at hw
    have hwφ : w = Complex.exp ((2 * π * δ : ℝ) * Complex.I) := by
      have h1 := (hlev _ _).1 hxa
      rw [← hzw, h.angle z w (by rw [hw]; norm_num) (by rw [hw]; norm_num), hw] at h1
      simpa using h1
    have hpos : ((side (⟨x, hxb, hxa⟩, u) : {x // 0 ≤ g x}) : Canon.SphereThree) =
        σ (z, Complex.exp ((2 * π * (δ + u * (1 - 2 * δ)) : ℝ) * Complex.I)) := by
      show Θ _ (x : Canon.SphereThree) = _
      rw [← hzw, h.rotate _ z w (by rw [hw]; norm_num), hwφ, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add]
      congr 5
      ring
    refine ⟨z, by rw [← hzw, hwφ], hpos, (hlev _ _).2 ?_⟩
    rw [hpos, h.angle z _ (by rw [Complex.norm_exp_ofReal_mul_I]; norm_num)
      (by rw [Complex.norm_exp_ofReal_mul_I]; norm_num), Complex.norm_exp_ofReal_mul_I]
    simp
  have hIcc : ∀ u : unitInterval, δ + u * (1 - 2 * δ) ∈ Icc δ (1 - δ) := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  have hparam : ∀ {u u' : unitInterval}, Circle.exp (2 * π * (δ + u * (1 - 2 * δ))) =
      Circle.exp (2 * π * (δ + u' * (1 - 2 * δ))) → u = u' := fun {u u'} hu => by
    have h1 := eq_of_exp_two_pi_eq hu (by
      rw [abs_lt]
      constructor <;> linarith [(hIcc u).1, (hIcc u).2, (hIcc u').1, (hIcc u').2])
    have h2 : (1 - 2 * δ) ≠ 0 := by linarith
    exact Subtype.ext (mul_right_cancel₀ h2 (by linarith))
  have hside₀ : ∀ q, G (side q) = Circle.exp (2 * π * δ) → q.2 = 0 := fun q hq => by
    obtain ⟨z, -, -, hz⟩ := hside q
    exact hparam (u' := 0) (by rw [← hz, hq]; simp)
  have hside₁ : ∀ q, G (side q) = Circle.exp (2 * π * (1 - δ)) → q.2 = 1 := fun q hq => by
    obtain ⟨z, -, -, hz⟩ := hside q
    exact hparam (u' := 1) (by rw [← hz, hq, Icc.coe_one]; ring_nf)
  have hmem : ∀ q, side q ∈ (𝓡∂ 3).boundary {x // 0 ≤ g x} := fun q => by
    obtain ⟨z, -, hz, -⟩ := hside q
    exact (hB _).2 ⟨_, ⟨trivial, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)⟩,
      hz.symm⟩
  have hsurj : ∀ x ∈ (𝓡∂ 3).boundary {x // 0 ≤ g x}, ∀ u : unitInterval,
      G x = Circle.exp (2 * π * (δ + u * (1 - 2 * δ))) → ∃ p, side (p, u) = x := by
    intro x hxb u hxu
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hzw⟩ := (hB x).1 hxb
    rw [mem_sphere_zero_iff_norm] at hw
    dsimp only at hw
    let w₀ : ℂ := Complex.exp ((2 * π * δ : ℝ) * Complex.I)
    have hw₀ : ‖w₀‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hmem₀ : σ (z, w₀) ∈ σ '' (univ ×ˢ sphere (0 : ℂ) 1) :=
      ⟨_, ⟨trivial, mem_sphere_zero_iff_norm.2 hw₀⟩, rfl⟩
    let p : {x // 0 ≤ g x} := ⟨σ (z, w₀), ((hgzero _).2 hmem₀).ge⟩
    have hp : G p = Circle.exp (2 * π * δ) := (hlev _ _).2 (by
      show φ (σ (z, w₀)) = _
      rw [h.angle z _ (by rw [hw₀]; norm_num) (by rw [hw₀]; norm_num), hw₀]
      simp [w₀])
    refine ⟨⟨p, (hB _).2 hmem₀, hp⟩, Subtype.ext ?_⟩
    show Θ _ (σ (z, w₀)) = _
    have hw1 : w = Complex.exp ((2 * π * (δ + u * (1 - 2 * δ)) : ℝ) * Complex.I) := by
      have h1 := (hlev _ _).1 hxu
      rw [← hzw, h.angle z w (by rw [hw]; norm_num) (by rw [hw]; norm_num), hw] at h1
      simpa using h1
    rw [← hzw, h.rotate _ z w₀ (by rw [hw₀]; norm_num), hw1, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add]
    congr 5
    ring
  obtain ⟨H₁, hinj, hrange, h0, hs, h1⟩ := exists_band_product_of_side hGs
    (show δ < 1 - δ by linarith) (by linarith) hreg hirr hband hconn
    (fun c hc => by
      obtain ⟨z⟩ : Nonempty Circle := ⟨1⟩
      have hm : σ (z, Complex.exp ((2 * π * c : ℝ) * Complex.I)) ∈
          σ '' (univ ×ˢ sphere (0 : ℂ) 1) :=
        ⟨_, ⟨trivial, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)⟩, rfl⟩
      refine ⟨⟨_, ((hgzero _).2 hm).ge⟩, (hB _).2 hm, (hlev _ _).2 ?_⟩
      show φ (σ _) = _
      rw [h.angle z _ (by rw [Complex.norm_exp_ofReal_mul_I]; norm_num)
        (by rw [Complex.norm_exp_ofReal_mul_I]; norm_num), Complex.norm_exp_ofReal_mul_I]
      simp)
    hbij side
    (fun q q' hqq => by
      obtain ⟨z, hz, hzs, hzG⟩ := hside q
      obtain ⟨z', hz', hzs', hzG'⟩ := hside q'
      have hu : q.2 = q'.2 := hparam (by rw [← hzG, ← hzG', hqq])
      refine Prod.ext (Subtype.ext (Subtype.ext ?_)) hu
      have hσ := h.isOpenEmbedding.injective
        (hzs.symm.trans ((congrArg Subtype.val hqq).trans hzs'))
      rw [hz, hz', show z = z' from congrArg Prod.fst hσ])
    (fun x => Subtype.ext (by
      show Θ _ _ = _
      rw [Icc.coe_zero, zero_mul, mul_zero, h.flow_zero]))
    (by
      refine Subset.antisymm (range_subset_iff.2 fun q => ⟨hmem q, ?_⟩) fun x hx => ?_
      · obtain ⟨z, -, -, hz⟩ := hside q
        exact ⟨_, hIcc q.2, hz.symm⟩
      · obtain ⟨t, ht, htx⟩ := hx.2
        have h2 : (1 - 2 * δ) ≠ 0 := by linarith
        let u : unitInterval := ⟨(t - δ) / (1 - 2 * δ),
          div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2
            (by linarith [ht.2])⟩
        obtain ⟨p, hp⟩ := hsurj x hx.1 u (by
          rw [← htx]
          congr 2
          show t = δ + (t - δ) / (1 - 2 * δ) * (1 - 2 * δ)
          rw [div_mul_cancel₀ _ h2]
          ring)
        exact ⟨(p, u), hp⟩)
    (by
      refine Subset.antisymm (range_subset_iff.2 fun p => ⟨hmem _, ?_⟩) fun x hx => ?_
      · obtain ⟨z, -, -, hz⟩ := hside (p, 1)
        show G _ = Circle.exp (2 * π * (1 - δ))
        rw [hz, Icc.coe_one]
        ring_nf
      · obtain ⟨p, hp⟩ := hsurj x hx.1 1 (by
          rw [show G x = _ from hx.2, Icc.coe_one]
          ring_nf)
        exact ⟨p, hp⟩)
    hside₀ hside₁
  have hval' : ∀ q, 0 ≤ g ((H₁ q : {x // 0 ≤ g x}) : Canon.SphereThree) := fun q => (H₁ q).2
  refine ⟨⟨fun q => H₁ (e q.1, q.2), continuous_subtype_val.comp
      (H₁.continuous.comp ((hec.comp continuous_fst).prodMk continuous_snd))⟩,
    fun q q' hqq => ?_, ?_, fun y => congrArg Subtype.val (h0 (e y)), fun y u hy => ?_, ?_⟩
  · have h' := Prod.ext_iff.1 (hinj (Subtype.ext hqq))
    exact Prod.ext (he.1 h'.1) h'.2
  · refine Subset.antisymm (range_subset_iff.2 fun q => ?_) fun x hx => ?_
    · obtain ⟨t, ht, htq⟩ := hrange.subset (mem_range_self (e q.1, q.2))
      exact ⟨(hgside _).1 (hval' _), t, ht, (hlev _ _).1 htq.symm⟩
    · obtain ⟨hx, t, ht, htx⟩ := hx
      obtain ⟨⟨a, u⟩, hau⟩ := hrange.superset (show (⟨x, (hgside x).2 hx⟩ : {x // 0 ≤ g x}) ∈
        _ from ⟨t, ht, ((hlev _ _).2 htx).symm⟩)
      obtain ⟨y, rfl⟩ := he.2 a
      exact ⟨(y, u), congrArg Subtype.val hau⟩
  · have hb : (⟨Θ (2 * π * δ) y, hflow _ _ ((hgside _).2 y.2.1)⟩ : {x // 0 ≤ g x}) ∈
        (𝓡∂ 3).boundary {x // 0 ≤ g x} := by
      refine (hB _).2 ((h.flow_mem_image_iff
        (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
        (fun w hw u hu => ?_) _ _).2 hy)
      rw [mem_sphere_zero_iff_norm, norm_mul, hu, one_mul]
      exact mem_sphere_zero_iff_norm.1 hw
    refine (congrArg Subtype.val (hs ⟨_, hb, (e y).2⟩ u)).trans ?_
    show Θ _ (Θ _ (y : Canon.SphereThree)) = _
    rw [← h.flow_add]
    congr 1
    ring
  · refine Subset.antisymm (range_subset_iff.2 fun y => ?_) fun x hx => ?_
    · refine ⟨(hgside _).1 (hval' _), (hlev _ _).1 ?_⟩
      rw [show G (H₁ (e y, 1)) = _ from h1.subset (mem_range_self (e y)), hexp]
    · obtain ⟨a, ha⟩ := h1.superset (show (⟨x, (hgside x).2 hx.1⟩ : {x // 0 ≤ g x}) ∈ _ from
        ((hlev _ _).2 hx.2).trans hexp.symm)
      obtain ⟨y, rfl⟩ := he.2 a
      exact ⟨y, congrArg Subtype.val ha⟩

end IsSheetTurning

end FarFloer.FibredDetection
