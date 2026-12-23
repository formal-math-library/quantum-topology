/-
The torus bundle is the zero surgery along the lift of the trefoil.
-/
import Canon.Lemmas.CassonGordon.Trefoil.Character
import Canon.Lemmas.CassonGordon.Trefoil.FillTube
import Canon.Lemmas.CassonGordon.Trefoil.FrameTube

/-!
# The torus bundle as the zero surgery

Squeezing the tube and undoing the identification of the bundle with the cover exchanges the two
circles of a zero-framed tube, so the bundle, oriented by this map, is the zero surgery.  Its
meridian lifts to a path at a fixed fibre direction along a third of the time, so the character
vanishes on it and the degree is a unit.

## Main definitions

* `Knot.CassonGordon.Hex.discMap`, `Knot.CassonGordon.Hex.surgeryMap`,
  `Knot.CassonGordon.Hex.surgeryInclusion`.

## Main results

* `Knot.CassonGordon.Hex.exists_isLiftMeridian_surgery`: the surgery with its meridian.
-/

open Set Filter Topology Metric AlgebraicTopology SingularHomology
open Knot.IsZeroSurgeryOfLift
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The new disc times the circle. -/
def discMap (b : Bool) (q : ℂ × Circle) : Bundle :=
  fillPoint (q.1, (timeDegree b : ℝ) * Complex.arg (q.2 : ℂ) / (6 * π))

theorem discMap_exp (b : Bool) {c : ℂ} (hc : ‖c‖ < 1) (θ : ℝ) :
    discMap b (c, Circle.exp θ) = fillPoint (c, (timeDegree b : ℝ) * θ / (6 * π)) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ)).symm
  rw [discMap]
  refine (congrArg (fun t => fillPoint (c, t)) ?_).trans
    (fillPoint_add_int (q := (c, (timeDegree b : ℝ) * θ / (6 * π))) hc (-(timeDegree b * n)))
  show (timeDegree b : ℝ) * Complex.arg (Circle.exp θ : ℂ) / (6 * π) = _
  rw [show Complex.arg (Circle.exp θ : ℂ) = θ - n * (2 * π) by linarith]
  push_cast
  field_simp
  ring

theorem exists_discTube (b : Bool) :
    ∃ ν : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) Bundle ∞,
      ν.source = ball (0 : ℂ) 1 ×ˢ (univ : Set Circle) ∧
        ν.target = discMap b '' (ball (0 : ℂ) 1 ×ˢ (univ : Set Circle)) ∧
          (ν : ℂ × Circle → Bundle) = discMap b := by
  refine Manifold.exists_partialDiffeomorph_of_injOn (fun q hq => ?_) (fun q hq q' hq' h => ?_)
    (isOpen_ball.prod isOpen_univ)
  · obtain ⟨c, v⟩ := q
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    have hc : ‖c‖ < 1 := mem_ball_zero_iff.1 hq.1
    set a : ℝ := 6 * π * timeDegree b
    have ha : a ≠ 0 := by
      cases b <;> simp [a, timeDegree, Real.pi_ne_zero]
    let j : ℂ × ℝ → ℂ × Circle := Prod.map id fun t => Circle.exp (a * t)
    have hj : j (c, θ / a) = (c, Circle.exp θ) := by
      simp [j, mul_div_cancel₀ θ ha]
    rw [← hj]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j' := fillPoint) (w := (c, θ / a))
      (((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph.prodMap
        (Manifold.isLocalDiffeomorph_circleExp_mul ha)) (c, θ / a)) ?_ ?_
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact isLocalDiffeomorphAt_fillPoint (q := (c, θ / a)) hc
    · filter_upwards [(continuous_fst.norm).continuousAt.eventually (gt_mem_nhds
        (show ‖((c, θ / a) : ℂ × ℝ).1‖ < 1 from hc))] with p hp
      show discMap b (p.1, Circle.exp (a * p.2)) = fillPoint p
      rw [discMap_exp b hp]
      refine congrArg fillPoint (Prod.ext rfl ?_)
      show (timeDegree b : ℝ) * (a * p.2) / (6 * π) = p.2
      have hb : (timeDegree b : ℝ) * timeDegree b = 1 := by exact_mod_cast timeDegree_mul_self b
      simp only [a]
      field_simp
      linear_combination p.2 * hb
  · obtain ⟨h1, h2⟩ := fillPoint_inj (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq'.1) h
    refine Prod.ext h1 ?_
    have he : ∀ t : ℝ, 6 * π * ((timeDegree b : ℝ) * t / (6 * π)) = timeDegree b • t := fun t => by
      rw [zsmul_eq_mul]
      field_simp
    rw [he, he, Circle.exp_zsmul, Circle.exp_zsmul, Circle.exp_arg, Circle.exp_arg] at h2
    cases b <;> simpa [timeDegree] using h2

/-- The new solid torus. -/
def discTube (b : Bool) : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) Bundle ∞ :=
  (exists_discTube b).choose

theorem discTube_source (b : Bool) : (discTube b).source = ball (0 : ℂ) 1 ×ˢ (univ : Set Circle) :=
  (exists_discTube b).choose_spec.1

theorem coe_discTube (b : Bool) : (discTube b : ℂ × Circle → Bundle) = discMap b :=
  (exists_discTube b).choose_spec.2.2

theorem image_discTube_zero (b : Bool) :
    discTube b '' ({0} ×ˢ (univ : Set Circle)) = core := by
  rw [coe_discTube]
  ext y
  constructor
  · rintro ⟨⟨c, v⟩, ⟨hc, -⟩, rfl⟩
    obtain rfl : c = 0 := hc
    exact (fillPoint_mem_core_iff (q := (0, _)) (by simp)).2 rfl
  · intro hy
    obtain ⟨t, rfl⟩ := exists_fillPoint_eq hy
    refine ⟨(0, Circle.exp (timeDegree b * (6 * π * t))), ⟨rfl, mem_univ _⟩, ?_⟩
    rw [discMap_exp b (by simp)]
    have hb : (timeDegree b : ℝ) * timeDegree b = 1 := by exact_mod_cast timeDegree_mul_self b
    refine congrArg fillPoint (Prod.ext rfl ?_)
    show (timeDegree b : ℝ) * (timeDegree b * (6 * π * t)) / (6 * π) = t
    rw [← mul_assoc, hb, one_mul]
    field_simp

/-- The squeeze followed by the inverse of the identification. -/
theorem exists_surgeryMap : ∃ ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Cover Bundle ∞,
    ψ.source = (coverProj ⁻¹' knot.carrier)ᶜ ∧ ψ.target = coreᶜ ∧
      (∀ (b : Bool) (u v : Circle) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
        ψ (frameMap b (u, s • (v : ℂ))) = discMap b (s • (u : ℂ), v)) ∧
      ∀ y ∉ core, coverPoint y ∉ liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1) →
        ψ (coverPoint y) = y := by
  obtain ⟨Φ, hΦs, hΦt, hΦ⟩ := exists_coverDiffeomorph
  obtain ⟨R, hRs, hRt, hR, hRid⟩ := exists_squeeze
  let S : Set Cover := {x | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0}
  have hsrc : (coverProj ⁻¹' knot.carrier)ᶜ = S := by
    rw [preimage_carrier]
    rfl
  refine ⟨R.trans Φ.symm, ?_, ?_, fun b u v s hs => ?_, fun y hy hK => ?_⟩
  · rw [hsrc]
    ext x
    show x ∈ R.source ∧ R x ∈ Φ.target ↔ x ∈ S
    rw [hRs, hΦt]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := R.map_source (hRs.symm.subset h)
    rwa [hRt] at this
  · ext y
    show y ∈ Φ.source ∧ Φ y ∈ R.target ↔ y ∈ coreᶜ
    rw [hΦs, hRt]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := Φ.map_source (hΦs.symm.subset h)
    rwa [hΦt] at this
  swap
  · show Φ.symm (R (coverPoint y)) = y
    rw [hRid _ hK, ← hΦ]
    exact Φ.left_inv (hΦs.symm.subset hy)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
  show Φ.symm (R (frameMap b (u, s • (Circle.exp θ : ℂ)))) = _
  set t : ℝ := (timeDegree b : ℝ) * θ / (6 * π) with ht
  have hn : ‖frameDisc b (s • (Circle.exp θ : ℂ))‖ ≤ innerRadius := by
    rw [norm_frameDisc, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.1.le]
    exact mul_le_of_le_one_right innerRadius_pos.le hs.2.le
  rw [frameMap, hR u _ hn, discMap_exp b (by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.1.le]; exact hs.2), ← ht]
  have hrot : rotation ((timeDegree b : ℝ) * θ) = rotation (2 * π * t) ^ 3 := by
    rw [rotation, rotation, ← Complex.exp_nat_mul, ht]
    congr 1
    push_cast
    field_simp
    ring
  have he : ‖frameDisc b (s • (Circle.exp θ : ℂ))‖ ^ 2 • frameDisc b (s • (Circle.exp θ : ℂ)) =
      ((innerRadius * s) ^ 3 : ℝ) * rotation (2 * π * t) ^ 3 := by
    rw [norm_frameDisc, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.1.le,
      frameDisc_apply, map_smul, tubeFlip_circleExp, hrot, smul_smul, smul_smul, Complex.real_smul]
    push_cast
    ring
  rw [he, ← coverPoint_fillPoint u hs.1 hs.2 t, ← hΦ]
  refine Φ.left_inv (hΦs.symm.subset fun h => ?_)
  have hc := (fillPoint_mem_core_iff (q := (s • (u : ℂ), t)) (by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.1.le]; exact hs.2)).1 h
  exact smul_ne_zero hs.1.ne' (Circle.coe_ne_zero u) hc

/-- The map of the surgery. -/
def surgeryMap : PartialDiffeomorph (𝓡 3) (𝓡 3) Cover Bundle ∞ := exists_surgeryMap.choose

theorem surgeryMap_source : surgeryMap.source = (coverProj ⁻¹' knot.carrier)ᶜ :=
  exists_surgeryMap.choose_spec.1

theorem surgeryMap_target : surgeryMap.target = coreᶜ := exists_surgeryMap.choose_spec.2.1

theorem surgeryMap_frameMap (b : Bool) (u v : Circle) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    surgeryMap (frameMap b (u, s • (v : ℂ))) = discMap b (s • (u : ℂ), v) :=
  exists_surgeryMap.choose_spec.2.2.1 b u v s hs

/-- The complement of the branch circle in the surgery. -/
def surgeryInclusion : C(↥((coverProj ⁻¹' knot.carrier)ᶜ), Bundle) :=
  ⟨fun x => surgeryMap x, surgeryMap.contMDiffOn_toFun.continuousOn.comp_continuous
    continuous_subtype_val fun x => surgeryMap_source.symm.subset x.2⟩

/-- Away from the squeezed tube the map of the surgery undoes the identification. -/
theorem surgeryMap_coverPoint {y : Bundle} (hy : y ∉ core)
    (hK : coverPoint y ∉ liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)) :
    surgeryMap (coverPoint y) = y :=
  exists_surgeryMap.choose_spec.2.2.2 y hy hK

/-- The meridian of the lift. -/
theorem exists_meridianCurve (b : Bool) :
    ∃ γ : C(Circle, ↥((coverProj ⁻¹' knot.carrier)ᶜ)),
      ∀ v, (γ v : Cover) = frameTube b (1, (2 : ℂ)⁻¹ * v) := by
  have hlt : ∀ v : Circle, ‖(2 : ℂ)⁻¹ * v‖ < 1 := fun v => by
    rw [norm_mul, Circle.norm_coe, mul_one]
    norm_num
  have hmem : ∀ v : Circle,
      frameTube b (1, (2 : ℂ)⁻¹ * v) ∈ (coverProj ⁻¹' knot.carrier)ᶜ := fun v => by
    rw [coe_frameTube]
    exact mem_preimage_carrier_compl.2 fun h0 =>
      mul_ne_zero (inv_ne_zero two_ne_zero) (Circle.coe_ne_zero v)
        ((frameMap_snd_eq_zero_iff (hlt v)).1 h0)
  exact ⟨⟨fun v => ⟨_, hmem v⟩,
    ((frameTube b).contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) fun v =>
      (frameTube_source b).symm.subset ⟨mem_univ _, mem_ball_zero_iff.2 (hlt v)⟩).subtype_mk hmem⟩,
    fun _ => rfl⟩

/-- The values of the character and the degree on the meridian. -/
theorem bundle_values_meridian (b : Bool) (γ : C(Circle, ↥((coverProj ⁻¹' knot.carrier)ᶜ)))
    (hγ : ∀ v, (γ v : Cover) = frameTube b (1, (2 : ℂ)⁻¹ * v)) :
    bundleCharacter (chainClass (chainImage surgeryInclusion
        (Finsupp.single (circleSimplex γ) 1))) = 0 ∧
      bundleDegree (chainClass (chainImage surgeryInclusion
        (Finsupp.single (circleSimplex γ) 1))) = timeDegree b := by
  have hc : ‖((2 : ℝ)⁻¹ • ((1 : Circle) : ℂ))‖ < 1 := by
    rw [norm_smul, Circle.norm_coe]
    norm_num
  set c : ℂ := (2 : ℝ)⁻¹ • ((1 : Circle) : ℂ)
  have himg : chainImage surgeryInclusion (Finsupp.single (circleSimplex γ) 1) =
      Finsupp.single (circleSimplex (surgeryInclusion.comp γ)) 1 := by
    rw [chainImage, Finsupp.mapDomain_single]
    rfl
  rw [himg]
  let θ : C(unitInterval, ℝ) := ⟨fun s => (timeDegree b : ℝ) * (s : ℝ) / 3, by fun_prop⟩
  have hL : Continuous fun s : unitInterval => proj (fillLift (c, θ s)) := by
    refine Manifold.FlatTorus.continuous_proj.comp (continuous_iff_continuousAt.2 fun s => ?_)
    exact (injective_fderiv_fillLift (q := (c, θ s)) hc).1.continuousAt.comp
      (f := fun s : unitInterval => ((c, θ s) : ℂ × ℝ)) (by fun_prop)
  let Γ : C(unitInterval, FlatTorus 3) := ⟨_, hL⟩
  have hΓ : ∀ s, toBundle (Γ s) = surgeryInclusion.comp γ (Circle.exp (2 * π * s)) := fun s => by
    show fillPoint (c, θ s) = surgeryMap (γ (Circle.exp (2 * π * s)) : Cover)
    rw [hγ, coe_frameTube, show (2 : ℂ)⁻¹ * (Circle.exp (2 * π * s) : ℂ) =
      (2 : ℝ)⁻¹ • (Circle.exp (2 * π * s) : ℂ) by simp [Complex.real_smul],
      surgeryMap_frameMap b _ _ ⟨by norm_num, by norm_num⟩, discMap_exp b hc]
    refine congrArg fillPoint (Prod.ext rfl ?_)
    show (timeDegree b : ℝ) * (s : ℝ) / 3 = (timeDegree b : ℝ) * (2 * π * (s : ℝ)) / (6 * π)
    field_simp
    ring
  obtain ⟨g, hg1, hg⟩ : ∃ g : Deck, g.1 = 0 ∧ Γ 1 = deck₃ g (Γ 0) := by
    cases b
    · refine ⟨(0, 1), rfl, ?_⟩
      show proj (fillLift (c, θ 1)) = deck₃ (0, 1) (proj (fillLift (c, θ 0)))
      rw [← proj_fillLift_third (q := (c, θ 0)) hc]
      simp [θ, timeDegree]
    · refine ⟨-(0, 1), by simp, ?_⟩
      show proj (fillLift (c, θ 1)) = deck₃ (-(0, 1)) (proj (fillLift (c, θ 0)))
      have h := proj_fillLift_third (q := (c, θ 1)) hc
      rw [show θ 1 + 1 / 3 = θ 0 by simp [θ, timeDegree]; norm_num] at h
      rw [h]
      show _ = Multiplicative.ofAdd (-(0, 1) : Deck) •
        (Multiplicative.ofAdd ((0, 1) : Deck) • proj (fillLift (c, θ 1)))
      rw [smul_smul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, one_smul]
  refine ⟨(bundleCharacter_circleSimplex hΓ hg).trans hg1,
    bundleDegree_circleSimplex hΓ θ (fun s => ?_) ?_⟩
  · show proj (fillLift (c, θ s)) 2 = _
    rfl
  · simp [θ]

/-- **The bundle is the zero surgery along the lift, with the values on the meridian.** -/
theorem exists_isLiftMeridian_surgery {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 2 knot o coverProj) {oN : Manifold.Orientation (𝓡 3) Bundle}
    (hpres : ∀ x ∈ surgeryMap.source, o.PreservesAt oN surgeryMap x) :
    ∃ (μ : integralH1 Bundle) (e : ℤ),
      IsLiftMeridian knot o coverProj oN surgeryInclusion μ ∧ e * e = 1 ∧
        bundleCharacter μ = 0 ∧ bundleDegree μ = e := by
  obtain ⟨b, hν⟩ := exists_isZeroFramedTube h
  obtain ⟨γ, hγ⟩ := exists_meridianCurve b
  obtain ⟨hchar, hdeg⟩ := bundle_values_meridian b γ hγ
  refine ⟨_, timeDegree b, ⟨⟨2, two_pos, h⟩, frameTube b, surgeryMap, γ, hν,
    ⟨inferInstance, inferInstance, surgeryMap_source, discTube b, discTube_source b, ?_, hpres,
      fun u v s hs => ?_⟩, fun _ => rfl, hγ, rfl⟩, timeDegree_mul_self b, hchar, hdeg⟩
  · rw [surgeryMap_target, image_discTube_zero]
  · rw [coe_frameTube, coe_discTube]
    exact surgeryMap_frameMap b u v hs

end Knot.CassonGordon.Hex

end
