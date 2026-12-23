/-
Nielsen-Thurston types on the sphere with four marked points read from the older classes.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.CircleStabiliser
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.Surface.NielsenThurston
import Canon.Lemmas.Surface.PuncturedPlane
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Transport

/-!
# Types of classes of the sphere with four marked points

A diffeomorphism that is isotopic to the identity fixing the marked points is trivial in
`Surface.Mod`, so equality and finite order of its older class carry over. A diffeomorphism that
keeps the image of the circle round `-1` and `0` in a plane chart is reducible: two of the three
marked points of the chart lie inside, one outside, so the image is essential.

## Main results

* `Export.SphereFour.mk_eq_mk_of_other_eq`: equal older classes give equal classes;
* `Export.SphereFour.isPeriodic_of_other_isOfFinOrder`: finite older order gives periodicity;
* `Export.SphereFour.isReducible_of_image_circle`: keeping the circle gives reducibility.
-/

noncomputable section

open Set Function Topology
open Canon.FourPuncturedSphere
open scoped Manifold ContDiff

namespace Export.SphereFour

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] {o : Manifold.Orientation I S} {P : Set S}

/-- A diffeomorphism isotopic to the identity fixing the marked points has trivial class. -/
theorem mk_eq_one_of_isSmoothlyIsotopicToId (f : _root_.Surface.diffeoGroup o P)
    (hf : Canon.IsSmoothlyIsotopicToId I P (f : S ≃ₜ S)) :
    (QuotientGroup.mk f : _root_.Surface.Mod o P) = 1 := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩ := hf
  rw [QuotientGroup.eq_one_iff, _root_.Surface.mem_smoothIsotopicToOne]
  have hFt : ∀ t, ContMDiff I I ∞ fun x => F (t, x) :=
    fun t => hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hGt : ∀ t, ContMDiff I I ∞ fun x => G (t, x) :=
    fun t => hG.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : ℝ → S ≃ₜ S := fun t =>
    { toFun := fun x => F (1 - t, x)
      invFun := fun x => G (1 - t, x)
      left_inv := fun x => hGF _ x
      right_inv := fun x => hFG _ x
      continuous_toFun := (hFt _).continuous
      continuous_invFun := (hGt _).continuous }
  have hτ : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × S => (c * p.1, p.2)) := fun c =>
    (((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨Φ, fun t => (_root_.Surface.mem_diffeoGroup_iff_other o P).2 ⟨⟨hFt _, hGt _⟩, ?_,
    (image_congr fun p hp => hP _ p hp).trans (image_id' P)⟩,
    hF.comp ((((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk
      contMDiff_snd), ?_, ?_⟩
  · exact Canon.IsSmoothlyIsotopicToId.isOrientationPreserving (P := P) o.toOther
      ⟨fun p => F ((1 - t) * p.1, p.2), fun p => G ((1 - t) * p.1, p.2), hF.comp (hτ _),
        hG.comp (hτ _), fun _ x => hGF _ x, fun _ x => hFG _ x, fun _ p hp => hP _ p hp,
        fun x => by simp only [mul_zero, h0], fun x => by simp only [mul_one]; rfl⟩
  · ext x
    change F (1 - 0, x) = _
    rw [sub_zero, h1]
  · ext x
    change F (1 - 1, x) = x
    rw [sub_self, h0]

/-- Equal older mapping classes give equal mapping classes. -/
theorem mk_eq_mk_of_other_eq {f g : _root_.Surface.diffeoGroup o P}
    (h : Canon.MappingClassGroup.mk o.toOther P (_root_.Surface.diffeoGroupEquivOther o P f) =
      Canon.MappingClassGroup.mk o.toOther P (_root_.Surface.diffeoGroupEquivOther o P g)) :
    (QuotientGroup.mk f : _root_.Surface.Mod o P) = QuotientGroup.mk g := by
  have h1 := mk_eq_one_of_isSmoothlyIsotopicToId (f⁻¹ * g)
    (Canon.MappingClassGroup.mk_eq_mk_iff.1 h)
  rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one] at h1

/-- A diffeomorphism whose older class has finite order has periodic class. -/
theorem isPeriodic_of_other_isOfFinOrder {f : _root_.Surface.diffeoGroup o P}
    (h : IsOfFinOrder
      (Canon.MappingClassGroup.mk o.toOther P (_root_.Surface.diffeoGroupEquivOther o P f))) :
    _root_.Surface.Mod.IsPeriodic (QuotientGroup.mk f : _root_.Surface.Mod o P) := by
  obtain ⟨k, hk, hfk⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine _root_.Surface.Mod.isPeriodic_of_isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, ?_⟩)
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one]
  refine mk_eq_mk_of_other_eq ?_
  rw [map_pow, map_pow, hfk, map_one, map_one]

end Classes

/-- The complement of the three points of the plane. -/
abbrev PuncturedPlane : Type :=
  ↥((points : Set ℂ)ᶜ)

/-- The circle round `-1` and `0` avoids the three points. -/
theorem circleSet_subset : circleSet ⊆ (points : Set ℂ)ᶜ := by
  intro z hz hzp
  rw [circleSet_eq, Metric.mem_sphere, dist_eq_norm] at hz
  simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff] at hzp
  rcases hzp with rfl | rfl | rfl <;> norm_num at hz

/-- The circle round `-1` and `0` in the punctured plane is a simple closed curve, neither
contractible nor peripheral. -/
theorem essential_circleSet :
    _root_.Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' circleSet : Set PuncturedPlane) ∧
      ¬ _root_.Surface.IsContractibleCurve (Subtype.val ⁻¹' circleSet : Set PuncturedPlane) ∧
      ¬ _root_.Surface.IsPeripheralLoop (Subtype.val ⁻¹' circleSet : Set PuncturedPlane) := by
  have hS : Metric.sphere (-(1 / 2) : ℂ) (9 / 10) ⊆ (points : Set ℂ)ᶜ :=
    circleSet_eq ▸ circleSet_subset
  have hr : (0 : ℝ) < 9 / 10 := by norm_num
  rw [circleSet_eq]
  have hmem : ∀ z : Circle, (-(1 / 2) : ℂ) + ((9 / 10 : ℝ) : ℂ) * (z : ℂ) ∈ (points : Set ℂ)ᶜ :=
    fun z => hS (by simp [mem_sphere_iff_norm, Circle.norm_coe])
  let γ : C(Circle, PuncturedPlane) := ⟨fun z => ⟨_, hmem z⟩, by fun_prop⟩
  have hγ : IsEmbedding γ := by
    refine IsEmbedding.of_comp γ.continuous continuous_subtype_val ?_
    refine ((by fun_prop : Continuous fun z : Circle =>
      (-(1 / 2) : ℂ) + ((9 / 10 : ℝ) : ℂ) * (z : ℂ)).isClosedEmbedding ?_).isEmbedding
    intro z w h
    exact Circle.ext (mul_left_cancel₀ (by norm_num) (add_left_cancel h))
  have hrange : range γ = Subtype.val ⁻¹' Metric.sphere (-(1 / 2) : ℂ) (9 / 10) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      simp [γ, mem_sphere_iff_norm, Circle.norm_coe]
    · intro hx
      rw [mem_preimage, mem_sphere_iff_norm] at hx
      refine ⟨⟨((x : ℂ) - -(1 / 2)) / ((9 / 10 : ℝ) : ℂ), ?_⟩, Subtype.ext ?_⟩
      · show _ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, hx, Complex.norm_real]
        norm_num
      · show (-(1 / 2) : ℂ) + ((9 / 10 : ℝ) : ℂ) *
          (((x : ℂ) - -(1 / 2)) / ((9 / 10 : ℝ) : ℂ)) = x
        rw [mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
  refine ⟨⟨γ, hγ, hrange⟩, ?_, ?_⟩
  · rintro hc
    rw [← hrange] at hc
    have hn := ((_root_.Surface.isContractibleCurve_iff_forall_parametrisation _).1 hc).2 γ hγ rfl
    -- the direction seen from the point `-1` inside has degree one
    have hne : ∀ x : PuncturedPlane, (x : ℂ) + 1 ≠ 0 := fun x hx => x.2 <| by
      rw [add_eq_zero_iff_eq_neg.1 hx]
      simp [points]
    have hdir : Continuous fun x : PuncturedPlane =>
        ((x : ℂ) + 1) / (‖(x : ℂ) + 1‖ : ℂ) :=
      (continuous_subtype_val.add continuous_const).div
        (Complex.continuous_ofReal.comp (continuous_subtype_val.add continuous_const).norm)
        fun x => by simpa using hne x
    have hdirC : ∀ x : PuncturedPlane,
        ((x : ℂ) + 1) / (‖(x : ℂ) + 1‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun x => by
      show _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (hne x))]
    let dir : C(PuncturedPlane, Circle) := ⟨fun x => ⟨_, hdirC x⟩, hdir.subtype_mk hdirC⟩
    let v : unitInterval × Circle → ℂ := fun p =>
      (((1 - (p.1 : ℝ)) / 2 : ℝ) : ℂ) + ((9 / 10 : ℝ) : ℂ) * (p.2 : ℂ)
    have hv : ∀ p, v p ≠ 0 := fun p h => by
      have h2 := congrArg norm (add_eq_zero_iff_eq_neg.1 h)
      rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe] at h2
      have h3 := p.1.2.1
      have h4 := p.1.2.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)] at h2
      linarith
    have hvC : ∀ p, v p / (‖v p‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun p => by
      show _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (hv p))]
    have hvc : Continuous fun p => v p / (‖v p‖ : ℂ) := by
      have h : Continuous v := by fun_prop
      exact h.div (Complex.continuous_ofReal.comp h.norm) fun p => by simpa using hv p
    have hH : (dir.comp γ).Homotopic (ContinuousMap.id Circle) := ⟨{
      toFun := fun p => ⟨_, hvC p⟩
      continuous_toFun := hvc.subtype_mk hvC
      map_zero_left := fun z => by
        apply Circle.ext
        show v (0, z) / (‖v (0, z)‖ : ℂ) = ((γ z : ℂ) + 1) / (‖(γ z : ℂ) + 1‖ : ℂ)
        have e : v (0, z) = (γ z : ℂ) + 1 := by
          simp [v, γ]
          ring
        rw [e]
      map_one_left := fun z => by
        apply Circle.ext
        show v (1, z) / (‖v (1, z)‖ : ℂ) = (z : ℂ)
        simp [v, Circle.norm_coe] }⟩
    obtain ⟨y, hy⟩ := hn.comp_right dir
    exact Circle.not_nullhomotopic_id ⟨y, hH.symm.trans hy⟩
  · rintro ⟨f, hf, hfC⟩
    have hU : ((points : Set ℂ)ᶜ)ᶜ.Finite := by
      rw [compl_compl]
      exact points.finite_toSet
    have h := (_root_.Surface.PuncturedPlane.exists_isClosedEmbedding_iff hU hr hS).1 ⟨f, hf, hfC⟩
    have hm : (-1 : ℂ) ∈ Metric.ball (-(1 / 2) : ℂ) (9 / 10) := by norm_num [dist_eq_norm]
    have hz : (0 : ℂ) ∈ Metric.ball (-(1 / 2) : ℂ) (9 / 10) := by norm_num [dist_eq_norm]
    rcases h with ⟨v, hv⟩ | h
    · rw [compl_compl] at hv
      have h1 : (-1 : ℂ) ∈ ({v} : Set ℂ) := hv ▸ ⟨by simp [points], hm⟩
      have h2 : (0 : ℂ) ∈ ({v} : Set ℂ) := hv ▸ ⟨by simp [points], hz⟩
      rw [mem_singleton_iff] at h1 h2
      norm_num [← h2] at h1
    · have h1 := h (by simp [points] : (1 : ℂ) ∈ ((points : Set ℂ)ᶜ)ᶜ)
      norm_num [dist_eq_norm] at h1

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The image of the circle round `-1` and `0` in a plane chart is a system of essential
curves. -/
theorem isEssentialCurveSystem_image_circle {ψ : ℂ → M} {P : Finset M} (hψ : IsPlaneChart ψ P) :
    _root_.Surface.IsEssentialCurveSystem (𝓡 2) (P : Set M) (ψ '' circleSet) := by
  obtain ⟨p, hr, hP⟩ := hψ.exists_infinity
  have hinj := hψ.isOpenEmbedding.injective
  have hint : (𝓡 2).interior M = univ := ModelWithCorners.interior_eq_univ
  have himage : ψ '' ((points : Set ℂ)ᶜ) = (𝓡 2).interior M \ (P : Set M) := by
    rw [hint, hP]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_univ _, fun h => ?_⟩
      rcases h with h | ⟨q, hq, hqz⟩
      · exact (hr ▸ mem_range_self z : ψ z ∈ ({p}ᶜ : Set M)) h
      · exact hz (hinj hqz ▸ hq)
    · rintro ⟨-, hx⟩
      obtain ⟨z, rfl⟩ : x ∈ range ψ := by
        rw [hr]
        exact fun h => hx (Or.inl h)
      exact ⟨z, fun hz => hx (Or.inr ⟨z, hz, rfl⟩), rfl⟩
  let e : PuncturedPlane ≃ₜ ↥((𝓡 2).interior M \ (P : Set M)) :=
    (hψ.isOpenEmbedding.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himage)
  have he : ∀ x, (e x : M) = ψ (x : ℂ) := fun x => rfl
  have hC : e '' (Subtype.val ⁻¹' circleSet) =
      Subtype.val ⁻¹' (ψ '' circleSet) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, (he x).symm⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨⟨z, circleSet_subset hz⟩, hz, Subtype.ext ((he _).trans hzy)⟩
  obtain ⟨h1, h2, h3⟩ := essential_circleSet
  refine _root_.Surface.isEssentialCurveSystem_of_essential
    (himage ▸ image_mono circleSet_subset) ?_
  rw [← hC]
  refine ⟨_root_.Surface.CurveSystem.isSimpleClosedCurve_image_homeomorph h1 e,
    fun h => h2 ((_root_.Surface.CurveSystem.isContractibleCurve_image_homeomorph_iff e _).1 h), ?_⟩
  rintro ⟨f, hf, hfC⟩
  refine h3 ⟨e.symm ∘ f, e.symm.isClosedEmbedding.comp hf, ?_⟩
  rw [image_comp, hfC, ← image_comp, e.symm_comp_self, image_id]

/-- A diffeomorphism keeping the image of the circle in a plane chart has reducible class. -/
theorem isReducible_of_image_circle {o : Manifold.Orientation (𝓡 2) M} {ψ : ℂ → M} {P : Finset M}
    (hψ : IsPlaneChart ψ P) {f : _root_.Surface.diffeoGroup o (P : Set M)}
    (hf : (f : M ≃ₜ M) '' (ψ '' circleSet) = ψ '' circleSet) :
    _root_.Surface.Mod.IsReducible (QuotientGroup.mk f : _root_.Surface.Mod o (P : Set M)) :=
  ⟨f, rfl, _, isEssentialCurveSystem_image_circle hψ, hf⟩

end Surface

end Export.SphereFour

end
