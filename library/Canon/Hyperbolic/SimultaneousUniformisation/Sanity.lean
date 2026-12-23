import Canon.Hyperbolic.LimitSet.Sanity
import Canon.Hyperbolic.SimultaneousUniformisation
import Canon.Lemmas.Kleinian.Uniformisation.FuchsianExample
import Canon.Lemmas.Kleinian.Uniformisation.HolomorphicStructure
import Canon.Lemmas.Kleinian.Uniformisation.PuncturedPlane
import Canon.Lemmas.Kleinian.Uniformisation.Uniformises
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for `Hyperbolic.IsUniformisingCovering` and `Hyperbolic.UniformisesPair`

The plane over itself and over the punctured plane, with the direction of the translations, data
that are not quotients, a closed Fuchsian surface with its mirror, and representations
that uniformise no pair.
-/

namespace SimultaneousUniformisationSanity

open Hyperbolic Kleinian.Uniformisation Set Function Topology
open scoped Manifold MatrixGroups ContDiff

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Coverings -/

/-- Inhabitant: the plane, the sphere without infinity, is the quotient of itself by the trivial
group, for the structure `i` and by the identity. -/
theorem exists_isUniformisingCovering_plane :
    ∃ X : Surface.ComplexStructure ℂ ℂ, (∀ x v : ℂ, @Eq ℂ (X.J x v) (Complex.I * v)) ∧
      IsUniformisingCovering X (1 : FundamentalGroup ℂ (0 : ℂ) →* PSL(2, ℂ))
        (range ((↑) : ℂ → OnePoint ℂ)) (fun y => Option.elim y 0 id) := by
  obtain ⟨X, hX⟩ := exists_mul_I_structure ℂ
  have hone : ∀ h : SL(2, ℂ), (h : PSL(2, ℂ)) ∈ (1 : FundamentalGroup ℂ (0 : ℂ) →* PSL(2, ℂ)).range →
      ∀ y, moebiusAtInfinity h y = y := fun h ⟨_, hh⟩ y =>
    (moebiusAtInfinity_eq_of_coe_eq ((hh.symm.trans (QuotientGroup.mk_one _).symm) :
      (h : PSL(2, ℂ)) = ((1 : SL(2, ℂ)) : PSL(2, ℂ))) y).trans (moebiusAtInfinity_one y)
  refine ⟨X, hX, OnePoint.isOpenEmbedding_coe.isOpen_range,
    fibre_eq_orbit_of_image_eq (fun h hh => ?_) ?_, ?_, ?_, fun h z hz => ?_, ?_⟩
  · rw [image_congr fun y _ => hone h hh y, image_id']
  · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
    refine ⟨fun h => ⟨1, ⟨1, (map_one _).trans (QuotientGroup.mk_one _).symm⟩, ?_⟩, ?_⟩
    · rw [moebiusAtInfinity_one, show y = z from h]
    · rintro ⟨h, hh, he⟩
      rw [hone h hh] at he
      exact OnePoint.coe_injective he
  · convert finiteHomeomorph.isCoveringMap using 1
    funext y
    show Option.elim (y : OnePoint ℂ) 0 id = finiteHomeomorph y
    rw [← coe_finiteHomeomorph y]
    rfl
  · exact fun z _ => ⟨(z : OnePoint ℂ), mem_range_self z, rfl⟩
  · have hden : h 1 0 * z + h 1 1 ≠ 0 := fun e => by
      obtain ⟨u, hu⟩ := hz
      exact OnePoint.coe_ne_infty u (hu.trans (moebiusAtInfinity_coe_pole e))
    set m : ℂ → ℂ := fun w => (h 0 0 * w + h 0 1) / (h 1 0 * w + h 1 1)
    have hm : ContDiffAt ℂ ∞ m z := by fun_prop (disch := exact hden)
    have hev : (fun w : ℂ => Option.elim (moebiusAtInfinity h w) 0 id) =ᶠ[𝓝 z] m := by
      filter_upwards [(isOpen_ne.preimage (by fun_prop :
        Continuous fun w : ℂ => h 1 0 * w + h 1 1)).mem_nhds hden] with w hw
      rw [moebiusAtInfinity_coe_div hw]
      rfl
    refine ⟨(hm.restrict_scalars ℝ).contMDiffAt.congr_of_eventuallyEq hev, fun v => ?_⟩
    exact (mfderiv_real_mul_I ((hm.contMDiffAt.congr_of_eventuallyEq hev).mdifferentiableAt
      (by simp)) v).trans (hX _ _).symm
  · refine ⟨(0 : ℂ), mem_range_self _, rfl, fun γ h hh => ?_⟩
    have hfix := hone h ⟨γ, hh.symm⟩ ((0 : ℂ) : OnePoint ℂ)
    exact ⟨(Path.refl ((0 : ℂ) : OnePoint ℂ)).cast hfix rfl, Path.refl 0,
      fun t => mem_range_self _, fun t => rfl, Subsingleton.elim _ _⟩

/-- Non-example: the identity of the plane is antiholomorphic for the conjugate structure, so it
is no uniformising covering for it. -/
theorem not_isUniformisingCovering_plane_conjugate :
    ∀ X : Surface.ComplexStructure ℂ ℂ, (∀ x v : ℂ, @Eq ℂ (X.J x v) (-(Complex.I * v))) →
      ¬ IsUniformisingCovering X (1 : FundamentalGroup ℂ (0 : ℂ) →* PSL(2, ℂ))
        (range ((↑) : ℂ → OnePoint ℂ)) (fun y => Option.elim y 0 id) := by
  intro X hX hc
  have h1 : ∀ w : ℂ, moebiusAtInfinity (1 : SL(2, ℂ)) (w : OnePoint ℂ) = w := fun w =>
    moebiusAtInfinity_one _
  have h := (hc.holomorphic 1 0 (by rw [h1]; exact mem_range_self _)).2 1
  have hfun : (fun w : ℂ => Option.elim (moebiusAtInfinity (1 : SL(2, ℂ)) w) 0 id) = id :=
    funext fun w => by rw [h1]; rfl
  rw [hfun, mfderiv_id] at h
  have h' : Complex.I * 1 = -(Complex.I * 1) := h.trans (hX _ _)
  norm_num [Complex.ext_iff] at h'

/-- Inhabitant with the marking: the exponential presents the punctured plane as the quotient of
the plane by translations, and the positive circle acts as the translation by `-2 π i`, because
its lift ends at the marked point. -/
theorem exists_isUniformisingCovering_exp :
    ∃ (X : Surface.ComplexStructure ℂ Punctured)
      (ρ : FundamentalGroup Punctured puncturedBase →* PSL(2, ℂ)),
      (∀ (x : Punctured) (v : ℂ), @Eq ℂ (X.J x v) (Complex.I * v)) ∧
        ρ (FundamentalGroup.fromPath ⟦circleLoop⟧) = translationMatrix (-(2 * Real.pi * Complex.I)) ∧
        IsUniformisingCovering X ρ (range ((↑) : ℂ → OnePoint ℂ)) expProj := by
  obtain ⟨X, hX⟩ := exists_mul_I_structure Punctured
  obtain ⟨τ, hτ, hfib, hlift, hcirc⟩ := exists_periods
  refine ⟨X, translationHom τ hτ, hX, congrArg (fun c => (translationMatrix c : PSL(2, ℂ))) hcirc, ?_⟩
  have hρ : ∀ γ (h : SL(2, ℂ)), (h : PSL(2, ℂ)) = translationHom τ hτ γ → ∀ z : ℂ,
      moebiusAtInfinity h z = ((z + τ γ : ℂ) : OnePoint ℂ) := fun γ h hh z =>
    (moebiusAtInfinity_eq_of_coe_eq (show (h : PSL(2, ℂ)) = translationMatrix (τ γ) from hh) _).trans
      (moebiusAtInfinity_translation_coe _ _)
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpen_range, fibre_eq_orbit_of_image_eq ?_ ?_,
    isCoveringMap_expProj, ?_, fun h z hz => ⟨(expProj_moebius h z hz).1, fun v => ?_⟩, ?_⟩
  · rintro h ⟨γ, hγ⟩
    rw [← range_comp]
    ext w
    simp only [mem_range, comp_apply, hρ γ h hγ.symm]
    exact ⟨fun ⟨y, hy⟩ => ⟨y + τ γ, hy⟩, fun ⟨y, hy⟩ => ⟨y - τ γ, by rw [sub_add_cancel, hy]⟩⟩
  · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
    rw [expProj_coe, expProj_coe, hfib]
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨translationMatrix (τ γ), ⟨γ, rfl⟩, moebiusAtInfinity_translation_coe _ _⟩
    · rintro ⟨h, ⟨γ, hγ⟩, he⟩
      exact ⟨γ, OnePoint.coe_injective ((hρ γ h hγ.symm y).symm.trans he)⟩
  · intro s _
    exact ⟨(Complex.log s : ℂ), mem_range_self _, Subtype.ext (Complex.exp_log s.2)⟩
  · exact (mfderiv_real_mul_I ((expProj_moebius h z hz).2.mdifferentiableAt (by simp)) v).trans
      (hX _ _).symm
  · refine ⟨(0 : ℂ), mem_range_self _, Subtype.ext Complex.exp_zero, fun γ h hh => ?_⟩
    obtain ⟨lp, Λ, hΛ, hΛlp, hΛ0, hΛ1, hlp⟩ := hlift γ
    exact ⟨{ toFun := fun t => (Λ t : OnePoint ℂ)
             continuous_toFun := OnePoint.continuous_coe.comp hΛ
             source' := by rw [hρ γ h hh, hΛ0, zero_add]
             target' := by rw [hΛ1] },
      lp, fun t => mem_range_self _, hΛlp, hlp⟩

/-- Non-example: the same covering is not compatible with the marking for a representation that
takes the positive circle to the translation by `+2 π i`. -/
theorem not_isUniformisingCovering_exp_reversed :
    ∀ (X : Surface.ComplexStructure ℂ Punctured)
      (ρ : FundamentalGroup Punctured puncturedBase →* PSL(2, ℂ)),
      ρ (FundamentalGroup.fromPath ⟦circleLoop⟧) = translationMatrix (2 * Real.pi * Complex.I) →
        ¬ IsUniformisingCovering X ρ (range ((↑) : ℂ → OnePoint ℂ)) expProj := by
  intro X ρ hρ hc
  obtain ⟨_, ⟨a, rfl⟩, -, hx⟩ := hc.exists_marking
  obtain ⟨c, lp, hcD, hclp, hlp⟩ :=
    hx (FundamentalGroup.fromPath ⟦circleLoop⟧) (translationMatrix (2 * Real.pi * Complex.I)) hρ.symm
  have h := sub_eq_of_circle (c.cast (moebiusAtInfinity_translation_coe _ a).symm rfl)
    (fun t => hcD t) (fun t => hclp t) hlp
  have h2 : 2 * (2 * Real.pi * Complex.I) = 0 := by linear_combination -h
  simp [Real.pi_ne_zero] at h2

/-- Non-example: the trivial group is too small for the exponential covering. -/
theorem not_isUniformisingCovering_exp_trivial :
    ∀ X : Surface.ComplexStructure ℂ Punctured,
      ¬ IsUniformisingCovering X (1 : FundamentalGroup Punctured puncturedBase →* PSL(2, ℂ))
        (range ((↑) : ℂ → OnePoint ℂ)) expProj := by
  intro X hc
  obtain ⟨h, ⟨_, hh⟩, he⟩ := (hc.fibre_eq_orbit ((0 : ℂ) : OnePoint ℂ) (mem_range_self _)
    ((2 * Real.pi * Complex.I : ℂ) : OnePoint ℂ)).1
    ⟨mem_range_self _, Subtype.ext (by simp [expCover, Complex.exp_two_pi_mul_I])⟩
  rw [moebiusAtInfinity_eq_of_coe_eq ((hh.symm.trans (QuotientGroup.mk_one _).symm) :
    (h : PSL(2, ℂ)) = ((1 : SL(2, ℂ)) : PSL(2, ℂ))), moebiusAtInfinity_one] at he
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    (OnePoint.coe_injective he).symm

/-- Non-example: the identity of the punctured plane is not a quotient by a representation that
takes the positive circle to the inversion `z ↦ z⁻¹`, as this moves `2` to `1/2`, although it
fixes the marked point `1`. -/
theorem not_isUniformisingCovering_inversion :
    ∀ (X : Surface.ComplexStructure ℂ Punctured)
      (ρ : FundamentalGroup Punctured puncturedBase →* PSL(2, ℂ)),
      (∃ h : SL(2, ℂ), (h : PSL(2, ℂ)) = ρ (FundamentalGroup.fromPath ⟦circleLoop⟧) ∧
        moebiusAtInfinity h ((2 : ℂ) : OnePoint ℂ) = (((2 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) →
        ¬ IsUniformisingCovering X ρ (range fun z : Punctured => ((z : ℂ) : OnePoint ℂ))
          puncturedProj := by
  intro X ρ ⟨h, hh, h2⟩ hc
  obtain ⟨-, he⟩ := (hc.fibre_eq_orbit ((2 : ℂ) : OnePoint ℂ) ⟨⟨2, two_ne_zero⟩, rfl⟩
    (((2 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)).2 ⟨h, ⟨_, hh.symm⟩, h2⟩
  rw [puncturedProj_coe _ (inv_ne_zero two_ne_zero), puncturedProj_coe _ two_ne_zero,
    Subtype.mk.injEq] at he
  norm_num at he

section General

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {s₀ : S}

/-- Non-example: a surface that is not compact is not the quotient of the whole sphere. -/
theorem not_isUniformisingCovering_univ [NoncompactSpace S] (X : Surface.ComplexStructure ℂ S)
    (ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)) (p : OnePoint ℂ → S) :
    ¬ IsUniformisingCovering X ρ univ p := by
  intro hc
  have hp : Continuous p := by
    have h := hc.isCoveringMap.continuous
    exact continuousOn_univ.1 (continuousOn_iff_continuous_domRestrict.2 h)
  have hr : range p = univ := eq_univ_of_forall fun s => by
    obtain ⟨y, -, hy⟩ := hc.surjOn (mem_univ s)
    exact ⟨y, hy⟩
  exact noncompact_univ S (hr ▸ isCompact_range hp)

/-! ### Pairs -/

/-- A uniformised surface is connected, as the image of a disc. -/
theorem preconnectedSpace_of_uniformisesPair {X Y : Surface.ComplexStructure ℂ S}
    {ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)} (h : UniformisesPair X Y ρ) :
    PreconnectedSpace S := by
  obtain ⟨-, -, -, D, -, -, hD⟩ := h
  obtain ⟨⟨e⟩, p, hp⟩ := hD 0
  have : ConnectedSpace (Metric.ball (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_ball _ _).isConnected ⟨0, by simp⟩)
  have : ConnectedSpace (D 0) := e.symm.surjective.connectedSpace e.symm.continuous
  have hs : Function.Surjective ((D 0).domRestrict p) := fun s => by
    obtain ⟨y, hy, hys⟩ := hp.surjOn (mem_univ s)
    exact ⟨⟨y, hy⟩, hys⟩
  exact (hs.connectedSpace hp.isCoveringMap.continuous).toPreconnectedSpace

/-- Non-example: the trivial representation uniformises no pair, as its limit set is empty. -/
theorem not_uniformisesPair_one (X Y : Surface.ComplexStructure ℂ S) :
    ¬ UniformisesPair X Y (1 : FundamentalGroup S s₀ →* PSL(2, ℂ)) := by
  rintro ⟨-, -, ⟨c, -, hc⟩, -⟩
  have hr : (1 : FundamentalGroup S s₀ →* PSL(2, ℂ)).range =
      (⊥ : Subgroup SL(2, ℂ)).map (QuotientGroup.mk' _) := by
    rw [Subgroup.map_bot]; exact MonoidHom.range_one
  rw [hr, Hyperbolic.LimitSetSanity.pslLimitSet_map, Subgroup.map_bot,
    Hyperbolic.LimitSetSanity.limitSet_bot] at hc
  exact (mem_empty_iff_false _).1 (hc ▸ mem_range_self (1 : Circle))

/-- Non-example: a simply connected surface has no uniformised pair. -/
theorem not_uniformisesPair_of_simplyConnected [SimplyConnectedSpace S]
    (X Y : Surface.ComplexStructure ℂ S) (ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)) :
    ¬ UniformisesPair X Y ρ := by
  rw [MonoidHom.ext (f := ρ) (g := 1) fun γ => (congrArg ρ (Subsingleton.elim γ 1)).trans (map_one ρ)]
  exact not_uniformisesPair_one X Y

/-- The notion is symmetric: the discs change places with the structures. -/
theorem uniformisesPair_symm {X Y : Surface.ComplexStructure ℂ S}
    {ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)} (h : UniformisesPair X Y ρ) :
    UniformisesPair Y X ρ := by
  obtain ⟨hinj, hdisc, hcurve, D, hd, hu, hD⟩ := h
  refine ⟨hinj, hdisc, hcurve, ![D 1, D 0], hd.symm, (union_comm _ _).trans hu, fun i => ?_⟩
  fin_cases i
  exacts [hD 1, hD 0]

/-- Conjugation by any element of `PSL(2, ℂ)` keeps the pair. -/
theorem uniformisesPair_conjugate {X Y : Surface.ComplexStructure ℂ S}
    {ρ ρ' : FundamentalGroup S s₀ →* PSL(2, ℂ)} (h : UniformisesPair X Y ρ) (a : PSL(2, ℂ))
    (hρ : ∀ γ, ρ' γ = a * ρ γ * a⁻¹) : UniformisesPair X Y ρ' :=
  h.conj hρ

end General

/-- Inhabitant: some closed surface has a Fuchsian representation that uniformises a complex
structure and its conjugate. -/
theorem exists_uniformisesPair_fuchsian :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsManifold 𝓘(ℝ, ℂ) ∞ S) (s₀ : S) (X Y : Surface.ComplexStructure ℂ S)
      (ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)),
      CompactSpace S ∧ (∀ (s : S) (v : ℂ), @Eq ℂ (X.J s v) (Complex.I * v)) ∧
        (∀ s, Y.J s = -X.J s) ∧ UniformisesPair X Y ρ :=
  exists_fuchsian_uniformisesPair

end

end SimultaneousUniformisationSanity
