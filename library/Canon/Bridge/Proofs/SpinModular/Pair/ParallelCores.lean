import Canon.Bridge.Proofs.SpinModular.Pair.Loops
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeToCore

/-!
# Meridians and parallels in tubes

The tubes of a link in space carry a meridian of each chosen component, framed along it, and the
parallels through one, framed by the imaginary unit. Beside a graph off the tubes the parallels
are isotopic to the cores with a constant field.

## Main definitions

* `Canon.RibbonValue.meridians`
* `Canon.RibbonValue.parallels`

## Main results

* `Canon.RibbonValue.withLoops_parallels_isIsotopic`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace RibbonValue

universe w v u

open Skein.RibbonLevel

variable {T : Link} {τ : Fin T.numComponents → ℝ × ℂ → E3} (h : T.IsOpenTubeFamily τ) {n : ℕ}

/-- The meridians of chosen components in their tubes, each framed along its component. -/
def meridians (ι : Fin n → Fin T.numComponents) (hι : Function.Injective ι) :
    SpatialFramedLink where
  numComponents := n
  curve j t := τ (ι j) (0, unitPoint t)
  smooth j := (h.smooth (ι j)).comp (contDiff_const.prodMk
    contDiff_unitPoint)
  periodic j t := by simp only [unitPoint_add_one]
  deriv_ne_zero j t := by
    have hd : HasDerivAt (fun t : ℝ => τ (ι j) (0, unitPoint t)) _ t :=
      ((h.smooth (ι j)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_unitPoint t))
    rw [hd.deriv]
    refine fun e => ?_
    have := congrArg Prod.snd ((h.deriv_bijective (ι j) _).1 (e.trans (map_zero _).symm))
    simp [Real.pi_ne_zero, unitPoint] at this
  eq_imp i j s t e := by
    obtain ⟨hij, huv, -⟩ := h.eq_imp (ι i) (ι j) _ _ e
    refine ⟨hι hij, ?_⟩
    obtain ⟨m, hm⟩ := (Circle.exp_eq_exp.1 (Circle.coe_injective huv.symm) :
      ∃ m : ℤ, 2 * π * t = 2 * π * s + m * (2 * π))
    exact ⟨m, mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hm)⟩
  framing j t := fderiv ℝ (τ (ι j)) (0, unitPoint t) ((2 * π)⁻¹, 0)
  isFraming j :=
    { smooth := (((h.smooth (ι j)).fderiv_right (by norm_num)).comp
        (contDiff_const.prodMk contDiff_unitPoint)).clm_apply contDiff_const
      periodic := fun t => by simp only [unitPoint_add_one]
      ne_smul_deriv := fun t c e => by
        have hd : HasDerivAt (fun t : ℝ => τ (ι j) (0, unitPoint t)) _ t :=
          ((h.smooth (ι j)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_unitPoint t))
        rw [hd.deriv, ← map_smul] at e
        have := congrArg Prod.fst ((h.deriv_bijective (ι j) _).1 e)
        simp [Real.pi_ne_zero] at this }

variable {τ : Fin n → ℝ × ℂ → E3} (hθ : IsTubeSystem τ)

/-- The parallels through one in tubes, framed by the imaginary unit. -/
def parallels : FramedLink (𝓡 3) E3 :=
  ⟨n, _, hθ.isFramedLinkBand_straight (c := fun _ => 1) (w := fun _ => Complex.I)
    fun _ => Complex.I_ne_zero⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

omit [Field k] [Abelian C] [Linear k C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)] in
/-- Beside a graph off the tubes, parallels are isotopic to the cores with the constant field. -/
theorem withLoops_parallels_isIsotopic [RightRigidCategory C] (G : ClosedGraph C)
    (hG : ∀ j q, τ j q ∉ G.1.image)
    (L : FramedLink (𝓡 3) E3) (e : Fin n ≃ Fin L.numComponents)
    (hL : ∀ j t, L.band (e j) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (c : Fin n → C) (hd : Disjoint (parallels hθ).image G.1.image)
    (hd' : Disjoint L.image G.1.image) :
    (withLoops G (parallels hθ) c hd).IsIsotopic (withLoops G L (c ∘ e.symm) hd') := by
  let W : ℝ → ℂ := fun s => Complex.I * Complex.exp (-((s : ℂ) * Complex.log Complex.I))
  have hW : ∀ s, W s ≠ 0 := fun s => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  let β : Fin n → ℝ × ℝ → TangentBundle (𝓡 3) E3 := fun j p =>
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j) ⟨(p.2, ((1 - p.1 : ℝ) : ℂ)), ((0 : ℝ), W p.1)⟩
  refine withLoops_isIsotopic_of_family G (L := parallels hθ) β e (fun j => ?_)
    (fun s => hθ.isFramedLinkBand_straight (c := fun _ => ((1 - s : ℝ) : ℂ)) (w := fun _ => W s)
      fun _ => hW s) (fun j t => ?_) (fun j t => ?_) (fun s j t => hG j _) c hd hd'
  · have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
        fun p : ℝ × ℝ => (((p.2, ((1 - p.1 : ℝ) : ℂ)), ((0 : ℝ), W p.1)) :
          ModelProd (ℝ × ℂ) (ℝ × ℂ)) :=
      (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.sub contDiff_fst))).contMDiff.prodMk (contDiff_const.prodMk
          (contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
            contDiff_const).neg.cexp))).contMDiff
    erw [chartedSpaceSelf_prod] at hm
    exact ((hθ.isLocalDiffeomorph j).contMDiff.contMDiff_tangentMap (by simp)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hm)
  · exact congrArg₂ (fun a b => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j) ⟨(t, a), ((0 : ℝ), b)⟩)
      (show ((1 - (0 : ℝ) : ℝ) : ℂ) = 1 by simp) (show W 0 = Complex.I by simp [W])
  · refine Eq.trans ?_ (hL j t).symm
    exact congrArg₂ (fun a b => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j) ⟨(t, a), ((0 : ℝ), b)⟩)
      (show ((1 - (1 : ℝ) : ℝ) : ℂ) = 0 by simp) (show W 1 = 1 by
        simp [W, Complex.exp_neg, Complex.exp_log Complex.I_ne_zero])

end RibbonValue

end Canon

end
