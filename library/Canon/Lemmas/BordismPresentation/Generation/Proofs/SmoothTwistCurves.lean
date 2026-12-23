/-
Realised twists about isotopic curves of a standard closed component.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.AxisBands
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.ChainCurves
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HandleInsert
import Canon.Lemmas.BordismPresentation.Generation.Proofs.TwistRelations
import Canon.Lemmas.BordismPresentation.Generation.Proofs.TwistSystem
import Canon.Lemmas.BordismPresentation.Generation.Standard.BuildModel
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Twists about smooth curves and their isotopic copies

The middle circle of an annulus in a closed bordism of surfaces carries a Dehn twist whichever
orientation the annulus has, and on a connected closed bordism of positive genus twists about
isotopic curves are equal.  A standard closed component with `g` handles has genus `g`.

## Main results

* `BordismPresentation.Generation.exists_isDehnTwist_of_injective`: the twist of an annulus.
* `BordismPresentation.Generation.eq_of_isDehnTwist_of_isotopic`: independence of the isotopy
  class of the curve.
* `BordismPresentation.Generation.isOfType_closedComponentValue`: the type of the component.
-/

open Set Function
open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB
open BordismPresentation.Model
open Manifold (Orientation)

noncomputable section

namespace BordismPresentation.Generation

open Surface (circleOrientation IsDehnTwist IsotopicWithCompactSupport IsOfType)

section General

variable {M N : ClosedOrientedManifold 1} {S : BordismB M N}

/-- An injective smooth annulus with bijective differential carries a Dehn twist about its middle
circle: read backwards round the circle if need be, it preserves orientation. -/
theorem exists_isDehnTwist_of_injective {e : Circle × Icc (0 : ℝ) 1 → S.carrier}
    (he : Injective e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p)) :
    ∃ τ, IsDehnTwist S.orientation (∅ : Set S.carrier)
      (e '' {p | (p.2 : ℝ) = 1 / 2}) τ := by
  let o₀ := circleOrientation.prod (Orientation.icc 0 1)
  -- from an annulus of the right sign
  have key : ∀ f : Circle × Icc (0 : ℝ) 1 → S.carrier, Injective f →
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ f → o₀.Preserves S.orientation f →
      ∃ τ, IsDehnTwist S.orientation (∅ : Set S.carrier) (f '' {p | (p.2 : ℝ) = 1 / 2}) τ := by
    intro f hf hfs hfo
    obtain ⟨r, hre, hro⟩ := Surface.AnnulusExtension.exists_twist S.orientation hf hfs
      (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hfo) (P := ∅) (disjoint_empty _)
    exact ⟨_, f, r, (hfs.continuous.isClosedEmbedding hf).isEmbedding, hfs, hfo,
      disjoint_empty _, rfl, hre, hro, rfl⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  let p₀ : Circle × Icc (0 : ℝ) 1 := (1, ⟨0, left_mem_Icc.2 zero_le_one⟩)
  rcases Orientation.preservesAt_or_neg o₀ S.orientation (hbij p₀) with h | h
  · exact key e he hsm fun p => Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ (hsm.of_le (by simp)).contMDiffOn (fun x _ => hbij x)
      (mem_univ p₀) h (mem_univ p)
  · have hneg : o₀.Preserves (-S.orientation) e := fun p =>
      Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ isPreconnected_univ
        (hsm.of_le (by simp)).contMDiffOn (fun x _ => hbij x) (mem_univ p₀) h (mem_univ p)
    let ι : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map (fun z => z⁻¹) id
    have hι : Involutive ι := fun p => Prod.ext (inv_inv _) rfl
    have hιs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ ι :=
      ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd
    have hιo : o₀.Preserves (-o₀) ι := by
      rw [← Orientation.neg_prod]
      exact Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
        (fun x => Orientation.preservesAt_id _ x)
        ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
    have heo : (-o₀).Preserves S.orientation e := Orientation.neg_preserves_iff.2 hneg
    obtain ⟨τ, hτ⟩ := key (e ∘ ι) (he.comp hι.injective) (hsm.comp hιs) fun p =>
      Orientation.PreservesAt.comp (heo (ι p)) (hιo p)
        (hsm.mdifferentiableAt (by simp)) (hιs.mdifferentiableAt (by simp))
    refine ⟨τ, ?_⟩
    rwa [image_comp, show ι '' {p | (p.2 : ℝ) = 1 / 2} = {p | (p.2 : ℝ) = 1 / 2} from
      subset_antisymm (image_subset_iff.2 fun p hp => hp) fun p hp => ⟨ι p, hp, hι p⟩] at hτ

variable [IsEmpty M.carrier] [IsEmpty N.carrier] {g : ℕ} {c c' : Set S.carrier}
  {τ τ' : Surface.Mod S.orientation (∅ : Set S.carrier)}

/-- **Twists about isotopic curves are equal.** -/
theorem eq_of_isDehnTwist_of_isotopic (hS : IsOfType S.carrier g 0 0) (hg : 1 ≤ g)
    (h : IsDehnTwist S.orientation ∅ c τ) (h' : IsDehnTwist S.orientation ∅ c' τ')
    (hcc' : IsotopicWithCompactSupport c c') : τ = τ' :=
  inv_injective (injective_homeoClass hS hg (Surface.IsLeftDehnTwist.eq_of_isotopic
    (Sg := closedOriented hS) (isLeftDehnTwist_homeoClass h) (isLeftDehnTwist_homeoClass h')
    (hcc'.image (surfaceEquiv S).toHomeomorph)))

end General

variable {M N M' N' : ClosedOrientedManifold 1}

/-- An annulus inside a piece of a bordism carries a Dehn twist about the image of its middle
circle. -/
theorem exists_isDehnTwist_image {P : BordismB M N} {S : BordismB M' N'}
    {f : P.carrier → S.carrier} (hf : IsInteriorPiece P S f)
    {e : Circle × Icc (0 : ℝ) 1 → P.carrier} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves P.orientation e)
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (e p)) :
    ∃ τ, IsDehnTwist S.orientation (∅ : Set S.carrier)
      (f '' (e '' {p | (p.2 : ℝ) = 1 / 2})) τ := by
  have hd := fun p => hf.isLocalDiffeomorphAt _ (hint p)
  rw [← image_comp]
  refine exists_isDehnTwist_of_injective (hf.injective.comp he)
    (fun p => (hd p).contMDiffAt.comp p (hsm p)) fun p => ?_
  rw [mfderiv_comp p ((hd p).mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))]
  exact ((hd p).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor p)

section Component

variable {I : BuildInput} (hA : I.data.IsAnomalyFree) {ι : I.mul.carrier → ℂ}

/-- The standard closed component with `g` handles of an input of the circle is a closed surface
of genus `g`. -/
theorem isOfType_closedComponentValue (hI : I.IsCircleInput) (g : ℕ) :
    IsOfType (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence.{0} g)).carrier g 0 0 :=
  isOfType_closedComponentSentence (dataHom I.data) (classOf_mul hI) (classOf_comul hI)
    (classOf_unit hI) (classOf_counit hI) g

end Component

end BordismPresentation.Generation
