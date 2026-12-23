/-
Invariance of Kirby-coloured Khovanov homology: the proof.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.Common
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Fixes.Independent
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Invariant.Handlebodies
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Discharge
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.SatelliteDegrees
import Canon.FoamCategories.Kirby.ColouredHomology.Statements

/-!
# Kirby-coloured Khovanov homology is an invariant of 2-handlebodies: the proof

An orientation-preserving diffeomorphism of 2-handlebodies carries the homology of one satellite to
that of the other, keeping renormalized degrees, and the homology of a satellite does not depend on
the algebra that stands for `KhR₂`.

## Main results

* `FoamCat.KirbyColour.kirbyColouredKhR_invariant_proved`: the theorem.
-/

open CategoryTheory Lasagna
open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FoamCat.KirbyColour

/-- Kirby-coloured Khovanov homology is an invariant of 2-handlebodies.

Route: as in the source, invariance is read off the comparison with the skein lasagna module.  The
homologies coloured by the halves are the cabled homologies
(`IsColouredKhR.nonempty_equiv_cabled`); by the two-handle formula
(`Lasagna.IsHandleMaps.exists_isHandleCoordinates_equiv_of_isKhRTwo`) these are summands of the
module, which a diffeomorphism carries over with their framing numbers, hence with their
renormalized degrees (`nonempty_linearEquiv_satellite`).  Classes leaving `{0, 1}ⁿ` are brought back
by periodicity (`hasPeriodicity_isKhRTwo`), left implicit in the source, as is the independence of
the algebra that stands for `KhR₂`
(`nonempty_equiv_of_isRenormalizedKirbyKhR`).  Such an algebra exists
(`KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`) and has the properties of `KhR₂` that these
steps use (`Lasagna.GlTwo.isKhRTwo_of_isFoamKhRAlgebra`).  Links related by a handle slide have a
2-handlebody in common (`Kirby.IsHandleSlide.exists_common_isTwoHandlebody`). -/
theorem kirbyColouredKhR_invariant_proved (k : Type) [Field k] [CharZero k] :
    (∃ A : Lasagna.Theory.{0} k 2, IsFoamKhRAlgebra A) ∧
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W),
        haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
        _root_.Kirby.IsTwoHandlebody L W o) ∧
    ∀ K : {A : Lasagna.Theory.{0} k 2 // IsFoamKhRAlgebra A},
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ H, IsRenormalizedKirbyKhR K.1 L H) ∧
    ∀ (K' : {A : Lasagna.Theory.{0} k 2 // IsFoamKhRAlgebra A}) (n n' : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (H H' : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)),
      IsRenormalizedKirbyKhR K.1 L H → IsRenormalizedKirbyKhR K'.1 L' H' →
      (∀ (W W' : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W']
        [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
        (o : Manifold.Orientation (𝓡∂ 4) W) (o' : Manifold.Orientation (𝓡∂ 4) W'),
        haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
        haveI : IsManifold (𝓡∂ 4) 1 W' := IsManifold.of_le (n := ∞) (by simp)
        _root_.Kirby.IsTwoHandlebody L W o → _root_.Kirby.IsTwoHandlebody L' W' o' →
        (∃ f : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W', o.Preserves o' f) →
        ∀ p, Nonempty (H p ≅ H' p)) ∧
      (L.IsotopicB L' ∨ _root_.Kirby.IsHandleSlide L L' →
        ∀ p, Nonempty (H p ≅ H' p)) := by
  refine ⟨KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl,
    fun n L => _root_.Kirby.exists_compact_isTwoHandlebody L,
    fun ⟨A, hA⟩ => ⟨fun n L => exists_isRenormalizedKirbyKhR hA L,
      fun K' n n' L L' H H' hH hH' => ?_⟩⟩
  suffices carried : _ from ⟨carried, fun moved P => ?_⟩
  · rcases moved with hiso | hslide
    · obtain ⟨W, _, _, _, _, _, o, hW, hW'⟩ :=
        _root_.Kirby.IsTwoHandlebody.exists_common_of_isotopicB hiso
      exact carried W W o o hW hW'
        ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id o⟩ P
    · obtain ⟨W, _, _, _, _, _, o, hW, hW'⟩ := hslide.exists_common_isTwoHandlebody
      exact carried W W o o hW hW'
        ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id o⟩ P
  intro W W' _ _ _ _ _ _ o o' hW hW' ⟨f, hf⟩ P
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 4) 1 W' := IsManifold.of_le (n := ∞) (by simp)
  have := hW.t2Space
  have := hW'.t2Space
  obtain ⟨T, g, η, hT, hg⟩ := hW.exists_isHandleMaps
  obtain ⟨T', g', η', hT', hg'⟩ := hW'.exists_isHandleMaps
  have hK := GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA
  obtain ⟨H₁, hH₁⟩ := exists_isRenormalizedKirbyKhR hA L'
  obtain ⟨e⟩ := nonempty_linearEquiv_satellite hT hT'
    (hg.exists_isHandleCoordinates_equiv_of_isKhRTwo hK)
    (hg'.exists_isHandleCoordinates_equiv_of_isKhRTwo hK) (hasPeriodicity_isKhRTwo hK L')
    f hf hH hH₁ P
  exact (nonempty_equiv_of_isRenormalizedKirbyKhR hH₁ hH' P).map fun e' =>
    (e.trans e').toModuleIso

end FoamCat.KirbyColour

end
