/-
The dichromatic invariant of a finite group as a count of colourings of a presentation.
-/
import Canon.Lemmas.Dichromatic.Evaluation
import Canon.Lemmas.Dichromatic.RepInclusion
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# The values of the dichromatic invariant of a finite group

For an inclusion of `Rep G` in `Z(Vec_G)` the assumptions of `Dichromatic.IsInvariant` hold, so
its values are the numbers of colourings of the presentations by dotted framed links.

## Main results

* `Dichromatic.IsUnitDegreeInclusion.isInvariant_iff`.
-/

open CategoryTheory MonoidalCategory Limits
open TensorCat TensorCat.VecG groupCohomology ReshetikhinTuraev
open scoped Manifold ContDiff

noncomputable section

namespace Dichromatic

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : Type} [Group G] [Finite G]
  {F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))} [F.Monoidal]

/-- The values of the dichromatic invariant of a finite group on a manifold without boundary are
the numbers of colourings of the presentations. -/
theorem IsUnitDegreeInclusion.isInvariant_iff (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (W : Type*) [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] [BoundarylessManifold I W] (o : Manifold.Orientation I W) (z : k) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    IsInvariant k (doubleTwist k G) F W o z ↔
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (m : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (e : Fin m → Component w) (d : Set (Fin m)),
        Braid.IsFramedClosure w L e ∧ Kirby.IsDottedPresentation L d W o ∧
          z = (Nat.card {ψ : Fin n → G //
            (∀ j, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of j)) = ψ j) ∧
              (∀ j, Component.mk w j ∈ e '' d ∨ ψ j = 1) ∧
              ∀ j, FreeGroup.lift ψ (loopWord w j) = 1} : k) := by
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  have hD := (isModular_doubleTwist k G).1
  have hfus := hD.1
  have hsph := isSphericalFusion_fdRep (k := k) hC
  constructor
  · rintro ⟨-, -, -, -, -, -, -, -, -, -, -, n, w, m, L, e, d, hw, hL, _, _, _, rfl⟩
    exact ⟨n, w, m, L, e, d, hw, hL, hF.linkInvariant_eq w _⟩
  · rintro ⟨n, w, m, L, e, d, hw, hL, rfl⟩
    have hpiv := hF.isPivotalFunctor hC
    have hG : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have : Finite (SimpleClass (FDRep k G)) := SimpleClass.finite_of_isFiniteAbelian k _
    have : Finite (SimpleClass (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))) :=
      SimpleClass.finite_of_isFiniteAbelian k _
    let _ := Fintype.ofFinite (SimpleClass (FDRep k G))
    let _ := Fintype.ofFinite (SimpleClass (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))))
    have := IsLocallyFinite.hasFiniteBiproducts (k := k)
      (C := DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))
    refine ⟨hsph, hF.additive, hF.linear, ⟨hD, ?_⟩, fun Y hY => doubleTwist_app_eq_id_of_mugerCenter hY,
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X,
      fun Y _ => IsLocallyFinite.bijective_algebraMap_end k Y, ?_, ?_, ?_,
      ModelWithCorners.Boundaryless.boundary_eq_empty,
      n, w, m, L, e, d, hw, hL, inferInstance, inferInstance, inferInstance,
      (hF.linkInvariant_eq w _).symm⟩
    · rw [show twistPivotal (doubleTwist k G) hD.2.1 = _ from twistPivotal_pivotalTwist]
      exact hpiv
    · rw [kirbyDim_fdRep]
      exact hG
    · rw [premodularDim_doubleTwist]
      exact pow_ne_zero 2 hG
    · rw [hF.transparentDim_eq_one]
      exact one_ne_zero

end Dichromatic
