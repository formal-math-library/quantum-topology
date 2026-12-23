/-
Proof of the monoidality of the graded theory of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.Bridge.Proofs.CGP.State.Assembly
import Canon.Bridge.Proofs.CGP.State.Pants.ImagePants
import Canon.Bridge.Proofs.CGP.State.Pants.Scalars
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Bridge.Proofs.CGP.State.UnitBallTranslation
import Canon.CGP.GradedStateSpace.Statements

/-!
# Monoidality of the graded vector spaces of decorated surfaces

The proof transfers the monoidal functor of the parallel presentation of decorated cobordisms.
-/

open scoped TensorProduct
open BordismB CategoryTheory MonoidalCategory

-- the statement preserves the empty coproduct through finite colimits; keep it so over the imports
attribute [local instance 2000] Limits.PreservesFiniteColimits.preservesFiniteColimits

namespace CGP

/-- **Monoidality of the graded theory** (Blanchet, Costantino, Geer, Patureau-Mirand,
Corollary 5.5, with Theorem 5.4).

Route: the proof of Corollary 5.5, run on the parallel presentation of decorated cobordisms
(`Canon.DecoratedCobordism`) and carried over. The comparison, a departure: cobordisms and their
values are read there by `CGP.isMonoidalTranslation_toOther`, and the functor is carried over by
`CGP.IsMonoidalTranslation.exists_monoidal_gradedStateSpace`, through scalars of the pants and of
the unit ball, as the two presentations agree on those only up to a reflection and a change of
colours (`CGP.Translation.exists_scalars_of_images`). The functor there,
`Canon.IsStatePairing.exists_isMonoidalFunctor_of_not_dvd`, follows the source. Theorem 5.4: `Pᵗ` is
natural by `IsStatePairing.pantsProduct_natural`, bijective and homogeneous by
`bijective_pantsProduct` and `map_pantsProduct_part`. Proposition 3.9, multiplicative values:
`IsStatePairing.exists_test_disjointUnion`. Exercise 4.20, pants of pants act alike:
`IsStatePairing.vector_eq_of_pants_assoc`; merging spheres is injective:
`IsStatePairing.injective_merge_of_snake`, by a snake of grading spheres in place of the reversed
pants. The unit relation, a ball in a hole of the pants does nothing:
`IsStatePairing.vector_eq_of_pants_unit` on the right, `IsStatePairing.vector_eq_unit_left` on the
left. Proposition 4.8, the cut of the sphere of the unit:
`IsStatePairing.exists_test_cut_gradingSphere_zero`. Proposition 4.28, shifts act by the degree:
`IsStatePairing.vector_degreeShift_gradingSphere_eq_smul`. Theorem 4.26, spheres span:
`IsStatePairing.exists_normalForm`, by induction on the components from the connected case
`IsStatePairing.exists_isSpanningFamily_gradingSphere`. Lemma 4.22, finite dimension:
`finite_gradedStateSpace`. -/
theorem exists_monoidal_gradedStateSpace_proved {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ∃ (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
        (GradedStateSpace S ⟶ GradedStateSpace T))
      (P : ∀ S T : DecoratedSurface r,
        GradedStateSpace S ⊗ GradedStateSpace T ≅ GradedStateSpace (S.sum T))
      (u₀ : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
        GradedStateSpace (DecoratedSurface.empty r)),
      (∀ S : DecoratedSurface r,
        GradedObject.isFiniteDimensional ℤ (ULift.{1} ℂ) (GradedStateSpace S)) ∧
      (∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T), IsGradedStateMap M (map M)) ∧
      (∀ S T : DecoratedSurface r, IsTensorMap S T (P S T).hom) ∧
      IsUnitMap u₀.hom ∧
      IsMonoidalCobordismFunctor GradedStateSpace map P u₀ ∧
      ∀ (S T : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
        (k' : Fin T.numComponentsB → ℤ) (d : ℤ) (h : ∑ i, k i + ∑ i, k' i = d)
        (h' : ∑ i, Fin.append k k' i = d),
        Submodule.span ℂ
            {z : StateSpace r ((S.sum T).sum (sphere r (-d))) |
              ∃ x ∈ gradedMultidegreePart S k (∑ i, k i) rfl,
              ∃ y ∈ gradedMultidegreePart T k' (∑ i, k' i) rfl,
                (GradedObject.Monoidal.ιTensorObj (GradedStateSpace S) (GradedStateSpace T)
                  (∑ i, k i) (∑ i, k' i) d h ≫ (P S T).hom d).hom (x ⊗ₜ[ULift.{1} ℂ] y) = z} =
          gradedMultidegreePart (S.sum T) (Fin.append k k') d h' := by
  have : r.AtLeastTwo := ⟨hr⟩
  have hF : IsMonoidalTranslation (toOtherTranslation r) :=
    isMonoidalTranslation_toOther h4
  exact hF.exists_monoidal_gradedStateSpace h4 isDiffeomorphic_toOther_relabel
    (isDiffeomorphic_state_toOther_degreeShift hF) fun P hP ↦
      Translation.exists_scalars_of_images h4 hP isDiffeomorphic_toOther_sphereImage
        isDiffeomorphic_state_toOther_sphereImage

end CGP
