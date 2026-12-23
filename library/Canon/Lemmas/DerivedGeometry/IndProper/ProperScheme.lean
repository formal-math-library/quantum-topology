import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.AlgebraicGeometry.ProperInduction
import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableDescent
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableEverywhere

/-!
# De Rham prestacks of proper morphisms are universally left adjointable

The de Rham prestacks of schemes are those of their functors of points.  If closed immersions and
projections from products with the projective line give universally left adjointable maps of
them, and pullback along jointly surjective families detects zero sheaves over every affine
point, then so does every proper morphism of separated schemes of finite type: by Chow's lemma
it is covered by morphisms which are closed immersions into products with lines, followed by the
projections, and left adjointability descends along such a cover.

## Main results

* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_of_isProper`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k]

/-- The de Rham prestack of a scheme over the ring, functorially. -/
abbrev schemeDeRham : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k :=
  Scheme.schemePoints (CommRingCat.of k) ⋙ functorDeRham k

variable {k} [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]
  [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

/-- **Proper morphisms give universally left adjointable maps of de Rham prestacks**, once closed
immersions and projections from lines do, universally left adjointable maps are left adjointable
at every map into their target and jointly surjective families detect zero sheaves. -/
theorem isUniversallyLeftAdjointable_of_isProper [IsNoetherianRing k]
    (hclosed : ∀ {X Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (f : X ⟶ Y),
      IsSeparatedFiniteType Y → IsClosedImmersion f.left →
        IsUniversallyLeftAdjointable ((schemeDeRham k).map f))
    (hline : ∀ X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)), IsSeparatedFiniteType X →
      IsUniversallyLeftAdjointable
        ((schemeDeRham k).map (productProjection X (projectiveLine k).hom)))
    (hat : ∀ {X V U : Prestack k} (f : X ⟶ V), IsUniversallyLeftAdjointable f →
      ∀ g : U ⟶ V, IsLeftAdjointableAt f g)
    (hsurj : ∀ {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}, IsSeparatedFiniteType X →
      ∀ {ι : Type u} [Finite ι] (Z : ι → Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (g : ∀ i, Z i ⟶ X), (∀ x : X.left, ∃ i z, (g i).left z = x) →
        ∀ {V : Prestack k} (m : (schemeDeRham k).obj X ⟶ V) (A : (animatedAlgebras k) _⦋0⦌)
          (t : Spec A ⟶ V) (M : qcohHo.obj (op (fibreProduct m t))),
          (∀ i, IsZero ((sheafPullback (fibreProduct.mapLeft
            (f := (schemeDeRham k).map (g i) ≫ m) ((schemeDeRham k).map (g i)) rfl)).obj M)) →
            IsZero M)
    {X Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (f : X ⟶ Y)
    (hY : IsSeparatedFiniteType Y) [IsProper f.left] :
    IsUniversallyLeftAdjointable ((schemeDeRham k).map f) := by
  refine prop_of_isProper (fun _ _ φ => IsUniversallyLeftAdjointable ((schemeDeRham k).map φ))
    hclosed hline (fun g₁ g₂ _ _ _ h₁ h₂ => ?_) (fun φ hY' hφ ι _ Z g hg _ hW hWf => ?_) f hY
  · rw [Functor.map_comp]
    exact h₂.comp (fun A t => hat _ h₁ _)
  · exact IsUniversallyLeftAdjointable.of_forall_comp
      (g := fun i => (schemeDeRham k).map (g i)) (fun i A t => hat _ (hW i) _)
      (fun A t => hsurj (IsSeparatedFiniteType.of_isProper φ hY') Z g hg _ A t)
      (fun i => (schemeDeRham k).map_comp (g i) φ ▸ hWf i)

end DerivedGeometry.Prestack

end
