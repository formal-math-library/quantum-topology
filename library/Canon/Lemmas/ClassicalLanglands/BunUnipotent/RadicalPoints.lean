/-
Points of the unipotent radical on affine schemes and the arrows of its cospan on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalCospan
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartFrame

/-!
# Points of the radical and arrows on two charts

Points of the unipotent radical with values in an algebra are the maps of its spectrum to `N`,
and conjugation by a point of the torus is conjugation in `B`. So a pair of points on the charts
is an arrow of the cospan exactly when it intertwines the transitions `g' τ` and `g τ` in `B`.

## Main results

* `HopfAlgebra.BorelTorus.radicalPoint_act`: conjugation, in `B`.
* `HopfAlgebra.BorelTorus.carries_iff`: the arrows.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj TensorProduct
open PositiveGradedBialgebra BunUnipotent BunUnipotent.Cospan

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {A B : CommAlgCat.{u} k}

/-- The points of the radical as maps of spectra. -/
def radicalPoint (A : CommAlgCat.{u} k) :
    Points k (H ⧸ P.radical) A ≃* (affineBase A ⟶ P.radicalGroup) :=
  Generators.specPointsEquiv A

/-- The points of the radical are natural in the algebra. -/
theorem affineMap_radicalPoint (f : A ⟶ B) (g : Points k (H ⧸ P.radical) A) :
    affineMap f ≫ radicalPoint A g = radicalPoint B (pointsMap k (H ⧸ P.radical) f.hom g) :=
  Generators.specPointsEquiv_comp f.hom g

instance isMonHom_borelInclusion : IsMonHom P.borelInclusion :=
  isMonHom_algHomEquivSpec (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)

/-- The inclusion of the Borel subgroup is a monomorphism. -/
theorem borelInclusion_cancel {D : Over (Spec (CommRingCat.of k))}
    {b b' : D ⟶ P.borelGroup} (h : b ≫ P.borelInclusion = b' ≫ P.borelInclusion) : b = b' := by
  have : IsClosedImmersion P.borelInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact Over.OverMorphism.ext ((cancel_mono P.borelInclusion.left).1
    (congrArg CommaMorphism.left h))

/-- A point of the radical in the ambient group. -/
theorem radicalPoint_borelInclusion (g : Points k (H ⧸ P.radical) A) :
    radicalPoint A g ≫ P.radicalInclusion ≫ P.borelInclusion =
      Generators.specPointsEquiv A (subgroupPoints P.radical g) := by
  refine Over.OverMorphism.ext ?_
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- A point of the torus in the ambient group. -/
theorem charPoint_borelInclusion (t : Multiplicative X →* A) :
    charPoint t ≫ P.torusInclusion ≫ P.borelInclusion = Generators.specPointsEquiv A
      (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t) := by
  refine Over.OverMorphism.ext ?_
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- Conjugation of the radical by the torus, on maps of spectra. -/
theorem radicalPoint_act (t : Multiplicative X →* A) (g : Points k (H ⧸ P.radical) A) :
    (radicalPoint A ((CharacterAction.conjugation P.isNormalised_radical).act t g) ≫
        P.radicalInclusion) * (charPoint t ≫ P.torusInclusion) =
      (charPoint t ≫ P.torusInclusion) * (radicalPoint A g ≫ P.radicalInclusion) := by
  refine borelInclusion_cancel ?_
  simp only [MonObj.mul_comp, Category.assoc, radicalPoint_borelInclusion,
    charPoint_borelInclusion, ← map_mul, CharacterAction.subgroupPoints_act, inv_mul_cancel_right]

/-- An arrow of the cospan intertwines the transitions in `B`. -/
theorem carries_iff {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R)
    (t : Multiplicative X →* R) (g' g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A))
    (l : Points k (H ⧸ P.radical) ((chartFunctor R₀).obj A))
    (r : Points k (H ⧸ P.radical) ((chartFunctor R₁).obj A)) :
    (P.radicalCospan a₀ a₁ t).Carries g' g (l, r) ↔
      (affineMap ((chartMap a₀).app A) ≫ radicalPoint _ l ≫ P.radicalInclusion) *
          ((radicalPoint _ g' ≫ P.radicalInclusion) *
            ((affineMap (chartLeft R A) ≫ charPoint t) ≫ P.torusInclusion)) =
        (radicalPoint _ g ≫ P.radicalInclusion) *
            ((affineMap (chartLeft R A) ≫ charPoint t) ≫ P.torusInclusion) *
          (affineMap ((chartMap a₁).app A) ≫ radicalPoint _ r ≫ P.radicalInclusion) := by
  rw [affineMap_charPoint, reassoc_of% affineMap_radicalPoint, reassoc_of% affineMap_radicalPoint,
    mul_assoc (radicalPoint _ g ≫ P.radicalInclusion), ← radicalPoint_act, ← mul_assoc,
    ← mul_assoc, mul_left_inj, ← MonObj.mul_comp, ← MonObj.mul_comp, ← map_mul, ← map_mul]
  exact ⟨fun h => congrArg (fun x => radicalPoint _ x ≫ P.radicalInclusion) h,
    fun h => (radicalPoint _).injective (radicalInclusion_cancel h)⟩

end HopfAlgebra.BorelTorus
