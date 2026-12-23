/-
The tautological functor of the empty smoothing on formal complexes of cobordisms.
-/
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.KobLift
import Canon.Lemmas.BarNatan.DottedKhovanov
import Mathlib.Algebra.Homology.Additive

/-!
# The tautological functor on formal complexes

Applying the tautological functor of a smoothing without loops to the image over dotted
cobordisms of a formal complex of cobordisms is, naturally in the complex, Khovanov's field theory
with its scalars extended, applied within `Kob`.

## Main results

* `BarNatan.nonempty_tautologicalComplexIso`.
-/

open CategoryTheory

namespace BarNatan

/-- An additive functor followed by the extension to formal direct sums of a second one is
isomorphic to the extension of their composite. -/
noncomputable def mapMatLiftIso {C : Type 1} [Category.{0} C] [Preadditive C] {D : Type 1}
    [Category.{0} D] [Preadditive D] {E : Type 1} [Category.{0} E] [Preadditive E]
    [Limits.HasFiniteBiproducts E] (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] :
    F.mapMat_ ⋙ Mat_.lift G ≅ Mat_.lift (F ⋙ G) :=
  Mat_.liftUnique (F ⋙ G) (F.mapMat_ ⋙ Mat_.lift G)
    (NatIso.ofComponents (fun X => (Mat_.embeddingLiftIso G).app (F.obj X))
      fun f => (Mat_.embeddingLiftIso G).hom.naturality (F.map f))

/-- Isomorphic additive functors have isomorphic extensions to formal direct sums. -/
noncomputable def liftIsoOfIso {C : Type 1} [Category.{0} C] [Preadditive C] {E : Type 1}
    [Category.{0} E] [Preadditive E] [Limits.HasFiniteBiproducts E] {F G : C ⥤ E} [F.Additive]
    [G.Additive] (e : F ≅ G) : Mat_.lift F ≅ Mat_.lift G :=
  Mat_.liftUnique G (Mat_.lift F) (Mat_.embeddingLiftIso F ≪≫ e)

/-- On cobordisms, the functor to dotted cobordisms factors through `Cob³/l`. -/
theorem Cob3l.quotient_comp_toDotted (R : Type) [CommRing R] (k : ℕ) :
    Cob3l.quotient k ⋙ Cob3l.toDotted R k = Free.lift ℤ (Cob3.toDotl R k) :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- For a smoothing `O₀` without loops, the tautological functor applied to the image of a formal
complex over dotted cobordisms gives, naturally in the complex, the complex that Khovanov's field
theory with scalars extended to `R` makes of it within `Kob`. -/
theorem nonempty_tautologicalComplexIso (R : Type) [CommRing R] (O₀ : Smoothing 0)
    [IsEmpty O₀.Loop] :
    let FO := (linearCoyoneda R (Cob3Dotl R 0)).obj (Opposite.op (Cob3Dotl.of R O₀))
    let FR := (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) ⋙
      ModuleCat.extendScalars (Int.castRingHom R)
    Nonempty ((finiteLength (Mat_ (Free ℤ (Cob3 0)))).ι ⋙
        (Free.lift ℤ (Cob3.toDotl R 0)).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (Mat_.lift FO).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      toKob 0 ⋙ kobLift FR ⋙ (finiteLength (ModuleCat R)).ι) := by
  intro FO FR
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  let α : Free.lift ℤ (Cob3.toDotl R 0) ⋙ FO ≅ Cob3l.quotient 0 ⋙ FR :=
    Functor.isoWhiskerRight (eqToIso (Cob3l.quotient_comp_toDotted R 0)).symm FO ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (Cob3l.quotient 0) (khovanovRepresentableIso R O₀).symm
  let β : (Free.lift ℤ (Cob3.toDotl R 0)).mapMat_ ⋙ Mat_.lift FO ≅
      (Cob3l.quotient 0).mapMat_ ⋙ Mat_.lift FR :=
    mapMatLiftIso _ _ ≪≫ liftIsoOfIso α ≪≫ (mapMatLiftIso _ _).symm
  exact ⟨Functor.isoWhiskerLeft (finiteLength (Mat_ (Free ℤ (Cob3 0)))).ι
    ((Functor.mapHomologicalComplexCompIso β (ComplexShape.up ℤ)))⟩

end BarNatan
