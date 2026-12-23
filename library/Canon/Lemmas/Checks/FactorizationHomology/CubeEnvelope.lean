/-
The envelope of the little cubes and the families of unions of cubes.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Square
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The envelope of the little cubes and the families of unions of cubes

The symmetric monoidal envelope of an ∞-operad consists of its objects with an active map.  For
the little cubes these are the families of unions of cubes with their cubes numbered, so that
forgetting the numbers is an equivalence, over pointed finite sets, from the envelope of the little
cubes to `FactorizationHomology.cubeEnvelope`.

## Main definitions and results

* `Checks.CubeEnvelope.envelope`: the symmetric monoidal envelope of the little cubes.
* `Checks.CubeEnvelope.exists_isEquivalence_cubeEnvelope`: the equivalence.
-/

open CategoryTheory InfinityCat FactorizationHomology SSet

noncomputable section

namespace Checks.CubeEnvelope

variable (n : ℕ)

/-- The symmetric monoidal envelope of the little cubes. -/
abbrev envelope : SSet.{1} :=
  symmetricMonoidalEnvelope (LittleCubesOperad.liftProj.{1} n ≫ nfinIso.hom)

/-- It is the nerve of the little cubes with an active map. -/
def envelopeIso : SimplicialNerve (Pair n) ≅ envelope n :=
  (isPullback_toActive n).isoPullback

/-- The isomorphism lies over pointed finite sets. -/
theorem envelopeIso_hom_proj : (envelopeIso n).hom ≫ symmetricMonoidalEnvelope.proj _ =
    toPointedArrows n ≫ evalArrow _ 1 := by
  refine ((isPullback_toActive n).isoPullback_hom_snd_assoc _).trans ?_
  rw [toActive, Subcomplex.lift_ι_assoc]

/-- The nerve of the category of families of unions of cubes. -/
def familiesIso : SimplicialNerve (CubeObj.Families n) ≅ (cubeEnvelope.{1} n).1 :=
  CubeObj.nerveIso n ≪≫ RectFam.nerveIso

/-- The isomorphism lies over pointed finite sets. -/
theorem familiesIso_hom_proj : (familiesIso n).hom ≫ (cubeEnvelope n).2 =
    OperadicNerve.proj (CubeObj.points n) CubeObj.continuous_comp :=
  (Category.assoc _ _ _).trans ((congrArg _ RectFam.nerveIso_hom_comp_proj).trans
    CubeObj.nerveIso_hom_comp_proj)

/-- The family of unions of cubes of little cubes with an active map: the cubes over each point. -/
def comparison : envelope n ⟶ (cubeEnvelope.{1} n).1 :=
  (envelopeIso n).inv ≫ CoherentNerve.mapOfEnriched (toFamilies n) ≫ (familiesIso n).hom

/-- The comparison lies over pointed finite sets. -/
theorem comparison_proj : comparison n ≫ (cubeEnvelope n).2 ≫ nfinIso.hom =
    symmetricMonoidalEnvelope.proj _ := by
  rw [comparison, Category.assoc, Category.assoc, Iso.inv_comp_eq, envelopeIso_hom_proj,
    toPointedArrows_comp_evalArrow_one, ← familiesIso_hom_proj]
  rfl

/-- The comparison is a trivial fibration. -/
theorem rlp_comparison : (MorphismProperty.monomorphisms SSet.{1}).rlp (comparison n) :=
  MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
    (MorphismProperty.comp_mem _ _ _ rlp_mapOfEnriched_toFamilies
      (MorphismProperty.rlp_of_isIso _ _))

/-- The comparison is an equivalence. -/
theorem isEquivalence_comparison : IsEquivalence (comparison n) := by
  have : Quasicategory (cubeEnvelope.{1} n).1 := quasicategory_cubeFamilies n
  have := quasicategory_of_trivialFibrations (rlp_comparison n)
  exact isEquivalence_of_trivialFibration _ fun m =>
    rlp_comparison n _ (MorphismProperty.monomorphisms.infer_property _)

/-- The envelope of the little cubes is equivalent, over pointed finite sets, to the families of
unions of cubes. -/
theorem exists_isEquivalence_cubeEnvelope :
    ∃ Φ : envelope n ⟶ (cubeEnvelope.{1} n).1,
      IsEquivalence Φ ∧ (MorphismProperty.monomorphisms SSet.{1}).rlp Φ ∧
        Φ ≫ (cubeEnvelope n).2 ≫ nfinIso.hom = symmetricMonoidalEnvelope.proj _ :=
  ⟨comparison n, isEquivalence_comparison n, rlp_comparison n, comparison_proj n⟩

end Checks.CubeEnvelope
