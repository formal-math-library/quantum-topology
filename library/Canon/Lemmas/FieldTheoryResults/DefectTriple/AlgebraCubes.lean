/-
Algebra colours times cubes as cubes of one dimension more.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.WhiskerEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.GridProductNerve

/-!
# Algebra colours times cubes

The intervals of the algebra colours times unions of `d`-cubes are unions of `(d + 1)`-cubes:
a map of two variables over the smash product of pointed finite sets, which sends coCartesian
pairs to coCartesian edges and extends, up to equivalence, the product of grids with cubes.

See more: Lurie, *Higher algebra*, Theorem 5.1.2.2.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.algebraCubes d Λ`: the map, as the restriction of the map on left modules
  times cubes built on `Λ`, with its properties `algebraCubes_spec`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.OperadicNerve ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable (d : ℕ)

/-- The isomorphism with the operadic nerve keeps and reflects coCartesian edges. -/
theorem isPullback_cubesAsNerve_inv :
    IsPullback (cubesAsNerve d).inv
      (proj (CubeObj.points d) (CubeObj.continuous_comp (n := d))) (cubeFamilies.proj.{1} d)
      (𝟙 NFin.{1}) := by
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  rw [Category.comp_id, cubesAsNerve, Iso.trans_inv, Iso.symm_inv,
    Iso.symm_inv, Category.assoc, RectFam.nerveIso_hom_comp_proj,
    CubeObj.nerveIso_hom_comp_proj]

/-- Algebra colours times cubes as cubes of one dimension more, along a map on left modules
lifting the classes of operations. -/
def algebraCubes
    (Λ : nerve ModuleFamily.{1} ⟶
      OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))) :
    nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶
      (cubeFamilies.{1} (d + 1) : SSet.{1}) :=
  nerveMap algebraInclusion ▷ _ ≫ (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
    (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
      operadicNerveMap (hC := HalfCubes.continuous_comp (d := d))
        (hC' := CubeObj.continuous_comp (n := d + 1))
        (HalfCubes.keepsDisjoint_forget (d := d)) HalfCubes.continuous_forget_map ≫
      (cubesAsNerve (d + 1)).inv

/-- The map lies over the smash product, sends coCartesian pairs to coCartesian edges and restricts
to the product of grids with cubes along every reading of grids as algebra colours that is the one
of grids as left modules. -/
theorem algebraCubes_spec
    {Λ : nerve ModuleFamily.{1} ⟶
      OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (hM : ((Λ ⊗ₘ (cubesAsNerve d).hom) ≫
        (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d))) ≫
      OperadicNerve.proj _ _ = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d)) :
    algebraCubes d Λ ≫ cubeFamilies.proj.{1} (d + 1) =
        smashProj algebraEnvelope (cubeFamilies.proj.{1} d) ∧
      (∀ (e : (nerve hasNoModulePoint.{1}.FullSubcategory) _⦋1⦌)
          (e' : (cubeFamilies.{1} d : SSet.{1}) _⦋1⦌),
        IsCoCartesianEdge algebraEnvelope e → IsCoCartesianEdge (cubeFamilies.proj.{1} d) e' →
        IsCoCartesianEdge (cubeFamilies.proj.{1} (d + 1))
          ((algebraCubes d Λ).app (op ⦋1⦌) (e, e'))) ∧
      (∀ g : nerve (CubeGrid.{1} 1) ⟶ nerve hasNoModulePoint.{1}.FullSubcategory,
        g ≫ nerveMap algebraInclusion = gridModules.{1} →
        AreNaturallyEquivalentOver (cubeFamilies.proj.{1} (d + 1))
          (g ▷ (cubeFamilies.{1} d : SSet.{1}) ≫ algebraCubes d Λ) (gridProduct d)) := by
  have hc := isPullback_cubesAsNerve_inv (d + 1)
  let R := operadicNerveMap (hC := HalfCubes.continuous_comp (d := d))
      (U' := CubeObj.points (d + 1))
      (hC' := CubeObj.continuous_comp (n := d + 1))
      (HalfCubes.keepsDisjoint_forget (d := d)) HalfCubes.continuous_forget_map ≫
    (cubesAsNerve (d + 1)).inv
  have hR : R ≫ cubeFamilies.proj.{1} (d + 1) =
      proj (HalfCubes.points d) (HalfCubes.continuous_comp (d := d)) := by
    simp only [R, Category.assoc, hc.w, Category.comp_id, operadicNerveMap_comp_proj]
  unfold algebraCubes
  refine ⟨?_, ?_, ?_⟩
  · rw [← nerveMap_algebraInclusion_comp]
    simp only [Category.assoc, hc.w, Category.comp_id, operadicNerveMap_comp_proj]
    rw [← Category.assoc (Λ ⊗ₘ _), hM, smashProj, smashProj, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  · intro e e' he he'
    obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_horiz_isIso
      (fst := (cubesAsNerve (d + 1)).hom) (g := 𝟙 _) (snd := cubeFamilies.proj.{1} (d + 1))
      (f := proj (CubeObj.points (d + 1)) (CubeObj.continuous_comp (n := d + 1))) ⟨?_⟩) ?_
    · have h := congrArg ((cubesAsNerve (d + 1)).hom ≫ ·) hc.w
      simpa using h.symm
    have h : (((nerveMap algebraInclusion ▷ _) ≫ (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
        (intervalCubes d).nerveProd ≫ R) ≫ (cubesAsNerve (d + 1)).hom) =
        (nerveMap algebraInclusion ▷ _) ≫ (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
          (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
          operadicNerveMap HalfCubes.keepsDisjoint_forget HalfCubes.continuous_forget_map := by
      simp [R]
    refine (congrArg (IsCoCartesianEdge _)
      (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f, e')) h)).mpr ?_
    refine (congrArg (fun z => IsCoCartesianEdge (proj (CubeObj.points (d + 1)) _)
      ((((Λ ⊗ₘ (cubesAsNerve d).hom) ≫ (intervalCubes d).nerveProd
          (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap HalfCubes.keepsDisjoint_forget HalfCubes.continuous_forget_map).app
          (op ⦋1⦌)) (z, e'))) (nerveMap_app_mk₁ algebraInclusion f)).mpr ?_
    exact isCoCartesianEdge_moduleCubes hΛ (ComposableArrows.mk₁ f.hom) e'
      ((isCoCartesianEdge_algebraEnvelope_iff f).1 he) he'
  · intro g hg
    have : InnerFibration (cubeFamilies.proj.{1} (d + 1)) :=
      (isCoCartesianFibration_cubeFamilies (d + 1)).1
    have e := (HalfIntervals.areNaturallyEquivalentOver_gridFamilies hΛ).whiskerRight_comp
      (q := cubeFamilies.proj.{1} (d + 1))
      ((_ ◁ (cubesAsNerve d).hom) ≫ (intervalCubes d).nerveProd ≫ R)
      ((NFin.{1} ◁ ((cubesAsNerve d).hom ≫ proj (CubeObj.points d) _)) ≫ smashNFin)
      (by
        simp only [Category.assoc, hR, PairingData.nerveProd_comp_proj, smashProj]
        rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp, Category.comp_id])
    rw [← hg] at e
    rw [← gridProduct_eq d]
    simp only [R, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id, Category.assoc] at e ⊢
    exact e

end FieldTheoryResults.DefectTriple

end
