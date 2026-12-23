/-
Bar complexes as images of the resolution by free modules.
-/
import Canon.Lemmas.Algebra.Homology.AugmentedResolutionTail
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Exact

/-!
# Bar complexes as images of the resolution by free modules

The powers `G M, G (G M), …` of the free cover `G` resolve a module `M`.  If a functor `F'` turns
`⨁ A, - A ⊗ K A` into `G` followed by a functor `F`, compatibly with the two multiplications of
neighbouring factors, it turns the bar complex of `M` into the image of this resolution under `F`.

## Main results

* `CategoryTheory.Linear.RightModule.mapBarIso`: bar complexes as images of the resolution.
-/

universe v w w'

open CategoryTheory Limits AugmentedResolution ComplexShape ZeroObject

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

variable (K : PreBimodule k C D) [IsLinearBimodule K] {W : Type w} [Category.{w'} W] [Preadditive W]
  (F : RightModule k C ⥤ W) [F.Additive] (F' : RightModule k D ⥤ W) [F'.Additive]
  (β : freeCover k C ⋙ F ≅ bimoduleSum K ⋙ F')

/-- A step of the comparison of the bar complex with the resolution. -/
theorem map_step_comp_eq
    (hβ : ∀ X, F.map ((freeCounit k C).app ((freeCover k C).obj X)) ≫ β.hom.app X =
      β.hom.app ((freeCover k C).obj X) ≫ F'.map (actMap K X))
    {X : RightModule k C} (d : (freeCover k C).obj X ⟶ X) :
    F.map (step (freeCounit k C) d) ≫ β.hom.app X =
      β.hom.app ((freeCover k C).obj X) ≫ F'.map (actMap K X - (bimoduleSum K).map d) := by
  let b : F.obj ((freeCover k C).obj X) ⟶ F'.obj ((bimoduleSum K).obj X) := β.hom.app X
  let b' : F.obj ((freeCover k C).obj ((freeCover k C).obj X)) ⟶
      F'.obj ((bimoduleSum K).obj ((freeCover k C).obj X)) := β.hom.app ((freeCover k C).obj X)
  have h₁ : F.map (aug (freeCounit k C) ((freeCover k C).obj X)) ≫ b =
      b' ≫ F'.map (actMap K X) := hβ X
  have h₂ : F.map ((freeCover k C).map d) ≫ b = b' ≫ F'.map ((bimoduleSum K).map d) :=
    β.hom.naturality d
  show F.map (step (freeCounit k C) d) ≫ b = b' ≫ F'.map _
  rw [AugmentedResolution.step, F.map_sub, F'.map_sub, Preadditive.sub_comp, Preadditive.comp_sub,
    h₁, h₂]

/-- The comparison, degree by degree. -/
def coverBarIsoX (M : RightModule k C) : ∀ p, F.obj (tailObj (freeCover k C) M p) ≅ F'.obj (barObj K M p)
  | Int.negSucc n => β.app (power (freeCover k C) M (n + 1))
  | Int.ofNat 0 => β.app (power (freeCover k C) M 0)
  | Int.ofNat (_ + 1) => (F.map_isZero (isZero_zero _)).iso (F'.map_isZero (isZero_zero _))

/-- **A bar complex as the image of the resolution.** -/
def mapBarIso
    (hβ : ∀ X, F.map ((freeCounit k C).app ((freeCover k C).obj X)) ≫ β.hom.app X =
      β.hom.app ((freeCover k C).obj X) ≫ F'.map (actMap K X))
    (M : RightModule k C) :
    (F.mapHomologicalComplex (up ℤ)).obj (tail M (freeCounit k C)) ≅
      (F'.mapHomologicalComplex (up ℤ)).obj ((bar K).obj M) :=
  HomologicalComplex.Hom.isoOfComponents (coverBarIsoX K F F' β M) <| by
    rintro p _ rfl
    show (coverBarIsoX K F F' β M p).hom ≫ F'.map (((bar K).obj M).d p (p + 1)) =
      F.map ((tail M (freeCounit k C)).d p (p + 1)) ≫ (coverBarIsoX K F F' β M (p + 1)).hom
    rw [show ((bar K).obj M).d p (p + 1) = barD K M p from CochainComplex.of_d _ _ p,
      show (tail M (freeCounit k C)).d p (p + 1) = tailD M (freeCounit k C) p from CochainComplex.of_d _ _ p]
    match p with
    | Int.negSucc (n + 1) =>
      exact (map_step_comp_eq K F F' β hβ (coverDiff M (n + 1))).symm
    | Int.negSucc 0 => exact (map_step_comp_eq K F F' β hβ (coverDiff M 0)).symm
    | Int.ofNat 0 => exact (F'.map_isZero (isZero_zero _)).eq_of_tgt _ _
    | Int.ofNat (m + 1) => exact (F.map_isZero (isZero_zero _)).eq_of_src _ _

end CategoryTheory.Linear.RightModule
