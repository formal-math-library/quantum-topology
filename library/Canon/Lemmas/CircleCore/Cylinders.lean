/-
Cylinders of simplicial spaces.
-/
import Canon.Lemmas.HigherCat.LoopingBaseChange

/-!
# Cylinders

A map out of the cylinder of a simplicial space is a family of paths. It may be constructed relative
to the two ends of the cylinder.

## Main definitions

* `AdditionalLemmas.CircleCore.cylinder X`, with its ends `AdditionalLemmas.CircleCore.cylinderEnds X`.
* `AdditionalLemmas.CircleCore.cylinderPath`: the family of paths of a map out of a cylinder.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n}

/-- The cylinder of a simplicial space. -/
abbrev cylinder (X : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n :=
  X ⋙ tensorLeft Δ[1]

/-- The two ends of the cylinder. -/
def cylinderEnds (X : NUpleSimplicialSpace.{u} n) :
    X ⋙ tensorLeft (∂Δ[1] : SSet.{u}) ⟶ cylinder X where
  app K := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ X.obj K
  naturality _ _ _ := whisker_exchange _ _

instance : Mono (cylinderEnds X) :=
  have (K : (Fin n → SimplexCategory)ᵒᵖ) : Mono ((cylinderEnds X).app K) :=
    have (l : SimplexCategoryᵒᵖ) : Mono (((cylinderEnds X).app K).app l) :=
      (mono_iff_injective _).2 fun _ _ h =>
        Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.ext_iff.1 h).2
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

/-- A map on both ends of the cylinder. -/
def endsDesc (a b : X ⟶ Y) : X ⋙ tensorLeft (∂Δ[1] : SSet.{u}) ⟶ Y where
  app K := boundaryOneTensorDesc (a.app K) (b.app K)
  naturality K K' φ := by
    refine (whiskerLeft_boundaryOneTensorDesc _ _ _).trans ?_
    rw [a.naturality, b.naturality]
    ext l x
    exact (apply_ite ((Y.map φ).app l) _ _ _).symm

theorem endsDesc_comp (a b : X ⟶ Y) (g : Y ⟶ Z) :
    endsDesc a b ≫ g = endsDesc (a ≫ g) (b ≫ g) := by
  ext K l x
  exact apply_ite ((g.app K).app l) _ _ _

/-- The family of paths of a map out of a cylinder. -/
def cylinderPath (F : cylinder X ⟶ Y) : X ⟶ pathUple Y where
  app K := MonoidalClosed.curry (F.app K)
  naturality K K' φ := by
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans
      (Eq.trans ?_ (MonoidalClosed.curry_natural_right _ _))
    exact congrArg MonoidalClosed.curry (F.naturality φ)

/-- The end `i` of the cylinder. -/
def cylinderIncl (X : NUpleSimplicialSpace.{u} n) (i : Fin 2) : X ⟶ cylinder X where
  app K := pathSpace.incl (X.obj K) i
  naturality K K' φ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl, SSet.comp_const]

theorem cylinderEnds_comp (F : cylinder X ⟶ Y) :
    cylinderEnds X ≫ F = endsDesc (cylinderIncl X 0 ≫ F) (cylinderIncl X 1 ≫ F) :=
  NatTrans.ext (funext fun K => boundary_ι_whiskerRight_comp (F.app K))

theorem cylinderIncl_comp {F : cylinder X ⟶ Y} {a b : X ⟶ Y}
    (h : cylinderEnds X ≫ F = endsDesc a b) (i : Fin 2) : cylinderIncl X i ≫ F = ![a, b] i := by
  have h₀ (K : (Fin n → SimplexCategory)ᵒᵖ) := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (congrArg (fun t => t.app K) h)
  fin_cases i
  exacts [NatTrans.ext (funext fun K => (h₀ K).1), NatTrans.ext (funext fun K => (h₀ K).2)]

/-- The ends of the paths. -/
theorem cylinderPath_ev (F : cylinder X ⟶ Y) (i : Fin 2) :
    cylinderPath F ≫ pathUple.ev Y i = cylinderIncl X i ≫ F := by
  ext K : 2
  exact (pathSpace.comp_ev _ i).trans (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _))

end AdditionalLemmas.CircleCore

end
