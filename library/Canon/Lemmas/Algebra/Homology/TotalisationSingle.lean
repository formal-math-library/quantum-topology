/-
The totalisation of a complex with one term.
-/
import Canon.Lemmas.Algebra.Homology.Totalisation
import Mathlib.Algebra.Homology.Additive

/-!
# Totalisation on complexes with one term

An object in degree zero gives a bicomplex with one column, which flipped is a bicomplex with one
row.  So the totalisation of a complex-valued functor extends the functor.

## Main results

* `HomologicalComplex₂.totalisationOnSingleIso`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u v' u'

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Preadditive A] [HasZeroObject A] {B : Type u}
  [Category.{v} B] [Abelian B] (Φ : A ⥤ CochainComplex B ℤ) [Φ.Additive]

/-- The bicomplexes of objects in degree zero. -/
abbrev ofColumn : A ⥤ HomologicalComplex₂ B (up ℤ) (up ℤ) :=
  HomologicalComplex.single A (up ℤ) 0 ⋙ Φ.mapHomologicalComplex (up ℤ)

/-- The rows of the bicomplex of an object in degree zero. -/
def flipSingleIsoX (M : A) (q : ℤ) :
    ((ofColumn Φ).obj M).flip.X q ≅
      ((ofRow B).obj (Φ.obj M)).X q :=
  (HomologicalComplex.singleMapHomologicalComplex (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)
    (up ℤ) 0).app M

/-- The bicomplex of an object in degree zero, flipped, has one row. -/
def flipSingleIso (M : A) :
    ((ofColumn Φ).obj M).flip ≅ (ofRow B).obj (Φ.obj M) :=
  HomologicalComplex.Hom.isoOfComponents (flipSingleIsoX Φ M) fun q q' _ => by
    ext p
    by_cases hp : p = 0
    · subst hp
      show ((flipSingleIsoX Φ M q).hom).f 0 ≫
          ((HomologicalComplex.single B (up ℤ) 0).map ((Φ.obj M).d q q')).f 0 =
        ((Φ.obj (((HomologicalComplex.single A (up ℤ) 0).obj M).X 0)).d q q') ≫
          ((flipSingleIsoX Φ M q').hom).f 0
      dsimp only [flipSingleIsoX, Iso.app_hom]
      erw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc,
        (Φ.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom).comm_assoc]
      rfl
    · exact (isZero_ofRow_X_X (Φ.obj M) q' p hp).eq_of_tgt _ _

/-- The isomorphism of rows is natural in the object. -/
theorem flipSingleIso_hom_naturality {M N : A} (f : M ⟶ N) :
    flipMap ((ofColumn Φ).map f) ≫ (flipSingleIso Φ N).hom =
      (flipSingleIso Φ M).hom ≫ (ofRow B).map (Φ.map f) :=
  HomologicalComplex.hom_ext _ _ fun q =>
    (HomologicalComplex.singleMapHomologicalComplex (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)
      (up ℤ) 0).hom.naturality f

variable [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

omit [Preadditive A] [HasZeroObject A] [Abelian B] in
/-- Three squares side by side. -/
theorem squares_comp {D : Type*} [Category D] {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : D} {a : X₁ ⟶ Y₁}
    {i : X₁ ⟶ X₂} {i' : Y₁ ⟶ Y₂} {c : X₂ ⟶ Y₂} {e : X₂ ⟶ X₃} {e' : Y₂ ⟶ Y₃} {d : X₃ ⟶ Y₃}
    {r : X₃ ⟶ X₄} {r' : Y₃ ⟶ Y₄} {g : X₄ ⟶ Y₄} (h₁ : a ≫ i' = i ≫ c) (h₂ : c ≫ e' = e ≫ d)
    (h₃ : d ≫ r' = r ≫ g) : a ≫ i' ≫ e' ≫ r' = (i ≫ e ≫ r) ≫ g := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- The totalisation of an object in degree zero is the complex of the object. -/
def totalisationOnSingleIso : HomologicalComplex.single A (up ℤ) 0 ⋙ totalisation Φ ≅ Φ :=
  NatIso.ofComponents
    (fun M => (totalFlipIso _ (up ℤ)).symm ≪≫
      (totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapIso (flipSingleIso Φ M) ≪≫
        totalOfRowIso (Φ.obj M))
    fun {M N} f => by
      have h1 := totalFlipIso_hom_naturality ((ofColumn Φ).map f)
      have h2 := congrArg (fun φ => total.map φ (up ℤ)) (flipSingleIso_hom_naturality Φ f)
      have h3 := totalOfRowIso_hom_naturality (Φ.map f)
      simp only [total.map_comp] at h2
      have h1' : total.map ((ofColumn Φ).map f) (up ℤ) ≫ (totalFlipIso _ (up ℤ)).inv =
          (totalFlipIso _ (up ℤ)).inv ≫ total.map (flipMap ((ofColumn Φ).map f)) (up ℤ) :=
        (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
            (Category.comp_id _)))))
      exact squares_comp h1' h2 h3

end HomologicalComplex₂
