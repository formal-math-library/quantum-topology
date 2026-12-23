import Canon.Lemmas.Algebra.Homology.Concentrated
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The totalisation of a functor with homology in degree zero, in the derived category

On a complex bounded above on whose terms the values of `Φ` have homology only in degree `0`, the
totalisation of `Φ` is the termwise `H⁰Φ` in the derived category, naturally in the complex.

## Main results

* `HomologicalComplex₂.concentratedIso`, `HomologicalComplex₂.concentratedIso_naturality`
* `HomologicalComplex₂.concentratedIsoOf`, `HomologicalComplex₂.concentratedIsoOf_naturality`: the
  same for a functor isomorphic to a totalisation after a resolution.
-/

noncomputable section

open CategoryTheory Limits

universe w v u v' u'

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B] [Abelian B]
  [EnoughInjectives B] [HasDerivedCategory.{w} B]
  [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms] {K L : CochainComplex A ℤ}

/-- The complex is bounded above and the values of `Φ` on its terms have homology only in degree
`0`. -/
def IsConcentratedOn (K : CochainComplex A ℤ) : Prop :=
  (∃ b : ℤ, ∀ p, b < p → IsZero (K.X p)) ∧ ∀ p i, i ≠ 0 → (Φ.obj (K.X p)).ExactAt i

variable {Φ} in
lemma IsConcentratedOn.isIso_ι (h : IsConcentratedOn Φ K) :
    IsIso (DerivedCategory.Q.map ((truncationToTotalisation Φ).app K)) :=
  have := quasiIso_truncationToTotalisation_app Φ K h.1.choose_spec fun p i hi => h.2 p i hi.ne'
  inferInstance

variable {Φ} in
lemma IsConcentratedOn.isIso_π (h : IsConcentratedOn Φ K) :
    IsIso (DerivedCategory.Q.map ((truncationToTermwiseHomology Φ).app K)) :=
  have := quasiIso_truncationToTermwiseHomology_app Φ K h.1.choose_spec h.2
  inferInstance

/-- There the totalisation is the termwise homology in degree `0`. -/
def concentratedIso (h : IsConcentratedOn Φ K) :
    DerivedCategory.Q.obj ((totalisation Φ).obj K) ≅
      DerivedCategory.Q.obj (((Φ ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ)
        0).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  (@asIso _ _ _ _ _ h.isIso_ι).symm ≪≫ @asIso _ _ _ _ _ h.isIso_π

/-- The comparison is natural in the complex. -/
theorem concentratedIso_naturality (hK : IsConcentratedOn Φ K) (hL : IsConcentratedOn Φ L)
    (φ : K ⟶ L) :
    DerivedCategory.Q.map ((totalisation Φ).map φ) ≫ (concentratedIso Φ hL).hom =
      (concentratedIso Φ hK).hom ≫ DerivedCategory.Q.map (((Φ ⋙ HomologicalComplex.homologyFunctor B
        (ComplexShape.up ℤ) 0).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  have h₁ := congr(DerivedCategory.Q.map $((truncationToTotalisation Φ).naturality φ))
  have h₂ := congr(DerivedCategory.Q.map $((truncationToTermwiseHomology Φ).naturality φ))
  simp only [Functor.map_comp] at h₁ h₂
  have := hK.isIso_ι
  have := hL.isIso_ι
  simp only [concentratedIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc]
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← h₁, Category.assoc, IsIso.hom_inv_id_assoc]
  exact h₂

section Resolution

variable {A' : Type*} [Category* A'] {R : A' ⥤ CochainComplex A ℤ} {F : A' ⥤ CochainComplex B ℤ}
  (e : R ⋙ totalisation Φ ≅ F) {X Y : A'}

/-- A functor that is the totalisation of `Φ` after a resolution `R` is, where `Φ` is
concentrated, the termwise `H⁰Φ` after `R`. -/
def concentratedIsoOf (h : IsConcentratedOn Φ (R.obj X)) :
    DerivedCategory.Q.obj (F.obj X) ≅
      DerivedCategory.Q.obj (((Φ ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ)
        0).mapHomologicalComplex (ComplexShape.up ℤ)).obj (R.obj X)) :=
  DerivedCategory.Q.mapIso (e.app X).symm ≪≫ concentratedIso Φ h

/-- The comparison is natural. -/
theorem concentratedIsoOf_naturality (hX : IsConcentratedOn Φ (R.obj X))
    (hY : IsConcentratedOn Φ (R.obj Y)) (f : X ⟶ Y) :
    DerivedCategory.Q.map (F.map f) ≫ (concentratedIsoOf Φ e hY).hom =
      (concentratedIsoOf Φ e hX).hom ≫ DerivedCategory.Q.map (((Φ ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) 0).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (R.map f)) := by
  simp only [concentratedIsoOf, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc, ← Functor.map_comp_assoc]
  rw [e.inv.naturality f, Functor.comp_map, Functor.map_comp, Category.assoc,
    concentratedIso_naturality Φ hX hY (R.map f)]

end Resolution

end HomologicalComplex₂
