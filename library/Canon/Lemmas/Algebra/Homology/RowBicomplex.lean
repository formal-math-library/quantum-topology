import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TotalQuasiIso
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.TotalComplexShift
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Bicomplexes with one row

A complex of objects gives the bicomplex having it as row `0` and zero elsewhere. Its total
complex is the complex itself, so a map from a bicomplex to such a bicomplex, that is an
augmentation of its columns, induces a map from its total complex. For a third-quadrant bicomplex
this is a quasi-isomorphism as soon as every column augmentation is one.

## Main results

* `HomologicalComplex₂.totalOfRowIso`: the total complex of a bicomplex with one row.
* `HomologicalComplex₂.quasiIso_total_map_of_columns`: quasi-isomorphisms of columns give
  quasi-isomorphisms of totals, for third-quadrant bicomplexes.
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex₂

variable (C : Type u) [Category.{v} C]

section Row

variable [Preadditive C] [HasZeroObject C]

/-- The bicomplex with a given complex as row `0` and zero elsewhere. -/
abbrev ofRow : CochainComplex C ℤ ⥤
    HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) 0).mapHomologicalComplex (ComplexShape.up ℤ)

variable {C} (L : CochainComplex C ℤ)

lemma isZero_ofRow_X_X (p q : ℤ) (hq : q ≠ 0) : IsZero ((((ofRow C).obj L).X p).X q) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (L.X p) q hq

/-- The component `(p, q)` of the projection of the total complex of one row to the row. -/
def ofRowDesc (p q n : ℤ) (h : p + q = n) : (((ofRow C).obj L).X p).X q ⟶ L.X n :=
  if hq : q = 0 then
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (L.X p) q hq).hom ≫
      (L.XIsoOfEq (show p = n by omega)).hom
  else 0

lemma ofRowDesc_zero (p n : ℤ) (h : p + 0 = n) :
    ofRowDesc L p 0 n h = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X p)).hom ≫
      (L.XIsoOfEq (show p = n by omega)).hom := by
  rw [ofRowDesc, dif_pos rfl]
  rfl

variable [((ofRow C).obj L).HasTotal (ComplexShape.up ℤ)]

/-- The total complex of a bicomplex with one row, in degree `n`, is the row in degree `n`. -/
def totalOfRowIsoX (n : ℤ) :
    (((ofRow C).obj L).total (ComplexShape.up ℤ)).X n ≅ L.X n where
  hom := ((ofRow C).obj L).totalDesc fun p q h => ofRowDesc L p q n h
  inv := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X n)).inv ≫
    ((ofRow C).obj L).ιTotal (ComplexShape.up ℤ) n 0 n (add_zero n)
  hom_inv_id := by
    refine total.hom_ext _ fun p q h => ?_
    change p + q = n at h
    rw [ι_totalDesc_assoc, Category.comp_id]
    by_cases hq : q = 0
    · subst hq
      obtain rfl : p = n := by omega
      rw [ofRowDesc_zero]
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
      exact Iso.hom_inv_id_assoc _ _
    · exact (isZero_ofRow_X_X L p q hq).eq_of_src _ _
  inv_hom_id := by
    erw [Category.assoc, ι_totalDesc, ofRowDesc_zero]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- The total complex of a bicomplex with one row is that row. -/
def totalOfRowIso : ((ofRow C).obj L).total (ComplexShape.up ℤ) ≅ L :=
  HomologicalComplex.Hom.isoOfComponents (totalOfRowIsoX L) fun n m hnm => by
    change n + 1 = m at hnm
    refine total.hom_ext _ fun p q h => ?_
    change p + q = n at h
    by_cases hq : q = 0
    · subst hq
      obtain rfl : p = n := by omega
      simp only [totalOfRowIsoX, total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc,
        ι_D₂_assoc, ι_totalDesc_assoc]
      rw [d₁_eq _ _ (show (ComplexShape.up ℤ).Rel p m from hnm) 0 m (show m + 0 = m by omega),
        d₂_eq' _ _ p (show (ComplexShape.up ℤ).Rel 0 1 from zero_add 1)]
      simp [ofRowDesc_zero, HomologicalComplex.single_map_f_self,
        show (((ofRow C).obj L).X p).d 0 1 = 0 from rfl]
    · exact (isZero_ofRow_X_X L p q hq).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
lemma totalOfRowIso_hom_naturality {L L' : CochainComplex C ℤ} (φ : L ⟶ L')
    [((ofRow C).obj L).HasTotal (ComplexShape.up ℤ)]
    [((ofRow C).obj L').HasTotal (ComplexShape.up ℤ)] :
    total.map ((ofRow C).map φ) (ComplexShape.up ℤ) ≫ (totalOfRowIso L').hom =
      (totalOfRowIso L).hom ≫ φ := by
  ext n : 1
  refine total.hom_ext _ fun p q h => ?_
  change p + q = n at h
  by_cases hq : q = 0
  · subst hq
    obtain rfl : p = n := by omega
    simp [totalOfRowIso, totalOfRowIsoX, ofRowDesc_zero, HomologicalComplex.single_map_f_self]
  · exact (isZero_ofRow_X_X L p q hq).eq_of_src _ _

end Row

section ThirdQuadrant

variable {C} [Abelian C] {b : ℤ} {K L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]
  [K.flip.HasTotal (ComplexShape.up ℤ)] [L.flip.HasTotal (ComplexShape.up ℤ)]

/-- A morphism of bicomplexes, flipped. -/
abbrev flipMap (φ : K ⟶ L) : K.flip ⟶ L.flip :=
  (flipFunctor C (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map φ

set_option backward.isDefEq.respectTransparency false in
lemma totalFlipIso_hom_naturality (φ : K ⟶ L) :
    total.map (flipMap φ) (ComplexShape.up ℤ) ≫
      (L.totalFlipIso (ComplexShape.up ℤ)).hom =
    (K.totalFlipIso (ComplexShape.up ℤ)).hom ≫ total.map φ (ComplexShape.up ℤ) := by
  ext n : 1
  refine total.hom_ext _ fun q p h => ?_
  simp [ιTotal_totalFlipIso_f_hom_assoc, ιTotal_totalFlipIso_f_hom]

/-- Auxiliary case of `quasiIso_total_map_of_columns`: a morphism of bicomplexes vanishing in positive first degrees that is a quasi-isomorphism on
every column induces a quasi-isomorphism of total complexes. -/
theorem quasiIso_total_map_of_columns_zero [EnoughInjectives C] (φ : K ⟶ L)
    (hK : ∀ p q, 0 < p → IsZero ((K.X p).X q)) (hL : ∀ p q, 0 < p → IsZero ((L.X p).X q))
    (hφ : ∀ p, QuasiIso (φ.f p)) : QuasiIso (total.map φ (ComplexShape.up ℤ)) := by
  have : QuasiIso (total.map (flipMap φ) (ComplexShape.up ℤ)) :=
    ClassicalLanglands.DerivedTensor.quasiIso_total_map (flipMap φ)
      (fun _ p hp => hK p _ hp) (fun _ p hp => hL p _ hp) hφ
  rw [show total.map φ (ComplexShape.up ℤ) = (K.totalFlipIso (ComplexShape.up ℤ)).inv ≫
      total.map (flipMap φ) (ComplexShape.up ℤ) ≫
        (L.totalFlipIso (ComplexShape.up ℤ)).hom by
    rw [totalFlipIso_hom_naturality, Iso.inv_hom_id_assoc]]
  infer_instance

/-- A morphism of bicomplexes vanishing in first degrees above `b` that is a quasi-isomorphism on
every column induces a quasi-isomorphism of total complexes. -/
theorem quasiIso_total_map_of_columns [EnoughInjectives C]
    [((shiftFunctor₁ C b).obj K).flip.HasTotal (ComplexShape.up ℤ)]
    [((shiftFunctor₁ C b).obj L).flip.HasTotal (ComplexShape.up ℤ)] (φ : K ⟶ L)
    (hK : ∀ p q, b < p → IsZero ((K.X p).X q)) (hL : ∀ p q, b < p → IsZero ((L.X p).X q))
    (hφ : ∀ p, QuasiIso (φ.f p)) : QuasiIso (total.map φ (ComplexShape.up ℤ)) := by
  have := quasiIso_total_map_of_columns_zero ((shiftFunctor₁ C b).map φ)
    (fun p q hp => hK (p + b) q (by omega)) (fun p q hp => hL (p + b) q (by omega))
    fun p => hφ (p + b)
  rw [← CochainComplex.quasiIso_shift_iff _ b,
    show (total.map φ (ComplexShape.up ℤ))⟦b⟧' = (totalShift₁Iso K b).inv ≫
      total.map ((shiftFunctor₁ C b).map φ) (ComplexShape.up ℤ) ≫ (totalShift₁Iso L b).hom by
    rw [totalShift₁Iso_hom_naturality, Iso.inv_hom_id_assoc]]
  infer_instance

end ThirdQuadrant

end HomologicalComplex₂
