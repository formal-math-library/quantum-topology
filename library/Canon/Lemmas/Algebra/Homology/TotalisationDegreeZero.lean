import Canon.Lemmas.Algebra.Homology.Totalisation

/-!
# Totalisation in degree zero

If the values of a functor to complexes have only one term, in degree zero, then the totalisation
of the functor applies these terms to each term of a complex. The total complex of a bicomplex
with one column is that column.

## Main results

* `HomologicalComplex₂.totalisationDegreeZeroIso`
* `HomologicalComplex₂.nonempty_total_iso_of_isZero`
-/

noncomputable section

open CategoryTheory Limits

universe v u v' u'

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B]
  [Preadditive B] [HasZeroObject B]

set_option backward.isDefEq.respectTransparency.types false in
/-- A complex with one term only, in degree zero. -/
def termSingleIso (K : CochainComplex B ℤ) (h : ∀ i, i ≠ 0 → IsZero (K.X i)) :
    K ≅ (HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj (K.X 0) where
  hom := HomologicalComplex.mkHomToSingle (𝟙 _) fun i (hi : i + 1 = 0) =>
    (h i (by omega)).eq_of_src _ _
  inv := HomologicalComplex.mkHomFromSingle (𝟙 _) fun i (hi : 0 + 1 = i) =>
    (h i (by omega)).eq_of_tgt _ _
  hom_inv_id := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp
    · exact (h i hi).eq_of_src _ _
  inv_hom_id := HomologicalComplex.from_single_hom_ext (by simp)

omit [Preadditive A] in
set_option backward.isDefEq.respectTransparency.types false in
/-- A functor to complexes with one term only, in degree zero, is the functor of these terms. -/
def functorSingleIso (Φ : A ⥤ CochainComplex B ℤ)
    (h : ∀ M i, i ≠ 0 → IsZero ((Φ.obj M).X i)) :
    Φ ≅ (Φ ⋙ HomologicalComplex.eval _ _ 0) ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0 :=
  NatIso.ofComponents (fun M => termSingleIso _ (h M)) fun {M N} f =>
    HomologicalComplex.to_single_hom_ext (by
      simp only [termSingleIso, HomologicalComplex.comp_f,
        HomologicalComplex.mkHomToSingle_f, Functor.comp_map, HomologicalComplex.eval_map,
        HomologicalComplex.single_map_f_self, Category.id_comp]
      exact (Iso.inv_hom_id_assoc (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((Φ.obj M).X 0)) _).symm)

variable [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]

/-- A functor with values in degree zero totalises to the functor of the terms in degree zero. -/
def totalisationDegreeZeroIso (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms]
    (h : ∀ M i, i ≠ 0 → IsZero ((Φ.obj M).X i)) :
    totalisation Φ ≅ (Φ ⋙ HomologicalComplex.eval _ _ 0).mapHomologicalComplex
      (ComplexShape.up ℤ) :=
  totalisationIso (functorSingleIso Φ h) ≪≫ totalisationSingleIso _

omit [HasZeroObject B] [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)] in
/-- The total complex of a bicomplex with one column is that column. -/
theorem nonempty_total_iso_of_isZero
    (K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (hK : ∀ a, a ≠ 0 → IsZero (K.X a)) :
    Nonempty (K.total (ComplexShape.up ℤ) ≅ K.X 0) := by
  let inv : ∀ j, (K.total (ComplexShape.up ℤ)).X j ⟶ (K.X 0).X j := fun j =>
    K.totalDesc fun a b hab =>
      if h : a = 0 then (K.XXIsoOfEq _ _ _ h (by
        have : a + b = j := hab
        omega)).hom else 0
  refine ⟨Iso.symm (HomologicalComplex.Hom.isoOfComponents (fun j =>
    { hom := K.ιTotal (ComplexShape.up ℤ) 0 j j (zero_add j)
      inv := inv j
      hom_inv_id := ?_
      inv_hom_id := ?_ }) fun i j hij => ?_)⟩
  · simp [inv]
  · refine total.hom_ext _ fun a b hab => ?_
    simp only [inv, ι_totalDesc_assoc, Category.comp_id]
    by_cases h : a = 0
    · rw [dif_pos h, XXIsoOfEq_hom_ιTotal]
    · exact ((HomologicalComplex.eval _ _ b).map_isZero (hK a h)).eq_of_src _ _
  · have h₁ : IsZero ((K.X 1).X i) :=
      (HomologicalComplex.eval _ _ i).map_isZero (hK 1 one_ne_zero)
    dsimp
    rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂, K.d₂_eq _ 0 hij j (zero_add j),
      K.d₁_eq' _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl) i j,
      h₁.eq_of_tgt ((K.d 0 1).f i) 0, zero_comp, smul_zero, zero_add]
    simp

end HomologicalComplex₂
