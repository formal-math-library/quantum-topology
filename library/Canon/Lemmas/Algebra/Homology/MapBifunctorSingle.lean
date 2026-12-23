import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Single

/-!
# The value of a bifunctor at a complex and an object in degree zero

For a biadditive bifunctor `F`, an object `P` and a complex `K`, the complex
`mapBifunctor K P[0] F` is `F(-, P)` applied in each degree to `K`, naturally in `K`.

## Main definitions and results

* `HomologicalComplex.mapBifunctorSingleRight`: the comparison.
* `HomologicalComplex.isIso_mapBifunctorSingleRight`: it is an isomorphism.
* `HomologicalComplex.mapBifunctorSingleRight_naturality`: it is natural.
-/

open CategoryTheory Limits

noncomputable section

namespace HomologicalComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] [HasZeroObject C₂]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive] (P : C₂)
  (K : CochainComplex C₁ ℤ)
  [HasMapBifunctor K ((single C₂ (ComplexShape.up ℤ) 0).obj P) F (ComplexShape.up ℤ)]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The inclusion of the only summands, as a map of complexes. -/
def mapBifunctorSingleRight :
    ((F.flip.obj P).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      mapBifunctor K ((single C₂ (ComplexShape.up ℤ) 0).obj P) F (ComplexShape.up ℤ) where
  f m := (F.obj (K.X m)).map (singleObjXSelf (ComplexShape.up ℤ) 0 P).inv ≫
    ιMapBifunctor K _ F (ComplexShape.up ℤ) m 0 m (add_zero m)
  comm' m m' h := by
    have h₀ : m + 1 = m' := h
    subst h₀
    rw [Functor.mapHomologicalComplex_obj_d, Category.assoc]
    change (F.obj (K.X m)).map _ ≫ ιMapBifunctor K _ F _ m 0 m _ ≫
      (mapBifunctor.D₁ _ _ F _ m (m + 1) + mapBifunctor.D₂ _ _ F _ m (m + 1)) = _
    rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl) 0 (m + 1)
        (add_zero _),
      mapBifunctor.d₂_eq _ _ _ _ m (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl) (m + 1)
        (by simp), single_obj_d, Functor.map_zero]
    simp [NatTrans.naturality_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison is an isomorphism. -/
theorem isIso_mapBifunctorSingleRight : IsIso (mapBifunctorSingleRight F P K) := by
  have (m : ℤ) : IsIso ((mapBifunctorSingleRight F P K).f m) := by
    refine ⟨mapBifunctorDesc fun i j hij => if hj : j = 0 then
      (F.obj (K.X i)).map (singleObjXIsoOfEq (ComplexShape.up ℤ) 0 P j hj).hom ≫
        eqToHom (by
          have h₀ : i + j = m := hij
          obtain rfl : i = m := by omega
          rfl) else 0, ?_, mapBifunctor.hom_ext fun i j hij => ?_⟩
    · simp only [mapBifunctorSingleRight, Category.assoc, ι_mapBifunctorDesc, dite_true,
        eqToHom_refl, Category.comp_id]
      change (F.obj (K.X m)).map (singleObjXSelf (ComplexShape.up ℤ) 0 P).inv ≫
        (F.obj (K.X m)).map (singleObjXSelf (ComplexShape.up ℤ) 0 P).hom = _
      rw [← Functor.map_comp, Iso.inv_hom_id]
      exact (F.obj (K.X m)).map_id _
    · have h₀ : i + j = m := hij
      rw [Category.comp_id, ι_mapBifunctorDesc_assoc]
      by_cases hj : j = 0
      · subst hj
        obtain rfl : i = m := by omega
        simp only [dite_true, eqToHom_refl, Category.comp_id, mapBifunctorSingleRight,
          ← Category.assoc]
        change ((F.obj (K.X i)).map (singleObjXSelf (ComplexShape.up ℤ) 0 P).hom ≫
          (F.obj (K.X i)).map (singleObjXSelf (ComplexShape.up ℤ) 0 P).inv) ≫ _ = _
        rw [← Functor.map_comp, Iso.hom_inv_id]
        exact (congrArg (· ≫ _) ((F.obj (K.X i)).map_id _)).trans (Category.id_comp _)
      · exact ((F.obj (K.X i)).map_isZero
          (isZero_single_obj_X (ComplexShape.up ℤ) 0 P j hj)).eq_of_src _ _
  exact Hom.isIso_of_components _

variable {K} {L : CochainComplex C₁ ℤ}
  [HasMapBifunctor L ((single C₂ (ComplexShape.up ℤ) 0).obj P) F (ComplexShape.up ℤ)]

/-- The comparison is natural. -/
theorem mapBifunctorSingleRight_naturality (φ : K ⟶ L) :
    ((F.flip.obj P).mapHomologicalComplex (ComplexShape.up ℤ)).map φ ≫
        mapBifunctorSingleRight F P L =
      mapBifunctorSingleRight F P K ≫
        mapBifunctorMap φ (𝟙 ((single C₂ (ComplexShape.up ℤ) 0).obj P)) F (ComplexShape.up ℤ) := by
  refine Hom.ext (funext fun m => ?_)
  change (F.map (φ.f m)).app P ≫ (F.obj (L.X m)).map _ ≫ _ = _
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (ι_mapBifunctorMap φ (𝟙 _) F (ComplexShape.up ℤ) m 0 m (add_zero m)))).symm
  rw [id_f]
  refine Eq.trans ?_ (congrArg (fun x => (F.obj (K.X m)).map _ ≫ (F.map (φ.f m)).app _ ≫ x)
    ((congrArg (· ≫ _) ((F.obj (L.X m)).map_id _)).trans (Category.id_comp _))).symm
  exact ((F.map (φ.f m)).naturality_assoc _ _).symm

end HomologicalComplex

end
