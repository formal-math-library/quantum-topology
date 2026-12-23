/-
The structure sheaf of a point is a unit of external products.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedExternalProductAssoc
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PointLike
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleExternal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitSheaf

/-!
# The structure sheaf of a point is a unit of external products

External product with the structure sheaf of a point is pullback along the projection away from
the point, on modules and on derived categories, on either side.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.externalProductUnit`
* `AlgebraicGeometry.GradedRingDiagram.derivedExternalProductRightUnit`
* `AlgebraicGeometry.GradedRingDiagram.derivedExternalProductLeftUnit`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct DirectSum ComplexShape

noncomputable section

namespace CategoryTheory.Linear.RightModule

universe u

variable {k : Type u} [CommRing k] {C D E : Type u} [SmallCategory C] [Preadditive C] [Linear k C]
  [SmallCategory D] [Preadditive D] [Linear k D] [SmallCategory E] [Preadditive E] [Linear k E]

/-- Restriction along a composite is the composite of the restrictions. -/
def restrictCompIso (F : D ⥤ E) [F.Additive] [F.Linear k] (G : C ⥤ D) [G.Additive] [G.Linear k]
    (H : C ⥤ E) [H.Additive] [H.Linear k] (e : G ⋙ F ≅ H) :
    restrict (k := k) F ⋙ restrict (k := k) G ≅ restrict (k := k) H :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ ((Functor.associator G F M.obj).symm ≪≫
      Functor.isoWhiskerRight e M.obj))
    fun {M N} α => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => by
      show α.hom.app (F.obj (G.obj A)) ≫ 𝟙 _ ≫ N.obj.map (e.hom.app A) =
        (𝟙 _ ≫ M.obj.map (e.hom.app A)) ≫ α.hom.app (H.obj A)
      simp [α.hom.naturality]))

end CategoryTheory.Linear.RightModule

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P)
  (Z : GradedRingDiagram Q) [IsPointLike Z]

namespace Map

/-- Projecting away a point identifies the functions. -/
theorem bijective_fst_app (U : P × Q) : Function.Bijective ((fst X Z).app U) := by
  let e : X.ring U.1 ≃ₐ[ℂ] X.ring U.1 ⊗[ℂ] Z.ring U.2 :=
    (Algebra.TensorProduct.rid ℂ ℂ (X.ring U.1)).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (Z.constEquiv U.2))
  have h : ∀ a, (fst X Z).app U a = e a := fun a => by
    show a ⊗ₜ[ℂ] (1 : Z.ring U.2) = a ⊗ₜ[ℂ] Z.constEquiv U.2 1
    rw [map_one]
  exact (funext h : ⇑((fst X Z).app U) = e) ▸ e.bijective

/-- Projecting away a point on the left identifies the functions. -/
theorem bijective_snd_app_swap (U : Q × P) : Function.Bijective ((snd Z X).app U) := by
  have h : ⇑((snd Z X).app U) = ⇑((swap Z X).app U) ∘ ⇑((fst X Z).app (U.2, U.1)) :=
    funext fun b => (swap_app_tmul Z X U b (1 : Z.ring U.1)).symm
  exact h ▸ (bijective_swap_app Z X U).comp (bijective_fst_app X Z (U.2, U.1))

/-- The functor of opens and weights of the projection away from a point. -/
abbrev fstFunctor : (X.prod Z).Site ⥤ X.Site :=
  (fst X Z).siteFunctor (bijective_fst_app X Z)

/-- The functor of opens and weights of the projection away from a point on the left. -/
abbrev sndFunctor : (Z.prod X).Site ⥤ X.Site :=
  (snd Z X).siteFunctor (bijective_snd_app_swap X Z)

/-- Swapping and projecting away the point is projecting away the point. -/
def swapFstFunctorIso : swapFunctor Z X ⋙ fstFunctor X Z ≅ sndFunctor X Z :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {A B} f => by
    rw [Iso.refl_hom, Iso.refl_hom]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Subtype.ext ((bijective_snd_app_swap X Z B.pos).1 ?_)
    rw [siteFunctor_map_app (snd Z X) (bijective_snd_app_swap X Z) f]
    refine (swap_app_tmul Z X B.pos _ (1 : Z.ring B.pos.1)).symm.trans ?_
    exact (congrArg ((swap Z X).app B.pos) (siteFunctor_map_app (fst X Z)
      (bijective_fst_app X Z) ((swapFunctor Z X).map f))).trans
        (siteFunctor_map_app (swap Z X) (bijective_swap_app Z X) f)

end Map

namespace External

variable {X Z} (M : X.Modules)

/-- The sections of the external product with the structure sheaf of a point. -/
def unitSections (U : P × Q) : Tot (obj M (unitSheaf Z)) U ≃ₗ[ℂ] Tot M U.1 :=
  totEquivPairTot M (unitSheaf Z) U ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl ℂ _)
      ((totUnitEquiv U.2).restrictScalars ℂ ≪≫ₗ (Z.constEquiv U.2).symm.toLinearEquiv) ≪≫ₗ
    TensorProduct.rid ℂ _

theorem unitSections_sectionTmul (U : P × Q) (x : Tot M U.1) (y : Tot (unitSheaf Z) U.2) :
    unitSections M U (sectionTmul M (unitSheaf Z) U x y) =
      (Z.constEquiv U.2).symm (totUnitValue U.2 y) • x := by
  show TensorProduct.rid ℂ _ (TensorProduct.congr (LinearEquiv.refl ℂ _) _
    (totEquivPairTot M (unitSheaf Z) U (sectionTmul M (unitSheaf Z) U x y))) = _
  rw [totEquivPairTot_sectionTmul, TensorProduct.congr_tmul, TensorProduct.rid_tmul]
  rfl

theorem unitSections_totOf_mem (U : P × Q) (d : ℤ)
    (z : (obj M (unitSheaf Z)).obj.obj (⟨U, d⟩ : (X.prod Z).Site)) :
    unitSections M U (totOf (obj M (unitSheaf Z)) U d z) ∈
      LinearMap.range (totOf M U.1 d) := by
  refine apply_totOf_mem M (unitSheaf Z) (unitSections M U).toLinearMap _
    (fun i j hij x y => ?_) z
  show unitSections M U _ ∈ _
  rw [unitSections_sectionTmul, totUnitValue_totOf]
  by_cases hj : j = 0
  · obtain rfl : i = d := by omega
    exact Submodule.smul_mem _ _ ⟨x, rfl⟩
  · rw [pointLike_eq_zero_of_mem_piece (Z := Z) hj (unitValue_mem _ y), map_zero, zero_smul]
    exact zero_mem _

theorem unitSections_smul (U : P × Q) (g : X.ring U.1)
    (t : Tot (obj M (unitSheaf Z)) U) :
    unitSections M U ((Map.fst X Z).app U g • t) = g • unitSections M U t := by
  induction t using sections_induction M (unitSheaf Z) with
  | hadd t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | htmul x y =>
    refine (congrArg (unitSections M U)
      (smul_sectionTmul M (unitSheaf Z) (U := U) g (1 : Z.ring U.2) x y)).trans ?_
    rw [unitSections_sectionTmul, unitSections_sectionTmul, one_smul]
    exact (smul_comm g _ x).symm

theorem unitSections_totRes {U V : P × Q} (h : U ≤ V) (t : Tot (obj M (unitSheaf Z)) U) :
    unitSections M V (totRes (obj M (unitSheaf Z)) h t) =
      totRes M h.1 (unitSections M U t) := by
  induction t using sections_induction M (unitSheaf Z) with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y =>
    rw [totRes_sectionTmul, unitSections_sectionTmul, unitSections_sectionTmul,
      totUnitValue_totRes, ← algebraMap_smul (X.ring U.1) ((Z.constEquiv U.2).symm _) x,
      map_smulₛₗ, show (X.res h.1).toRingHom (algebraMap ℂ (X.ring U.1) _) =
        algebraMap ℂ (X.ring V.1) _ from (X.res h.1).commutes _, algebraMap_smul]
    refine congrArg (· • totRes M h.1 x) ?_
    obtain ⟨r, hr⟩ := (IsPointLike.bijective_algebraMap (Z := Z) U.2).2 (totUnitValue U.2 y)
    rw [← hr, AlgHom.commutes]
    exact ((Z.constEquiv V.2).symm.commutes r).trans ((Z.constEquiv U.2).symm.commutes r).symm

variable {M} in
theorem unitSections_map {M' : X.Modules} (φ : M ⟶ M') (U : P × Q)
    (t : Tot (obj M (unitSheaf Z)) U) :
    unitSections M' U (totMapLin U (map φ (𝟙 (unitSheaf Z))) t) =
      totMapLin U.1 φ (unitSections M U t) := by
  induction t using sections_induction M (unitSheaf Z) with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y =>
    rw [totMapLin_map_sectionTmul, unitSections_sectionTmul, unitSections_sectionTmul, map_smul]
    refine congrArg (fun y' => (Z.constEquiv U.2).symm (totUnitValue U.2 y') • _) ?_
    exact congrFun (congrArg DFunLike.coe (totMapLin_id _ _)) y

variable (Z) in
/-- **The structure sheaf of a point is a unit.** -/
def unitIso : obj M (unitSheaf Z) ≅
    (RightModule.restrict (k := ℂ) (Map.fstFunctor X Z)).obj M :=
  restrictIsoOfSections (Map.fst X Z) (Map.bijective_fst_app X Z) (unitSections M)
    (unitSections_totOf_mem M) (unitSections_smul M) (unitSections_totRes M)

end External

/-- **External product with the structure sheaf of a point is restriction**, naturally. -/
def externalProductUnit :
    (externalProduct X Z).flip.obj (unitSheaf Z) ≅
      RightModule.restrict (k := ℂ) (Map.fstFunctor X Z) :=
  NatIso.ofComponents (fun M => External.unitIso Z M)
    fun φ => restrictIsoOfSections_naturality _ _ _ _ _ _ _ _ _ _ _ _
      (External.unitSections_map φ)

/-- The derived external product with the structure sheaf of a point, as restriction. -/
def derivedExternalProductUnitRestrict :
    (derivedExternalProduct X Z).flip.obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj (unitSheaf Z)) ≅
      (RightModule.restrict (k := ℂ) (Map.fstFunctor X Z)).mapDerivedCategory :=
  derivedExternalProductSingleIso (unitSheaf Z) 0 ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorZero' _ (-0) neg_zero) ≪≫ Functor.rightUnitor _ ≪≫
    Functor.mapDerivedCategoryIso _ (externalProductUnit X Z)

/-- **The structure sheaf of a point is a right unit of derived external products.** -/
def derivedExternalProductRightUnit :
    (derivedExternalProduct X Z).flip.obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj (unitSheaf Z)) ≅
      derivedPullback (Map.fst X Z) :=
  derivedExternalProductUnitRestrict X Z ≪≫
    (derivedPullbackIsoRestrict (Map.fst X Z) (Map.bijective_fst_app X Z)).symm

/-- **The structure sheaf of a point is a left unit of derived external products.** -/
def derivedExternalProductLeftUnit :
    (derivedExternalProduct Z X).obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj (unitSheaf Z)) ≅
      derivedPullback (Map.snd Z X) :=
  (derivedExternalProductSwapRestrict Z X).app _ ≪≫
    Functor.isoWhiskerRight (derivedExternalProductUnitRestrict X Z) _ ≪≫
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryIso _ (RightModule.restrictCompIso (Map.fstFunctor X Z)
      (Map.swapFunctor Z X) (Map.sndFunctor X Z) (Map.swapFstFunctorIso X Z)) ≪≫
    (derivedPullbackIsoRestrict (Map.snd Z X) (Map.bijective_snd_app_swap X Z)).symm

end AlgebraicGeometry.GradedRingDiagram

end
