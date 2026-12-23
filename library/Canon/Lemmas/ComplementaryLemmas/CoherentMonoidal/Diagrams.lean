import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Products
import Canon.Lemmas.InfinityCat.Operators.BraidedFunctor
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.RestrictionComparisons

/-!
# Tensor products of diagrams, compatible with restriction

Let `T` be a tensor product and `e` a unit object of a symmetric monoidal infinity-category `C` with
underlying infinity-category `U`.  In the symmetric monoidal homotopy category of functors from `K`
to `U` the map `(p, q) ≫ T` is the tensor product of `p` and `q`.  The isomorphisms can be chosen
compatible with restriction along all maps `L ⟶ K` and with homotopies of `p` and `q`, by taking
them from the universal case `K = U ⊗ U`.

## Main definitions and results

* `ComplementaryLemmas.CoherentMonoidal.diagramProducts`: the chosen products.
* `ComplementaryLemmas.CoherentMonoidal.mapProduct_tensorIso`: they are compatible with restriction.
* `ComplementaryLemmas.CoherentMonoidal.mulHom_diagramHom`: the product of homotopies is the homotopy
  obtained with `T`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace ComplementaryLemmas.CoherentMonoidal

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K L : SSet.{u}}
  {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
  {e : (underlying C.proj : SSet.{u}) _⦋0⦌} (he : C.IsUnitObject e)

/-- Restriction carries the object of a map to that of an equal composite. -/
theorem colour_pre_eq (a : L ⟶ K) {p : K ⟶ underlyingSSet C} {q : L ⟶ underlyingSSet C}
    (h : a ≫ p = q) : (preFunctor a).obj (diagramColour p) = diagramColour q :=
  (colour_pre a p).trans (congrArg diagramColour h)

/-- Equal homotopies give the same morphism. -/
theorem diagramHom_eq_of_eq {p q : K ⟶ underlyingSSet C} {h k : K ⊗ Δ[1] ⟶ underlyingSSet C}
    (e : h = k) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q) (k₀ : ι₀ ≫ k = p) (k₁ : ι₁ ≫ k = q) :
    diagramHom h h₀ h₁ = diagramHom k k₀ k₁ := by
  subst e
  rfl

/-- The tensor product of the two projections. -/
noncomputable def universalProduct :
    diagramColour (fst (underlyingSSet C) (underlyingSSet C)) ⊗
      diagramColour (snd (underlyingSSet C) (underlyingSSet C)) ≅ diagramColour T :=
  (nonempty_diagramColour_tensor_iso hT (fst _ _) (snd _ _)).some ≪≫
    eqToIso (congrArg diagramColour (by rw [lift_fst_snd, Category.id_comp]))

/-- The tensor product of two diagrams, restricted from that of the projections. -/
noncomputable def tensorIso (p q : K ⟶ underlyingSSet C) :
    diagramColour p ⊗ diagramColour q ≅ diagramColour (lift p q ≫ T) :=
  mapProduct (preFunctor (lift p q)) (universalProduct hT) (colour_pre_eq _ (lift_fst _ _))
    (colour_pre_eq _ (lift_snd _ _)) (colour_pre_eq _ rfl)

/-- The tensor product of diagrams is compatible with restriction. -/
theorem mapProduct_tensorIso (a : L ⟶ K) (p q : K ⟶ underlyingSSet C)
    {p' q' : L ⟶ underlyingSSet C} (hp : a ≫ p = p') (hq : a ≫ q = q') :
    mapProduct (preFunctor a) (tensorIso hT p q) (colour_pre_eq a hp) (colour_pre_eq a hq)
      (colour_pre_eq a (by rw [comp_lift_assoc, hp, hq])) = tensorIso hT p' q' := by
  subst hp hq
  refine (mapProduct_mapProduct _ _ _ _ _ _ _ _ _).trans ?_
  exact mapProduct_congr (preCompIso a (lift p q) (lift (a ≫ p) (a ≫ q)) (comp_lift _ _ _)).hom
    (fun x => triangleIso_app _ x) _ _ _ _ _ _ _

/-- The unit of the diagrams out of `K` is the constant map to the unit object. -/
noncomputable def unitIso (K : SSet.{u}) :
    𝟙_ (DiagramColours C K) ≅ diagramColour (SSet.const e) :=
  mapUnit (constFunctor C K) (nonempty_objColour_iso_unit he).some.symm
    (constFunctor_obj_objColour e)

/-- The unit of diagrams is compatible with restriction. -/
theorem mapUnit_unitIso (a : L ⟶ K) :
    mapUnit (preFunctor a) (unitIso he K) (colour_pre_eq a (comp_const _ _)) = unitIso he L := by
  refine (mapUnit_mapUnit _ _ _ _ _).trans ?_
  exact mapUnit_congr (triangleIso (pointwiseConst_comp_pre a)).hom
    (fun x => triangleIso_app _ x) _ _ _

/-- The chosen products are natural in homotopies. -/
theorem tensorHom_comp_tensorIso {p p' q q' : K ⟶ underlyingSSet C}
    (h k : K ⊗ Δ[1] ⟶ underlyingSSet C)
    (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = p') (k₀ : ι₀ ≫ k = q) (k₁ : ι₁ ≫ k = q')
    (u₀ : ι₀ ≫ lift h k ≫ T = lift p q ≫ T) (u₁ : ι₁ ≫ lift h k ≫ T = lift p' q' ≫ T) :
    (diagramHom h h₀ h₁ ⊗ₘ diagramHom k k₀ k₁) ≫ (tensorIso hT p' q').hom =
      (tensorIso hT p q).hom ≫ diagramHom (lift h k ≫ T) u₀ u₁ := by
  have v₀ : ι₀ ≫ lift h k = lift p q := by rw [comp_lift, h₀, k₀]
  have v₁ : ι₁ ≫ lift h k = lift p' q' := by rw [comp_lift, h₁, k₁]
  refine mapProduct_natural (preNatTrans (lift h k) v₀ v₁) (universalProduct hT)
    (colour_pre_eq _ (lift_fst _ _)) (colour_pre_eq _ (lift_fst _ _))
    (colour_pre_eq _ (lift_snd _ _)) (colour_pre_eq _ (lift_snd _ _)) (colour_pre_eq _ rfl)
    (colour_pre_eq _ rfl) ?_ ?_ ?_
  · refine (preNatTrans_app_diagramColour (lift h k) v₀ v₁ (fst _ _) (p' := p) (q' := p')
      (by rw [lift_fst, h₀]) (by rw [lift_fst, h₁]) (colour_pre_eq _ (lift_fst _ _))
      (colour_pre_eq _ (lift_fst _ _))).trans ?_
    rw [diagramHom_eq_of_eq (lift_fst h k) _ _ h₀ h₁]
  · refine (preNatTrans_app_diagramColour (lift h k) v₀ v₁ (snd _ _) (p' := q) (q' := q')
      (by rw [lift_snd, k₀]) (by rw [lift_snd, k₁]) (colour_pre_eq _ (lift_snd _ _))
      (colour_pre_eq _ (lift_snd _ _))).trans ?_
    rw [diagramHom_eq_of_eq (lift_snd h k) _ _ k₀ k₁]
  · exact preNatTrans_app_diagramColour (lift h k) v₀ v₁ T u₀ u₁ (colour_pre_eq _ rfl)
      (colour_pre_eq _ rfl)

/-- The chosen products of diagrams out of `K`. -/
noncomputable abbrev diagramProducts (K : SSet.{u}) :
    ChosenProducts (DiagramColours C K) (K ⟶ underlyingSSet C) where
  obj := diagramColour
  mul p q := lift p q ≫ T
  iso := tensorIso hT

/-- The product of homotopies is the homotopy obtained with `T`. -/
theorem mulHom_diagramHom {p p' q q' : K ⟶ underlyingSSet C} (h k : K ⊗ Δ[1] ⟶ underlyingSSet C)
    (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = p') (k₀ : ι₀ ≫ k = q) (k₁ : ι₁ ≫ k = q')
    (u₀ : ι₀ ≫ lift h k ≫ T = lift p q ≫ T) (u₁ : ι₁ ≫ lift h k ≫ T = lift p' q' ≫ T) :
    (diagramProducts hT K).mulHom (diagramHom h h₀ h₁) (diagramHom k k₀ k₁) =
      diagramHom (lift h k ≫ T) u₀ u₁ :=
  (Iso.inv_comp_eq _).2 (tensorHom_comp_tensorIso hT h k h₀ h₁ k₀ k₁ u₀ u₁)

end ComplementaryLemmas.CoherentMonoidal
