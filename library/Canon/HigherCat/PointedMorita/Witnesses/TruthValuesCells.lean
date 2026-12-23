import Canon.HigherCat.PointedMorita.Witnesses.TruthValuesValues
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects
import Canon.Lemmas.HigherCat.UnderlyingSegalThreeComplete

/-!
# Pointed bimodules with a further direction: the truth values with identity cells

The truth values with disjunction are a symmetric monoidal `(∞, 2)`-category with only identity
2-cells.  With one multiplication it has a pointed Morita category with three directions: the
pointed bimodules, the maps between them, and the identity cells between these maps.

## Main results

* `HigherCat.isPointedMoritaRows_chainGamma_extendRows`
* `HigherCat.exists_isPointedMoritaGamma_truthValues_cells`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat

open NUpleSimplicialSpace

variable (k : SegalGamma)

/-- In every direction the levels of chains with a constant further direction are complete
Segal spaces. -/
theorem isCompleteSegalSpace_chainGamma_extendRows_slice (i : Fin (1 + 2))
    (K : Fin (1 + 2) → SimplexCategory) :
    IsCompleteSegalSpace
      (((PropFam.chainGamma.{u} 1 ⋙ extendRows (1 + 1) 1).obj k).slice i K) := by
  revert i
  refine Fin.lastCases (n := 2) ?_ fun j => ?_
  · have e : sliceFunctor (Fin.last 2) K ⋙ takeFunctor (1 + 1) 1 =
        (Functor.const SimplexCategory).obj ((takeFunctor (1 + 1) 1).obj K) :=
      Functor.pi_ext _ _ fun j => (if_neg (Fin.castSucc_lt_last j).ne :
        (if j.castSucc = Fin.last 2 then 𝟭 SimplexCategory
          else (Functor.const SimplexCategory).obj (K j.castSucc)) = _)
    show IsCompleteSegalSpace ((sliceFunctor (Fin.last 2) K ⋙ takeFunctor (1 + 1) 1).op ⋙
      (PropFam.chainGamma.{u} 1).obj k)
    rw [e]
    have hC := (isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex
      (((PropFam.chainFamilies.{u} 1).obj (FinPtd.ofGamma.{u}.obj k)).obj
        (op ((takeFunctor (1 + 1) 1).obj K))))
    have hV : ((Functor.const SimplexCategory).obj ((takeFunctor (1 + 1) 1).obj K)).op ⋙
        (PropFam.chainGamma.{u} 1).obj k = (Functor.const SimplexCategoryᵒᵖ).obj
          (((PropFam.chainGamma.{u} 1).obj k).obj (op ((takeFunctor (1 + 1) 1).obj K))) :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp
    rw [hV]
    exact hC
  · have e : sliceFunctor j.castSucc K ⋙ takeFunctor (1 + 1) 1 =
        sliceFunctor j ((takeFunctor (1 + 1) 1).obj K) :=
      Functor.pi_ext _ _ fun a => by
        show (if a.castSucc = j.castSucc then 𝟭 SimplexCategory
          else (Functor.const SimplexCategory).obj (K a.castSucc)) = _
        simp only [Fin.castSucc_inj]
        rfl
    show IsCompleteSegalSpace ((sliceFunctor j.castSucc K ⋙ takeFunctor (1 + 1) 1).op ⋙
      (PropFam.chainGamma.{u} 1).obj k)
    rw [e]
    exact PropFam.isCompleteSegalSpace_chainGamma_one_slice k j _

/-- The values, underlying fold Segal spaces, are complete. -/
theorem isCompleteNFoldSegal_underlyingSegal_chainGamma_extendRows :
    IsCompleteNFoldSegal ((underlyingSegal (1 + 1 + 1)).obj
      ((PropFam.chainGamma.{u} 1 ⋙ extendRows (1 + 1) 1).obj k)) :=
  isCompleteNFoldSegal_underlyingSegal_three _
    (fun _ => hasConstantPaths_discrete _) (isCompleteSegalSpace_chainGamma_extendRows_slice k)

/-- The fold Segal spaces underlying the chains of bimodules, constant in the last direction, form
a pointed Morita `Γ`-object of the rows constant at the truth values with disjunction. -/
theorem isPointedMoritaRows_chainGamma_extendRows :
    IsPointedMoritaRows (constRows 1 PropFam.proj.{u}) (constRows 1 PropFam.proj.{u}) (𝟙 _) 1
      ((PropFam.chainGamma.{u} 1 ⋙ extendRows (1 + 1) 1) ⋙ underlyingSegal (1 + 1 + 1)) :=
  ⟨fun _ => PropFam.isPointedObjects_id,
    fun _ _ hr => PropFam.hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hr,
    PropFam.chainGamma 1 ⋙ extendRows (1 + 1) 1, 𝟙 _,
    isAlgRows_constRows (PropFam.isAlgGamma_chainGamma 1) 1,
    fun k => isCompletion_id_hom
      (isCompleteNFoldSegal_underlyingSegal_chainGamma_extendRows k)⟩

/-- When the underlying fold Segal space of a space with discrete levels is complete, its objects
up to equivalence are the objects of that space. -/
theorem exists_objEquiv_of_isCompleteNFoldSegal_underlyingSegal (n : ℕ)
    (X : NUpleSimplicialSpace.{u} (n + 1)) (V : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u)
    (h : X = V ⋙ discrete) (hU : IsCompleteNFoldSegal ((underlyingSegal (n + 1)).obj X))
    {P : Type*} (v : V.obj (op (zeroIndex (n + 1))) ≃ P) :
    ∃ t : ((underlyingSegal (n + 1)).obj X).Obj → P, Function.Surjective t ∧
      ∀ x y, IsEquivalentObj ((underlyingSegal (n + 1)).obj X) x y ↔ t x = t y := by
  subst h
  have hb := (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1) (V ⋙ discrete)
    fun _ => discrete_kanComplex _).bijective_mapπ₀
  refine ⟨fun x => v (objMap ((underlyingSegalCounit (n + 1)).app (V ⋙ discrete)) x),
    v.surjective.comp (objMap_underlyingSegalCounit_surjective (n + 1) _),
    fun x y => (isEquivalentObj_iff_of_isCompleteNFoldSegal hU x y).trans
      ⟨fun h => ?_, fun h => hb.1 ?_⟩⟩
  · exact congrArg v (congrArg (π₀DiscreteEquiv _) (congrArg (SSet.mapπ₀
      (((underlyingSegalCounit (n + 1)).app (V ⋙ discrete)).app (op (zeroIndex (n + 1))))) h))
  · exact congrArg SSet.π₀.mk (v.injective h)

/-- The one chain at the lowest level at `⟨1⟩` is a truth value. -/
def chainFamiliesZeroEquiv :
    ((takeFunctor (1 + 1) 1).op ⋙ (PropFam.chainFamilies.{u} 1).obj
      (FinPtd.ofGamma.{u}.obj (1 : ℕ))).obj (op (zeroIndex (2 + 1))) ≃ Prop where
  toFun c := PropFam.chainTypeZeroEquiv
    (show (PropFam.chainType.{u} 1).obj (op (zeroIndex 2)) from c (0 : Fin 1))
  invFun p := fun _ => PropFam.chainTypeZeroEquiv.{u}.symm p
  left_inv c := funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact PropFam.chainTypeZeroEquiv.{u}.symm_apply_apply _
  right_inv p := PropFam.chainTypeZeroEquiv.{u}.apply_symm_apply p

/-- The truth values with disjunction and identity 2-cells have a pointed Morita category with
one multiplication whose objects at `⟨1⟩` up to equivalence are the truth values. -/
theorem exists_isPointedMoritaGamma_truthValues_cells :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1 + 1))
      (t : (B.obj (1 : ℕ)).Obj → Prop),
      IsPointedMoritaGamma (m := 1)
          ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) 1) 1 B ∧
        IsEvenHigherMoritaGamma (m := 1)
          ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) 1) 1 B ∧
        Function.Surjective t ∧ ∀ x y, IsEquivalentObj (B.obj (1 : ℕ)) x y ↔ t x = t y := by
  obtain ⟨t, ht⟩ := exists_objEquiv_of_isCompleteNFoldSegal_underlyingSegal (1 + 1)
    ((PropFam.chainGamma.{u} 1 ⋙ extendRows (1 + 1) 1).obj (1 : ℕ))
    ((takeFunctor (1 + 1) 1).op ⋙ (PropFam.chainFamilies.{u} 1).obj
      (FinPtd.ofGamma.{u}.obj (1 : ℕ))) rfl
    (isCompleteNFoldSegal_underlyingSegal_chainGamma_extendRows (1 : ℕ)) chainFamiliesZeroEquiv
  have hπ : IsRowPresentation (constRows 1 PropFam.proj.{u})
      ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) 1) :=
    isRowPresentation_of_isAlgRows (fun _ => PropFam.isSymmetricMonoidal_proj)
      (isAlgRows_constRows (isAlgGamma_discreteSpace_deltaPower PropFam.proj.{u}
        PropFam.exists_partialOrder_iso_deltaPower_proj) 1)
  exact ⟨_, t, ⟨_, _, _, _, _, hπ, isPointedMoritaRows_chainGamma_extendRows⟩,
    ⟨_, _, hπ, isPointedMoritaRows_chainGamma_extendRows.2⟩, ht⟩

end HigherCat
