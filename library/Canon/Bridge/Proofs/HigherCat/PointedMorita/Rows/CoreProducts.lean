import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Products
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreEquivalence

/-!
# Cores of maps into products of quasicategories

A map to a finite product of quasicategories which is a categorical equivalence gives, for every
simplicial set `K`, a weak equivalence from the core of the maps out of `K` to the product of the
cores.

## Main results

* `InfinityCat.isWeakEquivalence_piLift_coreMap_ihom`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- An equivalence of quasicategories is a weak equivalence of cores. -/
theorem isWeakEquivalence_coreMap_of_isCategoricalEquivalence [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f) :
    HigherCat.IsWeakEquivalence (coreMap f) := by
  have e : coreMap f = Subcomplex.homOfLE (core_eq_core X).le ≫ SSet.coreMap f ≫
      Subcomplex.homOfLE (core_eq_core Y).ge :=
    (cancel_mono (core Y).ι).1 rfl
  have : IsIso (Subcomplex.homOfLE (core_eq_core X).le) :=
    ⟨Subcomplex.homOfLE (core_eq_core X).ge, rfl, rfl⟩
  have : IsIso (Subcomplex.homOfLE (core_eq_core Y).ge) :=
    ⟨Subcomplex.homOfLE (core_eq_core Y).le, rfl, rfl⟩
  rw [e]
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1 ((Canon.IsWeakEquivalence.of_isIso _).comp
    (hf.isWeakEquivalence_coreMap.comp (Canon.IsWeakEquivalence.of_isIso _)))

variable {ι : Type}

/-- Composition into a product is bijective on simplices of maps. -/
theorem bijective_ihom_map_pi (B : ι → SSet.{u}) (K : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : ((ihom K).obj (∏ᶜ B)).obj m) i =>
      ((ihom K).map (Pi.π B i)).app m x := by
  have key : ∀ (g : SSet.stdSimplex.{u}.obj m.unop ⟶ (ihom K).obj (∏ᶜ B)) i,
      MonoidalClosed.uncurry (g ≫ (ihom K).map (Pi.π B i)) =
        MonoidalClosed.uncurry g ≫ Pi.π B i := fun g i => MonoidalClosed.uncurry_natural_right g _
  refine ⟨fun x y h => ?_, fun c => ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    refine MonoidalClosed.uncurry_injective (Pi.hom_ext _ _ fun i => ?_)
    rw [← key, ← key, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg (fun w => MonoidalClosed.uncurry (SSet.yonedaEquiv.symm w)) (congrFun h i)
  · refine ⟨SSet.yonedaEquiv (MonoidalClosed.curry
      (Pi.lift fun i => MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (c i)))), funext fun i => ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    rw [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
    exact (key _ i).trans (by rw [MonoidalClosed.uncurry_curry, Pi.lift_π])

/-- The core of a product of quasicategories is the product of the cores. -/
theorem bijective_coreMap_of_bijective {A : ι → SSet.{u}} [Quasicategory X]
    [∀ i, Quasicategory (A i)] (π : ∀ i, X ⟶ A i)
    (hπ : ∀ m, Function.Bijective fun (x : X.obj m) i => (π i).app m x) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : (core X : SSet.{u}).obj m) i => (coreMap (π i)).app m x := by
  refine ⟨fun x y h => Subtype.ext
    ((hπ m).1 (funext fun i => congrArg Subtype.val (congrFun h i))), fun c => ?_⟩
  obtain ⟨x, hx⟩ := (hπ m).2 fun i => (c i).1
  refine ⟨⟨x, fun e => (isInvertibleEdge_iff_isEquivalenceEdge _).2
    ((SSet.isEquivalenceEdge_iff_of_bijective hπ _).2 fun i => ?_)⟩,
    funext fun i => Subtype.ext (congrFun hx i)⟩
  refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' ((A i).map e.op (c i).1)) ?_
    ((isInvertibleEdge_iff_isEquivalenceEdge _).1 ((c i).2 e))
  exact (congrArg ((A i).map e.op) (congrFun hx i).symm).trans
    (NatTrans.naturality_apply (π i) e.op x).symm

/-- A categorical equivalence to a finite product gives weak equivalences to the products of the
cores of quasicategories of maps. -/
theorem isWeakEquivalence_piLift_coreMap_ihom [Finite ι] [Quasicategory X] {B : ι → SSet.{u}}
    [∀ i, Quasicategory (B i)] (f : ∀ i, X ⟶ B i)
    (h : IsCategoricalEquivalence_o (Pi.lift f)) (K : SSet.{u}) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i => coreMap ((ihom K).map (f i))) := by
  have : Quasicategory (∏ᶜ B) := SSet.quasicategory_pi (P := B)
  have := SSet.isIso_piLift_of_bijective
    (bijective_coreMap_of_bijective (fun i => (ihom K).map (Pi.π B i)) (bijective_ihom_map_pi B K))
  refine (congrArg HigherCat.IsWeakEquivalence (Pi.hom_ext _ _ fun i => ?_)).mp
    ((isWeakEquivalence_coreMap_of_isCategoricalEquivalence (h.ihom K)).comp
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso
        (Pi.lift fun i => coreMap ((ihom K).map (Pi.π B i))))))
  simp [← coreMap_comp, ← Functor.map_comp]

end InfinityCat
