import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.ChainVertex
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveFamily

/-!
# The algebras at the vertices of a family of sections

A point of the space of composite algebras of a family of diagrams is a chain of maps into a
relative nerve; its map at the vertex `0` is the section of the family at that vertex.  So
points in one component have naturally equivalent sections there.

## Main results

* `HigherCat.Bridge.chainVertex_moritaSpaceIncl`
* `HigherCat.Bridge.areNaturallyEquivalentOver_chainVertex_moritaSpaceIncl`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open Canon (NerveSection MultiSimplex relativeNerve moritaSpace HasStableFamilies)

namespace InfinityCat

variable {A C : SSet.{u}}

/-- The point of a curried map out of a product with the point is the vertex of its restriction. -/
theorem yonedaEquiv_curry (g : A ⊗ Δ[0] ⟶ C) :
    SSet.yonedaEquiv (MonoidalClosed.curry g) = InfinityCat.homVertexEquiv A C
      (lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ g) := by
  rw [homVertexEquiv_eq_mapVertex, mapVertex, mapSimplex, ← Category.assoc]
  refine congrArg (fun f => SSet.yonedaEquiv (MonoidalClosed.curry f)) ?_
  rw [show fst A Δ[0] ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) = 𝟙 _ from
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _),
    Category.id_comp]

end InfinityCat

namespace HigherCat.Bridge

variable {n : ℕ} {J : Type} [SmallCategory J] (F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

/-- The map at the vertex `0` of a family is its section there. -/
theorem chainVertex_moritaSpaceIncl (j : J) (K : Fin (n + 1) → SimplexCategory)
    (c : ((moritaSpace F).obj (j, op K)) _⦋0⦌) :
    chainVertex ((((moritaSpaceIncl F).app j).app (op K)).app (op ⦋0⦌) c) 0 =
      (overChainIso ((initFunctor n).obj K)).hom ≫
        (Canon.RelativeNerve.sectionEquiv (c.1.atVertex 0 0)).1 := by
  let I := (initFunctor n).obj K
  let t := c.1.pullback (Canon.toMoritaDomain (K : MultiSimplex (n + 1)) ⦋0⦌)
  let b : (Δ[(K (Fin.last n)).len] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine (Equiv.symm_apply_eq _).2 ?_
  show (valueAtVertex b _).app _ (SSet.yonedaEquiv
    (MonoidalClosed.curry (MonoidalClosed.curry (sectionMap (I := I) t)))) = _
  rw [yonedaEquiv_curry, evalVertex_app_homVertexEquiv]
  let v : Δ[0] ⟶ (SSet.stdSimplex.{u}.obj (K (Fin.last n)) ⊗ Δ[0] : SSet.{u}) :=
    lift (SSet.const b) (𝟙 _)
  have hv : (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
      MonoidalClosed.curry (sectionMap (I := I) t)).app (op ⦋0⦌) b =
      SSet.yonedaEquiv (MonoidalClosed.curry (NDelta.over.{u} I ◁ v ≫ sectionMap (I := I) t)) := by
    rw [MonoidalClosed.curry_natural_left, SSet.yonedaEquiv_comp]
    show (MonoidalClosed.curry (sectionMap (I := I) t)).app _ _ = _
    refine congrArg ((MonoidalClosed.curry (sectionMap (I := I) t)).app _) ?_
    refine Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  refine hv.trans ((yonedaEquiv_curry _).trans (congrArg (InfinityCat.homVertexEquiv _ _) ?_))
  have hs : lift (𝟙 (NDelta.over.{u} I)) (stdSimplex.isTerminalObj₀.from _) ≫
      NDelta.over.{u} I ◁ v ≫ (paramChainIso I (K (Fin.last n)) ⦋0⦌).hom =
      (overChainIso I).hom ≫ SSet.uliftFunctor.{u, 0}.map
        (lift (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0))) :=
    SSet.hom_ext fun _ => by
      refine ConcreteCategory.hom_ext _ _ fun _ => ?_
      refine ULift.ext _ _ (Prod.ext (Prod.ext rfl ?_) ?_)
      · exact SSet.stdSimplex.ext _ _ fun _ => rfl
      · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  show lift (𝟙 _) _ ≫ NDelta.over.{u} I ◁ v ≫ (paramChainIso I (K (Fin.last n)) ⦋0⦌).hom ≫
    (Canon.RelativeNerve.sectionEquiv t).1 = _
  refine ((congrArg (lift (𝟙 _) _ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (· ≫ (Canon.RelativeNerve.sectionEquiv t).1) hs).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg ((overChainIso I).hom ≫ ·)
    (Canon.RelativeNerve.uliftMap_sectionEquiv t _))

/-- Families in one component have naturally equivalent sections at the vertex `0`. -/
theorem areNaturallyEquivalentOver_chainVertex_moritaSpaceIncl
    (hF : ∀ j c, SSet.Quasicategory ((F.obj j).obj c)) (hst : ∀ j, HasStableFamilies F j)
    (j : J) (K : Fin (n + 1) → SimplexCategory) {c c' : ((moritaSpace F).obj (j, op K)) _⦋0⦌}
    (hc : SSet.π₀.mk c = SSet.π₀.mk c') :
    AreNaturallyEquivalentOver (diagramBase (F.obj j))
      (chainVertex ((((moritaSpaceIncl F).app j).app (op K)).app (op ⦋0⦌) c) 0)
      (chainVertex ((((moritaSpaceIncl F).app j).app (op K)).app (op ⦋0⦌) c') 0) := by
  have hq : SSet.Quasicategory (relativeNerve (F.obj j)) :=
    Canon.RelativeNerve.quasicategory_relativeNerve (F.obj j) (hF j)
  have hm : ∀ K, Mono (((moritaSpaceIncl F).app j).app K) := fun K =>
    (mono_and_range_moritaSpaceIncl F hF hst j K).1
  have hi : ∀ K, Mono ((predUpleIncl (predStable_isStableAlg (F.obj j))).app K) := fun K =>
    inferInstanceAs (Mono (predIncl _ _ K.unop))
  obtain ⟨e, he⟩ := @exists_iso_comp_eq_of_range_eq _ _ _ _ ((moritaSpaceIncl F).app j)
    (predUpleIncl (predStable_isStableAlg (F.obj j))) hm hi
    fun K => (mono_and_range_moritaSpaceIncl F hF hst j K).2
  rw [← he]
  exact areNaturallyEquivalentOver_chainVertex (predStable_isStableAlg (F.obj j))
    (((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ (e.hom.app (op K))) hc)).trans
      (SSet.mapπ₀_mk _ _)) 0

end HigherCat.Bridge
