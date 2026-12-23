import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.MappingPrestack.Statements
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.InfinityCat.KanInvertible

/-!
# Mapping prestacks: currying and the mapping stack

Over a field of characteristic zero composition with evaluation into a mapping prestack is an
equivalence, natural in the source, and maps into a derived stack form a derived stack.

## Main results

* `DerivedGeometry.isEquivalence_uncurryMap`, `DerivedGeometry.uncurryMap_natural`: currying.
* `DerivedGeometry.isDerivedStack_mappingPrestack`: the mapping stack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u}

/-- **Composition with evaluation is an equivalence.** -/
theorem isEquivalence_uncurryMap [CommRing k] (T Z W : Prestack k) :
    InfinityCat.IsEquivalence (mappingFibration.uncurryMap T.obj Z.obj W.obj) := by
  have := animatedAlgebras.quasicategory k
  have hM := mappingFibration.leftFibrations_hom (N := Z.obj) (W := W.obj) W.2
  have : SSet.KanComplex (SSet.overSHom T.obj (mappingFibration Z.obj W.obj)) :=
    SSet.kanComplex_overSHom _ _ hM
  have : SSet.KanComplex (SSet.overSHom (Over.mk (pullback.snd T.obj.hom Z.obj.hom ≫ Z.obj.hom))
      W.obj) := SSet.kanComplex_overSHom _ _ W.2
  obtain ⟨g, H, H'⟩ := mappingFibration.isHomotopyEquivalence_uncurryMap (N := Z.obj) T.2 W.2
  obtain ⟨H₁⟩ := SSet.KanHomotopy.homotopy_symm H
  obtain ⟨H₂⟩ := H'
  exact ⟨inferInstance, inferInstance, g,
    ⟨H₁.h, H₁.h₀, H₁.h₁, fun _ => isInvertibleEdge_of_kanComplex _⟩,
    H₂.h, H₂.h₀, H₂.h₁, fun _ => isInvertibleEdge_of_kanComplex _⟩

/-- Composition with evaluation is natural in the source. -/
theorem uncurryMap_natural [CommRing k] (Z W : Prestack k) {T T' : Prestack k} (g : T.obj ⟶ T'.obj) :
    mappingFibration.uncurryMap T'.obj Z.obj W.obj ≫
        SSet.overSHomPrecomp ((Over.pullback Z.proj ⋙ Over.map Z.proj).map g) W.obj =
      SSet.overSHomPrecomp g (mappingFibration Z.obj W.obj) ≫
        mappingFibration.uncurryMap T.obj Z.obj W.obj := by
  refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext
    (Functor.HomObj.ext (funext fun l => funext fun f => ConcreteCategory.hom_ext _ _ fun p => ?_))
  let G := ((Over.pullback Z.proj).map g).left
  refine congrArg ((mappingFibration.evalMap Z.obj W.obj).app l) (mappingFibration.pair_congr ?_ ?_)
  · exact congrArg (σ.1.app l f) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show G ≫ pullback.fst T'.obj.hom Z.obj.hom = pullback.fst T.obj.hom Z.obj.hom ≫ g.left from
        pullback.lift_fst _ _ _) l) p)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show G ≫ pullback.snd T'.obj.hom Z.obj.hom = pullback.snd T.obj.hom Z.obj.hom from
        pullback.lift_snd _ _ _) l) p

/-- **Maps into a derived stack form a derived stack.** -/
theorem isDerivedStack_mappingPrestack [Field k] [CharZero k] (Z W : Prestack k)
    (hW : IsDerivedStack W.obj) : IsDerivedStack (mappingFibration Z.obj W.obj) :=
  isDerivedStack_mappingFibration_of_isEquivalence (isEquivalence_toAnimated k) Z.2 hW

/-- The clauses of the theorem on currying, on stacks and on dg models. -/
theorem mappingPrestack_firstClauses [Field k] [CharZero k] :
    (∀ Z W : Prestack k,
      SSet.leftFibrations (mappingFibration Z.obj W.obj).hom ∧
      (∀ T : Prestack k,
        InfinityCat.IsEquivalence (mappingFibration.uncurryMap T.obj Z.obj W.obj)) ∧
      ∀ (T T' : Prestack k) (g : T.obj ⟶ T'.obj),
        mappingFibration.uncurryMap T'.obj Z.obj W.obj ≫
            SSet.overSHomPrecomp ((Over.pullback Z.proj ⋙ Over.map Z.proj).map g) W.obj =
          SSet.overSHomPrecomp g (mappingFibration Z.obj W.obj) ≫
            mappingFibration.uncurryMap T.obj Z.obj W.obj) ∧
    (∀ Z W : Prestack k, IsDerivedStack W.obj → IsDerivedStack (mappingFibration Z.obj W.obj)) ∧
    InfinityCat.IsEquivalence (toAnimated k) := by
  have := animatedAlgebras.quasicategory k
  exact ⟨fun Z W => ⟨mappingFibration.leftFibrations_hom W.2, fun T => isEquivalence_uncurryMap T Z W,
      fun _ _ g => uncurryMap_natural Z W g⟩,
    fun Z W => isDerivedStack_mappingPrestack Z W, isEquivalence_toAnimated k⟩

end DerivedGeometry

end
