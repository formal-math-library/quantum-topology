import Canon.AlgebraicTopology.Quasicategory.Enriched.FunctorSpace
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.KanComplex

/-!
# The space of V-functors is a Kan complex

The mapping space `Map(C, D)` of two infinity-categories enriched in `V` carries a universal family
of V-functors.  So it classifies the pairs of a map `f` of the spaces of objects and a
transformation from `C` to `f^*D`, and it is a Kan complex.

## Main definitions and results

* `ComplementaryLemmas.universalFamily C D`: the universal family.
* `ComplementaryLemmas.classifiesTransformations_functorSpace`: its universal property.
* `ComplementaryLemmas.kanComplex_functorSpace`: the space of V-functors is a Kan complex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace ComplementaryLemmas

variable {N : SSet.{u}} {ρ : N ⟶ deltaOpNerve.{u}} (C D : CategoricalAlgebraOnSpace ρ)

/-- The top simplex of a standard simplex, restricted. -/
theorem stdSimplex_map_top {m n : SimplexCategory} (θ : m ⟶ n) :
    (SSet.stdSimplex.{u}.map θ).app (op m) (stdSimplex.objEquiv.symm (𝟙 m)) =
      (SSet.stdSimplex.{u}.obj n).map θ.op (stdSimplex.objEquiv.symm (𝟙 n)) :=
  stdSimplex.objEquiv.injective ((Category.id_comp θ).trans (Category.comp_id θ).symm)

/-- The universal family of V-functors, parametrised by the mapping space. -/
def universalFamily : FunctorFamily C D (functorSpace C D) where
  map := { app := fun n => ↾fun x => (show FunctorFamily C D _ from x.2).map.app n
             (x.1, stdSimplex.objEquiv.symm (𝟙 n.unop))
           naturality := fun n n' θ => by
             refine ConcreteCategory.hom_ext _ _ fun x => ?_
             refine (congrArg (fun z => (show FunctorFamily C D _ from x.2).map.app n'
               (C.obj.map θ x.1, z)) (stdSimplex_map_top θ.unop)).trans ?_
             exact NatTrans.naturality_apply (show FunctorFamily C D _ from x.2).map θ
               ((x.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) :
                 (C.obj ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}).obj n) }
  trans := { app := fun n => ↾fun x => (show FunctorFamily C D _ from x.1.2).trans.app n
               ((x.1.1, stdSimplex.objEquiv.symm (𝟙 n.unop)), x.2)
             naturality := fun n n' θ => by
               refine ConcreteCategory.hom_ext _ _ fun x => ?_
               refine (congrArg (fun z => (show FunctorFamily C D _ from x.1.2).trans.app n'
                 (((operatorsOn C.obj).map θ x.1.1, z), (Δ[1] : SSet.{u}).map θ x.2))
                   (stdSimplex_map_top θ.unop)).trans ?_
               exact NatTrans.naturality_apply (show FunctorFamily C D _ from x.1.2).trans θ
                 (((x.1.1, stdSimplex.objEquiv.symm (𝟙 n.unop)), x.2) :
                   ((operatorsOn C.obj ⊗ SSet.stdSimplex.obj n.unop) ⊗ Δ[1] : SSet.{u}).obj n) }
  trans_zero := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show FunctorFamily C D _ from x.2).trans_zero n)
      ((x.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) :
        (operatorsOn C.obj ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}).obj n)
  trans_one := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show FunctorFamily C D _ from x.2).trans_one n)
      ((x.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) :
        (operatorsOn C.obj ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}).obj n)).trans ?_
    refine congrArg (D.toHom.app n) (Subtype.ext (Prod.ext rfl
      (funext fun m => funext fun g => funext fun v => ?_)))
    refine congrArg (fun h => Option.map h (x.1.1.2 m g v)) (funext fun s => ?_)
    exact congrArg (fun z => (show FunctorFamily C D _ from x.2).map.app m (s, z))
      (stdSimplex_map_top g).symm
  trans_over := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show FunctorFamily C D _ from x.1.2).trans_over n)
      (((x.1.1, stdSimplex.objEquiv.symm (𝟙 n.unop)), x.2) :
        ((operatorsOn C.obj ⊗ SSet.stdSimplex.obj n.unop) ⊗ Δ[1] : SSet.{u}).obj n)

/-- A family of V-functors is the restriction of the universal one along the map that it names. -/
theorem restrict_universalFamily {n : ℕ} (F : (functorSpace C D) _⦋n⦌) :
    (universalFamily C D).restrict (yonedaEquiv.symm F) = F := by
  have h {k : SimplexCategoryᵒᵖ} (t : (Δ[n] : SSet.{u}).obj k) :
      (SSet.stdSimplex.{u}.map (stdSimplex.objEquiv t)).app k
        (stdSimplex.objEquiv.symm (𝟙 k.unop)) = t :=
    stdSimplex.objEquiv.injective (Category.id_comp (stdSimplex.objEquiv t))
  refine FunctorFamily.ext ?_ ?_
  · refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun z => (show FunctorFamily C D _ from F).map.app k (x.1, z)) (h x.2)
  · refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun z => (show FunctorFamily C D _ from F).trans.app k ((x.1.1, z), x.2))
      (h x.1.2)

variable {C D} in
/-- The functor of a V-∞-category lies over `Δᵒᵖ`. -/
theorem toHom_comp : C.toHom ≫ ρ = operatorsOnSpace C.obj := by
  have hc := congrArg (yonedaEquiv.symm C.alg.1 ≫ ·) (pullback.condition
    (f := (ihom (operatorsOn C.obj)).map ρ) (g := SSet.const (X := Δ[0]) (yonedaEquiv
      (MonoidalClosed.curry (fst (operatorsOn C.obj) Δ[0] ≫ operatorsOnSpace C.obj)))))
  simp only [← Category.assoc, yonedaEquiv_symm_comp, comp_const] at hc
  rw [CategoricalAlgebraOnSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, yonedaEquiv_symm_comp, hc, ← yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The family of all maps from the space of objects of `C` to that of `D`. -/
abbrev objectMaps : C.obj ⊗ (ihom C.obj).obj D.obj ⟶ D.obj :=
  (ihom.ev C.obj).app D.obj

/-- The map of spaces of objects of a V-functor. -/
def functorSpace.toMaps : functorSpace C D ⟶ (ihom C.obj).obj D.obj :=
  MonoidalClosed.curry (universalFamily C D).map

/-- The maps of spaces of objects of the V-functors are those of the universal family. -/
theorem whiskerLeft_toMaps_objectMaps :
    C.obj ◁ functorSpace.toMaps C D ≫ objectMaps C D = (universalFamily C D).map :=
  (MonoidalClosed.uncurry_eq _).symm.trans (MonoidalClosed.uncurry_curry _)

/-- The space of V-functors classifies the pairs of a map `f` of the spaces of objects and a
transformation from `C` to `f^*D`. -/
theorem classifiesTransformations_functorSpace :
    ClassifiesTransformations (operatorsOnSpace C.obj) ρ C.toHom
      (operatorsOnFamily (objectMaps C D) ≫ D.toHom) (functorSpace.toMaps C D)
      (universalFamily C D).trans where
  source_eq := (universalFamily C D).trans_zero
  target_eq := by
    rw [(universalFamily C D).trans_one, whiskerLeft_operatorsOnFamily_assoc,
      whiskerLeft_toMaps_objectMaps]
  over := (universalFamily C D).trans_over
  existsUnique n s h h₀ h₁ hp := by
    let F : FunctorFamily C D Δ[n] :=
      { map := C.obj ◁ yonedaEquiv.symm s ≫ objectMaps C D
        trans := h
        trans_zero := h₀
        trans_one := by rw [h₁, whiskerLeft_operatorsOnFamily_assoc]
        trans_over := hp }
    have key (m : (functorSpace C D) _⦋n⦌) : (functorSpace.toMaps C D).app _ m = s ↔
        (show FunctorFamily C D Δ[n] from m).map = F.map := by
      have e : C.obj ◁ yonedaEquiv.symm ((functorSpace.toMaps C D).app _ m) ≫ objectMaps C D =
          (show FunctorFamily C D Δ[n] from m).map := by
        rw [← yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          whiskerLeft_toMaps_objectMaps]
        exact congrArg FunctorFamily.map (restrict_universalFamily C D m)
      refine ⟨fun hm => e.symm.trans (by rw [hm]), fun hm => yonedaEquiv.symm.injective
        (MonoidalClosed.uncurry_injective ?_)⟩
      rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
      exact e.trans hm
    refine ⟨F, ⟨(key F).2 rfl, congrArg FunctorFamily.trans (restrict_universalFamily C D F)⟩,
      fun m hm => FunctorFamily.ext ((key m).1 hm.1) ?_⟩
    exact (congrArg FunctorFamily.trans (restrict_universalFamily C D m)).symm.trans hm.2

/-- The family of all functors `Δ_Sᵒᵖ → Δ_Tᵒᵖ → N` lies over `Δᵒᵖ`. -/
theorem operatorsOnFamily_toHom_comp {K : SSet.{u}} (F : C.obj ⊗ K ⟶ D.obj) :
    (operatorsOnFamily F ≫ D.toHom) ≫ ρ = fst _ _ ≫ operatorsOnSpace C.obj := by
  rw [Category.assoc, toHom_comp]
  rfl

/-- **The space of V-functors is a Kan complex.** -/
theorem kanComplex_functorSpace [InnerFibration ρ] : KanComplex (functorSpace C D) := by
  have := D.kan
  exact (classifiesTransformations_functorSpace C D).kanComplex toHom_comp
    (operatorsOnFamily_toHom_comp C D _)

end ComplementaryLemmas

end
