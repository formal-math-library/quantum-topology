import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerModel
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.NerveCriterion

/-!
# The tower with its point in front, as arrows out of the point

Every member of the diagram of a point of finite type and its thickenings receives an arrow from
the point.  So the diagram maps to the arrows out of the point, the point going to its identity,
whose inclusion is left anodyne.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.towerOutArrows y`: the map, with
  `DerivedGeometry.DeRhamLine.towerOutArrows_hom`,
  `DerivedGeometry.DeRhamLine.nerveMap_incl_towerOutArrows`;
* `DerivedGeometry.DeRhamLine.isWeakEquivalence_precomp_towerOutArrows`: evaluation at the point.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat SSet.ArrowRetraction

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] (y : (finitePoints k).FullSubcategory)

/-- The members of the diagram under its point. -/
def towerUnder : TowerIndex.{u} ⥤ StructuredArrow y (𝟭 (finitePoints k).FullSubcategory) where
  obj j := StructuredArrow.mk ((towerDiagram y).map (WithInitial.starInitial.to j))
  map {i j} g := StructuredArrow.homMk ((towerDiagram y).map g) (by
    change (towerDiagram y).map _ ≫ (towerDiagram y).map g = _
    rw [← Functor.map_comp, WithInitial.starInitial.to_comp]
    rfl)
  map_id j := StructuredArrow.ext _ _ ((towerDiagram y).map_id j)
  map_comp f g := StructuredArrow.ext _ _ ((towerDiagram y).map_comp f g)

/-- The diagram, as chains of structured arrows from its point. -/
abbrev towerUnderMap :
    nerve TowerIndex.{u} ⟶ nerve (StructuredArrow y (𝟭 (finitePoints k).FullSubcategory)) :=
  nerveMap (towerUnder y ⋙ AsSmall.up.{u, u + 1, u + 1}) ≫ nerveOfAsSmall _

/-- The diagram, as arrows out of its point. -/
def towerOutArrows : nerve TowerIndex.{u} ⟶
    (outArrows (SSet.const (nerveEquiv.symm y) :
      Δ[0] ⟶ nerve (finitePoints k).FullSubcategory)).left :=
  towerUnderMap y ≫ structuredArrowToPairs.{u, u + 1} y (𝟭 _) ≫ pullback.fst _ _

/-- The arrows end at the diagram. -/
theorem towerOutArrows_hom :
    towerOutArrows y ≫ (outArrows (SSet.const (nerveEquiv.symm y) :
      Δ[0] ⟶ nerve (finitePoints k).FullSubcategory)).hom = towerMap y := by
  refine (Category.assoc _ _ _).trans ((congrArg (towerUnderMap y ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg
      (structuredArrowToPairs.{u, u + 1} y (𝟭 (finitePoints k).FullSubcategory) ≫ ·)
      pullback.condition).trans
        ((reassoc_of% structuredArrowToPairs_snd.{u, u + 1} y
          (𝟭 (finitePoints k).FullSubcategory)) _)))).trans ?_)
  exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl

/-- The arrows from the point to the thickenings, read in the diagram or in structured arrows. -/
theorem transformationFunctor_towerArrows :
    (𝟭 (Fin 2)).prod (WithInitial.incl ⋙ towerUnder y) ⋙
        transformationFunctor
          (structuredArrowHom.{u, u + 1} y (𝟭 (finitePoints k).FullSubcategory)) =
      (𝟭 (Fin 2)).prod (towerArrows y) ⋙
        transformationFunctor (structuredArrowHom.{u, u + 1} y (Under.forget (finiteTaut k))) := by
  refine CategoryTheory.Functor.hext (fun p => ?_) fun p q f => ?_
  · obtain ⟨i, n⟩ := p
    fin_cases i <;> rfl
  · obtain ⟨i, n⟩ := p
    obtain ⟨i', n'⟩ := q
    fin_cases i <;> fin_cases i'
    · exact HEq.rfl
    · exact HEq.rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f.1) (by decide)
    · exact HEq.rfl

/-- On the thickenings the arrows are those of the tower of structured arrows. -/
theorem nerveMap_incl_towerOutArrows :
    nerveMap (WithInitial.incl : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ TowerIndex.{u}) ≫
        towerOutArrows y =
      towerArrowsMap y ≫ structuredArrowToPairs.{u, u + 1} y (Under.forget (finiteTaut k)) ≫
        pullback.fst _ _ := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [towerOutArrows]
  simp only [Category.assoc, structuredArrowToPairs_fst]
  refine toHomotopy_injective ?_
  simp only [toHomotopy_comp, toHomotopy_toArrows]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨σ, t⟩ := x
  exact congrArg
    (fun G : Fin 2 × AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ (finitePoints k).FullSubcategory =>
      (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ G)
    (transformationFunctor_towerArrows y)

/-- At the point the arrow is the constant one. -/
theorem const_towerOutArrows :
    (SSet.const (nerveEquiv.symm (WithInitial.star : TowerIndex.{u})) : Δ[0] ⟶ _) ≫
        towerOutArrows y =
      constPair (SSet.const (nerveEquiv.symm y) :
        Δ[0] ⟶ nerve (finitePoints k).FullSubcategory) := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [towerOutArrows, constPair]
  simp only [Category.assoc, structuredArrowToPairs_fst, pullback.lift_snd]
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp_constArrow]
  simp only [toHomotopy_comp, toHomotopy_toArrows]
  have e : (towerDiagram y).map (WithInitial.starInitial.to (WithInitial.star : TowerIndex.{u})) =
      𝟙 y := by
    rw [show WithInitial.starInitial.to (WithInitial.star : TowerIndex.{u}) = 𝟙 _ from
      WithInitial.starInitial.hom_ext _ _]
    exact (towerDiagram y).map_id _
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  let T := transformationFunctor
    (structuredArrowHom.{u, u + 1} y (𝟭 (finitePoints k).FullSubcategory))
  let S : StructuredArrow y (𝟭 (finitePoints k).FullSubcategory) :=
    (towerUnder y).obj WithInitial.star
  have hobj : ∀ i : Fin 2, T.obj (i, S) = y := fun i => by fin_cases i <;> rfl
  have hmap : ∀ (i j : Fin 2) (h : i ⟶ j), T.map (X := (i, S)) (Y := (j, S)) (h, 𝟙 S) ≍ 𝟙 y := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact heq_of_eq ((Category.id_comp _).trans rfl)
    · exact heq_of_eq ((Category.comp_id _).trans e)
    · exact absurd (leOfHom h) (by decide)
    · exact heq_of_eq ((Category.id_comp _).trans rfl)
  refine CategoryTheory.Functor.hext (fun i => hobj _) fun i j f => ?_
  refine HEq.trans ?_
    (hmap _ _ ((SimplexCategory.toCat.map (stdSimplex.objEquiv x.2)).toFunctor.map f))
  refine heq_of_eq (congrArg T.map (Prod.ext rfl ?_))
  exact (towerUnder y).map_id _


/-- **Restriction to the point is a weak equivalence on maps into a left fibration.** -/
theorem isWeakEquivalence_precomp_towerOutArrows {X : SSet.{u + 1}}
    {p : X ⟶ nerve (finitePoints k).FullSubcategory} (hp : SSet.leftFibrations p) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      ((SSet.const (nerveEquiv.symm (WithInitial.star : TowerIndex.{u})) : Δ[0] ⟶ _) ≫
        towerOutArrows y)
      (π := (outArrows (SSet.const (nerveEquiv.symm y) :
        Δ[0] ⟶ nerve (finitePoints k).FullSubcategory)).hom) rfl p) := by
  have := mono_constPair (SSet.const (nerveEquiv.symm y) :
    Δ[0] ⟶ nerve (finitePoints k).FullSubcategory)
  have h := hp.isWeakEquivalence_precomp _
    (leftAnodyne_constPair (SSet.const (nerveEquiv.symm y) :
      Δ[0] ⟶ nerve (finitePoints k).FullSubcategory))
    (congrArg (· ≫ (outArrows (SSet.const (nerveEquiv.symm y) :
      Δ[0] ⟶ nerve (finitePoints k).FullSubcategory)).hom) (const_towerOutArrows y)).symm
  simpa only [const_towerOutArrows] using h

end DerivedGeometry.DeRhamLine
