import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerModelAnodyne
import Canon.Lemmas.InfinityCat.Proofs.TowerSectionsLimit

/-!
# Sections over the points under a point are sections over its thickenings

Sections of a left fibration over the points of finite type under `y` and the tautological point
restrict to the tower of thickenings by a weak equivalence. For nontrivial `y` the tower is left
anodyne. If the algebra of `y` is trivial, every point under both is initial, so every stage of
the tower computes the sections, and so does their limit.

## Main results

* `DerivedGeometry.DeRhamLine.isWeakEquivalence_precomp_towerArrowsMap`: the weak equivalence.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Limits SSet HomotopicalAlgebra SSet.modelCategoryQuillen
open InfinityCat MonoidalCategory

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] (y : (finitePoints k).FullSubcategory)

/-- A point under a point with trivial algebra has trivial algebra. -/
theorem subsingleton_of_structuredArrow [Subsingleton y.obj.alg]
    (W : StructuredArrow y (Under.forget (finiteTaut k))) :
    Subsingleton W.right.right.obj.alg :=
  subsingleton_of_zero_eq_one ((map_zero W.hom.hom.toAlgHom).symm.trans
    ((congrArg W.hom.hom.toAlgHom (Subsingleton.elim 0 1)).trans (map_one _)))

/-- Over a trivial algebra every point under both is initial. -/
def isInitialOfSubsingleton [Subsingleton y.obj.alg]
    (W : StructuredArrow y (Under.forget (finiteTaut k))) : IsInitial W :=
  have hs := subsingleton_of_structuredArrow y
  IsInitial.ofUniqueHom
    (fun W' => StructuredArrow.homMk
      (Under.homMk (ObjectProperty.homMk
          { toAlgHom :=
              { toFun := fun _ => 0
                map_one' := (hs W').elim _ _
                map_mul' := fun _ _ => (hs W').elim _ _
                map_zero' := (hs W').elim _ _
                map_add' := fun _ _ => (hs W').elim _ _
                commutes' := fun _ => (hs W').elim _ _ }
            isNilpotent := ⟨1, (hs W').elim _ _⟩ })
        (ObjectProperty.hom_ext _ (LinePoint.hom_ext (AlgHom.ext fun _ => (hs W').elim _ _))))
      (ObjectProperty.hom_ext _ (LinePoint.hom_ext (AlgHom.ext fun _ => (hs W').elim _ _))))
    fun W' _ => StructuredArrow.ext _ _ (Under.UnderMorphism.ext (ObjectProperty.hom_ext _
      (LinePoint.hom_ext (AlgHom.ext fun _ => (hs W').elim _ _))))

/-- A vertex of the points under both is left anodyne over a trivial algebra. -/
theorem leftAnodyne_vertex_of_subsingleton [Subsingleton y.obj.alg]
    (v : (nerve (StructuredArrow y (Under.forget (finiteTaut k)))) _⦋0⦌) :
    SSet.leftAnodyne (SSet.yonedaEquiv.symm v) := by
  obtain ⟨W, rfl⟩ := nerveEquiv.symm.surjective v
  exact sectionArrows.leftAnodyne_vertex_of_isInitial (isInitialOfSubsingleton y W)

/-- A diagram over `ℕᵒᵖ` that is constant has its value as limit. -/
def isLimitConstTower (A : SSet.{u + 1}) :
    IsLimit ({ pt := A, π := { app := fun _ => 𝟙 A } } : Cone ((Functor.const ℕᵒᵖ).obj A)) where
  lift s := s.π.app (op 0)
  fac s := fun ⟨m⟩ => (Category.comp_id _).trans
    ((s.w (homOfLE (Nat.zero_le m)).op).symm.trans (Category.comp_id _))
  uniq _ f hf := (Category.comp_id f).symm.trans (hf (op 0))

variable {X T : SSet.{u + 1}} (g : nerve (StructuredArrow y (Under.forget (finiteTaut k))) ⟶ T)
  {p : X ⟶ T}

/-- **Sections over the points under `y` and the tautological point are sections over the
thickenings of `y`.** -/
theorem isWeakEquivalence_precomp_towerArrowsMap (hp : SSet.leftFibrations p) :
    HigherCat.IsWeakEquivalence
      (mapOver.precomp (towerArrowsMap y) (p := towerArrowsMap y ≫ g) rfl p) := by
  cases subsingleton_or_nontrivial y.obj.alg
  swap
  · have := mono_towerArrowsMap y
    exact hp.isWeakEquivalence_precomp _ (leftAnodyne_towerArrowsMap y) rfl
  have := hp.kanComplex_mapOver g
  let r : (Functor.const ℕᵒᵖ).obj (mapOver g p) ⟶
      TowerSections.tower (towerArrowsMap y ≫ g) p :=
    { app := fun m => mapOver.precomp ((TowerSections.stage m.unop).ι ≫ towerArrowsMap y)
        (Category.assoc _ _ _) p
      naturality := fun m n f => (Category.id_comp _).trans rfl }
  refine TowerSections.isWeakEquivalence_limit_of_levelwise (fun _ => this)
    (fun _ => inferInstanceAs (Fibration (𝟙 (mapOver g p)))) (TowerSections.kanComplex_tower hp)
    (TowerSections.fibration_tower hp) r (fun m => ?_) (isLimitConstTower (mapOver g p))
    (TowerSections.isLimitCone (towerArrowsMap y ≫ g) p) _ fun m => ?_
  · refine (TowerSections.isWeakEquivalence_evalTop hp m.unop).of_comp_right ?_
    let v := (towerArrowsMap y).app (op ⦋0⦌) (TowerSections.top.{u + 1} m.unop).1
    have hv : SSet.yonedaEquiv.symm (TowerSections.top.{u + 1} m.unop) ≫
        (TowerSections.stage m.unop).ι ≫ towerArrowsMap y = SSet.yonedaEquiv.symm v := by
      rw [yonedaEquiv_symm_comp]
      rfl
    have := sectionArrows.mono_vertex v
    have hw := hp.isWeakEquivalence_precomp (SSet.yonedaEquiv.symm v)
      (leftAnodyne_vertex_of_subsingleton y v)
      (show SSet.yonedaEquiv.symm v ≫ g = SSet.yonedaEquiv.symm (TowerSections.top.{u + 1} m.unop) ≫
        (TowerSections.stage m.unop).ι ≫ towerArrowsMap y ≫ g by
          rw [← hv, Category.assoc, Category.assoc])
    refine Eq.mp (congrArg HigherCat.IsWeakEquivalence ?_) hw
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun h => Subtype.ext ?_
    change (_ ▷ _) ≫ h.1 = (_ ▷ _) ≫ (_ ▷ _) ≫ h.1
    rw [← hv, MonoidalCategory.comp_whiskerRight_assoc]
  · exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun h => rfl

end DerivedGeometry.DeRhamLine

end
