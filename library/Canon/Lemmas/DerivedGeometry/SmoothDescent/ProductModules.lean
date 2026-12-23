import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.FlatDescent.DiagramSections
import Canon.Lemmas.DerivedGeometry.FlatDescent.LimitCone
import Canon.Lemmas.DerivedGeometry.FlatDescent.RestrictionEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension

/-!
# Descent of modules along a finite product of algebras

Let `X` be a diagram of semifree algebras on finitely many points with an initial object adjoined
whose maps out of the initial object identify its homology with the product of those at the
points.  Then coCartesian sections of single modules over `X` are limit cones and those over the
points extend, so restriction of the coCartesian sections of the family of modules to the points
is an equivalence.

## Main results

* `DerivedGeometry.isLimitCone_of_product`, `DerivedGeometry.exists_extension_of_product`;
* `DerivedGeometry.isEquivalence_restrict_of_product`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat CoherentNerve MonoidalCategory
  CartesianMonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Q : Type (u + 1)} [Category.{u + 1} Q]
  {P₀ : Type u} [Category.{u} P₀] [Finite P₀] (hP : IsDiscreteCategory P₀) (e' : Q ⥤ P₀)
  (u' : P₀ ⥤ Q) (h : e' ⋙ u' = 𝟭 Q) (X : nerve (WithInitial Q) ⟶ DGAlgebra k)
  (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
  (hR : X.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star) = algebraVertex R)
  (T : P₀ → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ p, R.1 ⟶ (T p).1)
  (hX : ∀ p, X.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of (u'.obj p)))) =
    (algebraEdge (φ p)).edge)
  (hφ : ∀ n, Function.Bijective fun c p => CommDGAlgCat.homologyModuleMap (φ p) n c)

omit [Finite P₀] [Algebra ℚ k] in
/-- The cone on a point in the other category. -/
theorem mk₁_toPoint_map (p : P₀) :
    (ComposableArrows.mk₁ (ModuleDiagram.toPoint p) ⋙ WithInitial.map u' :
      ComposableArrows (WithInitial Q) 1) =
      ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of (u'.obj p))) :=
  ComposableArrows.ext₁ rfl rfl (WithInitial.starInitial.hom_ext _ _)

omit [Finite P₀] [Algebra ℚ k] in
include h in
/-- With initial objects adjoined the first composite is the identity too. -/
theorem map_comp_map_eq_id : WithInitial.map e' ⋙ WithInitial.map u' = 𝟭 (WithInitial Q) := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · cases x
    · exact congrArg WithInitial.of (Functor.congr_obj h _)
    · rfl
  · cases x
    · cases y
      · refine (WithInitial.incl.congr_map (Functor.congr_hom h f)).trans ?_
        simp only [Functor.map_comp, eqToHom_map, Functor.id_map]
        rfl
      · exact (WithInitial.false_of_to_star f).elim
    · exact WithInitial.starInitial.hom_ext _ _

include hP h hR hX hφ in
/-- **CoCartesian sections of single modules over a finite product are limit cones.** -/
theorem isLimitCone_of_product (c : nerve (WithInitial Q) ⟶ (singleModules k : SSet.{u + 1}))
    (hc : c ≫ singleModulesProj k = X)
    (he : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) :
    ConeCylinder.IsLimitCone (singleModulesProj k) c := by
  let D := ModuleDiagram.ofSection (WithInitial.map u') c
  refine isLimitCone_of_quasiIso e' u' h c D (fun _ => rfl)
    (D.isQuasiIsoAtVertices_apexConeMap_of_product (fun n => ?_) hP fun p => he _)
  have hv : R = (D.pair .star).alg := by
    refine congrArg (fun v : (DGAlgebra k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩)
      (hR.symm.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app hc.symm (op ⦋0⦌)) _).trans
        (congrArg (fun x => (singleModulesProj k).app _ (c.app (op ⦋0⦌) x))
          (ComposableArrows.ext₀ (F := nerveEquiv.symm WithInitial.star)
            (G := ComposableArrows.mk₀ WithInitial.star ⋙ WithInitial.map u') rfl))))
  refine bijective_pi_of_algebraEdge_eq (congrArg algebraVertex hv) (fun p => ?_) n (hφ n)
  · refine (hX p).symm.trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hc.symm (op ⦋1⦌)) _).trans ?_
    refine Eq.trans ?_ ((congrArg ((moduleFamilyToAlgebra k).app _)
      (D.edge_arrow (ModuleDiagram.toPoint p)).symm).trans
        (SemifreePair.moduleFamilyToAlgebra_edge (D.arrow (ModuleDiagram.toPoint p))))
    exact congrArg (fun x => (singleModulesProj k).app _ (c.app (op ⦋1⦌) x))
      (mk₁_toPoint_map u' p).symm

include hP h hR hX hφ in
/-- **Sections of single modules over the factors of a finite product extend to it.** -/
theorem exists_extension_of_product (c : nerve Q ⟶ (singleModules k : SSet.{u + 1}))
    (hc : c ≫ singleModulesProj k = ConeCylinder.inclMap Q ≫ X) :
    ∃ c' : nerve (WithInitial Q) ⟶ (singleModules k : SSet.{u + 1}),
      ConeCylinder.inclMap Q ≫ c' = c ∧ c' ≫ singleModulesProj k = X ∧
        ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c'.app _ e).1 := by
  let D := ModuleDiagram.ofSection u' c
  let Y : D.AlgebraCone R := ModuleDiagram.AlgebraCone.ofSection u' X hc R hR
  obtain ⟨E, hEi, hEa, hEc⟩ := Y.exists_coCartesian_extension_of_product hP φ
    (fun p => (congrArg (X.app (op ⦋1⦌)) (mk₁_toPoint_map u' p)).trans (hX p)) hφ
  refine ⟨E.toSection (WithInitial.map e'), ?_, ?_, fun e => hEc _⟩
  · ext d x
    refine Subtype.ext ((hEi (n := d.unop.len) (x ⋙ e')).trans ?_)
    exact congrArg (fun F => (c.app d (x ⋙ F)).1) h
  · ext d x
    refine (hEa (n := d.unop.len) (x ⋙ WithInitial.map e')).trans ?_
    exact congrArg (fun F => X.app d (x ⋙ F)) (map_comp_map_eq_id e' u' h)

include hP h hR hX hφ in
/-- **CoCartesian sections of modules over a finite product of algebras are those over its
factors.** -/
theorem isEquivalence_restrict_of_product :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (X ▷ NFin.{u + 1}) (ConeCylinder.inclMap Q)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  exact isEquivalence_restrict_of_isLimitCone (isCoCartesianFamily_moduleFamilyProj k)
    (Iso.refl _) X _ (Category.comp_id _)
    (fun c hc he => isLimitCone_of_product hP e' u' h X R hR T φ hX hφ c
      (hc.trans (Category.id_comp _)) he)
    fun c hc _ => by
      rw [Iso.refl_hom, Category.id_comp] at hc ⊢
      exact exists_extension_of_product hP e' u' h X R hR T φ hX hφ c hc

end DerivedGeometry
