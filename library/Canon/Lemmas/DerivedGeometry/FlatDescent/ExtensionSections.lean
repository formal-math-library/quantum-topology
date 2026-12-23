import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DGModule.Resolution
import Canon.Lemmas.DerivedGeometry.FlatDescent.DiagramSections
import Canon.Lemmas.DerivedGeometry.FlatDescent.ExtensionEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.RestrictionEquivalence
import Canon.Lemmas.InfinityCat.AbelianCones.UnderChains
import Canon.Lemmas.InfinityCat.ConeExtension

/-!
# Extending sections of single modules to the augmentation

A section of single modules over the simplex category, over the restriction of an augmented
cosimplicial algebra, is a coherent diagram of modules whose algebras extend to the augmentation.
A resolution of the cones extends it; the extension is coCartesian as soon as its arrows out of
the augmentation are.

## Main definitions and results

* `DerivedGeometry.sectionDiagram c`, `DerivedGeometry.sectionAlgebraCone`;
* `DerivedGeometry.exists_extension_section`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The simplex category in the larger universe to the one in the smaller. -/
def toSmallSimplices : AsSmall.{u + 1} SimplexCategory ⥤ SmallSimplex.{u} :=
  AsSmall.down ⋙ AsSmall.up

/-- The simplex category in the smaller universe to the one in the larger. -/
def ofSmallSimplices : SmallSimplex.{u} ⥤ AsSmall.{u + 1} SimplexCategory :=
  AsSmall.down ⋙ AsSmall.up

/-- Changing the universe of augmented simplices and back. -/
theorem map_toSmallSimplices_ofSmallSimplices :
    WithInitial.map toSmallSimplices.{u} ⋙ WithInitial.map ofSmallSimplices.{u} = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun x => by cases x <;> rfl) fun x y f => by
    cases x <;> cases y <;>
      first | rfl | (exact (WithInitial.false_of_to_star f).elim) |
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A section of single modules over the simplex category, as a coherent diagram of modules. -/
noncomputable def sectionDiagram
    (c : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ (singleModules k : SSet.{u + 1})) :
    ModuleDiagram k SmallSimplex.{u} :=
  ModuleDiagram.ofSection ofSmallSimplices c

variable (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k)
  {c : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ (singleModules k : SSet.{u + 1})}

/-- The algebras of a section over an augmented cosimplicial algebra extend to the
augmentation. -/
noncomputable def sectionAlgebraCone
    (hc : c ≫ singleModulesProj k = ConeCylinder.inclMap _ ≫ augmentedNerveIso.hom ≫ X)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R) :
    (sectionDiagram c).AlgebraCone R where
  simplex {n} x :=
    (augmentedNerveIso.hom ≫ X).app (op ⦋n⦌) (x ⋙ WithInitial.map ofSmallSimplices)
  simplex_comap f x := (NatTrans.naturality_apply (augmentedNerveIso.hom ≫ X) f.op
    (x ⋙ WithInitial.map ofSmallSimplices)).symm
  simplex_incl {n} σ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋n⦌)) (σ ⋙ ofSmallSimplices)).symm
  simplex_star := by
    refine Eq.trans ?_ hR
    exact congrArg (X.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- A section over the simplex category extends to a coCartesian section over the augmentation
when the arrows out of the augmentation in the extension by a resolution of the cones are
coCartesian. -/
theorem exists_extension_section [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R)
    (hc : c ≫ singleModulesProj k = ConeCylinder.inclMap _ ≫ augmentedNerveIso.hom ≫ X)
    (he : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1)
    (hApex : ∀ (K : SemifreeModule R.1.obj)
      (g : K.toDGModule ⟶ (sectionDiagram c).coneModule (sectionAlgebraCone X hc R hR).scalars),
      DGModule.IsAcyclicSurjection g → ∀ p,
        IsCoCartesianEdge (moduleFamilyProj k)
          (((sectionAlgebraCone X hc R hR).extension g).simplex
            (ComposableArrows.mk₁ (WithInitial.starInitial.to (WithInitial.of p))))) :
    ∃ c' : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶
        (singleModules k : SSet.{u + 1}),
      ConeCylinder.inclMap _ ≫ c' = c ∧ c' ≫ singleModulesProj k = augmentedNerveIso.hom ≫ X ∧
        ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c'.app _ e).1 := by
  obtain ⟨K, g, hg⟩ := DGModule.exists_semifree_resolution
    ((sectionDiagram c).coneModule (sectionAlgebraCone X hc R hR).scalars)
  let Y := sectionAlgebraCone X hc R hR
  let E := Y.extension g
  let e' := WithInitial.map toSmallSimplices.{u}
  let c' : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶
      (singleModules k : SSet.{u + 1}) :=
    { app := fun d => ↾fun x => ⟨E.simplex (n := d.unop.len) (x ⋙ e'),
        (mem_ofSimplex_vertex_iff _ _).2 (E.toNFin_simplex _)⟩
      naturality := fun d d' θ => by
        ext x
        exact Subtype.ext (E.simplex_comap θ.unop (x ⋙ e')).symm }
  refine ⟨c', ?_, ?_, fun e => ?_⟩
  · ext d x
    exact Subtype.ext (Y.extension_incl g (x ⋙ toSmallSimplices))
  · ext d x
    refine (Y.algebra_extension g (n := d.unop.len) (x ⋙ e')).trans ?_
    exact congrArg ((augmentedNerveIso.hom ≫ X).app d)
      ((Functor.assoc x _ _).trans ((congrArg (fun F => x ⋙ F)
        map_toSmallSimplices_ofSmallSimplices).trans (Functor.comp_id x)))
  · exact ModuleDiagram.isCoCartesianEdge_simplex_withInitial E
      (fun σ => (Y.extension_incl g σ).symm ▸ he (σ ⋙ ofSmallSimplices)) (p₀ := smallSimplex 0)
      (fun q => ⟨AsSmall.up.map (SimplexCategory.const ⦋0⦌ (AsSmall.down.obj q) 0)⟩)
      (hApex K g hg _) (e ⋙ e')

end DerivedGeometry
