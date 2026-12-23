import Canon.AlgebraicTopology.SimplicialSet.Smooth.Sanity
import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure.Sanity
import Canon.Lemmas.ComplementaryLemmas.Isotopy.EmptyTotal
import Canon.Lemmas.ComplementaryLemmas.Isotopy.NoReplacement

/-!
# Weak equivalences of geometric structures with isotopies: examples and properties

* Objectwise weak equivalences are weak equivalences, and of two maps and their composite all three
  are if two are.
* Maps that are isomorphisms over the families with nonempty total space are weak equivalences. So
  the empty structure is weakly equivalent to the one represented by the empty part of the plane,
  although not objectwise.
* The inclusion of a structure in two copies of itself is not a weak equivalence, for instance for
  the structure represented by the plane. This structure has no objectwise cofibrant replacement.
-/

namespace ComplementaryLemmas.GeometricStructureBar

open CategoryTheory Limits MonoidalCategory Opposite DiscretePresheaf SimplicialPresheaf
open StructuredManifoldSite StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity
open StructuredManifoldSite.GeometricStructureBar StructuredManifoldSite.GeometricStructureSanity
open scoped Manifold ContDiff

noncomputable section

variable {S : StructuredManifoldSite} {d : ℕ} {j : S.CartesianEmbedding}

/-- The weak equivalences, spelt out. -/
theorem weakEquivalences_iff {E E' : GeometricStructureBar S d j} (f : E ⟶ E') :
    weakEquivalences S d j f ↔ ∀ Z : GeometricStructureBar S d j, Z.IsLocal →
      Function.Bijective fun g : (objectwiseWeakEquivalences S d j).Q.obj E' ⟶
        (objectwiseWeakEquivalences S d j).Q.obj Z =>
          (objectwiseWeakEquivalences S d j).Q.map f ≫ g := by
  refine ⟨fun h Z hZ => h _ ⟨Z, hZ, ⟨Iso.refl _⟩⟩, fun h => ?_⟩
  rw [weakEquivalences, ← ObjectProperty.isoClosure_strictMap, ObjectProperty.isoClosure_isLocal]
  rintro - ⟨Z, hZ⟩
  exact h Z hZ

/-- Objectwise weak equivalences are weak equivalences. -/
theorem objectwiseWeakEquivalences_le :
    objectwiseWeakEquivalences S d j ≤ weakEquivalences S d j := fun _ _ f hf =>
  have : IsIso ((objectwiseWeakEquivalences S d j).Q.map f) := MorphismProperty.Q_inverts _ f hf
  ObjectProperty.isLocal_of_isIso _ _

/-- Of two maps and their composite, all three are weak equivalences if two are. -/
theorem weakEquivalences_two_out_of_three :
    (weakEquivalences S d j).HasTwoOutOfThreeProperty := by
  unfold weakEquivalences
  infer_instance

/-- A weak equivalence is bijective on the maps to a local structure that sees objectwise weak
equivalences as isomorphisms. -/
theorem bijective_comp {E E' Z : GeometricStructureBar S d j} {f : E ⟶ E'}
    (hf : weakEquivalences S d j f) (hZ : Z.IsLocal)
    (hZ' : (objectwiseWeakEquivalences S d j).isLocal Z) :
    Function.Bijective fun g : E' ⟶ Z => f ≫ g :=
  bijective_comp_of_localization hZ' ((weakEquivalences_iff f).1 hf Z hZ)

/-- A map of geometric structures is an isomorphism if its components are. -/
theorem isIso_of_app {E E' : GeometricStructureBar S d j} (f : E ⟶ E')
    (h : ∀ X, IsIso (f.app X)) : IsIso f := by
  refine ⟨⟨fun X => inv (f.app X), fun {X Y L} φ => ?_⟩, hom_ext fun X => IsIso.hom_inv_id _,
    hom_ext fun X => IsIso.inv_hom_id _⟩
  rw [NatIso.isIso_inv_app, NatIso.isIso_inv_app, IsIso.comp_inv_eq, Category.assoc,
    IsIso.eq_inv_comp]
  exact (f.comm φ).symm

/-! ### Manifolds -/

section

variable {j : manSite.CartesianEmbedding}

/-- A map that is an isomorphism over all families with nonempty total space is a weak equivalence:
the empty family covers the others. -/
theorem weakEquivalences_of_nonempty {E E' : GeometricStructureBar manSite d j} (f : E ⟶ E')
    (hf : ∀ X, Nonempty (space X) → IsIso (f.app X)) : weakEquivalences manSite d j f := by
  have : IsIso (collapse.map f) := isIso_of_app _ fun X => by
    by_cases hX : Nonempty (space X)
    · have := hf X hX
      exact inferInstanceAs (IsIso (Functor.whiskerRight (f.app X) (powerProp _)))
    · have hX := not_nonempty_iff.1 hX
      exact smooth_isIso _ fun L n =>
        ⟨fun s t _ => (existsUnique_collapse E hX L n).unique trivial trivial, fun t =>
          ⟨(existsUnique_collapse E hX L n).choose,
            (existsUnique_collapse E' hX L n).unique trivial trivial⟩⟩
  exact (weakEquivalences_iff f).2 fun Z hZ => bijective_localization_of_isIso_map collapse
    toCollapse collapse_objectwise f (toCollapse_objectwise hZ)

/-- The geometric structure without points. -/
def noPoints (d : ℕ) (j : manSite.CartesianEmbedding) : GeometricStructureBar manSite d j where
  obj _ := constantSmooth PEmpty
  act _ := 𝟙 _
  act_restrict _ _ := rfl
  act_id _ _ := rfl
  act_comp _ _ := rfl

/-- The map from the structure without points. -/
def fromEmpty (E : GeometricStructureBar manSite d j) : noPoints d j ⟶ E where
  app X :=
    { app L :=
        { app n := ↾PEmpty.elim
          naturality _ _ _ := by ext x; exact x.elim }
      naturality _ _ _ := by ext _ x; exact x.elim }
  comm φ := by ext _ x; exact x.elim

/-- The structure without points is weakly equivalent to the one represented by the empty part of
the plane. -/
theorem weakEquivalences_fromEmpty :
    weakEquivalences manSite 2 j (fromEmpty (representedStructure j emptyOverPoint)) :=
  weakEquivalences_of_nonempty _ fun X ⟨x⟩ => smooth_isIso _ fun L _ =>
    ⟨fun s => s.elim, fun φ => ((subDiffeo planeMan ⊥ (slice
      (show FEmb.BarPoint X emptyOverPoint (j.obj L.unop) from φ) (basePoint j _) x)).2).elim⟩

/-- This is not an objectwise weak equivalence. -/
theorem not_objectwiseWeakEquivalences_fromEmpty : ¬ objectwiseWeakEquivalences manSite 2 j
    (fromEmpty (representedStructure j emptyOverPoint)) := fun h => by
  obtain ⟨g, -⟩ := (bijective_comp_constantSmooth (h emptyOverPoint) PEmpty).2 (𝟙 _)
  exact ((g.app (op (ExtendedSimplex.cartesianSpace 0))).app (op (SimplexCategory.mk 0))
    (FEmb.BarPoint.id emptyOverPoint _)).elim

/-- The value of a constant family. -/
theorem slice_toBarPoint {X Y : manSite.FEmb d} (ψ : X ⟶ Y) {L : CartesianSpace}
    (l : parameterSpace j L) :
    slice (FEmb.toBarPoint ψ (j.obj L)) l = manSite.reduction.map ψ.hom.hom.left :=
  (prod.lift_fst_assoc _ _ _).trans (Category.id_comp _)

/-- The maps from the total spaces to two points, with and without isotopies. -/
def componentFunctionsIso : discFunctor (mapsTo d twoPoints) ⟶
    (toPresheaf manSite d j).obj (componentFunctions d j) ⋙ SmoothSSet.singular where
  app X := { app n := ↾fun f => f }
  naturality X Y ψ := by
    ext n f
    exact (congrArg (· ≫ f) (slice_toBarPoint ψ.unop _)).symm

/-- The functions of the components are a local structure. -/
theorem isLocal_componentFunctions : (componentFunctions d j).IsLocal := by
  refine ⟨fun A B i _ hi => ((componentAction d j).isLocal_toStructure i hi).2, ?_⟩
  refine isInfinitySheaf_of_injectiveWeakEquivalences _ componentFunctionsIso (fun X => ?_)
    (isLocal_mapsTo d twoPoints).2
  let f := (componentFunctionsIso (j := j)).app X
  have (n : SimplexCategoryᵒᵖ) : IsIso (f.app n) := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact weakEquivalences_of_isIso _

/-- Copies of a structure, one for each element of `I`. -/
def copies (E : GeometricStructureBar manSite d j) (I : Type) :
    GeometricStructureBar manSite d j where
  obj X := E.obj X ⋙ tensorRight (disc I)
  act φ := E.act φ ▷ disc I
  act_restrict a φ := by
    change ((E.obj _).map a.op ▷ disc I) ≫ (E.act _ ▷ disc I) =
      (E.act φ ▷ disc I) ≫ ((E.obj _).map a.op ▷ disc I)
    rw [← comp_whiskerRight, E.act_restrict, comp_whiskerRight]
  act_id X L := by
    rw [E.act_id, id_whiskerRight]
    rfl
  act_comp φ ψ := by rw [E.act_comp, comp_whiskerRight]

/-- The inclusion of one of the copies. -/
def copy (E : GeometricStructureBar manSite d j) {I : Type} (i : I) : E ⟶ copies E I where
  app X := { app L := { app n := ↾fun e => (e, i) } }
  comm _ := rfl

/-- A function of the copies, with values in two points: on each copy it is constant. -/
def copiesMap (E : GeometricStructureBar manSite d j) {I : Type} (c : I → twoPoints) :
    copies E I ⟶ componentFunctions d j where
  app X := { app L := { app n := ↾fun x => (ContMDiffMap.const (c x.2) : space X ⟶ twoPoints) } }
  comm φ := rfl

/-- The inclusion of a structure in two copies of itself is not a weak equivalence, unless the
structure has no points over families with nonempty total space. -/
theorem not_weakEquivalences_copy (E : GeometricStructureBar manSite d j) {X : manSite.FEmb d}
    (x : space X) {L : CartesianSpaceᵒᵖ} {n : SimplexCategoryᵒᵖ} (e : ((E.obj X).obj L).obj n) :
    ¬ weakEquivalences manSite d j (copy E true) := fun h => by
  let p (b : Bool) : twoPoints := if b then ⟨0, Or.inl rfl⟩ else ⟨1, Or.inr rfl⟩
  have h₁ : copiesMap E (fun _ => p true) = copiesMap E p :=
    (bijective_comp h isLocal_componentFunctions (componentAction d j).isLocal_toStructure).1 rfl
  have h₂ := congrArg (fun f => ((f.app X).app L).app n (e, false)) h₁
  have h₃ : p true = p false := congrArg (fun f : space X ⟶ twoPoints => f x) h₂
  exact zero_ne_one (congrArg (fun q : ({0, 1} : Set ℝ) => q.1) h₃)

/-- For example, the structure represented by the plane is not weakly equivalent to two copies of
itself. -/
theorem not_weakEquivalences_copy_plane :
    ¬ weakEquivalences manSite 2 j (copy (representedStructure j planeOverPoint) true) :=
  not_weakEquivalences_copy (representedStructure j planeOverPoint) (X := planeOverPoint)
    (planePoint 0 0) (L := op (ExtendedSimplex.cartesianSpace 0)) (n := op (SimplexCategory.mk 0))
    (FEmb.BarPoint.id planeOverPoint _)

/-- The structure represented by the plane has no objectwise cofibrant replacement. -/
theorem not_exists_cofibrant_replacement :
    ¬ ∃ (A : GeometricStructureBar manSite 2 j) (q : A ⟶ representedStructure j planeOverPoint),
      objectwiseWeakEquivalences manSite 2 j q ∧
        ∀ X, SmoothSSet.cofibrations (initial.to (A.obj X)) :=
  fun ⟨_, q, hq, hA⟩ => not_cofibrant_representedStructure q (hq _) (hA _)

end

end

end ComplementaryLemmas.GeometricStructureBar
