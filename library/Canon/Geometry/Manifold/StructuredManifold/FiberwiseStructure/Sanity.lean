import Canon.Geometry.Manifold.StructuredManifold.FiberwiseStructure
import Canon.Geometry.Manifold.StructuredManifold.FamilySite.Sanity
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Sanity
import Canon.Lemmas.SimplicialPresheaf.SheafDescent

/-!
# Tests for fiberwise geometric structures

The presheaf with one section on the families with empty total space and none on the others is a
fibrant local structure, while the presheaf without sections is not. So the empty structure maps
by a weak equivalence to the structure represented by a family exactly when its total space is
empty: the localization has more weak equivalences than the injective structure, and not all
maps. For such a family this map is a cofibration and is no fibration.
-/

namespace Manifold

namespace StructuredSite

namespace FiberwiseStructureTest

open CategoryTheory Limits Opposite Simplicial DiscretePresheaf GammaSegalSanity FamilySiteTest
open TopologicalSpace StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

noncomputable section

variable {S : StructuredSite} {d : ℕ}

/-- The structure represented by a family, levelwise discrete. -/
abbrev representable (X : S.FEmb d) : S.FiberwiseStructure d :=
  ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj X)).flip

/-- The presheaf with one section on a family with empty total space and none on the others. -/
def emptyTotal (S : StructuredSite) (d : ℕ) : (S.FEmb d)ᵒᵖ ⥤ Type where
  obj X := PLift (IsEmpty (S.reduction.obj X.unop.total))
  map φ := ↾fun h => ⟨⟨fun y => h.down.false (S.reduction.map φ.unop.total y)⟩⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- A family covered by families with empty total spaces has empty total space. -/
theorem isSheafFor_emptyTotal {X : S.FEmb d} {R : Presieve X}
    (hR : R ∈ (FEmb.precoverage S d).coverings X) : Presieve.IsSheafFor (emptyTotal S d) R := by
  intro x _
  have hX : IsEmpty (S.reduction.obj X.total) := ⟨fun p => by
    obtain ⟨Y, φ, hφ, y, -⟩ := hR.2 p
    exact (x φ hφ).down.false y⟩
  exact ⟨⟨hX⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- A covering family gives a weak equivalence: the augmentation of its Čech nerve. -/
theorem fiberwiseModelStructure_weakEquivalences_cechNerve {X : S.FEmb d} {R : Presieve X}
    (hR : R ∈ (FEmb.precoverage S d).coverings X) :
    (S.fiberwiseModelStructure d).2.1
      (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2) := by
  intro Z hZ
  exact hZ.2 _ (MorphismProperty.ofHoms.mk (f := fun c : Σ X : S.FEmb d,
    {R // R ∈ (FEmb.precoverage S d).coverings X} =>
      Presheaf.cechNerveAugmentation fun i : c.2.1.uncurry => i.1.2) ⟨X, R, hR⟩)

/-- A sheaf of sets for the covering families, made levelwise discrete, is fibrant and local. -/
theorem isLocal_disc_of_isSheafFor (Z₀ : (S.FEmb d)ᵒᵖ ⥤ Type)
    (h : ∀ (X : S.FEmb d), ∀ R ∈ (FEmb.precoverage S d).coverings X,
      Presieve.IsSheafFor Z₀ R) :
    SimplicialPresheaf.IsLocal (S.cechMaps d) (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) := by
  refine ⟨injectiveFibrations_disc _, fun A B s hs => ?_⟩
  rcases hs with ⟨⟨X, R, hR⟩⟩
  exact (weakEquivalences_mappingSpacePrecomp_iff _ _).2
    (bijective_cechNerveAugmentation_comp (h X R hR))

/-- The example is a fibrant local structure. -/
theorem isLocal_emptyTotal :
    SimplicialPresheaf.IsLocal (S.cechMaps d)
      (emptyTotal S d ⋙ Functor.const SimplexCategoryᵒᵖ) :=
  isLocal_disc_of_isSheafFor _ fun _ _ hR => isSheafFor_emptyTotal hR

/-- The Čech nerve of the empty family has no simplices. -/
theorem isIso_initial_to_cechNerve_bot (X : S.FEmb d) :
    IsIso (initial.to (Presheaf.cechNerve fun i : (⊥ : Presieve X).uncurry => i.1.2)) := by
  have : IsEmpty (⊥ : Presieve X).uncurry := ⟨fun i => i.2.elim⟩
  refine (NatTrans.isIso_iff_isIso_app _).2 fun W => ?_
  exact ⟨⟨toOfIsEmpty _ (isEmpty_cechNerve _ W (op ⦋0⦌)) _,
    hom_ext_of_isEmpty (DiscretePresheaf.isEmpty_initial_obj W (op ⦋0⦌)) _ _,
    hom_ext_of_isEmpty (isEmpty_cechNerve _ W (op ⦋0⦌)) _ _⟩⟩

/-- The empty structure maps by a weak equivalence to the structure of a family exactly when the
family has empty total space. -/
theorem fiberwiseModelStructure_weakEquivalences_initial_iff (X : S.FEmb d) :
    (S.fiberwiseModelStructure d).2.1 (initial.to (representable X)) ↔
      IsEmpty (S.reduction.obj X.total) := by
  constructor
  · intro h
    obtain ⟨φ, -⟩ := ((weakEquivalences_mappingSpacePrecomp_iff _ _).1
      (h _ isLocal_emptyTotal)).2 (initial.to _)
    exact ((φ.app (op X)).app (op ⦋0⦌) (𝟙 X)).down
  · intro hX
    have := isIso_initial_to_cechNerve_bot X
    have e : initial.to (representable X) =
        initial.to (Presheaf.cechNerve fun i : (⊥ : Presieve X).uncurry => i.1.2) ≫
          Presheaf.cechNerveAugmentation fun i : (⊥ : Presieve X).uncurry => i.1.2 :=
      initial.hom_ext _ _
    rw [e]
    exact SimplicialPresheaf.localWeakEquivalences_comp
      (SimplicialPresheaf.localWeakEquivalences_of_isIso _ _)
      (fiberwiseModelStructure_weakEquivalences_cechNerve ((bot_mem_precoverage_iff X).2 hX))

/-- No map from the empty structure to a representable one is an objectwise weak equivalence. -/
theorem not_injectiveWeakEquivalences_initial (X : S.FEmb d) :
    ¬ SimplicialPresheaf.injectiveWeakEquivalences (S.FEmb d)ᵒᵖ
      (initial.to (representable X)) := fun h =>
  (isEmpty_of_weakEquivalences (h (op X))
    (DiscretePresheaf.isEmpty_initial_obj (op X) (op ⦋0⦌))).false (𝟙 X)

/-- Examples: for the empty manifold over the line the map from the empty structure is a weak
equivalence, and for the plane over the point it is not. -/
theorem fiberwiseModelStructure_weakEquivalences_examples :
    (∃ X : manifolds.FEmb 1, (manifolds.fiberwiseModelStructure 1).2.1
        (initial.to ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj X)).flip)) ∧
      ¬ (manifolds.fiberwiseModelStructure 2).2.1
        (initial.to ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj planePointFamily)).flip) := by
  obtain ⟨⟨X, -, hX⟩, hp⟩ := exists_cover_bases_not_cover
  exact ⟨⟨X, (fiberwiseModelStructure_weakEquivalences_initial_iff X).2
      ((bot_mem_precoverage_iff X).1 hX)⟩,
    fun h => hp ((bot_mem_precoverage_iff _).2
      ((fiberwiseModelStructure_weakEquivalences_initial_iff _).1 h))⟩

/-- The weak equivalences have the two-out-of-three property. -/
theorem fiberwiseModelStructure_weakEquivalences_two_out_of_three
    {A B C : S.FiberwiseStructure d} (f : A ⟶ B) (g : B ⟶ C) :
    let W := (S.fiberwiseModelStructure d).2.1
    (W f → W g → W (f ≫ g)) ∧ (W f → W (f ≫ g) → W g) ∧ (W g → W (f ≫ g) → W f) :=
  ⟨SimplicialPresheaf.localWeakEquivalences_comp,
    SimplicialPresheaf.localWeakEquivalences_of_comp_of_left,
    SimplicialPresheaf.localWeakEquivalences_of_comp_of_right⟩

/-- A map between families with empty total spaces gives a weak equivalence of the structures
they represent, whatever it does on the bases. -/
theorem fiberwiseModelStructure_weakEquivalences_representable_map {X Y : S.FEmb d} (f : X ⟶ Y)
    (hX : IsEmpty (S.reduction.obj X.total)) (hY : IsEmpty (S.reduction.obj Y.total)) :
    (S.fiberwiseModelStructure d).2.1
      ((flipFunctor _ _ _).map ((Functor.const SimplexCategoryᵒᵖ).map (yoneda.map f))) := by
  refine SimplicialPresheaf.localWeakEquivalences_of_comp_of_left
    ((fiberwiseModelStructure_weakEquivalences_initial_iff X).2 hX) ?_
  have h := (fiberwiseModelStructure_weakEquivalences_initial_iff Y).2 hY
  rw [initial.hom_ext (_ ≫ _) (initial.to (representable Y))]
  exact h

/-- Example: the inclusion of the origin in the line gives, on empty manifolds, a weak equivalence
between representable structures that is no objectwise weak equivalence: it is neither of the
injective structure nor the augmentation of a Čech nerve. -/
theorem fiberwiseModelStructure_weakEquivalences_baseChange :
    let f : FEmb.trivial manifolds (d := 1) (subObj line ⊥) rfl pointCart ⟶
        FEmb.trivial manifolds (d := 1) (subObj line ⊥) rfl lineCart :=
      FEmb.trivialBaseChange (subObj line ⊥) rfl (ObjectProperty.homMk (pt (linePoint 0)))
    let φ := (flipFunctor _ _ _).map ((Functor.const SimplexCategoryᵒᵖ).map (yoneda.map f))
    (manifolds.fiberwiseModelStructure 1).2.1 φ ∧
      ¬ SimplicialPresheaf.injectiveWeakEquivalences _ φ := by
  intro f φ
  have hE : ∀ U, IsEmpty (manifolds.reduction.obj
      (FEmb.trivial manifolds (d := 1) (subObj line ⊥) rfl U).total) := fun U => by
    have : IsEmpty (subObj line ⊥) := ⟨fun x => (subDiffeo line ⊥ x).2.elim⟩
    exact ⟨fun x => isEmptyElim (α := subObj line ⊥) (manifolds.reduction.map
      (prod.fst : manifolds.embedding.obj (subObj line ⊥) ⨯ U.obj ⟶ _) x)⟩
  refine ⟨fiberwiseModelStructure_weakEquivalences_representable_map f (hE _) (hE _),
    fun h => ?_⟩
  classical
  let Y := FEmb.trivial manifolds (d := 1) (subObj line ⊥) rfl lineCart
  let c : (representable Y).obj (op Y) ⟶ disc Bool :=
    { app := fun n => ↾fun g => decide (∃ k, k ≫ f = g) }
  let c' : (representable Y).obj (op Y) ⟶ disc Bool := { app := fun n => ↾fun _ => true }
  have e : c = c' := eq_of_comp_eq (h (op Y)) (by ext n k; exact decide_eq_true ⟨k, rfl⟩)
  obtain ⟨k, hk⟩ : ∃ k, k ≫ f = 𝟙 Y :=
    of_decide_eq_true (congrArg (fun r => r.app (op ⦋0⦌) (𝟙 Y)) e)
  have h1 := congrArg (fun g => manifolds.reduction.map g (linePoint 1)) (congrArg FEmb.Hom.base hk)
  have h2 : linePoint 0 = linePoint 1 := h1
  have h3 := congrArg lineCoord h2
  rw [lineCoord_linePoint, lineCoord_linePoint] at h3
  exact zero_ne_one h3

/-- The cofibrations are the monomorphisms. -/
theorem fiberwiseModelStructure_cofibrations :
    (S.fiberwiseModelStructure d).1 = MorphismProperty.monomorphisms (S.FiberwiseStructure d) := by
  ext F G f
  exact (NatTrans.mono_iff_mono_app f).symm

/-- The map from the empty structure to a representable one is a cofibration. -/
theorem fiberwiseModelStructure_cofibrations_initial (X : S.FEmb d) :
    (S.fiberwiseModelStructure d).1 (initial.to (representable X)) := fun W =>
  (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun x =>
    (DiscretePresheaf.isEmpty_initial_obj W n).elim x

/-- The structure of two points does not map to that of one point by a cofibration. -/
theorem not_fiberwiseModelStructure_cofibrations :
    ¬ (manifolds.fiberwiseModelStructure 2).1 (Functor.whiskerRight
      ((Functor.const (manifolds.FEmb 2)ᵒᵖ).map (↾fun _ : Bool => PUnit.unit))
      (Functor.const SimplexCategoryᵒᵖ)) := fun h => by
  have h0 := (NatTrans.mono_iff_mono_app _).1 (h (op planePointFamily)) (op ⦋0⦌)
  exact Bool.false_ne_true ((mono_iff_injective _).1 h0 rfl)

/-- A sheaf of sets for the covering families, made levelwise discrete, is fibrant. -/
theorem fiberwiseModelStructure_fibrations_of_isSheafFor (Z₀ : (S.FEmb d)ᵒᵖ ⥤ Type)
    (h : ∀ (X : S.FEmb d), ∀ R ∈ (FEmb.precoverage S d).coverings X,
      Presieve.IsSheafFor Z₀ R) :
    (S.fiberwiseModelStructure d).2.2 (terminal.from (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  intro A B i hi
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨l, hl⟩ := ((weakEquivalences_mappingSpacePrecomp_iff i Z₀).1
    (hi.2 _ (isLocal_disc_of_isSheafFor Z₀ h))).2 f
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- The structure with one section on the families with empty total space is fibrant. -/
theorem fiberwiseModelStructure_fibrations_emptyTotal :
    (S.fiberwiseModelStructure d).2.2
      (terminal.from (emptyTotal S d ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  fiberwiseModelStructure_fibrations_of_isSheafFor _ fun _ _ hR => isSheafFor_emptyTotal hR

/-- The fibrations are the maps lifting against all trivial cofibrations. -/
theorem fiberwiseModelStructure_fibrations_eq_rlp :
    (S.fiberwiseModelStructure d).2.2 =
      ((S.fiberwiseModelStructure d).1 ⊓ (S.fiberwiseModelStructure d).2.1).rlp :=
  rfl

/-- For a family with empty total space, the trivial cofibration from the empty structure is not
a fibration. -/
theorem not_fiberwiseModelStructure_fibrations (X : S.FEmb d)
    (hX : IsEmpty (S.reduction.obj X.total)) :
    ¬ (S.fiberwiseModelStructure d).2.2 (initial.to (representable X)) := fun h => by
  have := h (initial.to (representable X)) ⟨fiberwiseModelStructure_cofibrations_initial X,
    (fiberwiseModelStructure_weakEquivalences_initial_iff X).2 hX⟩
  have sq : CommSq (𝟙 _) (initial.to (representable X)) (initial.to (representable X)) (𝟙 _) :=
    ⟨by simp⟩
  exact (DiscretePresheaf.isEmpty_initial_obj (op X) (op ⦋0⦌)).false
    ((sq.lift.app (op X)).app (op ⦋0⦌) (𝟙 X))

/-- Example: over the line some trivial cofibration from the empty structure to a representable
one is not a fibration. -/
theorem exists_not_fiberwiseModelStructure_fibrations :
    ∃ X : manifolds.FEmb 1, ¬ (manifolds.fiberwiseModelStructure 1).2.2
      (initial.to ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj X)).flip) :=
  have ⟨X, hX⟩ := fiberwiseModelStructure_weakEquivalences_examples.1
  ⟨X, not_fiberwiseModelStructure_fibrations X
    ((fiberwiseModelStructure_weakEquivalences_initial_iff X).1 hX)⟩

end

end FiberwiseStructureTest

end StructuredSite

end Manifold
