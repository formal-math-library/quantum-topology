import Canon.Lemmas.DerivedGeometry.AnimatedDG.ComponentsPresheaf

/-!
# Set-valued invariants of the values of a functor to spaces

A functor on Kan complexes to sets that takes one value on homotopic maps gives a map from the
∞-category of spaces to the nerve of the category of sets, and turns functors to spaces into
presheaves of sets.  If it takes contractible spaces to points and products to products, it turns
product-preserving functors to spaces into product-preserving presheaves.

## Main results

* `DerivedGeometry.valuesPresheaf_map`: the action on morphisms is through the maps of spaces.
* `DerivedGeometry.IsProductInvariant.isProductPreserving`: products are preserved.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- An invariant of Kan complexes with values in sets that depends on maps only up to homotopy
and that takes contractible spaces to points and homotopy products to products. -/
def IsProductInvariant (P : Kan.{u} ⥤ Type u) : Prop :=
  CoherentNerve.IsConstantOnEdges P ∧
    (∀ X : Kan.{u}, IsHomotopyEquivalence (toUnit X.obj) → Nonempty (Unique (P.obj X))) ∧
      ∀ (X Y Z : Kan.{u}) (f : Z ⟶ X) (g : Z ⟶ Y), IsHomotopyEquivalence (lift f.hom g.hom) →
        Function.Bijective fun c => (P.map f c, P.map g c)

/-- A product invariant takes one value on homotopic maps. -/
theorem IsProductInvariant.constant {P : Kan.{u} ⥤ Type u} (hP : IsProductInvariant P) :
    CoherentNerve.IsConstantOnEdges P :=
  hP.1

variable {P : Kan.{u} ⥤ Type u} (hP : CoherentNerve.IsConstantOnEdges P)

/-- The map from the ∞-category of spaces to sets of an invariant. -/
def invariantMap : SSet.infinityCategoryOfSpaces.{u} ⟶ (nerve (Type u) : SSet.{u + 1}) where
  app d := ↾fun S => CoherentNerve.toNerveApp hP d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality hP g.unop S

variable {A : Type} [Category.{u} A]

/-- The Kan complex that a map to spaces assigns to an object. -/
abbrev kanObj (r : FunctorNerve.smallNerve.{u} A ⟶ SSet.infinityCategoryOfSpaces.{u}) (a : A) :
    Kan.{u} :=
  (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} from
    r.app (op ⦋0⦌) (nerveEquiv.symm ((AsSmall.up (C := A)).obj a))).obj ⟨⟨0⟩⟩

/-- The functor to sets of values of an invariant on a map to spaces. -/
def valuesFunctor (r : FunctorNerve.smallNerve.{u} A ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    A ⥤ Type u :=
  FunctorNerve.functorOfMap (r ≫ invariantMap hP)

/-- Conjugating by equalities does not change a value. -/
theorem heq_map_conj {E E' : Type*} [Category E] [Category E'] (F : E ⥤ E') {X X' Y Y' : E}
    (p : X' = X) (q : Y = Y') (m : X ⟶ Y) : F.map (eqToHom p ≫ m ≫ eqToHom q) ≍ F.map m := by
  subst p q
  simp

/-- Each morphism of the index gives one map of Kan complexes, whose values at all invariants
give the action of the functors of values. -/
theorem exists_kanHom (r : FunctorNerve.smallNerve.{u} A ⟶ SSet.infinityCategoryOfSpaces.{u})
    {a b : A} (f : a ⟶ b) :
    ∃ m : kanObj r a ⟶ kanObj r b,
      (∀ (P : Kan.{u} ⥤ Type u) (hP : CoherentNerve.IsConstantOnEdges P),
        (valuesFunctor hP r).map f = P.map m) ∧
      m.hom ≍ SSet.infinityCategoryOfSpaces.edgeMap
        (r.app (op ⦋1⦌) (nerve.edgeMk ((AsSmall.up (C := A)).map f)).edge) := by
  let ε := (nerve.edgeMk ((AsSmall.up (C := A)).map f)).map r
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) Kan.{u} := ε.edge
  have h₀ : S.obj ⟨⟨0⟩⟩ = kanObj r a :=
    congrArg (fun v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ =>
      (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} from v).obj
        ⟨⟨0⟩⟩) ε.src_eq
  have h₁ : S.obj ⟨⟨1⟩⟩ = kanObj r b :=
    congrArg (fun v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ =>
      (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} from v).obj
        ⟨⟨0⟩⟩) ε.tgt_eq
  let m' := (CoherentNerve.underlying S).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  refine ⟨eqToHom h₀.symm ≫ m' ≫ eqToHom h₁, fun P hP => eq_of_heq ?_, ?_⟩
  · change nerve.homEquiv ((nerve.edgeMk ((AsSmall.up (C := A)).map f)).map
      (r ≫ invariantMap hP)) ≍ _
    refine HEq.trans (congr_arg_heq (fun z : ComposableArrows (Type u) 1 => z.map' 0 1)
      (FunctorNerve.edge_eq_mk₁ ((nerve.edgeMk ((AsSmall.up (C := A)).map f)).map
        (r ≫ invariantMap hP))).symm) ?_
    exact (heq_map_conj P h₀.symm h₁ m').symm
  · refine HEq.trans (heq_map_conj (ObjectProperty.ι _) h₀.symm h₁ m') (heq_of_eq ?_)
    refine congrArg InducedCategory.Hom.hom ?_
    refine (CoherentNerve.underlying_map S _).trans (congrArg (fun p => (homEquiv' _ _).symm p) ?_)
    refine congrArg ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)) ?_
    exact ComposableArrows.ext₀ (CoherentNerve.path_eq_edgePath SSet.edgePath).symm

variable {Q : Kan.{u} ⥤ Type u} (hQ : CoherentNerve.IsConstantOnEdges Q)

/-- A natural map of invariants gives a natural map of their values. -/
def valuesHom (η : P ⟶ Q)
    (r : FunctorNerve.smallNerve.{u} A ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    valuesFunctor hP r ⟶ valuesFunctor hQ r where
  app a := η.app (kanObj r a)
  naturality a b f := by
    obtain ⟨m, hm, -⟩ := exists_kanHom r f
    exact ((congrArg (fun l => l ≫ η.app (kanObj r b)) (hm P hP)).trans (η.naturality m)).trans
      (congrArg (fun l => η.app (kanObj r a) ≫ l) (hm Q hQ).symm)

end DerivedGeometry

namespace DerivedGeometry

variable {P : Kan.{u} ⥤ Type u} {k : Type u} [CommRing k]

theorem heq_eqToHom_comp {X X' Y Y' : SSet.{u}} (p : X' = X) (q : Y = Y') (m : X ⟶ Y) :
    eqToHom p ≫ m ≫ eqToHom q ≍ m := by
  subst p q
  simp

/-- On a functor to spaces, the values of an invariant act through the maps of spaces. -/
theorem valuesFunctor_map_op {C : Type} [Category.{u} C] (hP : CoherentNerve.IsConstantOnEdges P)
    (p : opIndex C ⟶ SSet.infinityCategoryOfSpaces.{u}) {a b : C} (f : a ⟶ b) :
    (valuesFunctor hP p).map f.op =
      P.map (ObjectProperty.homMk (spaceMap p f) : kanObj p (op b) ⟶ kanObj p (op a)) := by
  obtain ⟨m, hm, hm'⟩ := exists_kanHom p f.op
  refine (hm P hP).trans (congrArg P.map (ObjectProperty.hom_ext _ ?_))
  exact eq_of_heq (hm'.trans
    (heq_eqToHom_comp (spaceAt_source p f) (spaceAt_target p f) _).symm)

/-- An invariant that preserves products gives product-preserving presheaves. -/
theorem IsProductInvariant.isProductPreserving (hP : IsProductInvariant P)
    {p : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hp : IsProductPreservingAlgebra k p) :
    AlgebraPresheaf.IsProductPreserving k (valuesFunctor hP.constant p) := by
  refine ⟨hP.2.1 (kanObj p (op ⟨0⟩)) hp.1, fun R S => ?_⟩
  rw [valuesFunctor_map_op hP.constant p (R.inl S), valuesFunctor_map_op hP.constant p (R.inr S)]
  exact hP.2.2 _ _ _ _ _ (hp.2 R S)

end DerivedGeometry

end
