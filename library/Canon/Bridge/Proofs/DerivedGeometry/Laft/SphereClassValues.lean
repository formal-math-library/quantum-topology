import Canon.Bridge.Proofs.DerivedGeometry.Laft.SpaceClasses
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteValues

/-!
# Homotopy groups at the faces of a simplex of animated algebras

The algebras of classes of maps from a sphere along a simplex restrict along operators, and so do
the homotopy groups inside them.  At a vertex the underlying set is the set of classes of maps
from the sphere to the space at one variable, and along an edge the map is that of the edge of
spaces.

## Main results

* `DerivedGeometry.sphereClasses_map_obj`: restriction of the algebras.
* `DerivedGeometry.homotopyGroup_carrier_eq`: restriction of the homotopy groups.
* `DerivedGeometry.sphereClasses_map_heq`: the map along an edge, in spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite SSet InfinityCat DerivedGeometry.animatedAlgebras

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The space of an animated algebra at one variable. -/
abbrev lineSpace : animatedAlgebras k ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  animatedAlgebras.ι k ≫
    SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (⟨1⟩ : PolynomialAlgebraCat k))

variable {k}

/-- Two subtypes on equal types with matching conditions are equal. -/
theorem subtype_eq_of_iff {A B : Type u} {p : A → Prop} {q : B → Prop} (h : A = B)
    (hpq : ∀ a b, a ≍ b → (p a ↔ q b)) : {a // p a} = {b // q b} := by
  subst h
  obtain rfl : p = q := funext fun a => propext (hpq a a HEq.rfl)
  rfl

/-- Elements of subtypes on equal types with matching conditions agree exactly when their values
do. -/
theorem subtype_heq_iff {A B : Type u} {p : A → Prop} {q : B → Prop} (h : A = B)
    (hpq : ∀ a b, a ≍ b → (p a ↔ q b)) {x : {a // p a}} {y : {b // q b}} :
    x ≍ y ↔ x.1 ≍ y.1 := by
  subst h
  obtain rfl : p = q := funext fun a => propext (hpq a a HEq.rfl)
  simp [Subtype.ext_iff]

/-- The zeros of equal algebras agree. -/
theorem heq_zero_of_eq {A B : CommAlgCat.{u} k} (h : A = B) : (0 : A) ≍ (0 : B) := by
  subst h
  rfl

variable (n : ℕ) {m m' : SimplexCategoryᵒᵖ}

/-- The algebra of an invariant at a vertex of a face or degeneracy. -/
theorem invariantAlgebra_map_obj {P : InfinityCat.Kan.{u} ⥤ Type u} (hP : IsProductInvariant P)
    (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m) (i : Fin (m'.unop.len + 1)) :
    ((show ComposableArrows (CommAlgCat.{u} k) m'.unop.len from
      (invariantAlgebra hP).app m' ((animatedAlgebras k).map θ σ))).obj i =
    ((show ComposableArrows (CommAlgCat.{u} k) m.unop.len from
      (invariantAlgebra hP).app m σ)).obj (θ.unop.toOrderHom i) := by
  change (AlgebraPresheaf.toAlgebra k).obj ((modelChain hP ((animatedAlgebras k).map θ σ)).obj i) =
    (AlgebraPresheaf.toAlgebra k).obj ((modelChain hP σ).obj (θ.unop.toOrderHom i))
  exact congrArg (fun c : ComposableArrows _ m'.unop.len =>
    (AlgebraPresheaf.toAlgebra k).obj (c.obj i)) (modelChain_map hP θ σ)

/-- The algebras of sphere classes of a face at a vertex. -/
theorem sphereClasses_map_obj (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m)
    (i : Fin (m'.unop.len + 1)) :
    (sphereClasses n ((animatedAlgebras k).map θ σ)).obj i =
      (sphereClasses n σ).obj (θ.unop.toOrderHom i) :=
  invariantAlgebra_map_obj (isProductInvariant_homotopyClassesFunctor (sphere.{u} n)) θ σ i

/-- The algebras of components of a face at a vertex. -/
theorem piZeroChain_map_obj (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m)
    (i : Fin (m'.unop.len + 1)) :
    (piZeroChain ((animatedAlgebras k).map θ σ)).obj i =
      (piZeroChain σ).obj (θ.unop.toOrderHom i) :=
  invariantAlgebra_map_obj isProductInvariant_componentsFunctor θ σ i

/-- Evaluation at the base point is that of classes in the space at one variable. -/
theorem sphereEvaluation_apply (σ : (animatedAlgebras k).obj m) (i : Fin (m.unop.len + 1))
    (c : (sphereClasses n σ).obj i) :
    ((sphereEvaluation n σ).app i).hom c =
      evaluateClass (basePoint.{u} n)
        (X := (kanObj (simplexValues σ) (i, op ⟨1⟩)).obj) c :=
  rfl

/-- Constants evaluate to themselves. -/
theorem sphereEvaluation_sphereConstants (σ : (animatedAlgebras k).obj m)
    (i : Fin (m.unop.len + 1)) (c : (piZeroChain σ).obj i) :
    ((sphereEvaluation n σ).app i).hom (((sphereConstants n σ).app i).hom c) = c :=
  DiscreteValues.evaluateClass_constantClass (basePoint.{u} n)
    (X := (kanObj (simplexValues σ) (i, op ⟨1⟩)).obj) c

/-- The space at one variable of a vertex of a face is that of the vertex. -/
theorem kanObj_simplexValues_map (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m)
    (i : Fin (m'.unop.len + 1)) :
    kanObj (simplexValues ((animatedAlgebras k).map θ σ)) (i, op (⟨1⟩ : PolynomialAlgebraCat k)) =
      kanObj (simplexValues σ) (θ.unop.toOrderHom i, op ⟨1⟩) := by
  rw [simplexValues_map]
  refine congrArg (fun z => (show EnrichedFunctor SSet
    (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u} from
      (simplexValues σ).app (op ⦋0⦌) z).obj ⟨⟨0⟩⟩) ?_
  exact ComposableArrows.ext₀ rfl

/-- A class lies over `0` exactly when it does after restriction. -/
theorem sphereEvaluation_map_iff (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m)
    (i : Fin (m'.unop.len + 1)) (c : (sphereClasses n ((animatedAlgebras k).map θ σ)).obj i)
    (c' : (sphereClasses n σ).obj (θ.unop.toOrderHom i)) (hc : c ≍ c') :
    ((sphereEvaluation n ((animatedAlgebras k).map θ σ)).app i).hom c = 0 ↔
      ((sphereEvaluation n σ).app (θ.unop.toOrderHom i)).hom c' = 0 := by
  rw [sphereEvaluation_apply, sphereEvaluation_apply]
  have key : ∀ {X X' : InfinityCat.Kan.{u}}, X = X' →
      ∀ (d : π₀ (sHom (sphere.{u} n) X.obj)) (d' : π₀ (sHom (sphere.{u} n) X'.obj))
        (z : π₀ X.obj) (z' : π₀ X'.obj), d ≍ d' → z ≍ z' →
        (evaluateClass (basePoint.{u} n) d = z ↔ evaluateClass (basePoint.{u} n) d' = z') := by
    rintro X _ rfl d d' z z' hd hz
    rw [eq_of_heq hd, eq_of_heq hz]
  exact key (kanObj_simplexValues_map θ σ i) _ _ _ _ hc
    (heq_zero_of_eq (piZeroChain_map_obj θ σ i))

/-- The homotopy group of a vertex of a face is that of the vertex. -/
theorem homotopyGroup_carrier_eq (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m)
    (i : Fin (m'.unop.len + 1)) :
    (homotopyGroup n ((animatedAlgebras k).map θ σ) i : Type u) =
      homotopyGroup n σ (θ.unop.toOrderHom i) :=
  subtype_eq_of_iff (congrArg (fun A : CommAlgCat.{u} k => (A : Type u))
    (sphereClasses_map_obj n θ σ i)) fun a b hab => by
      rw [RingHom.mem_ker, RingHom.mem_ker]
      exact sphereEvaluation_map_iff n θ σ i a b hab

/-- Elements of the homotopy groups of a vertex and of a face agree exactly when their classes
do. -/
theorem homotopyGroup_heq_iff (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m)
    (i : Fin (m'.unop.len + 1)) {x : homotopyGroup n ((animatedAlgebras k).map θ σ) i}
    {y : homotopyGroup n σ (θ.unop.toOrderHom i)} : x ≍ y ↔ x.1 ≍ y.1 :=
  subtype_heq_iff (congrArg (fun A : CommAlgCat.{u} k => (A : Type u))
    (sphereClasses_map_obj n θ σ i)) fun a b hab => by
      rw [RingHom.mem_ker, RingHom.mem_ker]
      exact sphereEvaluation_map_iff n θ σ i a b hab

/-- The values along a simplex at a chain of pairs are those at one variable of a face. -/
theorem simplexValues_eq_lineSpace {d : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (z : (FunctorNerve.smallNerve.{u}
      (Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ)).obj d)
    (w : (animatedAlgebras k).obj d)
    (h₁ : ((FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ m.unop.len).app d z).1 =
      (SSet.const (opVertex (⟨1⟩ : PolynomialAlgebraCat k)) : animatedAlgebras k ⟶ _).app d w)
    (h₂ : (yonedaEquiv.symm σ.1).app d
      ((FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ m.unop.len).app d z).2 = w.1) :
    (simplexValues σ).app d z = (lineSpace k).app d w := by
  rw [simplexValues, uncurry_eq, lineSpace, SSet.evalAt]
  exact congrArg₂ (fun a b => (((ihom.ev (opIndex (PolynomialAlgebraCat k))).app
    SSet.infinityCategoryOfSpaces.{u}).app d) (a, b)) h₁ h₂

/-- The classes of a vertex are those of maps into its space at one variable. -/
theorem sphereClasses_obj_eq (σ : (animatedAlgebras k).obj m) (i : Fin (m.unop.len + 1)) :
    ((sphereClasses n σ).obj i : Type u) = nerveEquiv ((classesMap (sphere.{u} n)).app _
      ((lineSpace k).app _ ((animatedAlgebras k).map
        (SimplexCategory.const ⦋0⦌ m.unop i).op σ))) := by
  change nerveEquiv ((classesMap (sphere.{u} n)).app _ ((simplexValues σ).app (op ⦋0⦌)
    (nerveEquiv.symm (AsSmall.up.obj (i, op (⟨1⟩ : PolynomialAlgebraCat k)))))) = _
  refine congrArg (fun z => nerveEquiv ((classesMap (sphere.{u} n)).app (op ⦋0⦌) z)) ?_
  refine simplexValues_eq_lineSpace σ _ _ ?_ ?_
  · exact (ComposableArrows.ext₀ rfl).trans (SSet.const_app_vertex _ _).symm
  · exact congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ m.unop => ((ihom (opIndex
      (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}).map θ.op σ.1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

/-- Values along edges of spaces agree when the edges and the arguments do. -/
theorem classesMap_map_heq {S : SSet.{u}} {x y x' y' : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    (e : SSet.Edge x y) (e' : SSet.Edge x' y') (h : e.edge = e'.edge)
    (c : nerveEquiv ((classesMap S).app _ x)) (c' : nerveEquiv ((classesMap S).app _ x'))
    (hc : c ≍ c') :
    nerve.homEquiv (e.map (classesMap S)) c ≍ nerve.homEquiv (e'.map (classesMap S)) c' := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl := SSet.Edge.ext h
  rw [eq_of_heq hc]

/-- The algebra of an invariant acts by the values of the invariant. -/
theorem invariantAlgebra_map_apply {P : InfinityCat.Kan.{u} ⥤ Type u} (hP : IsProductInvariant P)
    (σ : (animatedAlgebras k).obj m) {i j : Fin (m.unop.len + 1)} (f : i ⟶ j)
    (c : (AlgebraPresheaf.toAlgebra k).obj ((modelChain hP σ).obj i)) :
    ((AlgebraPresheaf.toAlgebra k).map ((modelChain hP σ).map f)).hom c =
      (valuesFunctor hP.constant (simplexValues σ)).map
        ((f, 𝟙 (op (⟨1⟩ : PolynomialAlgebraCat k))) :
          (i, op (⟨1⟩ : PolynomialAlgebraCat k)) ⟶ (j, op ⟨1⟩)) c := by
  change ((valuesChain hP σ).map f).app (op (⟨1⟩ : PolynomialAlgebraCat k)) c = _
  rfl

/-- A value along a map of an index is the value at an edge of spaces. -/
theorem valuesFunctor_map_eq {A : Type} [Category.{u} A] {P : InfinityCat.Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P)
    (r : FunctorNerve.smallNerve.{u} A ⟶ SSet.infinityCategoryOfSpaces.{u}) {a b : A} (f : a ⟶ b) :
    (valuesFunctor hP r).map f =
      nerve.homEquiv (((nerve.edgeMk ((AsSmall.up (C := A)).map f)).map r).map (invariantMap hP)) :=
  rfl

/-- The map of sphere classes along an edge is that of the edge of spaces. -/
theorem sphereClasses_map_heq {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b)
    (c : (sphereClasses n e.edge).obj (0 : Fin 2))
    (c' : nerveEquiv ((classesMap (sphere.{u} n)).app _ ((lineSpace k).app _ a))) (hc : c ≍ c') :
    ((sphereClasses n e.edge).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom c ≍
      nerve.homEquiv ((e.map (lineSpace k)).map (classesMap (sphere.{u} n))) c' := by
  refine HEq.trans (heq_of_eq (invariantAlgebra_map_apply
    (isProductInvariant_homotopyClassesFunctor (sphere.{u} n)) e.edge
    (homOfLE (Fin.zero_le (1 : Fin 2))) c)) ?_
  rw [valuesFunctor_map_eq]
  refine classesMap_map_heq _ _ ?_ _ _ hc
  change (simplexValues e.edge).app _ (nerve.edgeMk _).edge = (lineSpace k).app _ e.edge
  refine simplexValues_eq_lineSpace (d := op ⦋1⦌) e.edge _ _ ?_ ?_
  · exact ComposableArrows.ext₁ rfl rfl rfl
  · refine (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => ((ihom (opIndex
      (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}).map θ.op e.edge.1)
        (?_ : _ = 𝟙 _)).trans (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j <;> rfl))

end DerivedGeometry

end
