import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.PointsAlgebra

/-!
# Cycles and the classes of the animated algebra of a dg algebra

Along a simplex of dg algebras with vertices `Rᵢ`, the maps from a sphere to the cycles of
`Rᵢ ⊗ Ω(Δ^•)` map to the algebra of classes of the animated algebra of `Rᵢ`, and the cycles of
degree zero to its algebra of components, both compatibly with the maps of the simplex.

* `DerivedGeometry.piZeroClass`: cycles of degree zero to components.
* `DerivedGeometry.sphereClass`: families of cycles on the sphere to classes.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}

variable (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1))

/-- The map of dg algebras between two vertices of a simplex. -/
def simplexMap {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    (simplexAlgebra σ i).1 ⟶ (simplexAlgebra σ j).1 :=
  underlyingAlgMap (simplexHom σ h)

theorem simplexHom_eq {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    (simplexHom σ h).1 = tensorFormsHom (simplexMap σ h) :=
  app_eq_tensorFormsHom _

theorem simplexHom_self : (simplexHom σ (le_refl i)).1 = 𝟙 (tensorForms (simplexAlgebra σ i).1) := by
  rw [simplexHom, CoherentNerve.edgePath_self, CategoryTheory.Functor.map_id]
  rfl

variable {P : Kan.{u} ⥤ Type u} (hP : IsProductInvariant P)

/-- At a vertex the polynomials act through the maps of spaces of points. -/
theorem modelChain_toAnimated_map {a b : (PolynomialAlgebraCat k)ᵒᵖ} (g : a ⟶ b) :
    ((modelChain hP ((toAnimated k).app m σ)).obj i).obj.map g =
      P.map (pointsHom (𝟙 (tensorForms (simplexAlgebra σ i).1)) g :
        (cyclePoints (simplexAlgebra σ i).1).obj a ⟶ (cyclePoints (simplexAlgebra σ i).1).obj b) := by
  refine (valuesFunctor_toAnimated_map hP.constant σ
    ((𝟙 i, g) : ((i, a) : Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ) ⟶ (i, b))).trans ?_
  rw [simplexHom_self]

/-- A map of the simplex acts at one variable through the maps of spaces of points. -/
theorem modelChain_toAnimated_map_app {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    ((modelChain hP ((toAnimated k).app m σ)).map (homOfLE h)).hom.app (op (⟨1⟩ : PolynomialAlgebraCat k)) =
      P.map (pointsHom (tensorFormsHom (simplexMap σ h)) (𝟙 (op (⟨1⟩ : PolynomialAlgebraCat k))) :
        (cyclePoints (simplexAlgebra σ i).1).obj (op (⟨1⟩ : PolynomialAlgebraCat k)) ⟶
          (cyclePoints (simplexAlgebra σ j).1).obj (op (⟨1⟩ : PolynomialAlgebraCat k))) := by
  refine (valuesFunctor_toAnimated_map hP.constant σ
    ((homOfLE h, 𝟙 _) : ((i, op (⟨1⟩ : PolynomialAlgebraCat k)) : Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ) ⟶
      (j, op (⟨1⟩ : PolynomialAlgebraCat k)))).trans ?_
  rw [simplexHom_eq]

/-- A family of maps from the points of an algebra to the values of an invariant at the spaces of
points, natural in the polynomial algebra, as a map to the presheaf of values at a vertex. -/
def valuesNat {M : CommAlgCat.{u} k}
    (η : ∀ a : (PolynomialAlgebraCat k)ᵒᵖ,
      (a.unop.Ring →ₐ[k] M) → P.obj ((cyclePoints (simplexAlgebra σ i).1).obj a))
    (hη : ∀ {a b : (PolynomialAlgebraCat k)ᵒᵖ} (g : a ⟶ b) (ψ : a.unop.Ring →ₐ[k] M),
      P.map (pointsHom (𝟙 (tensorForms (simplexAlgebra σ i).1)) g) (η a ψ) =
        η b (ψ.comp g.unop)) :
    (AlgebraPresheaf.points k).obj M ⟶ ((modelChain hP ((toAnimated k).app m σ)).obj i).obj where
  app a := ↾(η a)
  naturality a b g := by
    rw [modelChain_toAnimated_map]
    ext ψ
    exact (hη g ψ).symm

/-- The constants of a point of the cycles of degree zero. -/
def componentPoint {a : PolynomialAlgebraCat k} {R : CommDGAlgCat.{u} k}
    (ψ : a.Ring →ₐ[k] CommDGAlgCat.zeroCycles R) : (pointsSpace R a) _⦋0⦌ :=
  (show a.Ring →ₐ[k] (cycleAlgebra R).obj (op ⦋0⦌) from (constCycle (op ⦋0⦌)).comp ψ)

/-- The components at the points given by cycles of degree zero, naturally. -/
def componentsNat : (AlgebraPresheaf.points k).obj
      (CommAlgCat.of k (CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1)) ⟶
    ((modelChain isProductInvariant_componentsFunctor ((toAnimated k).app m σ)).obj i).obj :=
  valuesNat σ i isProductInvariant_componentsFunctor
    (fun a ψ => π₀.mk (componentPoint (a := a.unop) ψ)) fun _ _ => rfl

/-- The component of a cycle of degree zero. -/
def piZeroClass : CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1 →ₐ[k]
    (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).obj i :=
  AlgebraPresheaf.homOfPoints (componentsNat σ i)

theorem piZeroClass_apply (x : CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1) :
    (piZeroClass σ i x : π₀ (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩)) =
      π₀.mk (componentPoint (a := ⟨1⟩)
        (MvPolynomial.aeval fun _ => x : MvPolynomial (Fin 1) k →ₐ[k] _)) :=
  rfl

theorem mapπ₀_pointsEval_piZeroClass (x : CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1) :
    mapπ₀ (pointsEval (simplexAlgebra σ i).1)
        (piZeroClass σ i x : π₀ (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩)) =
      π₀.mk (X := cycleSpace (simplexAlgebra σ i).1) (constCycle (op ⦋0⦌) x) :=
  congrArg π₀.mk (congrArg (constCycle (op ⦋0⦌)) (MvPolynomial.aeval_X (fun _ : Fin 1 => x) 0))

section Subalgebra

variable {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C] (S : Subalgebra k A)

/-- A subalgebra as a bundled algebra.  Passing through this constant keeps comparisons of its
two commutative ring structures out of the proofs that instantiate it. -/
def subalgebraObj : CommAlgCat.{u} k :=
  CommAlgCat.of k S

variable {S}

/-- A map to the bundled subalgebra, as a map to the subalgebra. -/
def toSubalgebraHom (ψ : B →ₐ[k] subalgebraObj S) : B →ₐ[k] S :=
  ψ

/-- A map from the bundled subalgebra, as a map from the subalgebra. -/
def ofSubalgebraHom (f : subalgebraObj S →ₐ[k] B) : S →ₐ[k] B :=
  f

theorem toSubalgebraHom_comp (ψ : B →ₐ[k] subalgebraObj S) (g : C →ₐ[k] B) :
    toSubalgebraHom (ψ.comp g) = (toSubalgebraHom ψ).comp g :=
  rfl

theorem toSubalgebraHom_pointOf (x : S) :
    toSubalgebraHom (AlgebraPresheaf.pointOf (M := subalgebraObj S) fun _ : Fin 1 => x) =
      MvPolynomial.aeval fun _ => x :=
  MvPolynomial.algHom_ext fun l =>
    (MvPolynomial.aeval_X (fun _ : Fin 1 => (x : subalgebraObj S)) l).trans
      (MvPolynomial.aeval_X (fun _ => x) l).symm

end Subalgebra

/-- The classes of maps from the sphere given by families of cycles, naturally. -/
def classesNat (n : ℕ) : (AlgebraPresheaf.points k).obj
      (subalgebraObj (cycleMaps (animatedAlgebras.sphere.{u} n) (simplexAlgebra σ i).1)) ⟶
    ((modelChain (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n))
      ((toAnimated k).app m σ)).obj i).obj :=
  valuesNat σ i (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n))
    (fun a ψ => classOf _ (pointsOfCycleMaps (a := a.unop) (toSubalgebraHom ψ)))
    fun {_ _} g ψ => (classMap_classOf _ _ _).trans
      (congrArg (classOf _) ((pointsOfCycleMaps_comp g (toSubalgebraHom ψ)).trans
        (congrArg pointsOfCycleMaps (toSubalgebraHom_comp ψ g.unop).symm)))

/-- The class of a family of cycles on the sphere. -/
def sphereClass (n : ℕ) : cycleMaps (animatedAlgebras.sphere.{u} n) (simplexAlgebra σ i).1 →ₐ[k]
    (animatedAlgebras.sphereClasses n ((toAnimated k).app m σ)).obj i :=
  ofSubalgebraHom (AlgebraPresheaf.homOfPoints (classesNat σ i n))

theorem sphereClass_apply (n : ℕ)
    (x : cycleMaps (animatedAlgebras.sphere.{u} n) (simplexAlgebra σ i).1) :
    (sphereClass σ i n x : π₀ (sHom (animatedAlgebras.sphere.{u} n)
        (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩))) =
      classOf _ (pointsOfCycleMaps (a := ⟨1⟩)
        (MvPolynomial.aeval fun _ => x : MvPolynomial (Fin 1) k →ₐ[k] _)) :=
  congrArg (fun ψ : MvPolynomial (Fin 1) k →ₐ[k]
      cycleMaps (animatedAlgebras.sphere.{u} n) (simplexAlgebra σ i).1 =>
    classOf _ (pointsOfCycleMaps (a := ⟨1⟩) ψ)) (toSubalgebraHom_pointOf x)

theorem classMap_pointsEval_sphereClass (n : ℕ)
    (x : cycleMaps (animatedAlgebras.sphere.{u} n) (simplexAlgebra σ i).1) :
    classMap (animatedAlgebras.sphere.{u} n) (pointsEval (simplexAlgebra σ i).1)
        (show π₀ (sHom (animatedAlgebras.sphere.{u} n)
          (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩)) from sphereClass σ i n x) =
      classOf _ (CycleMaps.toMap x) :=
  (congrArg (classMap (animatedAlgebras.sphere.{u} n) _) (sphereClass_apply σ i n x)).trans
    ((classMap_classOf _ _ _).trans (congrArg (classOf _) (pointsOfCycleMaps_pointsEval x)))

/-- Classes are known after evaluation at the variable. -/
theorem bijective_classMap_pointsEval (K : SSet.{u}) (R : CommDGAlgCat.{u} k) :
    Function.Bijective (classMap K (pointsEval R)) :=
  have := isIso_pointsEval R
  bijective_classMap K (isHomotopyEquivalence_of_isIso _)

/-- Components are known after evaluation at the variable. -/
theorem bijective_mapπ₀_pointsEval (R : CommDGAlgCat.{u} k) :
    Function.Bijective (mapπ₀ (pointsEval R)) := by
  have := isIso_pointsEval R
  exact (isIso_iff_bijective (π₀Functor.map (pointsEval R))).1 inferInstance

/-- Maps of the simplex act on components through the maps of algebras. -/
theorem piZeroChain_map_piZeroClass {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (x : CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1) :
    ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom
        (piZeroClass σ i x) =
      piZeroClass σ j (CommDGAlgCat.zeroCyclesMap (simplexMap σ h) x) := by
  refine (ConcreteCategory.congr_hom (modelChain_toAnimated_map_app σ
    isProductInvariant_componentsFunctor h) _).trans ?_
  refine congrArg π₀.mk (MvPolynomial.algHom_ext fun l => ?_)
  refine Subtype.ext ?_
  show ((tensorFormsHom (simplexMap σ h)).app (op ⦋0⦌)).hom.toAlgHom
      (constForms _ _ ((MvPolynomial.aeval (fun _ : Fin 1 => x) (MvPolynomial.X l)).1)) =
    constForms _ _ ((MvPolynomial.aeval
      (fun _ : Fin 1 => CommDGAlgCat.zeroCyclesMap (simplexMap σ h) x) (MvPolynomial.X l)).1)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, tensorFormsHom_constForms]
  rfl

/-- Maps of the simplex act on classes through the maps of algebras. -/
theorem sphereClasses_map_sphereClass (n : ℕ) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (x : cycleMaps (animatedAlgebras.sphere.{u} n) (simplexAlgebra σ i).1) :
    ((animatedAlgebras.sphereClasses n ((toAnimated k).app m σ)).map (homOfLE h)).hom
        (sphereClass σ i n x) =
      sphereClass σ j n (cycleMapsPostcomp (tensorFormsHom (simplexMap σ h)) x) := by
  refine (ConcreteCategory.congr_hom (modelChain_toAnimated_map_app σ
    (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} n)) h) _).trans ?_
  refine (classMap_classOf _ _ _).trans (congrArg (classOf _) ?_)
  refine (pointsOfCycleMaps_pointsHom _ _).trans (congrArg pointsOfCycleMaps ?_)
  refine (congrArg (AlgHom.comp _) (toSubalgebraHom_pointOf x)).trans
    (Eq.trans ?_ (toSubalgebraHom_pointOf _).symm)
  exact MvPolynomial.algHom_ext fun l =>
    (congrArg (cycleMapsPostcomp _) (MvPolynomial.aeval_X (fun _ => x) l)).trans
      (MvPolynomial.aeval_X (fun _ => cycleMapsPostcomp (tensorFormsHom (simplexMap σ h)) x) l).symm

/-- The value at the base point of the class of two cycles. -/
theorem sphereEvaluation_sphereClass {n : ℕ}
    (a : CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1)
    (c : CommDGAlgCat.homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ)) :
    ((animatedAlgebras.sphereEvaluation n ((toAnimated k).app m σ)).app i).hom
        (sphereClass σ i n (sphereCycle a c)) = piZeroClass σ i a := by
  refine (congrArg (evaluateClass (animatedAlgebras.basePoint.{u} n))
    (sphereClass_apply σ i n (sphereCycle a c))).trans ((evaluateClass_classOf _ _).trans ?_)
  refine congrArg π₀.mk (MvPolynomial.algHom_ext (R := k) (σ := Fin 1) fun l => ?_)
  refine Subtype.ext ?_
  show cycleVal _ (((MvPolynomial.aeval fun _ : Fin 1 => sphereCycle a c)
      (MvPolynomial.X l)).1 _ (animatedAlgebras.basePoint n)) =
    constForms _ _ ((MvPolynomial.aeval (fun _ : Fin 1 => a) (MvPolynomial.X l)).1)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  exact cycleVal_sphereMap_basePoint a.2.1 a.2.2 c.2.1 c.2.2

/-- The class of a constant family is that of the component. -/
theorem sphereConstants_piZeroClass (n : ℕ)
    (a : CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1) :
    ((animatedAlgebras.sphereConstants n ((toAnimated k).app m σ)).app i).hom
        (piZeroClass σ i a) = sphereClass σ i n (sphereCycle a 0) := by
  refine Eq.trans ?_ (sphereClass_apply σ i n (sphereCycle a 0)).symm
  refine congrArg (classOf _) (boundary_hom_ext fun j =>
    MvPolynomial.algHom_ext (R := k) (σ := Fin 1) fun l => ?_)
  refine Subtype.ext ?_
  show (formsAlgMap (simplexAlgebra σ i).1 _).toAlgHom (constForms _ _
      ((MvPolynomial.aeval (fun _ : Fin 1 => a) (MvPolynomial.X l)).1)) =
    cycleVal _ (((MvPolynomial.aeval fun _ : Fin 1 => sphereCycle (n := n) a 0)
      (MvPolynomial.X l)).1 _ (boundaryFace n j))
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, formsAlgMap_constForms, val_sphereCycle_face]
  show _ = _ + formTerm _ _ (0 : (simplexAlgebra σ i).1.obj.carrier) _
  rw [formTerm_zero_left, add_zero]

end DerivedGeometry

end
