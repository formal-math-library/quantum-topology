import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.RanContractible.ResolutionPiZero
import Canon.Lemmas.DerivedGeometry.ReducedPoints.PointSpace

/-!
# The classes of cycles in the components of a semifree algebra

The component of the constant point at a cycle of degree zero is a map of algebras from the
cycles of degree zero of a semifree algebra to the algebra of its components. It is surjective,
its kernel is the ideal of boundaries, it is natural, and on the resolution of an algebra it is
the map to that algebra.

## Main definitions and results

* `DerivedGeometry.RanContractible.cycleClass`: the class of a cycle.
* `DerivedGeometry.RanContractible.ker_cycleClass`: its kernel is the ideal of boundaries.
* `DerivedGeometry.RanContractible.semifreePiZero_map_cycleClass`: naturality.
* `DerivedGeometry.RanContractible.resolutionPiZeroIso_cycleClass`: on resolutions.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [CommRing k]

/-- The components of the constant points at cycles of degree zero, naturally in the polynomial
algebra. -/
def cyclePointsNat (X : (semifreeAlgebras k).Obj) :
    (AlgebraPresheaf.points k).obj (CommAlgCat.of k (CommDGAlgCat.zeroCycles X.1)) ⟶
      (componentsPoints k).obj X where
  app a := ↾fun ψ => π₀.mk (componentPoint (a := a.unop) ψ)
  naturality _ _ _ := rfl

/-- The class of a cycle of degree zero in the algebra of components. -/
def cycleClass (X : (semifreeAlgebras k).Obj) :
    CommDGAlgCat.zeroCycles X.1 →ₐ[k] (semifreePiZero k).obj X :=
  AlgebraPresheaf.homOfPoints
    (F := ⟨(componentsPoints k).obj X, isProductPreserving_componentsPoints k X⟩)
    (cyclePointsNat X)

theorem cycleClass_apply (X : (semifreeAlgebras k).Obj) (x : CommDGAlgCat.zeroCycles X.1) :
    (cycleClass X x : π₀ (pointsSpace X.1 ⟨1⟩)) =
      π₀.mk (componentPoint (a := ⟨1⟩)
        (MvPolynomial.aeval fun _ => x : MvPolynomial (Fin 1) k →ₐ[k] _)) :=
  rfl

/-- At the variable, the class of a cycle is the component of the constant cycle. -/
theorem mapπ₀_pointsEval_cycleClass (X : (semifreeAlgebras k).Obj)
    (x : CommDGAlgCat.zeroCycles X.1) :
    mapπ₀ (pointsEval X.1) (cycleClass X x : π₀ (pointsSpace X.1 ⟨1⟩)) =
      π₀.mk (X := cycleSpace X.1) (constCycle (op ⦋0⦌) x) :=
  congrArg π₀.mk (congrArg (constCycle (op ⦋0⦌)) (MvPolynomial.aeval_X (fun _ : Fin 1 => x) 0))

/-- Every component is the class of a cycle. -/
theorem surjective_cycleClass (X : (semifreeAlgebras k).Obj) :
    Function.Surjective (cycleClass X) := by
  intro c
  let c₀ : π₀ (pointsSpace X.1 ⟨1⟩) := c
  obtain ⟨v, hv⟩ : ∃ v, π₀.mk v = mapπ₀ (pointsEval X.1) c₀ := by
    induction mapπ₀ (pointsEval X.1) c₀ using π₀.rec with
    | mk v => exact ⟨v, rfl⟩
  obtain ⟨a, rfl⟩ := exists_constCycle_eq v
  exact ⟨a, (bijective_mapπ₀_pointsEval _).1 ((mapπ₀_pointsEval_cycleClass X a).trans hv)⟩

/-- A map given by a map `f` of dg algebras acts on classes through `f`. -/
theorem semifreePiZero_map_cycleClass_of_eq {X Y : (semifreeAlgebras k).Obj} (φ : X ⟶ Y)
    (f : X.1 ⟶ Y.1) (hf : φ.1 = tensorFormsHom f) (x : CommDGAlgCat.zeroCycles X.1) :
    ((semifreePiZero k).map φ).hom (cycleClass X x) =
      cycleClass Y (CommDGAlgCat.zeroCyclesMap f x) := by
  refine congrArg π₀.mk (MvPolynomial.algHom_ext fun l => ?_)
  refine Subtype.ext ?_
  show (φ.1.app (op ⦋0⦌)).hom.toAlgHom
      (constForms _ _ ((MvPolynomial.aeval (fun _ : Fin 1 => x) (MvPolynomial.X l)).1)) =
    constForms _ _ ((MvPolynomial.aeval
      (fun _ : Fin 1 => CommDGAlgCat.zeroCyclesMap f x) (MvPolynomial.X l)).1)
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, hf]
  exact tensorFormsHom_constForms f _ x.1

/-- The classes are natural in the semifree algebra. -/
theorem semifreePiZero_map_cycleClass {X Y : (semifreeAlgebras k).Obj} (φ : X ⟶ Y)
    (x : CommDGAlgCat.zeroCycles X.1) :
    ((semifreePiZero k).map φ).hom (cycleClass X x) =
      cycleClass Y (CommDGAlgCat.zeroCyclesMap (underlyingAlgMap φ) x) :=
  semifreePiZero_map_cycleClass_of_eq φ _ (app_eq_tensorFormsHom φ) x

/-- The classes are natural along maps of dg algebras. -/
theorem semifreePiZero_map_homOfMap_cycleClass [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj}
    (f : X.1 ⟶ Y.1) (x : CommDGAlgCat.zeroCycles X.1) :
    ((semifreePiZero k).map (homOfMap f)).hom (cycleClass X x) =
      cycleClass Y (CommDGAlgCat.zeroCyclesMap f x) :=
  semifreePiZero_map_cycleClass_of_eq _ f rfl x

variable [Algebra ℚ k]

/-- The kernel of the class is the ideal of boundaries. -/
theorem ker_cycleClass (X : (semifreeAlgebras k).Obj) :
    RingHom.ker (cycleClass X) = CommDGAlgCat.zeroBoundaries X.1 := by
  refine Ideal.ext fun a => ?_
  rw [RingHom.mem_ker, ← map_zero (cycleClass X)]
  refine ⟨fun h => ?_, fun ⟨b, hb, e⟩ => ?_⟩
  · have h' := congrArg (fun c : π₀ (pointsSpace X.1 ⟨1⟩) => mapπ₀ (pointsEval X.1) c) h
    have h'' := ((mapπ₀_pointsEval_cycleClass X a).symm.trans h').trans
      (mapπ₀_pointsEval_cycleClass X 0)
    obtain ⟨b, hb, e⟩ := exists_primitive_of_mk_eq h''.symm
    exact ⟨b, hb, e.trans (sub_zero _)⟩
  · refine (bijective_mapπ₀_pointsEval _).1 ?_
    exact ((mapπ₀_pointsEval_cycleClass X a).trans
      (mk_constCycle_eq_of_boundary hb (e.trans (sub_zero _).symm)).symm).trans
        (mapπ₀_pointsEval_cycleClass X 0).symm

/-- On the resolution of an algebra the class of a cycle is its image in the algebra. -/
theorem resolutionPiZeroIso_cycleClass (A : Algebras k)
    (x : CommDGAlgCat.zeroCycles ((resolution k).obj A).1) :
    ((resolutionPiZeroIso k).hom.app A).hom (cycleClass ((resolution k).obj A) x) =
      resolutionPoint A.obj x := by
  refine (congrArg (augmentation A).hom.toAlgHom (pointEval_constants _ _)).trans ?_
  exact congrArg (fun z : CommDGAlgCat.zeroCycles ((resolution k).obj A).1 =>
    (augmentation A).hom.toAlgHom z.1) (MvPolynomial.aeval_X (fun _ : Fin 1 => x) (0 : Fin 1))

/-- The class of a cycle of a resolution, as a composite of maps of algebras. -/
theorem resolutionPiZeroIso_comp_cycleClass (A : Algebras k) :
    ((resolutionPiZeroIso k).hom.app A).hom.comp (cycleClass ((resolution k).obj A)) =
      resolutionPoint A.obj :=
  AlgHom.ext (resolutionPiZeroIso_cycleClass A)

end DerivedGeometry.RanContractible

end
