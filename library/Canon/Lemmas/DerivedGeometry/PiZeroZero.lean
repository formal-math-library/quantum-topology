import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscretePiZero
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.PointwiseFinal
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence

/-!
# Animated algebras with zero components

An animated algebra whose algebra of components is the zero ring has zero homotopy groups, so
all its spaces are contractible and it is final.  Conversely the components of a final animated
algebra form the zero ring, and this property passes along maps of animated algebras.

## Main results

* `DerivedGeometry.isStronglyFinal_of_subsingleton_piZero`
* `DerivedGeometry.subsingleton_piZero_of_isStronglyFinal`
* `DerivedGeometry.subsingleton_piZero_of_edge`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The space of an animated algebra at a number of variables, as a Kan complex. -/
abbrev animatedValueKan (A : (animatedAlgebras k) _⦋0⦌) (R : PolynomialAlgebraCat k) :
    InfinityCat.Kan.{u} :=
  vertexKan ((homOfVertex A.1).app (op ⦋0⦌) (opVertex R))

/-- The Kan complex used by the invariants of a vertex is its value. -/
theorem kanObj_simplexValues_vertex (A : (animatedAlgebras k) _⦋0⦌)
    (R : PolynomialAlgebraCat k) :
    kanObj (simplexValues A) ((0 : Fin 1), op R) = animatedValueKan A R := by
  have h0 : FunctorNerve.smallNerveMap (CategoryTheory.Prod.sectR (0 : Fin 1)
        (PolynomialAlgebraCat k)ᵒᵖ) ≫ FunctorNerve.splitMap (PolynomialAlgebraCat k)ᵒᵖ 0 =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rfl
  have h2 : FunctorNerve.smallNerveMap (CategoryTheory.Prod.sectR (0 : Fin 1)
        (PolynomialAlgebraCat k)ᵒᵖ) ≫ simplexValues A = homOfVertex A.1 := by
    rw [simplexValues, homOfVertex]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h0))
  exact congrArg vertexKan
    (ConcreteCategory.congr_hom (NatTrans.congr_app h2 (op ⦋0⦌)) (opVertex R))

/-- If the components are the zero ring, the space at one variable is contractible. -/
theorem isHomotopyEquivalence_value_one (A : (animatedAlgebras k) _⦋0⦌)
    (h : Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) :
    IsHomotopyEquivalence (toUnit (animatedValueKan A ⟨1⟩).obj) := by
  rw [← kanObj_simplexValues_vertex]
  let X := (kanObj (simplexValues A) ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat k))).obj
  have : KanComplex X :=
    (kanObj (simplexValues A) ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat k))).property
  obtain ⟨x⟩ : Nonempty (X _⦋0⦌) := by
    have c : π₀ X := (0 : (animatedAlgebras.piZeroChain A).obj (0 : Fin 1))
    induction c using π₀.rec with
    | mk x => exact ⟨x⟩
  refine isHomotopyEquivalence_toUnit_of_subsingleton_classes x fun n => ?_
  change Subsingleton ((animatedAlgebras.sphereClasses n A).obj (0 : Fin 1))
  have h0 : (0 : (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)) = 1 := Subsingleton.elim _ _
  have h1 := congrArg ((animatedAlgebras.sphereConstants n A).app (0 : Fin 1)).hom h0
  rw [map_zero, map_one] at h1
  exact subsingleton_of_zero_eq_one h1

/-- If the components are the zero ring, every space of the animated algebra is contractible. -/
theorem isHomotopyEquivalence_value (A : (animatedAlgebras k) _⦋0⦌)
    (h : Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) (n : ℕ) :
    IsHomotopyEquivalence (toUnit (animatedValueKan A ⟨n⟩).obj) := by
  have hA : IsProductPreservingAlgebra k (homOfVertex A.1) :=
    vertex_mem_fullSubcomplex_iff_pred _ _ |>.1 A.2
  induction n with
  | zero => exact hA.1
  | succ n ih =>
    have h₂ : IsHomotopyEquivalence (lift (spaceMap (homOfVertex A.1)
        ((⟨n⟩ : PolynomialAlgebraCat k).inl ⟨1⟩)) (spaceMap (homOfVertex A.1)
        ((⟨n⟩ : PolynomialAlgebraCat k).inr ⟨1⟩))) := hA.2 ⟨n⟩ ⟨1⟩
    have h₁ := isHomotopyEquivalence_value_one A h
    have : KanComplex (animatedValueKan A ⟨n + 1⟩).obj := (animatedValueKan A ⟨n + 1⟩).property
    obtain ⟨⟨c⟩, -⟩ := classesOfPoint (Δ[0] : SSet.{u}) ih
    obtain ⟨⟨c'⟩, -⟩ := classesOfPoint (Δ[0] : SSet.{u}) h₁
    obtain ⟨d, -⟩ := (bijective_classesOfProduct (Δ[0] : SSet.{u}) h₂).2 (c, c')
    obtain ⟨x, -⟩ := classOf_surjective (Δ[0] : SSet.{u}) d
    refine isHomotopyEquivalence_toUnit_of_subsingleton_classes
      (X := (animatedValueKan A ⟨n + 1⟩).obj) (SSet.yonedaEquiv x) fun m => ⟨fun a b => ?_⟩
    exact (bijective_classesOfProduct _ h₂).1
      (Prod.ext ((classesOfPoint _ ih).2.elim _ _) ((classesOfPoint _ h₁).2.elim _ _))

/-- An animated algebra whose components form the zero ring is final. -/
theorem isStronglyFinal_of_subsingleton_piZero {A : (animatedAlgebras k) _⦋0⦌}
    (h : Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) : IsStronglyFinal A :=
  isStronglyFinal_fullSubcomplex_of_app _ A fun a => by
    have e : a = opVertex (AsSmall.down.obj (a.obj (0 : Fin 1))).unop := ComposableArrows.ext₀ rfl
    rw [e]
    exact isStronglyFinal_of_contractible (isHomotopyEquivalence_value A h _)

/-- The map of components along a map of animated algebras. -/
theorem subsingleton_piZero_of_edge {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (h : Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) :
    Subsingleton ((animatedAlgebras.piZeroChain B).obj (0 : Fin 1)) := by
  let f := nerve.homEquiv (e.map (animatedAlgebras.piZero k))
  have h0 : (0 : (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)) = 1 := Subsingleton.elim _ _
  have h1 := congrArg f.hom h0
  exact subsingleton_of_zero_eq_one ((map_zero f.hom).symm.trans (h1.trans (map_one f.hom)))

variable (k) in
/-- There is an animated algebra whose components form the zero ring. -/
theorem exists_subsingleton_piZero :
    ∃ A : (animatedAlgebras k) _⦋0⦌,
      Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)) := by
  refine ⟨(animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (nerveEquiv.symm (CommAlgCat.of k PUnit.{u + 1})), ?_⟩
  obtain ⟨e⟩ := nonempty_piZero_ofAlgebraFunctor_equiv (CommAlgCat.of k PUnit.{u + 1})
  exact e.subsingleton

/-- The components of a final animated algebra form the zero ring. -/
theorem subsingleton_piZero_of_isStronglyFinal {A : (animatedAlgebras k) _⦋0⦌}
    (h : IsStronglyFinal A) :
    Subsingleton ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)) := by
  obtain ⟨Z, hZ⟩ := exists_subsingleton_piZero k
  obtain ⟨e⟩ := h.nonempty_edge Z
  exact subsingleton_piZero_of_edge e hZ

end DerivedGeometry

end
