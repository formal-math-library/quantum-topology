import Canon.DerivedGeometry.AlgebraInComplexes
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.InertMaps
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction

/-!
# The diagram of a commutative algebra is a commutative algebra object

The diagram of connective complexes of a commutative algebra lies over pointed finite sets and
sends inert maps to coCartesian edges, so `DerivedGeometry.algebraDiagram k` takes values in the
commutative algebra objects of the connective complexes.

## Main definitions and results

* `DerivedGeometry.algebraDiagramLift k`: the diagram as a family over pairs.
* `DerivedGeometry.toAlgebraObjects k`: commutative algebras to commutative algebra objects.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable (k : Type u) [Field k]

/-- The complexes of an algebra over the pairs of a pointed finite set and an algebra. -/
noncomputable def algebraDiagramLift :
    NFin.{u + 1} ⊗ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
      (connectiveVect k : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (algebraChains k ≫ constantForms (groundSemifree k))
    (range_algebraChains_le k)

/-- The complexes of the algebras lie over the pointed finite set. -/
theorem algebraDiagramLift_comp_proj :
    algebraDiagramLift k ≫ connectiveVectProj k = fst _ _ := by
  change (algebraChains k ≫ constantForms (groundSemifree k)) ≫
    modProj (algebraVertex (groundSemifree k)) = _
  rw [Category.assoc, constantForms_comp_toNFin]
  rfl

/-- The value of a map of two variables on a pair of maps. -/
theorem lift_comp_app.{w} {X Y Z W : SSet.{w}} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⊗ Z ⟶ W)
    (d : SimplexCategoryᵒᵖ) (x : X.obj d) :
    (lift f g ≫ h).app d x = h.app d (f.app d x, g.app d x) := rfl

/-- A map followed by its projection, on a simplex. -/
theorem comp_app_of_comp_eq.{w} {X Y Z : SSet.{w}} {F : X ⟶ Y} {q : Y ⟶ Z} {g : X ⟶ Z}
    (h : F ≫ q = g) (d : SimplexCategoryᵒᵖ) (x : X.obj d) :
    q.app d (F.app d x) = g.app d x := by
  subst h
  rfl

variable {k}

/-- An inert map gives a coCartesian edge between the tuples of an algebra. -/
theorem isCoCartesianEdge_algebraDiagramLift [CharZero k] (A : CommAlgCat.{u} k)
    {a b : FinPtd.{u + 1}} (α : a ⟶ b) (hα : FinPtd.IsInert α) :
    IsCoCartesianEdge (connectiveVectProj k)
      ((algebraDiagramLift k).app (op ⦋1⦌) (ComposableArrows.mk₁ α,
        ComposableArrows.mk₁ (𝟙 A))) := by
  let F : (algebraTuple A a : SemifreeOperators (groundAlgebra k)) ⟶ algebraTuple A b :=
    (algebraOperators k).map (X := (A, a)) (Y := (A, b)) (𝟙 A, α)
  have hval : (algebraDiagramLift k ≫ (connectiveVect k).ι).app (op ⦋1⦌)
      (ComposableArrows.mk₁ α, ComposableArrows.mk₁ (𝟙 A)) =
        (constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F) :=
    congrArg ((constantForms (groundSemifree k)).app (op ⦋1⦌))
      (ComposableArrows.ext₁ (F := (Functor.prod' (ComposableArrows.mk₁ (𝟙 A))
        (ComposableArrows.mk₁ α) ⋙ algebraOperators k :
          ComposableArrows (SemifreeOperators (groundAlgebra k)) 1)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  choose s hs hu using hα
  have hfib : ∀ j : Fin b.card, fibre F.1.indexHom j = {s j} := fun j => by
    ext i
    exact ⟨fun h => Finset.mem_singleton.2 (hu j i ((mem_fibre (α := α)).1 h)),
      fun h => (mem_fibre (α := α)).2 (Finset.mem_singleton.1 h ▸ hs j)⟩
  refine (isCoCartesianEdge_fullSubcomplex_ι _ _).comp_of_app (p := (connectiveVect k).ι) ?_
  refine (congrArg (IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))) hval).mpr ?_
  have key := @isCoCartesianEdge_constantForms_app k _ (groundSemifree k) (algebraTuple A a)
    (algebraTuple A b) _ F s hfib
  refine key (fun _ => Equiv.refl (Module.Free.ChooseBasisIndex k A)) (fun _ _ => rfl)
    fun j i => ?_
  refine (productMap_id_singleton (A := A) (j := s j) (hfib j) _).trans ?_
  exact congrArg DGModule.Homog.val
    (genTuple_gensSingleEquiv (algebraTuple A a).obj (s j) (hfib j) i)

/-- The diagrams of algebras are commutative algebra objects. -/
theorem range_algebraDiagram_le [CharZero k] :
    SSet.Subcomplex.range (algebraDiagram k) ≤
      operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k) := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun v => ?_)
  · change curry (algebraDiagramLift k) ≫ (ihom _).map (connectiveVectProj k) = _
    rw [← curry_natural_right, algebraDiagramLift_comp_proj]
    exact (congrArg curry (Category.comp_id _).symm).trans
      (Monadicity.curry_fst_eq_const (𝟙 NFin.{u + 1}))
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective v
  change IsOperadMap _ _ ((homVertexEquiv _ _).symm ((curry (algebraDiagramLift k)).app _
    (nerveEquiv.symm A)))
  refine (congrArg (IsOperadMap _ _) (Monadicity.homVertexEquiv_symm_curry_app
    (algebraDiagramLift k) (nerveEquiv.symm A))).mpr ?_
  have hFq : (lift (𝟙 NFin.{u + 1}) (SSet.const (nerveEquiv.symm A)) ≫ algebraDiagramLift k) ≫
      connectiveVectProj k = 𝟙 NFin.{u + 1} := by
    rw [Category.assoc, algebraDiagramLift_comp_proj, lift_fst]
  refine ⟨hFq, fun e he => ?_⟩
  obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hc : (SSet.const (nerveEquiv.symm A) :
      NFin.{u + 1} ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})).app (op ⦋1⦌)
        (ComposableArrows.mk₁ α) = ComposableArrows.mk₁ (𝟙 A) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hsec := (lift_comp_app (𝟙 NFin.{u + 1}) (SSet.const (nerveEquiv.symm A))
    (algebraDiagramLift k) (op ⦋1⦌) (ComposableArrows.mk₁ α)).trans
      (congrArg (fun t => (algebraDiagramLift k).app (op ⦋1⦌) (ComposableArrows.mk₁ α, t)) hc)
  refine ⟨?_, ?_⟩
  · exact (congrArg NFin.IsInertEdge
      (comp_app_of_comp_eq hFq (op ⦋1⦌) (ComposableArrows.mk₁ α))).mpr he.1
  · exact (congrArg (IsCoCartesianEdge (connectiveVectProj k)) hsec).mpr
      (isCoCartesianEdge_algebraDiagramLift A α he.1)

variable (k) in
/-- A commutative algebra as a commutative algebra object of connective complexes. -/
noncomputable def toAlgebraObjects [CharZero k] :
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ commutativeAlgebras (connectiveVectProj k) :=
  SSet.Subcomplex.lift (algebraDiagram k) range_algebraDiagram_le

/-- Forgetting the algebra structure gives back the diagram. -/
theorem toAlgebraObjects_ι [CharZero k] :
    toAlgebraObjects k ≫ (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι =
      algebraDiagram k :=
  SSet.Subcomplex.lift_ι _ _

end DerivedGeometry
