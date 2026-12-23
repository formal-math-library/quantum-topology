import Canon.DerivedGeometry.DGCategory
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.SquareZero
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.Algebras

/-!
# Trivial square-zero extensions as commutative algebra objects

For a complex `M` over a field of characteristic zero, the commutative dg algebra `k ⊕ M` is a
commutative algebra object of the complexes, functorially in `M`.

## Main definitions

* `ComplementaryLemmas.CoaffineStack.toAlgebras k`: complexes to commutative algebra objects.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace ComplementaryLemmas.CoaffineStack

variable (k : Type u) [CommRing k]

/-- Chains of complexes and pointed finite sets, as chains of tuples of complexes. -/
noncomputable def chains :
    NFin.{u + 1} ⊗ (nerve (SemifreeModuleCat (groundAlgebra k).obj) : SSet.{u + 1}) ⟶
      nerve (SemifreeOperators (groundAlgebra k)) where
  app d := ↾fun (y : ComposableArrows FinPtd.{u + 1} d.unop.len ×
      ComposableArrows (SemifreeModuleCat (groundAlgebra k).obj) d.unop.len) =>
    (Functor.prod' y.2 y.1 ⋙ operators k :
      ComposableArrows (SemifreeOperators (groundAlgebra k)) d.unop.len)
  naturality _ _ _ := rfl

/-- The tuples `(k ⊕ M, …, k ⊕ M)` in the infinity-category of complexes. -/
noncomputable def diagram :
    NFin.{u + 1} ⊗ (nerve (SemifreeModuleCat (groundAlgebra k).obj) : SSet.{u + 1}) ⟶
      (Vect k : SSet.{u + 1}) :=
  chains k ≫ constantForms (groundSemifree k)

/-- The tuples lie over the pointed finite set. -/
theorem diagram_comp_proj : diagram k ≫ vectProj k = fst _ _ := by
  rw [diagram, Category.assoc, constantForms_comp_toNFin]
  rfl

variable {k}

/-- An inert map gives a coCartesian edge between the tuples of an algebra. -/
theorem isCoCartesianEdge_diagram [Algebra ℚ k] (M : SemifreeModuleCat (groundAlgebra k).obj)
    {a b : FinPtd.{u + 1}} (α : a ⟶ b) (hα : FinPtd.IsInert α) :
    IsCoCartesianEdge (vectProj k)
      ((diagram k).app (op ⦋1⦌) (ComposableArrows.mk₁ α, ComposableArrows.mk₁ (𝟙 M))) := by
  let F : (extensionTuple M a : SemifreeOperators (groundAlgebra k)) ⟶ extensionTuple M b :=
    (operators k).map (X := (M, a)) (Y := (M, b)) (𝟙 M, α)
  have hval : (diagram k).app (op ⦋1⦌) (ComposableArrows.mk₁ α, ComposableArrows.mk₁ (𝟙 M)) =
      (constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F) :=
    congrArg ((constantForms (groundSemifree k)).app (op ⦋1⦌))
      (ComposableArrows.ext₁ (F := (Functor.prod' (ComposableArrows.mk₁ (𝟙 M))
        (ComposableArrows.mk₁ α) ⋙ operators k :
          ComposableArrows (SemifreeOperators (groundAlgebra k)) 1)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  choose s hs hu using hα
  have hfib : ∀ j : Fin b.card, fibre F.1.indexHom j = {s j} := fun j => by
    ext i
    exact ⟨fun h => Finset.mem_singleton.2 (hu j i ((mem_fibre (α := α)).1 h)),
      fun h => (mem_fibre (α := α)).2 (Finset.mem_singleton.1 h ▸ hs j)⟩
  refine (congrArg (IsCoCartesianEdge (vectProj k)) hval).mpr ?_
  have key := @isCoCartesianEdge_constantForms_app k _ (groundSemifree k) (extensionTuple M a)
    (extensionTuple M b) _ F s hfib
  refine key (fun _ => Equiv.refl (extension M).basis) (fun _ _ => rfl) fun j i => ?_
  refine (productMap_singleton (M := M) _ (j := s j) (hfib j) _).trans ?_
  refine ((congrArg _ (ringMap_id _)).trans (ofRing_toRing _)).trans ?_
  exact congrArg DGModule.Homog.val
    (genTuple_gensSingleEquiv (extensionTuple M a).obj (s j) (hfib j) i)

/-- The diagrams of the algebras `k ⊕ M` are commutative algebra objects. -/
theorem range_diagram_le [Algebra ℚ k] :
    SSet.Subcomplex.range (curry (diagram k)) ≤ operadAlgebras (𝟙 NFin.{u + 1}) (vectProj k) := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun v => ?_)
  · rw [← curry_natural_right, diagram_comp_proj]
    exact (congrArg curry (Category.comp_id _).symm).trans
      (Monadicity.curry_fst_eq_const (𝟙 NFin.{u + 1}))
  obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective v
  change IsOperadMap _ _ ((homVertexEquiv _ _).symm ((curry (diagram k)).app _
    (nerveEquiv.symm M)))
  refine (congrArg (IsOperadMap _ _) (Monadicity.homVertexEquiv_symm_curry_app
    (diagram k) (nerveEquiv.symm M))).mpr ?_
  have hFq : (lift (𝟙 NFin.{u + 1}) (SSet.const (nerveEquiv.symm M)) ≫ diagram k) ≫
      vectProj k = 𝟙 NFin.{u + 1} := by
    rw [Category.assoc, diagram_comp_proj, lift_fst]
  refine ⟨hFq, fun e he => ?_⟩
  obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hc : (SSet.const (nerveEquiv.symm M) : NFin.{u + 1} ⟶
      (nerve (SemifreeModuleCat (groundAlgebra k).obj) : SSet.{u + 1})).app (op ⦋1⦌)
        (ComposableArrows.mk₁ α) = ComposableArrows.mk₁ (𝟙 M) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hsec := (lift_comp_app (𝟙 NFin.{u + 1}) (SSet.const (nerveEquiv.symm M))
    (diagram k) (op ⦋1⦌) (ComposableArrows.mk₁ α)).trans
      (congrArg (fun t => (diagram k).app (op ⦋1⦌) (ComposableArrows.mk₁ α, t)) hc)
  refine ⟨?_, ?_⟩
  · exact (congrArg NFin.IsInertEdge
      (comp_app_of_comp_eq hFq (op ⦋1⦌) (ComposableArrows.mk₁ α))).mpr he.1
  · exact (congrArg (IsCoCartesianEdge (vectProj k)) hsec).mpr
      (isCoCartesianEdge_diagram M α he.1)

variable (k) in
/-- The complexes `M`, sent to the commutative algebra objects `k ⊕ M`. -/
noncomputable def toAlgebras [Algebra ℚ k] :
    (nerve (SemifreeModuleCat (groundAlgebra k).obj) : SSet.{u + 1}) ⟶
      commutativeAlgebras (vectProj k) :=
  SSet.Subcomplex.lift (curry (diagram k)) range_diagram_le

end ComplementaryLemmas.CoaffineStack
