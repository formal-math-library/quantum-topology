import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.MainEquivalence.ClassifyingPrestack.TorsorEdges
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The classifying stack has more than a set of points

Over a field the automorphisms of the trivial torsor in the classifying stack of an affine group are
the rational points of the group.  So a group with a rational point other than the unit has a
classifying stack with two edges at one point, over one edge of algebras, that are not homotopic
over it.

The group of units over the rationals is an example.

## Main results

* `ComplementaryLemmas.exists_edges_isClassifyingStack`.
* `ComplementaryLemmas.exists_edges_isClassifyingStack_units`: the group of units over the rationals.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
  SatakeTheory.DerivedFoundations

namespace ComplementaryLemmas

variable {k H : Type u} [Field k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **Automorphisms.** A rational point of the group other than the unit gives two edges at one
point of the classifying stack, over the same edge of algebras, that do not bound a triangle over
its degenerate one. -/
theorem exists_edges_isClassifyingStack (h : IsClassifyingStack k H η)
    {g : HopfAlgebra.Points k H k} (hg : g ≠ 1) :
    ∃ (x : Z.points _⦋0⦌) (e e' : SSet.Edge x x), Z.proj.app _ e.edge = Z.proj.app _ e'.edge ∧
      ∀ s : SSet.Edge.CompStruct e (SSet.Edge.id x) e',
        Z.proj.app _ s.simplex ≠ (animatedAlgebras k).σ 1 (Z.proj.app _ e.edge) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨ψ, hψ⟩ := exists_torsorsMap_isClassifyingStack h
  have hq : leftFibrations (classicalPointsProjection Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) isPullback_classicalPoints h.1
  have := hq.innerFibration
  have := SSet.quasicategory_of_innerFibration (classicalPointsProjection Z.obj)
  let P := ClassicalPrestack.torsors k H
  have : Quasicategory P.points := inferInstanceAs (Quasicategory (nerve _))
  have hE := isEquivalence_hoFunctor_map (isEquivalenceOver_torsors h ψ hψ).isEquivalence
  let F := torsorClassifyingFunctor k H
  let t : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  let f : t ⟶ t := ⟨𝟙 _, g, rfl⟩
  have hf : F.map f ≠ F.map (𝟙 t) := fun hf ↦ hg (congrArg ActedFunctor.QuotientPoint.Hom.elem
    ((fullyFaithfulClassifyingFunctor k H).map_injective hf))
  let a : SSet.Edge (X := P.points) _ _ := nerve.edgeMk (F.map f)
  let b : SSet.Edge (X := P.points) _ _ := nerve.edgeMk (F.map (𝟙 t))
  have hab : P.pointsProjection.app _ a.edge = P.pointsProjection.app _ b.edge :=
    ComposableArrows.ext₁ rfl rfl rfl
  have hp (n : SimplexCategoryᵒᵖ) (x : P.points.obj n) : Z.proj.app _ (ψ.left.app _ x) =
      (animatedAlgebras.ofAlgebraFunctor k).app _ (P.pointsProjection.app _ x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ψ) n) x
  refine ⟨_, a.map ψ.left, b.map ψ.left, ?_, fun s hs ↦ hf ?_⟩
  · exact (hp _ a.edge).trans ((congrArg _ hab).trans (hp _ b.edge).symm)
  let c := SSet.Edge.CompStruct.compId (a.map P.pointsProjection)
  let σ : (classicalPoints Z.obj).left _⦋2⦌ :=
    ⟨(s.simplex, c.simplex), hs.trans ((congrArg _ (hp _ a.edge)).trans
      (SSet.σ_naturality_apply ..).symm)⟩
  let s' : SSet.Edge.CompStruct (a.map (toClassicalPoints ψ)) (SSet.Edge.id _)
      (b.map (toClassicalPoints ψ)) :=
    .mk σ (Subtype.ext (Prod.ext s.d₂ c.d₂)) (Subtype.ext (Prod.ext s.d₀ c.d₀))
      (Subtype.ext (Prod.ext s.d₁ (c.d₁.trans hab)))
  have hs' := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s'⟩
  have key : SSet.edgeClass a = SSet.edgeClass b :=
    (hoFunctor.map (toClassicalPoints ψ)).toFunctor.map_injective
      ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
        (SSet.Truncated.HomotopyCategory.homMk_id _).symm).trans hs'))
  obtain ⟨r⟩ := (TwoCells.nonempty_compStruct_iff a (SSet.Edge.id _) b).2 ((congrArg (_ ≫ ·)
    (SSet.Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans key))
  exact (Category.comp_id _).symm.trans ((nerve.nonempty_compStruct_iff _ _ _).1
    ⟨r.ofEq rfl (congrArg SSet.Edge.edge (nerve.edgeMk_id (F.obj t)).symm) rfl⟩)

/-- **Units.** The classifying stack of the group of units over the rationals has two edges at one
point, over the same edge of algebras, that do not bound a triangle over its degenerate one. -/
theorem exists_edges_isClassifyingStack_units {Z : Prestack ℚ}
    {η : classifyingPoints ℚ (AddMonoidAlgebra ℚ ℤ) ⟶ Z.obj}
    (h : IsClassifyingStack ℚ (AddMonoidAlgebra ℚ ℤ) η) :
    ∃ (x : Z.points _⦋0⦌) (e e' : SSet.Edge x x), Z.proj.app _ e.edge = Z.proj.app _ e'.edge ∧
      ∀ s : SSet.Edge.CompStruct e (SSet.Edge.id x) e',
        Z.proj.app _ s.simplex ≠ (animatedAlgebras ℚ).σ 1 (Z.proj.app _ e.edge) := by
  let p : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) ℚ := HopfAlgebra.Points.ofAlgHom ℚ _
    (AddMonoidAlgebra.lift ℚ ℚ ℤ
      ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))))
  refine exists_edges_isClassifyingStack h (g := p) fun h0 ↦ ?_
  have h1 := congrArg (fun q : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) ℚ ↦
    (q : WithConv (AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ)).ofConv (AddMonoidAlgebra.single 1 1)) h0
  change AddMonoidAlgebra.lift ℚ ℚ ℤ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) =
    algebraMap ℚ ℚ (Coalgebra.counit (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ))) at h1
  rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.counit_single] at h1
  simp at h1

end ComplementaryLemmas
