/-
The points of the affine line as maps out of its semifree coordinate algebra.
-/
import Canon.Bridge.Proofs.InfinityCat.CoherentSliceComparison
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.AffineLine

/-!
# The affine line through dg algebras

When dg algebras model animated algebras, the slice under the resolution of `k[X]` maps by a
fibrewise weak equivalence to the prestack of the affine line. It carries the map of a point to
that point up to a chain of edges, and extensions of polynomial maps to precompositions.

## Main results

* `NonClassicalClause.exists_transport`
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet Limits DerivedGeometry
  InfinityCat InfinityCat.KanExtensions CoherentNerve
open CartesianMonoidalCategory (fst snd lift)
open scoped MonoidalCategory

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

variable (k : Type u) [CommRing k]

/-- The discrete animated algebra of polynomials in one variable. -/
abbrev lineAlgebra : (animatedAlgebras k) _⦋0⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (polynomialAlgebra k))

variable [Algebra ℚ k]

/-- The vertex of the slice under the resolution of the polynomials of a map out of it. -/
abbrev sliceVertex {T : (semifreeAlgebras k).Obj}
    (f : resolvedObj k (polynomialAlgebra k) ⟶ T) :
    (altSlice (SSet.const (vertexOf (resolvedObj k (polynomialAlgebra k))) :
      (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj)) _⦋0⦌ :=
  (familyInSlice (resolvedObj k (polynomialAlgebra k)) T).app (op ⦋0⦌) (mapVertex f)

/-- A fibrewise weak equivalence from the slice under the resolution of `k[X]` to the prestack of
the affine line, compatible with the points and with the extensions of polynomial maps. -/
theorem exists_transport (hT : InfinityCat.IsEquivalence (toAnimated k))
    (η₁ : (ClassicalPrestack.affineLine k).animatedPoints ⟶
      (Prestack.Spec (lineAlgebra k)).obj)
    (h₁ : η₁.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (initialPoint k)) =
      Prestack.Spec.identityPoint (lineAlgebra k)) :
    ∃ (θ : altSlice (SSet.const (vertexOf (resolvedObj k (polynomialAlgebra k))) :
          (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj) ⟶
        (Prestack.Spec (lineAlgebra k)).points)
      (hθ : θ ≫ (Prestack.Spec (lineAlgebra k)).proj = altSlice.forget _ ≫ toAnimated k),
      (∀ s : (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj,
        HigherCat.IsWeakEquivalence
          (leftFibrations.onFibre (pullback.lift θ (altSlice.forget _) hθ)
            (pullback.lift_snd (f := (Prestack.Spec (lineAlgebra k)).proj) (g := toAnimated k)
              _ _ hθ) s)) ∧
      (∀ (p : Polynomial k)
        (M : (Prestack.Spec (lineAlgebra k)).obj ⟶ (Prestack.Spec (lineAlgebra k)).obj),
        AreNaturallyEquivalentOver (Prestack.Spec (lineAlgebra k)).proj (η₁ ≫ M).left
            (ClassicalPrestack.animatedPointsMap (polynomialMap p) ≫ η₁).left →
          AreNaturallyEquivalentOver (Prestack.Spec (lineAlgebra k)).proj
            (SSet.const (M.left.app _ (θ.app _ (sliceVertex k (𝟙 _)))) :
              (Δ[0] : SSet.{u + 1}) ⟶ (Prestack.Spec (lineAlgebra k)).points)
            (SSet.const (θ.app _ (sliceVertex k
              ((resolvedSemifree k).map (evaluationHom (R := polynomialAlgebra k) p)))))) ∧
      ∀ (R : CommAlgCat.{u} k) (r : R), ∃ y, Nonempty (SSet.Edge
          (η₁.left.app (op ⦋0⦌)
            (ComposableArrows.mk₀ (ClassicalPrestack.affineLine.point k R r))) y) ∧
        Nonempty (SSet.Edge y
          (θ.app _ (sliceVertex k ((resolvedSemifree k).map (evaluationHom r))))) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ A A' : (semifreeAlgebras k).Obj, KanComplex (sHom A A') :=
    fun A A' => kanComplex_mapsUnderForms A'.1 A.2
  let W := Prestack.Spec (lineAlgebra k)
  have hW : leftFibrations W.proj := W.property
  have := hW.innerFibration
  have : Quasicategory W.points := quasicategory_of_innerFibration W.proj
  let P := resolvedObj k (polynomialAlgebra k)
  obtain ⟨H, hH₀, hH₁, hH⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm
  let K := (ClassicalPrestack.affineLine k).pointsProjection ▷ Δ[1] ≫ H
  obtain ⟨L, hL, hL₀⟩ := hW.exists_homotopy_lift₀ K η₁.left
    ((Over.w η₁).trans (by rw [ι₀_comp_assoc, hH₀]; rfl))
  let pt (a : (ClassicalPrestack.affineLine k).obj) :
      (ClassicalPrestack.affineLine k).animatedPoints.left _⦋0⦌ := ComposableArrows.mk₀ a
  let E (a : (ClassicalPrestack.affineLine k).obj) :
      SSet.Edge (η₁.left.app _ (pt a)) ((ι₁ ≫ L).app _ (pt a)) :=
    Edge.mk (yonedaEquiv (lift (SSet.const (pt a)) (𝟙 Δ[1]) ≫ L))
      ((δ_one_component L (pt a)).trans (congrArg (fun f => f.app _ (pt a)) hL₀))
      (δ_zero_component L (pt a))
  have hEq : ∀ a, W.proj.app _ (E a).edge = yonedaEquiv (lift (SSet.const
      ((ClassicalPrestack.affineLine k).pointsProjection.app _ (pt a))) (𝟙 Δ[1]) ≫ H) :=
    fun a => by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hL).trans ?_)
      exact (CartesianMonoidalCategory.lift_whiskerRight_assoc _ _ _ _).trans
        (congrArg (fun f => lift f _ ≫ H) (SSet.const_comp (X := Δ[1]) (pt a)
          (ClassicalPrestack.affineLine k).pointsProjection))
  have hEi : IsInvertibleEdge (E (initialPoint k)) := by
    refine (isInvertibleEdge_iff_edge _).2 (hW.isInvertibleEdge_of_map ?_)
    rw [hEq]
    exact (isInvertibleEdge_iff_edge _).1 (hH _)
  let i := (ι₁ ≫ L).app _ (pt (initialPoint k))
  have hi : IsStronglyInitial i := by
    obtain ⟨I⟩ := hEi.nonempty_invStruct
    exact (h₁ ▸ AffineOpenPoints.isStronglyInitial_identityPoint (lineAlgebra k) :
      IsStronglyInitial (η₁.left.app _ (pt (initialPoint k)))).of_invStruct I
  have hL₁ : (ι₁ ≫ L) ≫ W.proj =
      (ClassicalPrestack.affineLine k).pointsProjection ≫ resolvedPoints k ≫ toAnimated k := by
    rw [Category.assoc, hL, ι₁_comp_assoc, hH₁]
  have hi₀ : W.proj.app _ i = (toAnimated k).app _ (vertexOf P) :=
    (congrArg (fun f => f.app (op ⦋0⦌) (pt (initialPoint k))) hL₁).trans <| by
      refine congrArg ((toAnimated k).app (op ⦋0⦌)) ?_
      exact congrArg ((ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ (G := nerveEquiv.symm P) rfl)
  obtain ⟨θ, hθ, hθi, hwe⟩ := exists_sliceComparison (W := W.obj) hT hW hi hi₀
  have key : ∀ a : (ClassicalPrestack.affineLine k).obj,
      AreNaturallyEquivalentOver W.proj
        (SSet.const ((ι₁ ≫ L).app _ (pt a)) : (Δ[0] : SSet.{u + 1}) ⟶ W.points)
        (SSet.const (θ.app _ (sliceVertex k
          ((resolvedSemifree k).map (evaluationHom (R := a.1) a.2))))) := fun a => by
    obtain ⟨e, he⟩ := exists_edge_mapVertex (𝟙 P)
      ((resolvedSemifree k).map (evaluationHom (R := a.1) a.2))
    let e₁ : SSet.Edge i ((ι₁ ≫ L).app _ (pt a)) :=
      (nerve.edgeMk (fromInitialPoint a)).map (ι₁ ≫ L)
    let e₂ : SSet.Edge i (θ.app _ (sliceVertex k
        ((resolvedSemifree k).map (evaluationHom (R := a.1) a.2)))) :=
      (e.map θ).ofEq hθi
        (congrArg (fun f => θ.app _ (sliceVertex k f)) (Category.id_comp _))
    refine hW.areNaturallyEquivalentOver_of_edges e₁ e₂ ?_
    refine (congrArg (fun f => f.app (op ⦋1⦌) (nerve.edgeMk (fromInitialPoint a)).edge) hL₁).trans
      (Eq.symm ?_)
    refine (congrArg (fun f => f.app (op ⦋1⦌) e.edge) hθ).trans ?_
    refine congrArg ((toAnimated k).app (op ⦋1⦌)) (he.trans ?_)
    exact congrArg ((ofNerve _).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine ⟨θ, hθ, hwe, fun p M hM => ?_, fun R r => ⟨_, ⟨E _⟩, ?_⟩⟩
  · let a := (polynomialMap p).obj (initialPoint k)
    have h₀ : AreNaturallyEquivalentOver W.proj
        (SSet.const (M.left.app _ (η₁.left.app _ (pt (initialPoint k)))) :
          (Δ[0] : SSet.{u + 1}) ⟶ W.points)
        (SSet.const (η₁.left.app _ (pt a))) := by
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left
        (SSet.const (pt (initialPoint k)) : (Δ[0] : SSet.{u + 1}) ⟶ _) hM
      simp only [Over.comp_left, SSet.const_comp] at h
      exact (congrArg (fun x => AreNaturallyEquivalentOver W.proj _
        (SSet.const (η₁.left.app _ x))) (ComposableArrows.ext₀ rfl)).mp h
    have hM' := hW.areNaturallyEquivalentOver_of_edges_of_equivalent
      ((E (initialPoint k)).map M.left) (E a) (by
        refine ((congrArg (fun f => f.app (op ⦋1⦌) (E (initialPoint k)).edge) (Over.w M)).trans
          (hEq _)).trans ((congrArg (fun c => yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ H))
            (ComposableArrows.ext₀ rfl)).trans (hEq a).symm)) h₀
    rw [show θ.app _ (sliceVertex k (𝟙 P)) = i from hθi]
    refine CatTransfer.areNaturallyEquivalentOver_trans (leftFibrations.isCoCartesianFibration hW)
      hM' ?_
    have h := key a
    rwa [show sliceVertex k ((resolvedSemifree k).map (evaluationHom (R := a.1) a.2)) =
      sliceVertex k ((resolvedSemifree k).map (evaluationHom (R := polynomialAlgebra k) p)) from
        congrArg (fun r : polynomialAlgebra k =>
          sliceVertex k ((resolvedSemifree k).map (evaluationHom r)))
          (Polynomial.aeval_X_left_apply p)] at h
  · obtain ⟨e, -⟩ := leftFibrations.exists_edge_of_equivalent
      (key (ClassicalPrestack.affineLine.point k R r))
    exact ⟨e⟩

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
