import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionLocality
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceCofinal
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.UniversalTransport
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TautEdge
import Canon.Lemmas.DerivedGeometry.ReducedPoints.CorepresentedColimit

/-!
# The de Rham prestack of the line sees its points of finite type

The polynomial dg algebra is equivalent to the discrete `k[X]`, so the line has a strongly initial
point over this reduced algebra of finite type and takes the subalgebras of finite type of a
reduced algebra to a colimit.  Hence its de Rham prestack receives universally its points over
algebras of finite type.

## Main results

* `DerivedGeometry.DeRhamLine.isUniversalMapTo_linePrestack`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
  InfinityCat

namespace DerivedGeometry.DeRhamLine

open Prestack animatedAlgebras

variable (k : Type u) [Field k] [CharZero k]

/-- The animated polynomial algebra is equivalent to the discrete algebra `k[X]`. -/
theorem exists_invertibleEdge_polynomial :
    ∃ g : Edge ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))
        ((ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k)))),
      InfinityCat.IsInvertibleEdge g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_finitePointsMap k
  obtain ⟨e₀, he₀, -⟩ := exists_edge_tautEdge k (finitePointsMap_finiteTautVertex k)
  let E₁ := MapEdge.component H h₀ h₁ (finiteTautVertex k)
  have hE₁ : InfinityCat.IsInvertibleEdge E₁ :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := E₁) rfl (hH (finiteTautVertex k))
  obtain ⟨g, hg⟩ := exists_invertible_reverse hE₁ (he₀.map (toAnimated k))
  exact ⟨g.ofEq rfl (congrArg ((ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)),
    isInvertibleEdge_of_edge_eq (f := g) rfl hg⟩

/-- The line takes the subalgebras of finite type of a reduced algebra to a colimit. -/
theorem isWeakEquivalence_start_linePrestack (A : CommAlgCat.{u} k) [IsReduced A] :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (linePrestack k).proj
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ ReducedPoints.subMap A) ▷ Δ[1] ≫
        ReducedPoints.indexCocone A)) SSet.ι₀) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg⟩ := exists_invertibleEdge_polynomial k
  have hp : leftFibrations (linePrestack k).proj := (linePrestack k).property
  have := hp.innerFibration
  have : Quasicategory (linePrestack k).points := quasicategory_of_innerFibration (linePrestack k).proj
  -- the identity moved to `k[X]`
  obtain ⟨e, he₁, he⟩ := hp.exists_lift_edge (Spec.identityPoint _) g.edge
    (g.src_eq.trans (Spec.proj_identityPoint _).symm)
  let y : (linePrestack k).points _⦋0⦌ := (linePrestack k).points.δ 0 e
  let ed : Edge (Spec.identityPoint _) y := Edge.mk e he₁ rfl
  have hei : (linePrestack k).points.IsInvertibleEdge ed.edge :=
    hp.isInvertibleEdge_of_map (he.symm ▸ (isInvertibleEdge_iff_edge g).1 hg)
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge ed).2 hei).nonempty_invStruct
  have hy : IsStronglyInitial y :=
    (InfinityCat.HomInitial.isStronglyInitial_identity _).of_invStruct (I.ofEq rfl)
  have hy₀ : (linePrestack k).proj.app _ y =
      (ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))) :=
    (δ_naturality_apply _ 0 e).trans ((congrArg ((animatedAlgebras k).δ 0) he).trans g.tgt_eq)
  let R : (reducedFiniteType k).FullSubcategory :=
    ⟨CommAlgCat.of k (Polynomial k), inferInstanceAs (Algebra.FiniteType k (Polynomial k)),
      inferInstanceAs (IsReduced (Polynomial k))⟩
  let x : ReducedPoints.redPoints (linePrestack k) _⦋0⦌ :=
    ⟨(y, ComposableArrows.mk₀ ((ReducedPoints.finiteTypeToRed k).obj R)),
      hy₀.trans (congrArg ((ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))⟩
  exact (ReducedPoints.isWeakEquivalence_start_subCocone_iff A (isPullback_fibreProduct _ _)).1
    (ReducedPoints.isWeakEquivalence_start_of_isStronglyInitial R x hy rfl A)

/-- **The de Rham prestack of the line receives universally its points over algebras of finite
type.** -/
theorem isUniversalMapTo_linePrestack :
    IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point (deRham (linePrestack k)) (finiteTypeEmbedding k))
          (restrictedPoints.point_proj _ _) :
        Over.mk (restrictedPoints.base (deRham (linePrestack k)) (finiteTypeEmbedding k) ≫
            finiteTypeEmbedding k) ⟶ Over.mk (deRham (linePrestack k)).proj) :=
  isUniversalMapTo_restrictedPoints_of_dgPoints (isEquivalence_toAnimated k) _
    (ReducedPoints.isLocalAlong_deRham_resolutionPoints_of_start
      (fun A _ => isWeakEquivalence_start_linePrestack k A) ReducedPoints.isCofinal_sliceToIndex)

end DerivedGeometry.DeRhamLine

end
