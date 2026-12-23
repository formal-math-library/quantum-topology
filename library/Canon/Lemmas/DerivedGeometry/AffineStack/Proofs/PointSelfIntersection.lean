import Canon.Lemmas.DerivedGeometry.AffineStack.Proofs.PolynomialPointLoops
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance

/-!
# Self-intersections of points of polynomial affine prestacks

The fibre product by paths with itself of a point `o : T ⟶ Y`, for `T` a trivial fibration over
animated algebras, has connected fibre at an algebra when the loops of `Y` there are connected; so
has everything linked to it by trivial fibrations.

## Main results

* `DerivedGeometry.subsingleton_π₀_algebraFibre_pathFibreProduct_self`
* `DerivedGeometry.subsingleton_π₀_squareZeroShift_of_trivialSpan`
-/

universe u

open CategoryTheory Opposite Simplicial Limits MonoidalCategory CartesianMonoidalCategory
open InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X T Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Connectedness of a fibre passes along spans of trivial fibrations. -/
theorem subsingleton_π₀_algebraFibre_of_trivialSpan {P : Over (animatedAlgebras k : SSet.{u + 1})}
    (p : P ⟶ X) (q : P ⟶ Y) (hp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.left)
    (hq : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp q.left) (A : CommDGAlgCat.{u} k)
    (hY : Subsingleton (SSet.π₀ (algebraFibre Y A))) :
    Subsingleton (SSet.π₀ (algebraFibre X A)) :=
  have hq' := HigherCat.isWeakEquivalence_of_rlp_monomorphisms
    (SSet.leftFibrations.rlp_onFibre q.left (Over.w q) hq (SSet.const (resolvedPoint A)))
  have hp' := HigherCat.isWeakEquivalence_of_rlp_monomorphisms
    (SSet.leftFibrations.rlp_onFibre p.left (Over.w p) hp (SSet.const (resolvedPoint A)))
  have := hq'.bijective_mapπ₀.1.subsingleton
  hp'.bijective_mapπ₀.2.subsingleton

/-- **The self-intersection of a point has connected fibres where the loops are connected.** -/
theorem subsingleton_π₀_algebraFibre_pathFibreProduct_self
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.hom)
    (hY : SSet.leftFibrations Y.hom) (o : T ⟶ Y) (A : CommDGAlgCat.{u} k)
    (h : ∀ y : Δ[0] ⟶ algebraFibre Y A, Subsingleton (SSet.π₀ (HigherCat.hoPullback y y))) :
    Subsingleton (SSet.π₀ (algebraFibre (pathFibreProduct o o) A)) := by
  let s : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const (resolvedPoint A)
  have hTA : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (pullback.snd T.hom s) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom s) hT
  obtain ⟨t, -, ht⟩ := exists_lift_of_rlp_mono hTA (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (𝟙 Δ[0]) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have := animatedAlgebras.quasicategory k
  have := kanComplex_fibre_of_leftFibration (SSet.leftFibrations.of_rlp_monomorphisms hT)
    (resolvedPoint A)
  have := kanComplex_fibre_of_leftFibration hY (resolvedPoint A)
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have htw : HigherCat.IsWeakEquivalence t := by
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_rlp_monomorphisms hTA) ?_
    rw [ht]
    exact HigherCat.isWeakEquivalence_id _
  let f := SSet.pullbackFibreMap o.left (Over.w o) s
  have := h (t ≫ f)
  have hmap := HigherCat.isWeakEquivalence_hoPullback_map htw htw
    (f' := t ≫ f) (g' := t ≫ f) (f := f) (g := f) (Category.comp_id _) (Category.comp_id _)
  have := hmap.bijective_mapπ₀.2.subsingleton
  exact (HigherCat.isWeakEquivalence_of_isIso
    (pathFibreProduct.toFibreHoPullback o o (resolvedPoint A))).bijective_mapπ₀.1.subsingleton

variable {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}

/-- **Connectedness over `R ⊕ N[j]`, `j ≥ 2`, of what is linked to the self-intersection of a
point of a polynomial affine prestack.** -/
theorem subsingleton_π₀_squareZeroShift_of_trivialSpan
    (hk : InfinityCat.IsEquivalence (toAnimated k)) (e : C ≃ₐ[k] MvPolynomial (Fin n) k)
    (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.hom)
    (o : T ⟶ (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k C)))).obj)
    {P : Over (animatedAlgebras k : SSet.{u + 1})} (p : P ⟶ X) (q : P ⟶ pathFibreProduct o o)
    (hp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp p.left)
    (hq : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp q.left)
    (R : Type u) [CommRing R] [Algebra k R] (N : Type u) [AddCommGroup N] [Module k N]
    [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N] [IsScalarTower k R N] {j : ℤ} (hj : 2 ≤ j) :
    Subsingleton (SSet.π₀ (algebraFibre X (squareZeroShift k R N j))) := by
  refine subsingleton_π₀_algebraFibre_of_trivialSpan p q hp hq _
    (subsingleton_π₀_algebraFibre_pathFibreProduct_self hT (Prestack.Spec _).property o _ ?_)
  have e₀ : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k C)) = animatedAlgebras.ofAlgebra (k := k) C :=
    DiscreteValues.discreteSimplex_mk₀ C
  rw [e₀]
  exact fun y => subsingleton_π₀_loops_spec R N hk e hj y

end DerivedGeometry
