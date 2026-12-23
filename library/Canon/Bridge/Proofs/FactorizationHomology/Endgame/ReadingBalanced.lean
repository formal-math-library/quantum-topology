/-
A balanced multiplication of planes that is the tensor product at two strips.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.BalancedReading
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingLaws

/-!
# A balanced multiplication beside a surface

When a map on surfaces restricts to the algebra of a balanced braided category and sends the
attachment of discs along a collar to an action, the reading at all families has coordinates of
planes that are the given objects at one and two planes, with a balanced multiplication which is
the tensor product at two strips moved to two round discs.

## Main results

* `FactorizationHomology.Bridge.exists_isBalanced_readingMul`: the coordinates, the comparisons
  and the multiplication.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve PrTensor
  PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor

section Restriction

universe vA uA v u

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P P' : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} (hP : ∀ X, P' X → P X) {A : Type uA} [Category.{vA} A]
  [MonoidalCategory A] {K : PlaneCoordinates (F.ofLE hP) A}

/-- A multiplication at two strips on a restriction, carried to round discs, as one of the
functor. -/
theorem ofLE_toPlane_mul (T : StripMultiplication K)
    (e : (K.ofLE hP).mult 2 ⋙ F.app (X := (K.ofLE hP).planesObj 2)
        (Y := (K.ofLE hP).planesObj 1) Disk2Op.mulMap.toHom ≅
      tensorAt (0 : Fin 2) 1 ⋙ (K.ofLE hP).one)
    (x : Fin 2 → A) (h : T.mul.hom.app x = e.hom.app x) :
    (T.toPlane.ofLE hP).mul x = Elements.move ((K.ofLE hP).ofNatIso e x) pairBack :=
  congrArg (fun t => Elements.move
    (⟨Disk2Op.mulMap.toHom, t⟩ : (K.ofLE hP).pt 2 x ⟶ (K.ofLE hP).val _) pairBack) h

end Restriction

variable {k : Type w} [Field k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [Canon.BalancedBraided A.carrier]
  [MonoidalRightAction A.carrier M.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- **A balanced multiplication beside a surface**: the tensor product at two strips, moved to
round discs, on coordinates that are the given objects. -/
theorem exists_isBalanced_readingMul (hS : SendsAttachmentsTo 𝔽 c A M)
    (hA : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ)
    (hθ : ∀ x, θ.hom.app x = (Canon.BalancedBraided.twist x).hom) :
    ∃ (K : PlaneCoordinates (disksReading 𝔽) A.carrier)
      (eB : readObj (diskData ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
        ⟨Disk2Op.planes 1, K.mem 1⟩ = single A)
      (O : PlaneMultiplication K) (η₁ : (K.ofDisk 𝔽).one ≅ planeIn hS)
      (η₂ : (K.ofDisk 𝔽).mult 2 ≅ labelsIn hS),
      O.IsBalanced ∧ ((K.one ⋙ oneEval eB).IsEquivalence ∧
        Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB)) ∧
      ∀ x, O.ofDisk.mul x =
        Elements.move ((K.ofDisk 𝔽).ofNatIso (readingMul hS η₁ η₂) x) pairBack := by
  obtain ⟨K, eB, T, η₁, η₂, hT, he, hx⟩ := exists_isBalanced_labels hA hθ
  refine ⟨K, eB, T.toPlane, η₁, η₂, hT, he, fun x => ?_⟩
  exact ofLE_toPlane_mul (F := familiesReading 𝔽)
    (fun _ (_ : IsDiskFamily.{w} _) => trivial) T (readingMul (K := K.ofDisk 𝔽) hS η₁ η₂) x (hx x)

end FactorizationHomology.Bridge

end
