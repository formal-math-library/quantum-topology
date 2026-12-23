/-
Restrictions of once-extended theories have semisimple algebras on round models.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Punctures
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Semisimple
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundRelations

/-!
# Semisimple algebras of restrictions

Let a theory be the restriction of a once-extended theory `E`.  If a closed manifold `Y` with a
round model is cut into `f` and `g`, so that a fibre of the model avoids each of them, and the
endomorphisms of the value of `f` have generalised inverses, then the ball and the pair of pants
of the model give a semisimple algebra.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.exists_semisimpleAlgebra_of_isRestrictionOf`.
-/

universe w v u x

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal
open CategoryTheory.Bicategory (SymMonBicat SymmetricMonoidalHomomorphism)
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

open TQFT.HandleCalculus (cell)

namespace RoundModel

variable {n : ℕ} [NeZero n] {Y : ClosedOrientedManifold 3} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  [BoundarylessManifold I X] {o : Manifold.Orientation I X}

/-- **The ball and the pair of pants of a round model give a semisimple algebra in a
restriction of a once-extended theory.** -/
theorem exists_semisimpleAlgebra_of_isRestrictionOf (M : RoundModel n Y o) (hn : 2 ≤ n)
    {k : Type x} [Field k] {C : SymMonBicat.{w, v, u}} {Z : TQFT 3 (ModuleCat.{x} k)}
    {T : SymmetricMonoidalHomomorphism (BordismBicat 2) C}
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k} [Φ.Monoidal] [Φ.Full]
    [Φ.Faithful] (hZ : HandleCalculus.IsRestrictionOf Z T Φ)
    {b : ClosedOrientedManifold 2} {f : BordismB (ClosedOrientedManifold.empty 2) b}
    {g : BordismB b (ClosedOrientedManifold.empty 2)}
    (e₀ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier)
    (he₀ : Y.orientation.Preserves (glue f g).orientation e₀)
    {d d' : EuclideanSpace ℝ (Fin n)} (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1)
    (hfib : ∀ z, M.proj (M.collar (0, z)) = d → e₀ z ∉ range (glueR f g))
    (hfib' : ∀ z, M.proj (M.collar (0, z)) = d' → e₀ z ∉ range (glueL f g))
    (hreg : ∀ R : T.ι.hom ≫ T.toPseudofunctor.map (cell f) ⟶
      T.ι.hom ≫ T.toPseudofunctor.map (cell f), ∃ S, R ≫ S ≫ R = R)
    {W : BordismB (ClosedOrientedManifold.empty 3) Y} {P : BordismB (Y.sum Y) Y}
    (hW : M.Realises W (Metric.closedBall 0 1) isEmptyElim (M.boundary id))
    (hP : M.Realises P (pants n) (Sum.elim (M.boundary (hom (pt (-(1 / 2))) (1 / 4)))
      (M.boundary (hom (pt (1 / 2)) (1 / 4)))) (M.boundary id)) :
    ∃ (R : Type x) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
      φ ((ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1 ∧
        (∀ a c : Z.obj Y,
          φ ((μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (a ⊗ₜ[k] c)) =
            φ a * φ c) ∧
        IsSemisimpleRing R := by
  have hcomm := (Hom.ofDiffeo_comp_mk P _ _).trans (M.pants_comm hn hP)
  obtain ⟨Q, hQ⟩ := M.exists_puncture_left e₀ he₀ hn hP hd hfib
  obtain ⟨Q', hQ'⟩ := M.exists_puncture_right e₀ he₀ hn hP hd' hfib'
  exact exists_semisimpleAlgebra_of_reduced Z (M.pants_unit hn hW hP) hcomm
    ((congrArg (fun t => Hom.comp t _) (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).trans
      (M.pants_rotate hn hP))
    fun a ha => TQFT.HandleCalculus.product_eq_zero_of_isRestrictionOf hZ P Q Q' e₀ he₀ e₀ he₀ hQ
        hQ' hreg
      (product_comm Z _ hcomm) ha

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB

end
