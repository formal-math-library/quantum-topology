/-
Semisimple sphere algebras give semisimple fusion algebras.
-/
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.SemisimpleLocalOperators.Proofs.CircleSums
import Canon.Bordism.SemisimpleLocalOperators.Proofs.HandleMoments
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereMoments
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereOperators
import Canon.Bordism.SemisimpleLocalOperators.SphereAlgebra
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveSemisimple
import Canon.Lemmas.Bordism.SpherePants

/-!
# Semisimple sphere algebras and semisimple fusion algebras

Let `Z` be a four-dimensional field theory over an algebraically closed field of characteristic
zero.  The powers of the handle element of the fusion algebra are the values of `V × S¹` for
3-dimensional bordisms `V` from the empty surface to the sphere.  The moments of an idempotent `s`
of the sphere algebra between two of them are values on the complement of a tube in the product of
a closed 3-manifold with the circle, so they are traces of the idempotent operator of `s`, which
are natural numbers.  This makes the handle element invertible and the fusion algebra semisimple.

## Main results

* `BordismB.TQFT.HasSemisimpleSphereAlgebra.hasSemisimpleFusionAlgebra`: the fusion algebra is
  semisimple if the sphere algebra is.
-/

open Set Function CategoryTheory MonoidalCategory Functor.LaxMonoidal RefinedNotions
  BordismB.HandleCalculus.RoundAlgebra
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace BordismB.TQFT

/-- **In characteristic zero a semisimple sphere algebra makes the fusion algebra semisimple.** -/
theorem HasSemisimpleSphereAlgebra.hasSemisimpleFusionAlgebra {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {Z : TQFT 3 (ModuleCat.{u} k)} (hZ : Z.HasSemisimpleSphereAlgebra) :
    Z.HasSemisimpleFusionAlgebra := by
  intro Y e W ι P ι' he hW hP
  have : Nonempty (ClosedOrientedManifold.sphere 2).carrier :=
    (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 3)) (x := 0)).2 zero_le_one
      |>.to_subtype
  obtain ⟨W', ι₁, hW'⟩ := exists_sphereDisc he
  obtain ⟨P', ι₂, hP'⟩ := exists_spherePants he
  obtain ⟨S, _, _, ψ, -, hψ, hS⟩ := hZ Y e W' ι₁ P' ι₂ he hW' hP'
  have hψ' : ∀ (s : S) (x : Z.obj Y),
      ψ.symm (s * ψ x) = product Z (Hom.mk P' : Y ⊗ Y ⟶ Y) x (ψ.symm s) := fun s x => by
    rw [ψ.symm_apply_eq]
    exact (mul_comm _ _).trans ((congrArg (ψ x * ·) (ψ.apply_symm_apply s).symm).trans
      (hψ x (ψ.symm s)).symm)
  have hn : 2 ≤ 3 := by norm_num
  have hb : ∀ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (y : Y.carrier),
      (torusModel he).boundary f y =
        ((f ((e y).1 : EuclideanSpace ℝ (Fin 3)), (e y).2) :
          EuclideanSpace ℝ (Fin 3) × Circle) := by
    intro f y
    conv_lhs => whnf
    simp [torusModel, torusBand]
    refine congrArg f ?_
    first
      | (simp [Manifold.radial]; done)
      | (unfold Manifold.radial; simp; done)
      | (ext i; simp [Manifold.radial]; done)
      | exact Manifold.radial_zero _
  refine exists_semisimpleAlgebra_of_moments Z
    ((torusModel he).pants_unit hn (?hM : (torusModel he).Realises W _ _ _)
      (?hM' : (torusModel he).Realises P _ _ _))
    ((Hom.ofDiffeo_comp_mk P _ _).trans ((torusModel he).pants_comm hn ?hM'))
    ((congrArg (fun t => Hom.comp t _) (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).trans
      ((torusModel he).pants_rotate hn ?hM'))
    ((torusModel he).pants_frobenius hn ?hM ?hM') ψ (fun s hs a b => ?_) fun s a b => ?_
  case hM =>
    obtain ⟨hd, hr, ho⟩ := hW
    refine ⟨ι, hd, hr.trans (prod_univ (β := Circle)),
      fun x => (IsEmpty.false (α := (ClosedOrientedManifold.empty 3).carrier) x).elim,
      fun y => (ho y).trans (hb _root_.id y).symm⟩
  case hM' =>
    obtain ⟨hd, hr, hl, hr₂, ho⟩ := hP
    refine ⟨ι', hd, hr.trans (prod_univ (β := Circle)), fun x => ?_,
      fun y => (ho y).trans (hb _root_.id y).symm⟩
    rcases x with x | x
    · exact (hl x).trans
        (hb (fun v => EuclideanSpace.single 0 (-(1 / 2) : ℝ) + (1 / 4 : ℝ) • v) x).symm
    · exact (hr₂ x).trans
        (hb (fun v => EuclideanSpace.single 0 (1 / 2 : ℝ) + (1 / 4 : ℝ) • v) x).symm
  · obtain ⟨V, hV, -⟩ := exists_prodCircle_handleChain he hW hP a
    obtain ⟨U, -, hU⟩ := exists_prodCircle_handleChain he hW hP b
    obtain ⟨K, β, h⟩ := exists_isNeck V U.reverse
    obtain ⟨T, hT, hT'⟩ := exists_tubeOperator Z he hP' h.1
    obtain ⟨C, c, ⟨κ, hκ, hr, hi, -⟩, hv⟩ := exists_complement Z he hP' h (δ := 1) abs_one
    have hi' : IsIdempotentElem (T (ψ.symm s)) := by
      rw [IsIdempotentElem, ← hT]
      refine congrArg T ?_
      rw [← hψ', ψ.apply_symm_apply, hs.eq]
    have : Module.Finite k (Z.obj K) := TQFT.finite_obj Z K
    refine ⟨Module.finrank k (LinearMap.range (T (ψ.symm s))), ?_⟩
    rw [hψ', ← (LinearMap.IsIdempotentElem.isProj_range _ hi').trace,
      ← hT' C κ ⟨hκ, hr, fun y => (hi y).trans (by simp)⟩, hv, ← hU, ← hV]
    rfl
  · obtain ⟨V, hV, hV'⟩ := exists_prodCircle_handleChain he hW hP a
    obtain ⟨U, hU, hU'⟩ := exists_prodCircle_handleChain he hW hP b
    rw [hψ', hψ', ← hV', ← hU', ← hV, ← hU]
    exact complement_comm Z he hP' V U _

end BordismB.TQFT
