/-
The group of classes of string links over an arbitrary compact connected oriented surface, from the
case of surfaces modelled on the plane.
-/
import Canon.Bridge.Proofs.Clasper.DiffeomorphTransport
import Canon.Bridge.Proofs.Clasper.StringLink.Isotopy
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Clasper.StringLinkAClass
import Canon.Surface.CompactConnectedOriented
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Nilpotent

/-!
# Classes of string links over surfaces with arbitrary models

A compact connected oriented surface has the same underlying manifold over a model on the plane,
and the thickened surface then has one over a model on space.  The identity carries string links
and their compositions from one model to the other.

## Main definitions and results

* `Clasper.IsClassGroup R C`: the classes of the relation `R` form a finitely generated nilpotent
  group whose product is induced by the composition `C`.
* `Clasper.isClassGroup_of_planar`: the group of classes of string links, given the group over
  surfaces modelled on the plane.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The thickened surface over any model and over the model on space. -/
def cylinderDiffeomorph (I : ModelWithCorners ℝ E H) [IsManifold I ∞ S]
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (S × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1),
      Canon.surfaceCylinderModel (I.transContinuousLinearEquiv e)⟯ (S × unitInterval) :=
  ((ContinuousLinearEquiv.toTransContinuousLinearEquiv I S e).prodCongr
      (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)).trans
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv
        ((I.transContinuousLinearEquiv e).prod (𝓡∂ 1))
      (S × unitInterval) Canon.planeLineEquiv)

omit [FiniteDimensional ℝ E] in
/-- The change of model keeps the points. -/
@[simp] theorem cylinderDiffeomorph_apply (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : S × unitInterval) : cylinderDiffeomorph I e q = q := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Interior points do not depend on the linear change of the model. -/
theorem isInteriorPoint_transContinuousLinearEquiv (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) {y : S}
    (hy : I.IsInteriorPoint y) : (I.transContinuousLinearEquiv e).IsInteriorPoint y := by
  have h := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I S e).preimage_interior
    (by simp)
  exact h.symm.subset hy

namespace CylinderLink

/-- `γ''` is made of the squeezed arcs of `γ` and `γ'`. -/
def IsStack {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {n : ℕ} {x : Fin n → S}
    (γ γ' γ'' : CylinderLink J x) : Prop :=
  ∀ i, range (γ''.arc i) = lowerHalf '' range (γ.arc i) ∪ upperHalf '' range (γ'.arc i)

end CylinderLink

/-- The classes of the relation `R` form a finitely generated nilpotent group, whose product is
induced by the composition `C`: whenever `C a b c`, the class of `c` is the product of the classes
of `a` and `b`, and any two classes have representatives that can be composed. -/
def IsClassGroup {L : Type*} (R : L → L → Prop) (C : L → L → L → Prop) : Prop :=
  ∃ _G : Group (Quot R),
    (∀ a b c, C a b c → (Quot.mk R a * Quot.mk R b : Quot R) = Quot.mk R c) ∧
    (∀ p q : Quot R, ∃ a b c, Quot.mk R a = p ∧ Quot.mk R b = q ∧ C a b c) ∧
    Group.IsNilpotent (Quot R) ∧ Group.FG (Quot R)

/-- A bijection which respects the relations and the compositions carries the group of classes
back. -/
theorem IsClassGroup.of_equiv {L L' : Type*} {R : L → L → Prop} {C : L → L → L → Prop}
    {R' : L' → L' → Prop} {C' : L' → L' → L' → Prop} (h : IsClassGroup R' C') (f : L ≃ L')
    (hR : ∀ a b, R' (f a) (f b) ↔ R a b) (hC : ∀ a b c, C' (f a) (f b) (f c) ↔ C a b c) :
    IsClassGroup R C := by
  obtain ⟨G, hcomp, hrep, hnil, hfg⟩ := h
  let q : Quot R ≃ Quot R' := Quot.congr f fun a b => (hR a b).symm
  let := q.group
  have m : Quot R' ≃* Quot R := (Equiv.mulEquiv q).symm
  refine ⟨q.group, fun a b c h => q.injective ?_, fun p r => ?_, Group.nilpotent_of_mulEquiv m,
    Group.fg_of_surjective (f := m.toMonoidHom) m.surjective⟩
  · rw [Equiv.mul_def, Equiv.apply_symm_apply]
    exact hcomp _ _ _ ((hC a b c).2 h)
  · obtain ⟨a, b, c, ha, hb, h⟩ := hrep (q p) (q r)
    obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    obtain ⟨c, rfl⟩ := f.surjective c
    exact ⟨a, b, c, q.injective ha, q.injective hb, (hC a b c).1 h⟩

/-- **Classes of string links over surfaces with arbitrary models** form a finitely generated
nilpotent group under composition when they do so over surfaces modelled on the plane, for the
relation carried there by the change of model. -/
theorem isClassGroup_of_planar (T : Surface.CompactConnectedOriented I S) {n : ℕ} (x : Fin n → S)
    (hint : ∀ i, x i ∈ I.interior S) {R : StringLink I x → StringLink I x → Prop}
    (hgroup : ∀ [T2Space S] [CompactSpace S] [ConnectedSpace S]
      (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (o : Manifold.Orientation (Canon.surfaceCylinderModel (I.transContinuousLinearEquiv e))
        (S × unitInterval)),
      (T.orientation.prod (Manifold.Orientation.icc 0 1)).Preserves o (cylinderDiffeomorph I e) →
      (∀ i, (I.transContinuousLinearEquiv e).IsInteriorPoint (x i)) →
      ∃ R' : CylinderLink (I.transContinuousLinearEquiv e) x →
          CylinderLink (I.transContinuousLinearEquiv e) x → Prop,
        (∀ γ γ' : StringLink I x,
          R' (γ.mapDiffeomorph (cylinderDiffeomorph I e) fun _ => rfl)
            (γ'.mapDiffeomorph (cylinderDiffeomorph I e) fun _ => rfl) ↔ R γ γ') ∧
          IsClassGroup R' CylinderLink.IsStack) :
    IsClassGroup R IsComposition := by
  have := T.t2Space
  have := T.compactSpace
  have := T.connectedSpace
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq
    (by rw [T.finrank_eq_two, finrank_euclideanSpace_fin])
  set J := I.transContinuousLinearEquiv e
  set Φ := cylinderDiffeomorph (S := S) I e with hΦ
  set o := T.orientation.prod (Manifold.Orientation.icc 0 1)
  set o' : Manifold.Orientation (Canon.surfaceCylinderModel J) (S × unitInterval) :=
    Manifold.Orientation.ofOther (o.toOther.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor' : o'.Preserves o Φ.symm := (o'.preserves_toOther_iff o Φ.symm).1
    (o.toOther.isOrientationPreserving_comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  obtain ⟨R', hR', hG⟩ := hgroup e o' hor'.diffeomorph_symm fun i =>
    isInteriorPoint_transContinuousLinearEquiv e (hint i)
  exact hG.of_equiv
    { toFun := fun γ => γ.mapDiffeomorph Φ fun _ => rfl
      invFun := fun γ => γ.mapDiffeomorph Φ.symm fun _ => rfl
      left_inv := fun _ => Link.ext (fun _ _ => rfl) fun _ _ => rfl
      right_inv := fun _ => Link.ext (fun _ _ => rfl) fun _ _ => rfl } hR' fun _ _ _ => Iff.rfl

end Clasper
