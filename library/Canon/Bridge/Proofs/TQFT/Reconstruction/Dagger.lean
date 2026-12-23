/-
The reversal of weighted bordism classes of surfaces with Lagrangians.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Reverse
import Canon.Other.Proofs.TQFT.Weighted.MaslovExtension

/-!
# The dagger of the category of extended surfaces

Reversing the orientation of a weighted bordism and the sign of its weight is a dagger on the
symmetric monoidal category of extended surfaces: an involution that turns composition round,
respects disjoint unions and inverts the cylinders of diffeomorphisms, among them the structure
isomorphisms of the category.

## Main definitions

* `Canon.ExtendedSurface.dag`: the reversed class.

## Main results

* `dag_dag`, `dag_comp`, `dag_tensorHom`, `dag_id`: the laws of a monoidal dagger.
* `dag_ofDiffeomorph`, `dag_associator`, `dag_leftUnitor`, `dag_rightUnitor`, `dag_braiding`: the
  unitary isomorphisms.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory

namespace Canon

namespace Bordism

variable {d : ℕ} {X Y X' Y' : ClosedOrientedManifold d}

/-- Reversal respects equivalence of bordisms. -/
theorem IsEquivalent.reverse {W W' : Bordism X Y} (h : W.IsEquivalent W') :
    W.reverse.IsEquivalent W'.reverse :=
  let ⟨φ, hφ, hin, hout⟩ := h
  ⟨φ, isOrientationPreserving_neg_neg_iff.2 hφ, hout, hin⟩

/-- Reversing twice gives back the bordism up to equivalence. -/
theorem reverse_reverse (W : Bordism X Y) : W.reverse.reverse.IsEquivalent W := by
  refine ⟨Diffeomorph.refl _ _ _, ?_, fun _ => .rfl, fun _ => .rfl⟩
  show IsOrientationPreserving (- -W.orientation) W.orientation id
  rw [neg_neg]
  exact isOrientationPreserving_id _

/-- Reversal respects disjoint unions. -/
theorem reverse_sum (W : Bordism X Y) (W' : Bordism X' Y') :
    (W.sum W').reverse.IsEquivalent (W.reverse.sum W'.reverse) := by
  refine ⟨Diffeomorph.refl _ _ _, ?_, fun _ => .rfl, fun _ => .rfl⟩
  have h : -(W.orientation.sum W'.orientation) = (-W.orientation).sum (-W'.orientation) := by
    ext (x | x) <;> rfl
  show IsOrientationPreserving (-(W.orientation.sum W'.orientation))
    ((-W.orientation).sum (-W'.orientation)) id
  rw [h]
  exact isOrientationPreserving_id _

/-- The reversed cylinder of a diffeomorphism is the cylinder of its inverse, turned over. -/
theorem reverse_cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ) :
    (cylinder φ hφ).reverse.IsEquivalent (cylinder φ.symm hφ.symm_diffeomorph) := by
  refine ⟨φ.prodCongr Manifold.intervalFlip, ?_, fun y => .of_forall fun p => ?_,
    fun x => .of_forall fun p => ?_⟩
  · show IsOrientationPreserving (-(X.orientation.prod (ManifoldOrientation.Icc 0 1)))
      (Y.orientation.prod (ManifoldOrientation.Icc 0 1)) (Prod.map φ Manifold.intervalFlip)
    rw [ManifoldOrientation.neg_prod_right]
    rintro ⟨x, t⟩
    have h : PreservesOrientationAt (-ManifoldOrientation.Icc 0 1) (ManifoldOrientation.Icc 0 1)
        Manifold.intervalFlip t :=
      preservesOrientationAt_neg_neg_iff.1 (by
        rw [neg_neg]
        exact isOrientationReversing_intervalFlip t)
    exact PreservesOrientationAt.prodMap (hφ x) h
      (φ.mdifferentiable (by simp) x) (Manifold.intervalFlip.mdifferentiable (by simp) t)
  · exact Prod.ext (φ.apply_symm_apply p.1) (Manifold.intervalFlip_intervalFlip _)
  · exact Prod.ext rfl rfl

end Bordism

namespace ExtendedSurface

variable {S T U S' T' : ExtendedSurface}

/-- The dagger of a class: the reversed bordism with the opposite weight. -/
def dag (f : S ⟶ T) : T ⟶ S :=
  ⟨Quotient.map Bordism.reverse (fun _ _ h => Bordism.IsEquivalent.reverse h) f.bordism,
    -f.weight⟩

/-- The dagger negates the weight. -/
theorem dag_weight (f : S ⟶ T) : (dag f).weight = -f.weight :=
  rfl

/-- The dagger is an involution. -/
@[simp] theorem dag_dag (f : S ⟶ T) : dag (dag f) = f := by
  obtain ⟨b, n⟩ := f
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective b
  exact hom_ext (Bord.homMk_sound W.reverse_reverse) (neg_neg n)

/-- The dagger turns composition round. -/
theorem dag_comp (f : S ⟶ T) (g : T ⟶ U) : dag (f ≫ g) = dag g ≫ dag f := by
  obtain ⟨b, n⟩ := f
  obtain ⟨b', n'⟩ := g
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective b
  obtain ⟨W', rfl⟩ := Bord.homMk_surjective b'
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology T.surface
  refine hom_ext (Bord.homMk_sound (W.reverse_comp W')) ?_
  show -(n + n' - maslovIndex T.surface.cupForm (W.pushLagrangian S.lagrangian) T.lagrangian
      (W'.pullLagrangian U.lagrangian)) =
    -n' + -n - maslovIndex T.surface.cupForm (W'.pullLagrangian U.lagrangian) T.lagrangian
      (W.pushLagrangian S.lagrangian)
  rw [maslovIndex_swap T.surface.cupForm_isAlt T.lagrangian (W'.pullLagrangian U.lagrangian),
    maslovIndex_rotate T.surface.cupForm_isAlt (W.pushLagrangian S.lagrangian)]
  ring

/-- The dagger respects disjoint unions. -/
theorem dag_tensorHom (f : S ⟶ T) (g : S' ⟶ T') : dag (f ⊗ₘ g) = dag f ⊗ₘ dag g := by
  obtain ⟨b, n⟩ := f
  obtain ⟨b', n'⟩ := g
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective b
  obtain ⟨W', rfl⟩ := Bord.homMk_surjective b'
  exact hom_ext (Bord.homMk_sound (W.reverse_sum W')) (neg_add n n')

/-- The cylinder of a diffeomorphism is unitary. -/
theorem dag_ofDiffeomorph (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ) :
    dag (ofDiffeomorph φ hφ) = ofDiffeomorph φ.symm hφ.symm_diffeomorph :=
  hom_ext (Bord.homMk_sound (Bordism.reverse_cylinder φ hφ)) neg_zero

/-- The dagger fixes identities. -/
@[simp] theorem dag_id (S : ExtendedSurface) : dag (𝟙 S) = 𝟙 S := by
  have h := dag_comp (dag (𝟙 S)) (𝟙 S)
  rw [Category.comp_id, dag_dag, Category.comp_id] at h
  exact h.symm

/-- The dagger commutes with whiskering on the left. -/
theorem dag_whiskerLeft (P : ExtendedSurface) (f : S ⟶ T) : dag (P ◁ f) = P ◁ dag f := by
  rw [← id_tensorHom, dag_tensorHom, dag_id, id_tensorHom]

/-- The dagger commutes with whiskering on the right. -/
theorem dag_whiskerRight (f : S ⟶ T) (P : ExtendedSurface) : dag (f ▷ P) = dag f ▷ P := by
  rw [← tensorHom_id, dag_tensorHom, dag_id, tensorHom_id]

/-- The associator is unitary for the dagger. -/
theorem dag_associator (S T U : ExtendedSurface) : dag (α_ S T U).hom = (α_ S T U).inv :=
  dag_ofDiffeomorph _ _

/-- The left unitor is unitary for the dagger. -/
theorem dag_leftUnitor (S : ExtendedSurface) : dag (λ_ S).hom = (λ_ S).inv :=
  dag_ofDiffeomorph _ _

/-- The right unitor is unitary for the dagger. -/
theorem dag_rightUnitor (S : ExtendedSurface) : dag (ρ_ S).hom = (ρ_ S).inv :=
  dag_ofDiffeomorph _ _

/-- The braiding is unitary for the dagger. -/
theorem dag_braiding (S T : ExtendedSurface) : dag (β_ S T).hom = (β_ S T).inv :=
  dag_ofDiffeomorph _ _

end ExtendedSurface

end Canon

end
