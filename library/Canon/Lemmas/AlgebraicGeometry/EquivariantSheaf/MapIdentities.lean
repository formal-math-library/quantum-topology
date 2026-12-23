/-
Identities between morphisms of products of diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardComposite
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSndRestrict
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution

/-!
# Identities between morphisms of products of diagrams

Composites of projections and exchanges of factors are recognised by the images of opens and the
pullbacks of products of functions.  These identities are the ones that composition and
associativity of kernels use.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.Map.ext_app`
* `AlgebraicGeometry.GradedRingDiagram.Map.exchange_proj₁₂`, `exchange_proj₂₃`: the projections
  of a triple product after the exchange.
-/

open TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Map

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- Morphisms with the same map of opens and the same pullbacks of functions are equal. -/
theorem ext_app {φ ψ : Map X Y} (hb : φ.base = ψ.base) (h : ∀ U, HEq (φ.app U) (ψ.app U)) :
    φ = ψ := by
  obtain ⟨b, _, a, _, _⟩ := φ
  obtain ⟨b', _, a', _, _⟩ := ψ
  subst hb
  obtain rfl : a = a' := funext fun U => eq_of_heq (h U)
  rfl

variable {R : Type} [Preorder R] {Z : GradedRingDiagram R}

theorem lift_app_tmul (φ : Map X Y) (ψ : Map X Z) (U : P) (a : Y.ring (φ.base U))
    (b : Z.ring (ψ.base U)) :
    (lift φ ψ).app U (a ⊗ₜ[ℂ] b) = φ.app U a * ψ.app U b :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) a b

/-- The first component of a morphism into a product. -/
theorem lift_fst (φ : Map X Y) (ψ : Map X Z) : (lift φ ψ).comp (fst Y Z) = φ :=
  ext_app rfl fun U => heq_of_eq <| AlgHom.ext fun a =>
    (lift_app_tmul φ ψ U a 1).trans ((congrArg (φ.app U a * ·) (map_one _)).trans (mul_one _))

/-- The second component of a morphism into a product. -/
theorem lift_snd (φ : Map X Y) (ψ : Map X Z) : (lift φ ψ).comp (snd Y Z) = ψ :=
  ext_app rfl fun U => heq_of_eq <| AlgHom.ext fun b =>
    (lift_app_tmul φ ψ U 1 b).trans ((congrArg (· * ψ.app U b) (map_one _)).trans (one_mul _))

/-- The two projections give the identity. -/
theorem lift_fst_snd : lift (fst Y Z) (snd Y Z) = Map.id (Y.prod Z) :=
  ext_app rfl fun U => heq_of_eq <| Algebra.TensorProduct.ext' fun (a : Y.ring U.1)
      (b : Z.ring U.2) => by
    refine (lift_app_tmul (fst Y Z) (snd Y Z) U a b).trans ?_
    show (a ⊗ₜ[ℂ] (1 : Z.ring U.2)) * ((1 : Y.ring U.1) ⊗ₜ[ℂ] b) = a ⊗ₜ[ℂ] b
    refine (Algebra.TensorProduct.tmul_mul_tmul a (1 : Y.ring U.1) (1 : Z.ring U.2) b).trans ?_
    rw [mul_one, one_mul]

/-- Composition is associative. -/
theorem comp_assoc {S : Type} [Preorder S] {W : GradedRingDiagram S} (φ : Map X Y) (ψ : Map Y Z)
    (χ : Map Z W) : (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) :=
  rfl

/-- The identity is neutral. -/
theorem comp_id (φ : Map X Y) : φ.comp (Map.id Y) = φ :=
  rfl

/-- Two morphisms into a product composed with one into their source. -/
theorem comp_lift {S : Type} [Preorder S] {W : GradedRingDiagram S} (χ : Map X Y) (φ : Map Y Z)
    (ψ : Map Y W) : χ.comp (lift φ ψ) = lift (χ.comp φ) (χ.comp ψ) :=
  ext_app rfl fun U => heq_of_eq <| Algebra.TensorProduct.ext' fun a b =>
    ((congrArg (χ.app U) (lift_app_tmul φ ψ (χ.base U) a b)).trans (map_mul _ _ _)).trans
      (lift_app_tmul (χ.comp φ) (χ.comp ψ) U a b).symm

section

variable (X Y Z)

theorem idProd_fst (χ : Map Y Z) : (Map.idProd X χ).comp (fst X Z) = fst X Y :=
  lift_fst _ _

theorem idProd_snd (χ : Map Y Z) : (Map.idProd X χ).comp (snd X Z) = (snd X Y).comp χ :=
  lift_snd _ _

theorem exchange_fst : (exchange X Y Z).comp (fst Y (X.prod Z)) =
    (snd X (Y.prod Z)).comp (fst Y Z) :=
  lift_fst _ _

theorem exchange_snd_fst :
    (exchange X Y Z).comp ((snd Y (X.prod Z)).comp (fst X Z)) = fst X (Y.prod Z) := by
  rw [← comp_assoc, exchange, lift_snd, lift_fst]

theorem exchange_snd_snd :
    (exchange X Y Z).comp ((snd Y (X.prod Z)).comp (snd X Z)) =
      (snd X (Y.prod Z)).comp (snd Y Z) := by
  rw [← comp_assoc, exchange, lift_snd, lift_snd]

end

section Triple

variable {ι : Type} {P R : Type} [Preorder P] [Preorder R] (X : GradedRingDiagram P) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram R)

/-- The projection to the first two factors after the exchange. -/
theorem exchange_proj₁₂ :
    (exchange X Y Z).comp (proj₁₂ X Y Z) = Map.idProd X (fst Y Z) := by
  rw [proj₁₂, comp_lift, exchange_snd_fst, exchange_fst]
  rfl

/-- The projection to the last two factors after the exchange. -/
theorem exchange_proj₂₃ : (exchange X Y Z).comp (proj₂₃ X Y Z) = snd X (Y.prod Z) := by
  rw [proj₂₃, comp_lift, exchange_fst, exchange_snd_snd]
  rw [← comp_lift, lift_fst_snd]
  rfl

end Triple

end AlgebraicGeometry.GradedRingDiagram.Map

end
