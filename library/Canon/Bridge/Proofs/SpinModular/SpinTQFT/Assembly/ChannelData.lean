/-
The channel of the spin theory and the evaluations of its realisation, from duals.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.TraceObjects
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Evaluation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Theory.Model
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.SelfDual
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.TraceChannel

/-!
# The channel of the spin theory

When every spin surface is paired with the opposite one by bent product cylinders, every one has
an evaluation for the realisation of spin bordisms.  If moreover the connected ones are trace
objects, disjoint unions of two connected ones are decomposed into connected ones and the two
closed values of the Lie torus differ by `-2`, the spin surfaces have a channel.

## Main definitions

* `BordismB.ExtendedSpinSurface.HasBentDual S`: the pairing by the bent product cylinders.

## Main results

* `BordismB.ExtendedSpinSurface.exists_evaluation_of_hasBentDual`
* `BordismB.ExtendedSpinSurface.nonempty_channel`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon.SpinTQFT Canon.SpinTQFT.Space

namespace BordismB.ExtendedSpinSurface

/-- A spin surface is paired with the opposite one by the evaluation and coevaluation of a bent
product cylinder. -/
def HasBentDual (S : ExtendedSpinSurface) : Prop :=
  ∃ (q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation)
    (h : IsBentProduct S.spin q) (P : ExactPairing S S.reverse),
    P.coevaluation' = homMk (ExtendedSpinBordism.coevaluation h).toLinked ∧
      P.evaluation' = (ExtendedSpinBordism.evaluation h).toHom

/-- A paired spin surface has an evaluation for the realisation of spin bordisms. -/
theorem exists_evaluation_of_hasBentDual {S : ExtendedSpinSurface} (hS : S.HasBentDual) :
    ∃ (σbar : Manifold.RigidSpinStructure S.toExtendedSurface.reverse.surface.orientation)
      (σ : Manifold.RigidSpinStructure
        (S.toExtendedSurface.reverse.sum S.toExtendedSurface).surface.orientation)
      (h : SpinSurface.IsSum ⟨S.toExtendedSurface.reverse, σbar⟩ S σ)
      (q : Manifold.RigidSpinStructure
        (BordismB.cylinder S.toExtendedSurface.surface).orientation),
      ∃ h₀ h₁, IsProductSpin S.spin q ∧
        ∃ P : ExactPairing S ⟨S.toExtendedSurface.reverse, σbar⟩,
          (sumObjIso _ S σ h).hom ≫ ExtendedSpinBordism.toHom (S := ⟨_, σ⟩) (T := ExtendedSpinSurface.empty)
            ⟨ExtendedBordismB.evaluation S.toExtendedSurface, q, h₀, h₁⟩ = P.evaluation' := by
  obtain ⟨q, hq, P, -, hε⟩ := hS
  refine ⟨S.reverse.spin, (S.reverse.disjointUnion S).spin,
    isSum_disjointUnion S.reverse S, q, (ExtendedSpinBordism.evaluation hq).restricts_in,
    (ExtendedSpinBordism.evaluation hq).restricts_out, hq.1, P, ?_⟩
  exact (Category.id_comp _).trans hε.symm

variable {τ : (𝟙_ ExtendedSpinSurface ⟶ 𝟙_ ExtendedSpinSurface) → ℂ}

/-- **The channel of the spin theory.** -/
theorem nonempty_channel (hone : τ (𝟙 _) = 1) (hmul : ∀ f g, τ (f ≫ g) = τ f * τ g)
    (hdual : ∀ S : ExtendedSpinSurface, S.HasBentDual)
    (hJ : ∀ S : ExtendedSpinSurface, ConnectedSpace S.toExtendedSurface.surface.carrier →
      IsTraceObject τ flips S)
    (hR : ∀ P Q : ExtendedSpinSurface, ConnectedSpace P.toExtendedSurface.surface.carrier →
      ConnectedSpace Q.toExtendedSurface.surface.carrier →
        IsDecomposed τ (fun T => ConnectedSpace T.toExtendedSurface.surface.carrier) (P ⊗ Q))
    (hT : ∀ [ExactPairing lieTorus lieTorus],
      τ (closedTrace lieTorus lieTorus (𝟙 lieTorus)) -
        τ (closedTrace lieTorus lieTorus (flips.app lieTorus)) = -2) :
    Nonempty (Channel τ) := by
  have hd : ∀ S : ExtendedSpinSurface, ∃ S', Nonempty (ExactPairing S S') := fun S => by
    obtain ⟨q, h, P, -⟩ := hdual S
    exact ⟨S.reverse, ⟨P⟩⟩
  obtain ⟨q, h, P, -⟩ := hdual lieTorus
  obtain ⟨j⟩ := nonempty_iso_lieTorus_reverse
  have : ExactPairing lieTorus lieTorus := @exactPairingCongrRight _ _ _ _ _ _ P j
  exact ⟨TraceData.toChannel
    { flips := flips
      obj := lieTorus
      tau_id := hone
      tau_comp := hmul
      exists_dual := hd
      isTraceObject := isTraceObject_of_connected hone hmul hd hJ hR
      closedTrace_sub := hT }⟩

end BordismB.ExtendedSpinSurface

end
