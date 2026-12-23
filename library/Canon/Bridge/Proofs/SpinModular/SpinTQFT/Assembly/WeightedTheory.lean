/-
The spin theory of quantum sl₂ at levels k ≡ 2 mod 4 on bordisms with weights.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.BentDual
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.Decomposed
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.Junction
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.SpinTheory
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.Value
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Closed.ThetaValue
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Colours
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.ClosedTrace
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.ClosedForward

/-!
# The spin theory of `sl₂` at levels `k ≡ 2 mod 4` on bordisms with weights

The spin surfaces and spin linked bordisms form a symmetric category with duals.  The spin theta
of closed bordisms, times two to the number of components, is multiplicative; by the forward
formula connected surfaces are trace objects, by the sphere relation every surface decomposes into
connected ones, and the Lie torus separates the flip.  The universal construction then gives the
spin theory with twice the spin parts as closed values.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory
open BordismB.ExtendedSpinSurface (homMk tau flips)

noncomputable section

namespace WRT

variable {k : ℕ} {A : ℂˣ}

/-- The root of unity of level `k ≡ 2 (mod 4)` is a spin root. -/
private theorem isSpinRoot_of_orderOf (hk4 : k % 4 = 2) (hA : orderOf A = 4 * (k + 2)) :
    Canon.SpinModular.IsSpinRoot (k + 2) A :=
  ⟨by omega, by omega, IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)⟩

/-- **The spin theory with Walker's weights.**  Its numbers of closed connected manifolds are the
spin parts of the invariant, times one number and the power of `κ` given by the weight. -/
theorem exists_spinExtendedTQFT (k : ℕ) (hk4 : k % 4 = 2) (A : ℂˣ) (hA : orderOf A = 4 * (k + 2)) :
    ∃ (Z : SpinExtendedTQFT) (c : ℂ), c ≠ 0 ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o)
        (σ : Manifold.SpinStructureB o p₀),
        (∃ X : SpinBordism SpinSurface.empty SpinSurface.empty, X.IsSpinManifold σ) ∧
        ∀ (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n : ℤ) (z : ℂ),
          X.IsSpinManifold σ → IsSpinPartValue (k + 2) A σ z →
            Z.closedValue X n = c * (kappa (2 * (k + 2)) A ^ n * z) := by
  have hr := isSpinRoot_of_orderOf hk4 hA
  let τ := tau (k + 2) A
  have hone : τ (𝟙 _) = 1 := ExtendedSpinSurface.tau_id hr
  have hmul : ∀ f g, τ (f ≫ g) = τ f * τ g := ExtendedSpinSurface.tau_comp hr
  have hp : 3 ≤ 2 * (k + 2) := by omega
  have ha : IsPrimitiveRoot (A : ℂ) (2 * (2 * (k + 2))) :=
    IsPrimitiveRoot.coe_units_iff.2 (by
      rw [show 2 * (2 * (k + 2)) = orderOf A by omega]; exact IsPrimitiveRoot.orderOf A)
  choose θ hθ using fun W => ((Canon.exists_bhmv_tqft_proved (2 * (k + 2)) hp A ha).1 W).exists
  let Z : Canon.SpinLinkedBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty → ℂ :=
    fun W => τ (homMk W)
  have hZ : ∀ M N, M.IsEquivalent N → Z M = Z N := fun M N h =>
    congrArg τ (ExtendedSpinSurface.homMk_eq_iff.2 h)
  have hF : ∀ W : Canon.LinkedBordism ExtendedSpinSurface.empty.toExtendedSurface.toOther
      ExtendedSpinSurface.empty.toExtendedSurface.toOther,
        W.HasForwardFormula hZ (fun V => θ V.withEmptySource.withEmptyTarget)
          (Canon.SpinModular.fermionColour (k + 2)) := fun W =>
    Canon.LinkedBordism.hasForwardFormula_of_isThetaValue hr hθ fun V z hz =>
      ExtendedSpinSurface.tau_homMk hr hz
  have hdual : ∀ S : ExtendedSpinSurface, S.HasBentDual := ExtendedSpinSurface.hasBentDual
  have hJ : ∀ S : ExtendedSpinSurface, ConnectedSpace S.toExtendedSurface.surface.carrier →
      Canon.SpinTQFT.IsTraceObject τ flips S := fun S _ => by
    obtain ⟨q, h, P, hη, -⟩ := hdual S
    exact @ExtendedSpinSurface.isTraceObject_of_coevaluation τ Z hone hmul hZ (fun _ => rfl) _ hp _
      ha θ hθ _ hF S _ q h P hη
  obtain ⟨C⟩ := ExtendedSpinSurface.nonempty_channel hone hmul hdual hJ
    (ExtendedSpinSurface.isDecomposed_tau hr hθ hF)
    (ExtendedSpinSurface.tau_closedTrace_lieTorus_sub hr)
  refine (exists_theory_of_channel C
    (Canon.SpinTQFT.model fun S => ExtendedSpinSurface.exists_evaluation_of_hasBentDual (hdual S))
    (2 * eta (2 * (k + 2)) A)
    fun M _ _ _ _ _ _ o p₀ σ X z hX hz => ?_).imp fun T hT =>
      ⟨2 * eta (2 * (k + 2)) A, mul_ne_zero two_ne_zero
        (eta_eq_so3Eta _ A ▸ Canon.LinkDiagram.eta_ne_zero ha hp), hT⟩
  have : ConnectedSpace X.toLinked.bordism.carrier := hX.choose
  refine (congrArg τ ?_).trans
    ((ExtendedSpinSurface.tau_homMk_of_connectedSpace hr (W := X.toLinked)
      (hX.isSpinThetaValue hz).2).trans (by ring))
  exact (Category.id_comp _).trans (Category.comp_id _)

end WRT

end
