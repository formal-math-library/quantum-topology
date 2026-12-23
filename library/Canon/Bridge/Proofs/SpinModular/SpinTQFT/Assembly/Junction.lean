/-
Connected spin surfaces are trace objects.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Flips
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.JunctionCoevaluation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.JunctionSpan
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.TraceObject
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction.Proofs

/-!
# Connected spin surfaces are trace objects

The field theory of `θ_p` has a bijective tensor, so fillings side by side span the plain space of
two surfaces, and the plain coevaluation is a combination of them.  With the forward formula the
junction relation makes every connected spin surface with a coevaluation of a bent product a trace
object of the spin values.

## Main results

* `Canon.bhmvSpace.joinSpan_eq_top_of_isThetaValue`
* `BordismB.ExtendedSpinSurface.isTraceObject_of_coevaluation`
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.bhmvSpace

/-- **Fillings side by side span**, for the values of `θ_p`. -/
theorem joinSpan_eq_top_of_isThetaValue {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) (P Q : ExtendedSurface) :
    joinSpan θ P Q = ⊤ := by
  obtain ⟨-, ⟨F, -, -, -, hjoin, -⟩, -⟩ := (exists_bhmv_tqft_proved p hp a ha).2 θ hθ
  let M := (joinSpan θ P Q).comap (F.tensor P Q).toLinearMap
  suffices h : ∀ x y, x ⊗ₜ[ℂ] y ∈ M by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    obtain ⟨z, rfl⟩ := (F.tensor P Q).surjective v
    show z ∈ M
    induction z using TensorProduct.induction_on with
    | zero => exact M.zero_mem
    | add x y hx hy => exact M.add_mem hx hy
    | tmul x y => exact h x y
  intro x y
  refine induction_vector (p := fun x => x ⊗ₜ[ℂ] y ∈ M) x (fun x => ?_)
    (by rw [TensorProduct.zero_tmul]; exact M.zero_mem)
    (fun b c hb hc => by rw [TensorProduct.add_tmul]; exact M.add_mem hb hc)
    fun k b hb => by rw [← TensorProduct.smul_tmul']; exact M.smul_mem k hb
  refine induction_vector (p := fun y => vector θ x ⊗ₜ[ℂ] y ∈ M) y (fun y => ?_)
    (by rw [TensorProduct.tmul_zero]; exact M.zero_mem)
    (fun b c hb hc => by rw [TensorProduct.tmul_add]; exact M.add_mem hb hc)
    fun k b hb => by rw [TensorProduct.tmul_smul]; exact M.smul_mem k hb
  show F.tensor P Q (vector θ x ⊗ₜ vector θ y) ∈ joinSpan θ P Q
  rw [hjoin]
  exact Submodule.subset_span ⟨(x, y), rfl⟩

/-- The values of `θ_p` agree on equivalent linked bordisms. -/
theorem thetaValue_eq_of_isEquivalent {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty} (h : W.IsEquivalent W') :
    θ W = θ W' :=
  ((exists_bhmv_tqft_proved p hp a ha).1 W').unique ((hθ W).of_isEquivalent h) (hθ W')

end Canon.bhmvSpace

namespace BordismB.ExtendedSpinSurface

open Canon (SpinLinkedBordism LinkedBordism)
open Canon.SpinTQFT

variable {τ : (𝟙_ ExtendedSpinSurface ⟶ 𝟙_ ExtendedSpinSurface) → ℂ}
  {Z : SpinLinkedBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty → ℂ}

/-- **A connected spin surface is a trace object**, if closed linked bordisms have the forward
formula for the values of `θ_p` and the coevaluation of the surface is that of a bent product. -/
theorem isTraceObject_of_coevaluation (hone : τ (𝟙 _) = 1)
    (hmul : ∀ f g, τ (f ≫ g) = τ f * τ g) (hZ : ∀ M N, M.IsEquivalent N → Z M = Z N)
    (hτ : ∀ W, τ (homMk W) = Z W) {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {θ : LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) (P : Polynomial ℂ)
    (hF : ∀ W : LinkedBordism ExtendedSpinSurface.empty.toExtendedSurface.toOther
        ExtendedSpinSurface.empty.toExtendedSurface.toOther,
      W.HasForwardFormula hZ (fun V => θ V.withEmptySource.withEmptyTarget) P)
    (S : ExtendedSpinSurface) [ConnectedSpace S.toExtendedSurface.surface.carrier]
    {q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation}
    (h : IsBentProduct S.spin q) [ExactPairing S S.reverse]
    (hη : η_ S S.reverse = homMk (ExtendedSpinBordism.coevaluation h).toLinked) :
    IsTraceObject τ flips S := by
  have := ExtendedSpinBordism.connectedSpace_toLinked_coevaluation h
  have : ConnectedSpace S.reverse.toExtendedSurface.surface.carrier :=
    (inferInstance : ConnectedSpace S.toExtendedSurface.surface.carrier)
  refine isTraceObject_of_mem_span hone hmul S S.reverse ?_
  rw [hη]
  exact vector_add_map_flip_mem_span hZ hτ (ExtendedSpinBordism.coevaluation h).toLinked
    (ExtendedSpinBordism.exists_eq_gauge_of_comap_inl_coevaluation h) _ P hF
    (LinkedBordism.exists_forall_eq_sum_sideOver
      (fun e => Canon.bhmvSpace.thetaValue_eq_of_isEquivalent hp ha hθ e)
      (Canon.bhmvSpace.joinSpan_eq_top_of_isThetaValue hp ha hθ _ _) _) (flips.app S) rfl

end BordismB.ExtendedSpinSurface

end
