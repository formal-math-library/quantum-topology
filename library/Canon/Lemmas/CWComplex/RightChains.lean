/-
The twisted cellular chain complex with the group acting on the right of the chains.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.Algebra.ExtendScalars

/-!
# Twisted chains from a right action on the chains

Friedl and Vidussi let a group `G` act on the right of the chains of a covering through inverses,
`σ · g = g⁻¹ σ`, and tensor them over `ℤ[G]` with a representation `α` of `G`.  For `α` of rank one
this is the complex `F ⊗_φ C_*(E)` with `φ(g) = α(g⁻¹)`: it has the universal property of their
tensor product.

## Main results

* `Topology.CWComplex.existsUnique_lift_of_right_action`
-/

universe u v w

/-- The tensor product over `ℤ[G]` of a left module `M`, made a right module by `m · g = g⁻¹ m`,
with a field on which `g` acts by `α g`, is `F ⊗_φ M` with `φ(g) = α(g⁻¹)`. -/
theorem ExtendScalars.existsUnique_lift_of_right_action {G : Type w} [Group G] {F : Type v}
    [Field F] {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] {α : G →* F}
    {φ : MonoidAlgebra ℤ G →+* F} (hφ : ∀ g, φ (.of ℤ G g) = α g⁻¹) {V : Type*} [AddCommGroup V]
    [Module F V] (b : M →+ F →ₗ[F] V)
    (hb : ∀ m g a, b (MonoidAlgebra.of ℤ G g⁻¹ • m) a = b m (α g * a)) :
    ∃! L : ExtendScalars φ M →ₗ[F] V, ∀ m a, L (a • mk φ m) = b m a := by
  have h1 : ∀ m a, b m a = a • b m 1 := fun m a => by rw [← map_smul, smul_eq_mul, mul_one]
  have h : ∀ (s : MonoidAlgebra ℤ G) m, b (s • m) 1 = φ s • b m 1 := fun s m => by
    induction s using MonoidAlgebra.induction_on with
    | of g => rw [← inv_inv g, hb, mul_one, hφ, inv_inv, h1]
    | add s t hs ht =>
      rw [add_smul, _root_.map_add, LinearMap.add_apply, hs, ht, _root_.map_add, add_smul]
    | smul r s hs => rw [smul_assoc, map_zsmul, LinearMap.smul_apply, hs, map_zsmul, smul_assoc]
  let f : M →+ V := ⟨⟨fun m => b m 1, by simp⟩, by simp⟩
  refine ⟨lift φ f h, fun m a => ?_, fun L hL => hom_ext φ fun m => ?_⟩
  · rw [map_smul, lift_mk, h1]
    rfl
  · rw [lift_mk, ← one_smul F (mk φ m), hL]
    rfl

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  {F : Type v} [Field F]

/-- **The complex of Friedl and Vidussi**: with `φ(g) = α(g⁻¹)` the vector space `F ⊗_φ C_n(E)` is
the tensor product of the right module `C_n(E)`, on which `g` acts by `σ · g = g⁻¹ σ`, with `F`, on
which `g` acts by `α g`. -/
theorem existsUnique_lift_of_right_action (hp : IsQuotientCoveringMap p G) {α : G →* F}
    {φ : MonoidAlgebra ℤ G →+* F} (hφ : ∀ g, φ (.of ℤ G g) = α g⁻¹) {V : Type*} [AddCommGroup V]
    [Module F V] {n : ℕ} (b : (coveringCellularChainComplex hp).X n →+ F →ₗ[F] V)
    (hb : ∀ σ g a, b (MonoidAlgebra.of ℤ G g⁻¹ • σ) a = b σ (α g * a)) :
    ∃! L : (twistedCellularChainComplex hp φ).X n →ₗ[F] V,
      ∀ σ a, L (a • ExtendScalars.mk φ σ) = b σ a :=
  ExtendScalars.existsUnique_lift_of_right_action hφ b hb

end Topology.CWComplex
