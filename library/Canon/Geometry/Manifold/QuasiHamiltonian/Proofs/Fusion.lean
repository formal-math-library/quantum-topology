import Canon.Geometry.Manifold.QuasiHamiltonian.Statements
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusionProductSpace

/-!
# Proof of the fusion theorem

Both parts are the lemmas `LieGroup.isQuasiHamiltonian_internalFusion` and
`LieGroup.isQuasiHamiltonian_fusionProduct`.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable [T2Space G] [CompactSpace G]

omit [T2Space G] [CompactSpace G] in
/-- The fusion product of two quasi-Hamiltonian spaces, with its two-form and the product of the
moment maps, is quasi-Hamiltonian. -/
theorem isQuasiHamiltonian_pairFusionForm {m : OrthogonalStructure I G}
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {F₁ K₁ F₂ K₂ : Type w} {M₁ M₂ : Type v}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace K₁]
    {J₁ : ModelWithCorners ℝ F₁ K₁} [TopologicalSpace M₁] [ChartedSpace K₁ M₁]
    [IsManifold J₁ ∞ M₁] [MulAction G M₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace K₂]
    {J₂ : ModelWithCorners ℝ F₂ K₂} [TopologicalSpace M₂] [ChartedSpace K₂ M₂]
    [IsManifold J₂ ∞ M₂] [MulAction G M₂]
    {σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ₁ : M₁ → G}
    {σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ₂ : M₂ → G}
    (h₁ : IsQuasiHamiltonian J₁ m σ₁ Ψ₁) (h₂ : IsQuasiHamiltonian J₂ m σ₂ Ψ₂) :
    IsQuasiHamiltonian (J₁.prod J₂) m (m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂)
      fun p : M₁ × M₂ => Ψ₁ p.1 * Ψ₂ p.2 :=
  isQuasiHamiltonian_fusionProduct m hm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂ h₁ h₂

set_option linter.unusedSectionVars false in
/-- **Fusion of quasi-Hamiltonian spaces.**

Route: `d(g₁^*θ, g₂^*θ̄)` is `LieGroup.extDeriv_wedgeOne_pullback` (the multiplicative identity
for `χ`); the moment map condition is `QuasiHamiltonian.fusion_moment`. The kernel: the published
argument is carried out in `QuasiHamiltonian.fusion_disjoint`, which shows that no kernel vector
is killed by the derivative of the moment map, and `QuasiHamiltonian.ker_iff_of_disjoint` turns
this into the description of the kernel. The product of two spaces is fused directly, without an
auxiliary trivial group. -/
theorem isQuasiHamiltonian_fusion_proved {E' H' G' : Type u} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace G'] [ChartedSpace H' G']
    [Group G'] [LieGroup I' ∞ G'] [T2Space G'] [CompactSpace G']
    (m : OrthogonalStructure I G) (_hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (m' : OrthogonalStructure I' G') (_hm' : ∀ X, X ≠ 0 → 0 < m'.form X X) :
    (∀ {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M]
      [IsManifold J ∞ M] [MulAction (G × G × G') M]
      (σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) (Φ₁ Φ₂ : M → G) (Φ₃ : M → G'),
      IsQuasiHamiltonian J (m.prod (m.prod m')) σ (fun x => (Φ₁ x, Φ₂ x, Φ₃ x)) →
      letI : MulAction (G × G') M := MulAction.compHom M
        ((MonoidHom.fst G G').prod ((MonoidHom.fst G G').prod (MonoidHom.snd G G')))
      IsQuasiHamiltonian J (m.prod m') (m.fusionForm J σ Φ₁ Φ₂)
        (fun x => (Φ₁ x * Φ₂ x, Φ₃ x))) ∧
    ∀ {F₁ K₁ F₂ K₂ : Type w} {M₁ M₂ : Type v}
      [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
      [TopologicalSpace K₁] (J₁ : ModelWithCorners ℝ F₁ K₁) [TopologicalSpace M₁]
      [ChartedSpace K₁ M₁] [IsManifold J₁ ∞ M₁] [MulAction G M₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
      [TopologicalSpace K₂] (J₂ : ModelWithCorners ℝ F₂ K₂) [TopologicalSpace M₂]
      [ChartedSpace K₂ M₂] [IsManifold J₂ ∞ M₂] [MulAction G M₂]
      (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₁ : M₁ → G)
      (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₂ : M₂ → G),
      IsQuasiHamiltonian J₁ m σ₁ Ψ₁ → IsQuasiHamiltonian J₂ m σ₂ Ψ₂ →
      IsQuasiHamiltonian (J₁.prod J₂) m
        (m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂)
        (fun p : M₁ × M₂ => Ψ₁ p.1 * Ψ₂ p.2) :=
  by
  constructor
  · intro F K M _ _ _ _ J _ _ _ _ σ Φ₁ Φ₂ Φ₃ h
    exact isQuasiHamiltonian_internalFusion m _hm m' _hm' J σ Φ₁ Φ₂ Φ₃ h
  · intro F₁ K₁ F₂ K₂ M₁ M₂ _ _ _ _ J₁ _ _ _ _ _ _ _ _ J₂ _ _ _ _ σ₁ Ψ₁ σ₂ Ψ₂ h₁ h₂
    exact isQuasiHamiltonian_pairFusionForm _hm h₁ h₂

end LieGroup

end
