/-
The theorems of Alekseev, Malkin and Meinrenken on quasi-Hamiltonian spaces.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Geometry.Manifold.QuasiHamiltonian.Constructions
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Geometry.Manifold.QuotientManifold
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.TwoFormPullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Quasi-Hamiltonian spaces: the main theorems

* `LieGroup.isQuasiHamiltonian_fusion`: fusion.
* `LieGroup.quasiHamiltonian_symplectic_reduction`: reduction.
* `LieGroup.isQuasiHamiltonian_double_and_conjugacyClass`: the basic examples.
-/

open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

/-- **Fusion of quasi-Hamiltonian spaces.** If `(M, σ, (Φ₁, Φ₂, Φ₃))` is a quasi-Hamiltonian
`G × G × G'`-space, then, for the diagonal action of `G × G'`, the form
`σ + (1/2) (Φ₁^*θ, Φ₂^*θ̄)` and the map `(Φ₁Φ₂, Φ₃)` make `M` a quasi-Hamiltonian `G × G'`-space.
In particular the product of two quasi-Hamiltonian `G`-spaces, with the diagonal action and the
pointwise product of the moment maps, is a quasi-Hamiltonian `G`-space.

Catalogue: qt-thm-w-fusion-of-quasi-hamiltonian-spaces-alekseevmalki
First proved or stated (we believe): Alekseev–Malkin–Meinrenken (1998), Lie group valued moment maps.
See more: amm-lie-group-valued p.12
Convention: generating fields are velocities of `exp (t ξ) • x`; inner products on products are orthogonal sums. -/
theorem isQuasiHamiltonian_fusion {E' H' G' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [I'.Boundaryless] [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    [T2Space G'] [CompactSpace G']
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
        (fun p : M₁ × M₂ => Ψ₁ p.1 * Ψ₂ p.2) := sorry

/-- **Symplectic reduction of quasi-Hamiltonian spaces.** Let `σ` or `-σ` make `M`, with `Φ` as
moment map, a quasi-Hamiltonian `G`-space. If `μ` is a regular value of `Φ` and its centraliser acts
freely on `Z = Φ⁻¹(μ)`, then `Z` is a closed submanifold, `Z / G_μ` is a quotient manifold of `Z`,
and exactly one two-form on it pulls back to the restriction of `σ` to `Z`; this form is symplectic.
The inclusion of `Z` in the preimage of the conjugacy class of `μ` induces a homeomorphism of
`Z / G_μ` with the quotient of that preimage by `G`, which thereby is the same symplectic manifold.
For `μ = 1` the centraliser is `G` and the class is `{1}`.

Catalogue: qt-thm-w-symplectic-reduction-of-quasi-hamiltonian-g-spac
First proved or stated (we believe): Alekseev–Malkin–Meinrenken (1998), Lie group valued moment maps.
See more: amm-lie-group-valued p.10
Convention: generating fields are velocities of `exp (t ξ) • x`, the source's `v^r - v^l`; a form `σ` that satisfies the conditions with the velocities of `exp (-t ξ) • x` is covered as well: invariance then gives `Φ^*χ = 0`, hence `dσ = 0`, and `-σ` satisfies them with those of `exp (t ξ) • x`. -/
theorem quasiHamiltonian_symplectic_reduction
    (m : OrthogonalStructure I G) (_hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    (_h : IsQuasiHamiltonian J m σ Φ ∨ IsQuasiHamiltonian J m (-σ) Φ) (μ : G)
    (_hreg : Manifold.IsRegularValueOn J I Φ μ Set.univ)
    (_hfree : ∀ (g : G) (x : M), g * μ = μ * g → Φ x = μ → g • x = x → g = 1) :
    IsClosed {x : M | Φ x = μ} ∧ T2Space (reducedSpace Φ μ) ∧
    SecondCountableTopology (reducedSpace Φ μ) ∧
    (∃ (k n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) {x : M // Φ x = μ})
      (_ : IsManifold (𝓡 k) ∞ {x : M // Φ x = μ})
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (reducedSpace Φ μ))
      (_ : IsManifold (𝓡 n) ∞ (reducedSpace Φ μ)),
      let π : {x : M // Φ x = μ} → reducedSpace Φ μ := Quotient.mk _
      Manifold.IsEmbeddedSubmanifold (𝓡 k) J (Subtype.val : {x : M // Φ x = μ} → M) ∧
      Manifold.IsQuotientManifold (𝓡 k) (𝓡 n) π ∧
      ∃ τ : SymplecticForm (𝓡 n) (reducedSpace Φ μ),
        Manifold.pullbackTwoForm (𝓡 k) (𝓡 n) π τ.toFun =
          Manifold.pullbackTwoForm (𝓡 k) J Subtype.val σ ∧
        (∀ τ' : (q : reducedSpace Φ μ) → TangentSpace (𝓡 n) q [⋀^Fin 2]→L[ℝ] ℝ,
          Manifold.pullbackTwoForm (𝓡 k) (𝓡 n) π τ' =
            Manifold.pullbackTwoForm (𝓡 k) J Subtype.val σ →
          τ' = τ.toFun) ∧
        ∃ (e : reducedSpace Φ μ ≃ₜ classReducedSpace Φ μ)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (classReducedSpace Φ μ))
          (_ : IsManifold (𝓡 n) ∞ (classReducedSpace Φ μ)),
          (∀ z : {x : M // Φ x = μ}, e (π z) =
            Quotient.mk _ ⟨z.1, z.2.symm ▸ IsConj.refl μ⟩) ∧
          ContMDiff (𝓡 n) (𝓡 n) ∞ e ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm ∧
          ∃ τC : SymplecticForm (𝓡 n) (classReducedSpace Φ μ),
            Manifold.pullbackTwoForm (𝓡 n) (𝓡 n) e τC.toFun = τ.toFun) ∧
    (μ = 1 → Subgroup.centralizer ({μ} : Set G) = ⊤ ∧ conjugatesOf μ = {1}) := sorry

/-- **The double and the conjugacy classes are quasi-Hamiltonian.** Some two-form makes `G × G`,
with simultaneous conjugation and the commutator `a b a⁻¹ b⁻¹` as moment map, a quasi-Hamiltonian
`G`-space. Every conjugacy class is an embedded submanifold whose tangent spaces are spanned by
the generating fields of conjugation; exactly one two-form on it is its conjugacy class form, with
the values `(1/2) ((Ad c ξ, η) - (Ad c η, ξ))` on them, and it makes the class a quasi-Hamiltonian
`G`-space with the inclusion as moment map.

Catalogue: qt-thm-w-conjugacy-classes-and-the-double-d-g-are-quasi-h
First proved or stated (we believe): Alekseev–Malkin–Meinrenken (1998), Lie group valued moment maps.
See more: amm-lie-group-valued p.5
Convention: generating fields are velocities of `exp (t ξ) • x`. -/
theorem isQuasiHamiltonian_double_and_conjugacyClass
    (m : OrthogonalStructure I G) (_hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    (letI : MulAction G (G × G) := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
      ∃ σ : (p : G × G) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ,
        IsQuasiHamiltonian (I.prod I) m σ (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)) ∧
    ∀ c : G,
      letI : MulAction G (MulAction.orbit (ConjAct G) c) :=
        MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
      ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MulAction.orbit (ConjAct G) c))
        (_ : IsManifold (𝓡 n) ∞ (MulAction.orbit (ConjAct G) c)),
        Manifold.IsEmbeddedSubmanifold (𝓡 n) I
          (Subtype.val : MulAction.orbit (ConjAct G) c → G) ∧
        (∀ p : MulAction.orbit (ConjAct G) c,
          Function.Surjective fun ξ : GroupLieAlgebra I G =>
            generatingVectorField I (𝓡 n) ξ p) ∧
        ∃ σ : (p : MulAction.orbit (ConjAct G) c) → TangentSpace (𝓡 n) p [⋀^Fin 2]→L[ℝ] ℝ,
          m.IsConjugacyClassForm (𝓡 n) Subtype.val σ ∧
          (∀ σ', m.IsConjugacyClassForm (𝓡 n) Subtype.val σ' → σ' = σ) ∧
          IsQuasiHamiltonian (𝓡 n) m σ Subtype.val := sorry

end LieGroup
