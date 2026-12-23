/-
The classical moment map of a Frobenius Poisson order on the moduli algebra.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Injective
import Canon.Skein.PoissonOrder.Frobenius

/-!
# The classical moment map of the moduli algebra

Let `A` be the moduli algebra of the surface of genus `g` with one disk removed.  The quantum
Frobenius makes the functions on `G ^ (2 g)` a central subalgebra of `A`, and those on `G` a
subalgebra of `O_q(G)`.  The classical moment map of a weakly Hamiltonian Frobenius Poisson order
on `A` is the restriction of the quantum moment map to these subalgebras.  So it does not depend on
the Poisson structure, and it is the product of the commutators.

## Main results

* `ChainFactorization.IsFrobeniusMap.eq_momentMap_iff`: the product of the commutators is the
  restriction of the quantum moment map of the boundary.
* `FrobeniusPoissonOrder.WeaklyHamiltonian.classical_eq_momentMap`: it is the classical moment map.
-/

open TensorProduct QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model

noncomputable section

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  (hq : G.IsFrobeniusOrder q) (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)

include hD

namespace ChainFactorization.IsFrobeniusMap

variable {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
  (hFr : IsFrobeniusMap D g Fr)

include hFr

/-- The quantum Frobenius takes the image of a coefficient of `V` under the product of the
commutators to the entry of the boundary matrix on the pull-back of `V`. -/
theorem map_momentMap_coeff (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) :
    Fr (momentMap (ClassicalFunctions G) g (ClassicalFunctions.coeff V v φ)) =
      entriesOf (momentMatrix D g (pullFree hq V)) (φ ∘ₗ LinearMap.applyₗ v) := by
  refine Eq.trans (Eq.symm ?_) (congrArg (fun X => entriesOf X (φ ∘ₗ LinearMap.applyₗ v))
    (map_momentMap hq V hFr hD))
  refine (entriesOf_map _ _ _).trans (congrArg Fr ?_)
  exact (entriesOf_map _ _ _).trans (congrArg _ (entriesOf_coeffMatrix_applyₗ V v φ))

/-- **The product of the commutators is the restriction of the quantum moment map.** Let `Fr` be the
quantum Frobenius from the functions on `G ^ (2 g)` to the moduli algebra.  An algebra map `μ` from
`O(G)` to `O(G ^ (2 g))` is the product of the commutators exactly when `Fr ∘ μ` is the restriction
to `O(G)` of the quantum moment map of the boundary (the square of Definition 3.18 of
Ganev–Jordan–Safronov): the coefficient `φ (x v)` of a representation `V` of `G` goes to the entry
at `(v, φ)` of the boundary matrix on the pull-back of `V`. -/
theorem eq_momentMap_iff {μ : ClassicalFunctions G →ₐ[ℂ] FramedRing (ClassicalFunctions G) g} :
    μ = momentMap (ClassicalFunctions G) g ↔
      ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
        Fr (μ (ClassicalFunctions.coeff V v φ)) =
          entriesOf (momentMatrix D g (pullFree hq V)) (φ ∘ₗ LinearMap.applyₗ v) := by
  refine ⟨fun h V _ v φ => h ▸ map_momentMap_coeff hq hD hFr V v φ, fun h => ?_⟩
  obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
  refine AlgHom.toLinearMap_injective (b.ext fun i => injective_of_isFrobeniusMap hFr ?_)
  obtain ⟨V, hV, v, φ, hi⟩ := hb i
  rw [hi]
  exact (h V v φ).trans (map_momentMap_coeff hq hD hFr V v φ).symm

end ChainFactorization.IsFrobeniusMap

/-- **The classical moment map is the product of the commutators** (Proposition 4.4 of
Ganev–Jordan–Safronov).  Let the moduli algebra of the surface of genus `g` with one disk removed,
with a Poisson structure on `O(G ^ (2 g))`, be a weakly Hamiltonian Frobenius Poisson order `W`.
Suppose that its central embedding is the quantum Frobenius and that its quantum moment map is that
of the boundary: on `O(G)`, which `incl` embeds into the algebra `O'` of `O_q(G)`, it has the
entries of the boundary matrices on pull-backs as values.  Then the classical moment map of `W` is
the product of the commutators. -/
theorem FrobeniusPoissonOrder.WeaklyHamiltonian.classical_eq_momentMap
    {O' : Type*} [Ring O'] [Algebra ℂ O']
    {δ : G.envelopingAlgebra ℂ →ₗ[ℂ] G.envelopingAlgebra ℂ ⊗[ℂ] G.envelopingAlgebra ℂ}
    {P : PoissonAlgebra ℂ (FramedRing (ClassicalFunctions G) g)}
    {O : FrobeniusPoissonOrder (G.quantumFrobenius q :
      RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ) δ P (moduliAlgebra.action D g)}
    {S : HopfAlgebra.MomentMapSetup ℂ (RestrictedUq G.latticeDatum ℂ q) O'}
    {incl : ClassicalFunctions G →ₐ[ℂ] O'}
    {MG : Bialgebra.ModuleAlgebra ℂ (G.envelopingAlgebra ℂ) (ClassicalFunctions G)}
    {dr : ClassicalFunctions G →ₗ[ℂ] ClassicalFunctions G ⊗[ℂ] G.envelopingAlgebra ℂ}
    (W : O.WeaklyHamiltonian S incl MG dr) (hO : IsFrobeniusMap D g O.toAlgHom)
    (hW : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
      W.toAlgHom (incl (ClassicalFunctions.coeff V v φ)) =
        entriesOf (momentMatrix D g (IsFrobeniusMap.pullFree hq V)) (φ ∘ₗ LinearMap.applyₗ v)) :
    W.classical = momentMap (ClassicalFunctions G) g :=
  (IsFrobeniusMap.eq_momentMap_iff hq hD hO).2 fun V _ v φ =>
    (W.toAlgHom_incl _).symm.trans (hW V v φ)

end
