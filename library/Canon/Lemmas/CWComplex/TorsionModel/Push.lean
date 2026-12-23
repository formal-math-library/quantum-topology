/-
Lemmas only: torsions of coverings pushed along maps of coverings.
-/
import Canon.Lemmas.CWComplex.CoveringBaseChange
import Canon.Lemmas.CWComplex.SingularComparison
import Canon.Lemmas.CWComplex.TorsionModel
import Canon.Lemmas.Torsion.ExtendScalarsComp

/-!
# Functoriality of the torsion of a covering

A based model of the chains of a covering `E` of `A` gives by extension of scalars one of every
covering `F` of `A` under `E`.  A covering of a finite CW complex has a based model, its
cellular chains.

## Main results

* `Topology.RelCWComplex.IsModelTorsion.push`: along an equivariant map of coverings.
* `Topology.RelCWComplex.IsModelTorsion.of_homeomorph`: along equivariant homeomorphisms.
* `Topology.RelCWComplex.exists_isModelTorsion_of_cwComplex`: existence.
-/

open CategoryTheory Set Topology ChainComplex

universe u

namespace Topology.RelCWComplex

variable {F G : Type u} [TopologicalSpace F] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {K : Type u} [Field K] {φ : MonoidAlgebra ℤ G →+* K}

namespace IsModelTorsion

variable {A E π : Type u} [TopologicalSpace A] [TopologicalSpace E] [CommGroup π] [MulAction π E]
  [ContinuousConstSMul π E] {p : E → A} {q : F → A}

/-- **Along an equivariant map of coverings** the torsion is that of the covering above. -/
theorem push (hp : IsQuotientCoveringMap p π) (hq : IsQuotientCoveringMap q G) (θ : π →* G)
    (L : C(E, F)) (hL : ∀ x, q (L x) = p x) (hθ : ∀ (g : π) (x : E), L (g • x) = θ g • L x)
    {τ : K} (h : IsModelTorsion E (φ.comp (MonoidAlgebra.mapDomainRingHom ℤ θ)) τ) :
    IsModelTorsion F φ τ := by
  obtain ⟨P, N, b, g, ε, hi, hs, ⟨m, hm⟩, rfl⟩ := h
  obtain ⟨g', hi', hs'⟩ := exists_quasiIso_extendScalars hp hq θ L hL hθ b hi hs
    (g := 𝟙 _) (injectiveOnHomology_of_bijective fun _ => Function.bijective_id)
    (surjectiveOnHomology_of_bijective fun _ => Function.bijective_id)
  refine ⟨_, N, fun n => ExtendScalars.basis _ (b n), g', ε, hi', hs', ⟨m, hm⟩, ?_⟩
  congr 1
  exact ExtendScalars.acyclicTorsion_complex_comp (MonoidAlgebra.mapDomainRingHom ℤ θ) φ P
    (fun n => ExtendScalars.basis _ (b n)) (fun n => ExtendScalars.basis _ (b n))
    (fun n j => b n j) (fun n j => ExtendScalars.basis_apply _ (b n) j)
    (fun n j => ExtendScalars.basis_apply _ (b n) j) m hm

/-- An equivariant homeomorphism carries torsions to torsions. -/
theorem of_homeomorph {F' : Type u} [TopologicalSpace F'] [MulAction G F']
    [ContinuousConstSMul G F'] (e : F ≃ₜ F') (he : ∀ (g : G) x, e (g • x) = g • e x) {τ : K}
    (h : IsModelTorsion F φ τ) : IsModelTorsion F' φ τ := by
  obtain ⟨P, N, b, g, ε, hi, hs, hm, hτ⟩ := h
  obtain ⟨g', hi', hs'⟩ := exists_model_of_homeomorph e he hi hs
  exact ⟨P, N, b, g', ε, hi', hs', hm, hτ⟩

end IsModelTorsion

/-- **A covering of a finite CW complex has a torsion**, that of its cellular chains. -/
theorem exists_isModelTorsion_of_cwComplex {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)] {q : F → X}
    (hq : IsQuotientCoveringMap q G) (φ : MonoidAlgebra ℤ G →+* K) :
    ∃ τ, IsModelTorsion F φ τ := by
  obtain ⟨fam⟩ := CWComplex.FundamentalFamily.nonempty_iff.2 ⟨hq.isCoveringMap, hq.surjective⟩
  obtain ⟨g, hgi, hgs⟩ := exists_chainMap_equivariantSingularComplex ℤ hq fam
  choose B _ using fun i => exists_basis_equivariantCellularComplex ℤ hq fam i
  have hfin : ∀ i, _root_.Finite (cell (Set.univ : Set X) i) :=
    fun i => FiniteType.finite_cell i
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  refine ⟨_, _, _, fun i => (B i).reindex (Finite.equivFin _), g, 1, hgi, hgs, ⟨M, fun i hi => ?_⟩,
    rfl⟩
  have := hM i hi.le
  exact Nat.card_of_isEmpty

end Topology.RelCWComplex
