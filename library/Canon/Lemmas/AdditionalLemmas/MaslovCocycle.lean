/-
The Maslov cocycle of a lagrangian and Meyer's signature.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.MeyerMaslov
import Canon.Topology.MappingClassGroup.MeyerCocycle

/-!
# The Maslov cocycle of a lagrangian and Meyer's signature

Let `ω` be a nondegenerate alternating form on a real space `V` of finite dimension, `L` a
Lagrangian subspace and `A`, `B` isometries.  The Maslov cocycle `c(A, B) = σ((A B) L, A L, L)` and
the signature `τ(A, B)` of Meyer's form are two-cocycles on the isometries.  Their sum is a
coboundary, that of the index of `L × L`, the graph of `A` and the diagonal in `V × V`
(`FloerTheory.AbsoluteGrading.meyerFormSig_add_maslovIndexB`).

## Main results

* `AdditionalLemmas.wallIndex_eq_maslovIndexB`: Wall's index is a Maslov index.
* `AdditionalLemmas.maslovCocycle_add_meyerFormSig`: the sum of the two cocycles is a coboundary.
-/

open QuadraticMap LinearMap.BilinForm FloerTheory.AbsoluteGrading

noncomputable section

namespace AdditionalLemmas

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}

/-- Wall's index of three subspaces, the first of them isotropic, is the Maslov index with the first
two exchanged. -/
theorem wallIndex_eq_maslovIndexB {A : Submodule ℝ V} (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (B C : Submodule ℝ V) : ω.wallIndex A B C = ω.maslovIndexB B A C := by
  let P : Submodule ℝ (A × B) := C.comap (A.subtype.coprod B.subtype)
  have hmem : ∀ x : V × V, x ∈ maslovDomain B A C ↔ x.1 ∈ B ∧ x.2 ∈ A ∧ x.1 + x.2 ∈ C :=
    fun x => by simp [maslovDomain, and_assoc]
  let e : P ≃ₗ[ℝ] maslovDomain B A C :=
    { toFun := fun p => ⟨((p : A × B).2, (p : A × B).1), (hmem _).2 ⟨(p : A × B).2.2,
        (p : A × B).1.2, by
          have h : ((p : A × B).1 : V) + (p : A × B).2 ∈ C := p.2
          rwa [add_comm]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨(⟨x.1.2, ((hmem _).1 x.2).2.1⟩, ⟨x.1.1, ((hmem _).1 x.2).1⟩), by
        show x.1.2 + x.1.1 ∈ C
        rw [add_comm]
        exact ((hmem _).1 x.2).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : Equivalent (LinearMap.BilinMap.toQuadraticMap
      (ω.compl₁₂ (A.subtype ∘ₗ LinearMap.fst ℝ A B ∘ₗ P.subtype)
        (B.subtype ∘ₗ LinearMap.snd ℝ A B ∘ₗ P.subtype))) (maslovForm ω B A C) :=
    ⟨{ toLinearEquiv := e
       map_app' := fun p => by
        show ω ((p : A × B).1 : V) (((p : A × B).2 : V) + (p : A × B).1) = ω _ _
        rw [map_add, hA _ (p : A × B).1.2 _ (p : A × B).1.2, add_zero]
        rfl }⟩
  rw [maslovIndexB, ← he.sigPos_eq, ← he.sigNeg_eq]
  rfl

/-- **The Maslov cocycle of a lagrangian and Meyer's signature stand for opposite classes**: for
isometries `A`, `B` of a nondegenerate alternating form on a space of finite dimension their sum is
the coboundary `m(A) + m(B) - m(A B)` of the index `m` of graphs. -/
theorem maslovCocycle_add_meyerFormSig [FiniteDimensional ℝ V] (hω : ω.IsAlt)
    (hn : ω.Nondegenerate) {L : Submodule ℝ V} (hL : ω.IsLagrangianB L) {A B : V ≃ₗ[ℝ] V}
    (hA : ∀ a b, ω (A a) (A b) = ω a b) (hB : ∀ a b, ω (B a) (B b) = ω a b) :
    maslovCocycle ω L A.toLinearMap B.toLinearMap + meyerFormSig ω A B =
      graphDefect ω L A + graphDefect ω L B - graphDefect ω L (A * B) := by
  have hAB := isLagrangianB_map (apply_mul_mul hA hB) hL
  rw [← meyerFormSig_add_maslovIndexB hω hn hL hA hB, add_comm, add_right_inj,
    ← maslovIndexB_rotate hω hL (isLagrangianB_map hA hL) hAB, ← wallIndex_eq_maslovIndexB hAB.1]
  rfl

end AdditionalLemmas
