/-
The link homology of the equivariant Frobenius system by tensor powers of its algebra.
-/
import Canon.Lemmas.Checks.Khovanov.GradedCube
import Canon.Lemmas.FurtherTheory.FibreIntegration.SystemComparison

/-!
# The cube of the equivariant Frobenius system

The rings `R_G = H^*(BU(2); ℤ)` and `A_G = H^*_{U(2)}(ℂP^1; ℤ)` are a Frobenius system, and
Khovanov's construction gives a link homology: the homology of the total complex of the cube of
tensor powers of `A_G` over `R_G`, with the product and the comultiplication of `A_G` on its edges.
The library computes it from a presentation of `A_G` by a generator and a quadratic equation.  The
two agree, and so do the quantum degrees, which come from the degrees of cohomology classes.

## Main definitions

* `Checks.TensorCube.lineGrading`: the cohomological degree on `A_G`.

## Main results

* `Checks.TensorCube.exists_equivariantBasis`: a homogeneous basis of `A_G` over `R_G`.
* `Checks.TensorCube.exists_equivariantHomologyEquiv`: the link homology with its degrees is that of
  the cube of tensor powers.
-/

open Diagram KhovanovB TensorProduct DirectSum Module CategoryTheory AlgebraicTopology MulAction
open scoped LinearAlgebra.Projectivization QuadraticAlgebra

noncomputable section

namespace Checks.TensorCube

/-- The comultiplication of the equivariant Frobenius system. -/
abbrev equivariantComul : EquivariantFrobeniusSystem.carrier →ₗ[EquivariantPointRing]
    EquivariantFrobeniusSystem.carrier ⊗[EquivariantPointRing] EquivariantFrobeniusSystem.carrier :=
  Coalgebra.comul

/-- The cohomological degree on the algebra of the equivariant system. -/
def lineGrading : ℤ → AddSubgroup EquivariantFrobeniusSystem.carrier
  | Int.ofNat n => (DirectSum.of (fun k => singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) n).range
  | Int.negSucc _ => ⊥

/-- `A_G` has a homogeneous basis, `1` and the class `X` of the quotient bundle, in which it has the
structure constants of a rank two system. -/
theorem exists_equivariantBasis :
    ∃ b : Basis Bool EquivariantPointRing EquivariantFrobeniusSystem.carrier, b false = 1 ∧
      b true = EquivariantFrobeniusSystem.X ∧
      IsRankTwoBasis equivariantComul b EquivariantFrobeniusSystem.h EquivariantFrobeniusSystem.t ∧
      ∀ n a, a ∈ lineGrading n ↔ b.repr a false ∈ equivariantPointGrading n ∧
        b.repr a true ∈ equivariantPointGrading (n - 2) := by
  obtain ⟨e, he⟩ := FurtherTheory.exists_rankTwoFrobenius_iso
  obtain ⟨b, h1, h2, H⟩ := isRankTwoBasis_map e
  have hab : ∀ a, FurtherTheory.linePullback (b.repr a false) +
      FurtherTheory.linePullback (b.repr a true) * EquivariantFrobeniusSystem.X = a := fun a => by
    have h := b.sum_repr a
    rw [Fintype.sum_bool, h1, h2, he, add_comm] at h
    refine Eq.trans (congrArg (· + _) ?_) h
    exact (mul_one (FurtherTheory.linePullback (b.repr a false))).symm
  have hu : ∀ r s, b.repr (FurtherTheory.linePullback r +
      FurtherTheory.linePullback s * EquivariantFrobeniusSystem.X) false = r ∧
      b.repr (FurtherTheory.linePullback r +
        FurtherTheory.linePullback s * EquivariantFrobeniusSystem.X) true = s := fun r s =>
    Prod.ext_iff.1 (EquivariantFrobeniusSystem.free.1 (a₁ := (_, _)) (a₂ := (r, s)) (hab _))
  have hof : ∀ (m : ℕ) r, FurtherTheory.linePullback (DirectSum.of (fun k => singularCohomologyB ℤ
      (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) m r) ∈ lineGrading m := fun m r =>
    ⟨_, (singularCohomologyRingMap_of ℤ _ m r).symm⟩
  have hneg : ∀ {m : ℕ}, m < 2 → Int.ofNat m - 2 = Int.negSucc (1 - m) := fun h => by
    rw [Int.ofNat_eq_natCast]
    omega
  have hadd : ∀ k : ℕ, Int.ofNat (k + 2) - 2 = k := fun k => by
    rw [Int.ofNat_eq_natCast]
    omega
  refine ⟨b, h1, h2.trans he, H, fun n a => ⟨fun ha => ?_, fun ⟨hr, hs⟩ => ?_⟩⟩
  · obtain m | m := n
    · obtain ⟨y, hy⟩ := ha
      have hself : DirectSum.of (fun k => singularCohomologyB ℤ (borelSpace
          (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) m
          ((FurtherTheory.linePullback (b.repr a false) +
            FurtherTheory.linePullback (b.repr a true) * EquivariantFrobeniusSystem.X) m) = a := by
        rw [hab, ← hy]
        exact congrArg _ (DirectSum.of_eq_same m y)
      obtain h | ⟨k, rfl⟩ : m < 2 ∨ ∃ k, m = k + 2 := by
        rcases lt_or_ge m 2 with h | h
        exacts [.inl h, .inr ⟨m - 2, by omega⟩]
      · have h0 : a = FurtherTheory.linePullback (DirectSum.of _ m (b.repr a false m)) +
            FurtherTheory.linePullback 0 * EquivariantFrobeniusSystem.X := by
          rw [map_zero, zero_mul, add_zero]
          refine hself.symm.trans ?_
          rw [DirectSum.add_apply, of_mul_apply_of_lt _ _ h, add_zero]
          refine Eq.trans (congrArg _ ?_) (singularCohomologyRingMap_of ℤ _ m _).symm
          exact singularCohomologyRingMap_apply _ _ m
        have h' := hu (DirectSum.of _ m (b.repr a false m)) 0
        rw [← h0] at h'
        rw [h'.1, h'.2]
        exact ⟨mem_equivariantPointGrading_iff.2 ⟨_, rfl⟩, zero_mem _⟩
      · have h := hself.symm.trans (FurtherTheory.of_apply_pullback_add_mul
          (q := EquivariantFrobeniusSystem.quotientClass) (b.repr a false) (b.repr a true) k)
        have h' := hu (DirectSum.of _ (k + 2) (b.repr a false (k + 2)))
          (DirectSum.of _ k (b.repr a true k))
        rw [← h] at h'
        rw [h'.1, h'.2, hadd]
        exact ⟨mem_equivariantPointGrading_iff.2 ⟨_, rfl⟩,
          mem_equivariantPointGrading_iff.2 ⟨_, rfl⟩⟩
    · obtain rfl : a = 0 := ha
      simp
  · rw [← hab a]
    obtain m | m := n
    · obtain ⟨y, hy⟩ := mem_equivariantPointGrading_iff.1 hr
      rw [hy]
      refine add_mem (hof m y) ?_
      obtain h | ⟨k, rfl⟩ : m < 2 ∨ ∃ k, m = k + 2 := by
        rcases lt_or_ge m 2 with h | h
        exacts [.inl h, .inr ⟨m - 2, by omega⟩]
      · rw [hneg h] at hs
        rw [(Submodule.mem_bot ℤ).1 hs, map_zero]
        exact (zero_mul EquivariantFrobeniusSystem.X).symm ▸ zero_mem _
      · rw [hadd] at hs
        obtain ⟨z, hz⟩ := mem_equivariantPointGrading_iff.1 hs
        rw [hz]
        refine ⟨_, ((congrArg (· * _) (singularCohomologyRingMap_of ℤ _ k z)).trans
          (DirectSum.of_mul_of _ _)).symm⟩
    · have hr : b.repr a false = 0 := (Submodule.mem_bot ℤ).1 hr
      have hs : b.repr a true = 0 := (Submodule.mem_bot ℤ).1 hs
      rw [hr, hs, map_zero, zero_add]
      exact zero_mul EquivariantFrobeniusSystem.X

/-- **The link homology of the equivariant system** is the homology of the cube of tensor powers of
`A_G` over `R_G`, and its quantum degree comes from the cohomological degrees. -/
theorem exists_equivariantHomologyEquiv (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    ∃ hd : ∀ {r r' r'' : ℤ} (hr : r + 1 = r') (hr' : r' + 1 = r''),
        d D equivariantComul σ hr' ∘ₗ d D equivariantComul σ hr = 0,
      ∀ i, ∃ e : (cubeComplex D equivariantComul o σ hd).homology i ≃ₗ[EquivariantPointRing]
          EquivariantFrobeniusSystem.linkHomology D o σ hσ i,
        ∀ j, (((chainPart equivariantPointGrading lineGrading D o i j).comap
          ((cubeComplex D equivariantComul o σ hd).iCycles i).hom.toAddMonoidHom).map
            ((cubeComplex D equivariantComul o σ hd).homologyπ i).hom.toAddMonoidHom).map
              e.toLinearMap.toAddMonoidHom =
          EquivariantFrobeniusSystem.linkHomologyPart D o σ hσ i j := by
  obtain ⟨b, -, -, H, hb⟩ := exists_equivariantBasis
  exact ⟨d_comp_d H hσ, fun i => ⟨_, fun j => map_classes_chainPart hb H
    EquivariantFrobeniusSystem.h_mem EquivariantFrobeniusSystem.t_mem o hσ i j⟩⟩

end Checks.TensorCube
