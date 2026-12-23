/-
Cubes of classes of degree one modulo two in the two parts of the library.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwoCocycle
import Canon.Other.Proofs.Manifold.CupCube

/-!
# Cubes in cohomology modulo two

A class of `AlgebraicTopology.singularCohomologyB (ZMod 2) X (ZMod 2) 1` has non-zero cube for
`AlgebraicTopology.cupProductB` exactly when the other part of the library's `Canon.HasNonzeroCupCube` holds:
modulo two the signs of the coboundary disappear and both products of cochains are the
Alexander–Whitney product.

## Main results

* `AlgebraicTopology.exists_cupProductB_cube_ne_zero_iff`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.LinkHomology

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A cochain modulo two on the singular simplicial set, read on continuous maps of simplices. -/
def cochainModTwoEquiv (n : ℕ) :
    singularCochain X (ZMod 2) n ≃ₗ[ZMod 2] (SingularSimplex X n → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
    (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm :
      SingularSimplex X n ≃ (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)

theorem cochainModTwoEquiv_apply (n : ℕ) (φ : singularCochain X (ZMod 2) n)
    (σ : SingularSimplex X n) :
    cochainModTwoEquiv n φ σ = φ (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) :=
  rfl

/-- Modulo two the coboundary is the sum over the faces. -/
theorem cochainModTwoEquiv_singularCoboundary (n : ℕ) (φ : singularCochain X (ZMod 2) n) :
    cochainModTwoEquiv (n + 1) (singularCoboundary (ZMod 2) X (ZMod 2) n φ) =
      modTwoCoboundary X n (cochainModTwoEquiv n φ) := by
  funext σ
  rw [cochainModTwoEquiv_apply, singularCoboundary_apply_eq_sum, modTwoCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ z : ZMod 2, ((-1) ^ (i : ℕ) : ℤ) • z = z := fun z => by
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rw [h]
    · exact one_smul _ z
    · rw [neg_smul, one_smul, ZMod.neg_eq_self_mod_two]
  rw [h]
  rfl

/-- Two continuous maps of simplices that are affine on equal vertices give one face. -/
theorem toSSet_map_eq_comp {p n : ℕ} (θ : ⦋p⦌ ⟶ ⦋n⦌) (g : Fin (p + 1) → Fin (n + 1))
    (h : ∀ i, θ.toOrderHom i = g i) (σ : SingularSimplex X n) :
    (TopCat.toSSet.obj (TopCat.of X)).map θ.op
        (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) =
      ((TopCat.of X).toSSetObjEquiv (op ⦋p⦌)).symm
        (σ.comp ⟨stdSimplex.map g, stdSimplex.continuous_map _⟩) := by
  obtain rfl : g = θ.toOrderHom := funext fun i => (h i).symm
  rfl

/-- The cube of a cochain of degree one modulo two is the cube in the other part of the library. -/
theorem cochainModTwoEquiv_cube (φ : singularCochain X (ZMod 2) 1) :
    cochainModTwoEquiv 3 (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 1
        (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 1 φ φ) φ) =
      cupProductModTwo 0
        (cupProductModTwo 0 (cochainModTwoEquiv 1 φ) (cochainModTwoEquiv 1 φ) 2)
        (cochainModTwoEquiv 1 φ) 3 := by
  funext σ
  rw [cupProductModTwo_two_one, cupProductModTwo_one_one]
  simp only [cochainModTwoEquiv_apply, cochainCup, LinearMap.mk₂_apply, LinearMap.mul_apply_apply]
  rw [toSSet_map_eq_comp (frontFace 2 (2 + 1)) ![0, 1, 2] (fun i => by fin_cases i <;> rfl),
    toSSet_map_eq_comp (backFace 1 (2 + 1)) ![2, 3] (fun i => by fin_cases i <;> rfl),
    toSSet_map_eq_comp (frontFace 1 (1 + 1)) ![0, 1] (fun i => by fin_cases i <;> rfl),
    toSSet_map_eq_comp (backFace 1 (1 + 1)) ![1, 2] (fun i => by fin_cases i <;> rfl)]
  rfl

/-- Some class of degree one modulo two has non-zero cube exactly when the other part of the library says
so. -/
theorem exists_cupProductB_cube_ne_zero_iff :
    (∃ x : singularCohomologyB (ZMod 2) X (ZMod 2) 1,
        cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
          (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x x) x ≠ 0) ↔
      HasNonzeroCupCube X := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
    refine ⟨cochainModTwoEquiv 1 φ.1, ?_, fun b hb => hx ?_⟩
    · rw [← cochainModTwoEquiv_singularCoboundary, mem_singularCocycles_iff.1 φ.2, map_zero]
    · obtain ⟨ψ, rfl⟩ := (cochainModTwoEquiv 2).surjective b
      rw [← cochainModTwoEquiv_singularCoboundary, ← cochainModTwoEquiv_cube] at hb
      exact (singularCohomologyB.mk_eq_zero_iff).2
        ⟨ψ, (cochainModTwoEquiv 3).injective hb⟩
  · rintro ⟨a, ha, hne⟩
    obtain ⟨φ, rfl⟩ := (cochainModTwoEquiv 1).surjective a
    have hφ : φ ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 1 := by
      rw [← cochainModTwoEquiv_singularCoboundary] at ha
      exact LinearMap.mem_ker.2 ((cochainModTwoEquiv 2).injective (ha.trans (map_zero _).symm))
    refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, fun h => ?_⟩
    obtain ⟨ψ, hψ⟩ := (singularCohomologyB.mk_eq_zero_iff).1 h
    exact hne (cochainModTwoEquiv 2 ψ) (by
      rw [← cochainModTwoEquiv_singularCoboundary, ← cochainModTwoEquiv_cube, hψ])

end AlgebraicTopology

end
