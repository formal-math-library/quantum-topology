import Canon.Lemmas.CobordismProgram.Realization.Cells
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.Topology.SimplexLift

/-!
# Realized simplices as cubes

The realization of a simplex is a cube, its boundary going to the boundary of the cube.

## Main results

* `CobordismProgram.Realization.exists_simplex_cube`: the cube.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Realization

/-- The realized boundary consists of the points with a vanishing coordinate. -/
theorem mem_range_toTop_boundary {n : ℕ} (p : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    p ∈ Set.range (SSet.toTop.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) ↔
      ∃ i, (⦋n⦌ : SimplexCategory).toTopHomeo p i = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨k, ⟨x, hx⟩, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq q
    obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    obtain ⟨i, hi⟩ := not_forall.1 hx
    refine ⟨i, ?_⟩
    have e := SSet.toTop_map_toTopSimplexMap
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (⟨_, hx⟩ : ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}).obj (op k)) z
    have e' : (⦋n⦌ : SimplexCategory).toTopHomeo (SSet.toTopSimplexMap
        (X := (Δ[n] : SSet.{u})) (SSet.stdSimplex.objEquiv.symm φ) z) =
          _root_.stdSimplex.map φ z := toTopHomeo_toTopSimplexMap φ z
    refine Eq.trans (congrArg (fun w => (⦋n⦌ : SimplexCategory).toTopHomeo w i) e) ?_
    refine Eq.trans (congrArg (fun w => w i) e') ?_
    exact map_apply_eq_zero _ z fun l hl => absurd ⟨l, hl⟩ hi
  · rintro ⟨i, hi⟩
    cases n with
    | zero =>
      have h := _root_.stdSimplex.sum_eq_one ((⦋0⦌ : SimplexCategory).toTopHomeo p)
      rw [Fintype.sum_eq_single i fun j hj => absurd (Subsingleton.elim (α := Fin 1) j i) hj] at h
      exact absurd (h.symm.trans hi) one_ne_zero
    | succ m =>
      let δ : ⦋m⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.δ i
      have hδ : SSet.stdSimplex.objEquiv.symm δ ∈
          (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := fun hs => by
        obtain ⟨a, ha⟩ := hs i
        exact Fin.succAbove_ne i a ha
      refine ⟨SSet.toTopSimplexMap
        (X := ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex) : SSet.{u})) ⟨_, hδ⟩
        (SingularKan.faceProj i _ hi), ?_⟩
      refine (SSet.toTop_map_toTopSimplexMap _ _ _).trans ?_
      refine ((⦋m + 1⦌ : SimplexCategory).toTopHomeo).injective ?_
      exact (toTopHomeo_toTopSimplexMap δ _).trans (SingularKan.map_faceProj i _ hi)

/-- A realized simplex is a cube, the realized boundary being the boundary of the cube. -/
theorem exists_simplex_cube (n : ℕ) :
    ∃ ψ : SSet.toTop.obj (Δ[n] : SSet.{u}) ≃ₜ (Fin n → I),
      ∀ p, ψ p ∈ Cube.boundary (Fin n) ↔
        p ∈ Set.range (SSet.toTop.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) := by
  refine ⟨((⦋n⦌ : SimplexCategory).toTopHomeo).trans (_root_.stdSimplex.cubeHomeomorph n).symm,
    fun p => ?_⟩
  rw [mem_range_toTop_boundary, ← _root_.stdSimplex.exists_cubeHomeomorph_eq_zero_iff]
  simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rfl

end CobordismProgram.Realization
