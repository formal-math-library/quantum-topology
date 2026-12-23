import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Coordinates on an algebra that is standard smooth over one with coordinates

If `A` has coordinates and `B` is standard smooth of relative dimension `d` over `A`, the
sequence `0 → B ⊗ Ω[A⁄k] → Ω[B⁄k] → Ω[B⁄A] → 0` is split exact, so the coordinates of `A` extend by
`d` others to coordinates of `B`.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_extend`.
-/

noncomputable section

open KaehlerDifferential TensorProduct

namespace DerivedGeometry.CoordinateSystem

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-- Coordinates extend along a standard smooth map. -/
theorem exists_extend {m : ℕ} (c : CoordinateSystem k A (Fin m)) (d : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension d A B] :
    ∃ c' : CoordinateSystem k B (Fin (m + d)),
      ∀ i, c'.coord (Fin.castAdd d i) = algebraMap A B (c.coord i) := by
  obtain ⟨ι, σ, _, _, P, hP⟩ := Algebra.IsStandardSmoothOfRelativeDimension.out (n := d) (R := A)
    (S := B)
  have : Fintype ι := Fintype.ofFinite ι
  have hsm : Algebra.IsStandardSmooth A B := P.isStandardSmooth
  have hcard : Nat.card ((Set.range P.map)ᶜ : Set ι) = d := by
    rw [← hP, Algebra.Presentation.dimension, Nat.card_coe_set_eq, Set.ncard_compl,
      ← Nat.card_coe_set_eq, Nat.card_range_of_injective P.map_inj]
  let e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin d := Finite.equivFinOfCardEq hcard
  let β := P.basisKaehler
  let g : Ω[B⁄A] →ₗ[B] Ω[B⁄k] := β.constr ℕ fun j => D k B (P.val j)
  have hg : KaehlerDifferential.map k A B B ∘ₗ g = LinearMap.id := β.ext fun j => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply, map_D,
      P.basisKaehler_apply]
    rfl
  have hinj : Function.Injective (mapBaseChange k A B) := by
    have : Subsingleton (Algebra.H1Cotangent A B) := inferInstance
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  let E := ((exact_mapBaseChange_map k A B).splitSurjectiveEquiv hinj ⟨g, hg⟩).1.symm
  let b := (((c.basis.baseChange B).prod (β.reindex e)).map E).reindex finSumFinEquiv
  refine ⟨⟨Fin.append (fun i => algebraMap A B (c.coord i)) fun j => P.val (e.symm j), b,
    fun i => ?_⟩, fun i => by simp⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · refine Eq.trans (b := E (c.basis.baseChange B i, 0)) (by simp [b]) ?_
    change (mapBaseChange k A B ∘ₗ LinearMap.fst B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A] +
      g ∘ₗ LinearMap.snd B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A])
      (c.basis.baseChange B i, 0) = _
    simp [c.basis_apply]
  · refine Eq.trans (b := E (0, β (e.symm j))) (by simp [b]) ?_
    change (mapBaseChange k A B ∘ₗ LinearMap.fst B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A] +
      g ∘ₗ LinearMap.snd B (B ⊗[A] Ω[A⁄k]) Ω[B⁄A])
      (0, β (e.symm j)) = _
    simp [g]

end DerivedGeometry.CoordinateSystem
