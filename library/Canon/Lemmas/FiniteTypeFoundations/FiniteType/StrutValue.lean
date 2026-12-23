/-
The part of internal degree zero of a value of the invariant.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.IdentityValue

/-!
# Values in internal degree zero

The struts of the Kontsevich–LMO value of a bottom-top tangle in a homology cube are those of its
linking matrix, and those of `T_g` are those of the identity.  So a value of a Lagrangian class
starts with the exponential of the struts of half its linking matrix.

## Main results

* `FiniteTypeFoundations.sub_expStruts_mem_iFilter_of_isLMOValue`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord

variable {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **Values read the linking matrix in internal degree zero.** -/
theorem sub_expStruts_mem_iFilter_of_isLMOValue (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    (hlink : ReadsLinking Φ) {w v : NonAssocWord Unit} (c : LagrangianClass g f)
    (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f) (hcL : c.HasLinking L)
    (hz : IsLMOValue Φ w v c.1 z) :
    z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
      JacobiSeries.iFilter ℚ _ 1 := by
  obtain ⟨-, M, u, t, hM, ⟨T, hTM, hcube, k, S, Lk, D, hS, hLk, hD, -, -, hu⟩, ht, rfl⟩ := hz
  obtain ⟨U, C, hU, h1, hW⟩ := hlink T S Lk D hS.2 hLk hD
  obtain ⟨L', hTL, -⟩ := T.existsUnique_isLinkingMatrix hcube
  obtain rfl : L = L' := hcL.unique ⟨M, hM, T, hcube, hTM, hTL⟩
  have hsymm : Lk.IsSymm := by
    obtain ⟨-, G, -, hG, -⟩ := hu
    exact IsSymm.ext fun i j => by simpa using hG.1.apply i j
  have hdet : Lk.det ≠ 0 := fun h => hu.1 (by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl,
      ← RingHom.map_det, h, map_zero])
  have hus : u.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
      JacobiSeries.iFilter ℚ _ 1 := by
    refine sub_mem_iFilter_one ?_
    rw [sPart_expStruts]
    refine sPart_of_isSurgeryValue hΦ (closed_of_presents hD) (hU.map _) hsymm
      (C := C.map (↑)) (fun a b => (h1 a b).trans ?_) (hW L hcube hdet hTL).symm hu
    rcases a with a | a <;> rcases b with b | b <;> rfl
  have hts : t.1 - (TsA.id ℚ g).1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
    refine sub_mem_iFilter_one ?_
    rw [ht, sPart_tGenus hA hΦ, ← expStruts_swapMatrix, sPart_expStruts]
  obtain ⟨q, rfl⟩ : ∃ q, t = TsA.id ℚ g + q := ⟨t - TsA.id ℚ g, by abel⟩
  have hq : q.1 ∈ JacobiSeries.iFilter ℚ _ 1 := by simpa using hts
  have huq : (TsA.comp u q).1 ∈ JacobiSeries.iFilter ℚ (ArcIndex g f) 1 :=
    TsA.iFilter_comp (a := 0) (b := 1) (by simp [JacobiSeries.iFilter]) hq
  rw [TsA.comp_add, TsA.comp_id, Submodule.coe_add, add_sub_right_comm]
  exact add_mem hus huq

end FiniteTypeFoundations

end
