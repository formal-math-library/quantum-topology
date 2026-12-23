/-
Closures of the elements of Aiston and Morton are Schur functions: proof.
-/
import Canon.Homfly.AistonMorton.Statements
import Canon.Lemmas.Homfly.Annulus.SchurValues

/-!
# The Schur functions in the skein of the annulus: proof

* `Homfly.Annulus.closure_aistonMortonElement_eq_schur_proved`.
-/

noncomputable section

namespace Homfly

namespace Annulus

open MvPolynomial SymmetricFunction in
/-- Over `F = ℚ(v, s)`, with `x = 1` and `z = s - s⁻¹`, the elements `e_λ` are quasi-idempotent,
and the closures `Q_λ` of their normalisations are the images of the Schur functions.

Route: of the results that the published proof cites, the matrix units of Wenzl and Blanchet are
`HeckeAlgebraB.ContentRep.matUnit`, with sum `1` (`HeckeAlgebraB.ContentRep.sum_matUnit_self`);
that a diagonal one closes up to the closure of the normalised `e_λ` is
`Homfly.exists_quasiIdempotent`; Macdonald's rule for the product of a Schur function with `h₁` is
the case of one cell of `HeckeAlgebraB.ContentRep.IsTraceFamily.mul_rowValue`.  The
quasi-idempotent law of Aiston and Morton is `Homfly.exists_smul_mul_self`.
Departures: the eigenvalues of the map that encircles a diagram by a loop, on the `Q_λ` and on the
Schur functions, and the basis of the `Q_λ` are not used.  Instead, closing up is a family of traces
on the Hecke algebras that multiplies along a cycle added beside a braid, and the branching of the
matrix units gives the determinants of Jacobi and Trudi
(`HeckeAlgebraB.ContentRep.IsTraceFamily.apply_matUnit_eq_jtDet`, `Homfly.apply_jacobiTrudi_eq`,
used as `Homfly.Annulus.map_jacobiTrudi`). -/
theorem closure_aistonMortonElement_eq_schur_proved (F : Type*) [Field F]
    [Algebra (MvPolynomial (Fin 2) ℚ) F] [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (x v s : Fˣ)
    (hx : x = 1)
    (hv : (v : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (X 0))
    (hs : (s : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (X 1)) :
    (∀ μ : YoungDiagram, aistonMortonElement x s μ ≠ 0 ∧
      ∃ α : F, α ≠ 0 ∧ aistonMortonElement x s μ * aistonMortonElement x s μ =
        α • aistonMortonElement x s μ) ∧
    ∀ α : YoungDiagram → F, (∀ μ, α μ ≠ 0 ∧
        aistonMortonElement x s μ * aistonMortonElement x s μ =
          α μ • aistonMortonElement x s μ) →
      closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) (⊥ : YoungDiagram).cells.card
          ((α ⊥)⁻¹ • aistonMortonElement x s ⊥) =
        ClosedSkein.mk x v _ (ClosedLink.empty region) ∧
      (∃ Φ : MvPolynomial ℕ F →ₗ[F] ClosedSkein region x v ((s : F) - ((s⁻¹ : Fˣ) : F)),
        Φ 1 = ClosedSkein.mk x v _ (ClosedLink.empty region) ∧
        (∀ p q, Φ (p * q) = mul x v _ (Φ q) (Φ p)) ∧
        ∀ (μ : YoungDiagram) (m : ℕ), μ.colLen 0 = 1 → μ.rowLen 0 = m + 1 →
          Φ (X m) = closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card
            ((α μ)⁻¹ • aistonMortonElement x s μ)) ∧
      ∀ Φ : MvPolynomial ℕ F →ₗ[F] ClosedSkein region x v ((s : F) - ((s⁻¹ : Fˣ) : F)),
        Φ 1 = ClosedSkein.mk x v _ (ClosedLink.empty region) →
        (∀ p q, Φ (p * q) = mul x v _ (Φ q) (Φ p)) →
        (∀ (μ : YoungDiagram) (m : ℕ), μ.colLen 0 = 1 → μ.rowLen 0 = m + 1 →
          Φ (X m) = closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card
            ((α μ)⁻¹ • aistonMortonElement x s μ)) →
        ∀ μ : YoungDiagram,
          Φ (schur F μ) = closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card
            ((α μ)⁻¹ • aistonMortonElement x s μ) ∧
          ∀ N : ℕ, μ.colLen 0 ≤ N →
            Φ (Matrix.det (Matrix.of fun i j : Fin N =>
                complete F ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))) =
              closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card
                ((α μ)⁻¹ • aistonMortonElement x s μ) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F
  have : CharZero F := charZero_of_injective_ringHom
    ((algebraMap (MvPolynomial (Fin 2) ℚ) F).comp
      (algebraMap ℚ (MvPolynomial (Fin 2) ℚ))).injective
  have ht : Transcendental ℤ (s : F) := by
    rw [hs]
    refine (transcendental_algebraMap_iff hinj).2 ?_
    exact (transcendental_X (R := ℚ) (1 : Fin 2)).restrictScalars
      (algebraMap ℤ ℚ).injective_int
  simp only [aistonMortonElement_eq_skeinClass, map_smul]
  refine ⟨exists_smul_mul_self x s rfl ht, fun α hα => ?_⟩
  have hrow : ∀ (ν : YoungDiagram) (j : ℕ),
      (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) ↔ ν.colLen 0 = 1 ∧ ν.rowLen 0 = j + 1 := by
    refine fun ν j => ⟨fun h => ?_, fun h i => ?_⟩
    · refine ⟨le_antisymm ?_ ?_, (h 0).trans (if_pos rfl)⟩
      · by_contra hc
        have := YoungDiagram.mem_iff_lt_rowLen.1
          ((YoungDiagram.mem_iff_lt_colLen (μ := ν) (i := 1) (j := 0)).2 (by omega))
        rw [h 1, if_neg one_ne_zero] at this
        omega
      · refine (YoungDiagram.mem_iff_lt_colLen (μ := ν) (i := 0) (j := 0)).1
          (YoungDiagram.mem_iff_lt_rowLen.2 ?_)
        rw [h 0, if_pos rfl]
        omega
    · split_ifs with hi
      · rw [hi, h.2]
      · by_contra hc
        have := (YoungDiagram.mem_iff_lt_colLen (μ := ν) (i := i) (j := 0)).1
          (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hc))
        omega
  obtain ⟨f, hmul, hf1, hX⟩ := exists_map_row (x := x) v ht rfl
  refine ⟨?_, ⟨f, hf1, fun p q => (hmul p q).trans (mul_comm' _ _),
    fun μ m h1 h2 => hX m μ (α μ) ((hrow μ m).2 ⟨h1, h2⟩) (hα μ).2⟩, ?_⟩
  · have h := map_jacobiTrudi v ht rfl hmul hf1 hX (⊥ : YoungDiagram) (hα ⊥).2 0
      (Nat.le_zero.2 (Nat.eq_zero_of_not_pos fun hc =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 hc)))
    rw [Matrix.det_fin_zero, hf1] at h
    exact h.symm
  intro Φ hΦ1 hΦmul hΦX μ
  have hmul' : ∀ p q, Φ (p * q) = mul x v _ (Φ p) (Φ q) := fun p q =>
    (hΦmul p q).trans (mul_comm' _ _)
  have hX' : ∀ (j : ℕ) (ν : YoungDiagram) (a : F),
      (∀ i, ν.rowLen i = if i = 0 then j + 1 else 0) →
      braidSkeinClass ((x⁻¹ : Fˣ) : F) ((s : F) - ((s⁻¹ : Fˣ) : F)) ν.cells.card
            (aistonMortonSum x s ν) *
          braidSkeinClass ((x⁻¹ : Fˣ) : F) _ ν.cells.card (aistonMortonSum x s ν) =
        a • braidSkeinClass ((x⁻¹ : Fˣ) : F) _ ν.cells.card (aistonMortonSum x s ν) →
      Φ (MvPolynomial.X j) = a⁻¹ • closure x v _ _
        (braidSkeinClass ((x⁻¹ : Fˣ) : F) _ ν.cells.card (aistonMortonSum x s ν)) := by
    intro j ν a hν ha
    have hne := (exists_smul_mul_self x s rfl ht ν).1
    rw [hΦX ν j ((hrow ν j).1 hν).1 ((hrow ν j).1 hν).2,
      show a = α ν from smul_left_injective F hne (ha.symm.trans (hα ν).2)]
  refine ⟨?_, fun N hN => map_jacobiTrudi v ht rfl hmul' hΦ1 hX' μ (hα μ).2 N hN⟩
  exact map_jacobiTrudi v ht rfl hmul' hΦ1 hX' μ (hα μ).2 (μ.colLen 0) le_rfl

end Annulus

end Homfly
