/-
The Morita 3-category of tensor categories is 1-dualizable: the proof.
-/
import Canon.BraidedDualizability.TensDuality.Proofs.Assembly
import Canon.BraidedDualizability.TensDuality.Statements

/-!
# Tens is 1-dualizable: proof

The existence of products, composites and external products, and the unit constraints, come from
the universal constructions of presentable categories, and the duality from
`BraidedDualizability.TensDual.nonempty_tensDuality_mulOpposite`.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

/-- **`Tens` is 1-dualizable** (Brochier, Jordan and Snyder, §1.4).

Route: Brochier, Jordan and Snyder give no proof on p.8; they cite Lurie for the fact that any
algebra is 1-dualizable with dual its multiplication opposite, and Scheimbauer and
Gwilliam–Scheimbauer for higher Morita categories. Departure: those general theorems are not used;
the duality is built directly. The clauses on existence are
`BraidedDualizability.exists_tensProduct`, `BraidedDualizability.exists_bimodComposite` and
`BraidedDualizability.exists_externalProduct`. The clause on the unit object is
`BraidedDualizability.exists_rightUnitProduct` and `BraidedDualizability.exists_leftUnitProduct`.
The dual is `BraidedDualizability.TensDual.nonempty_tensDuality_mulOpposite`: the evaluation and the
coevaluation are the category itself (`BraidedDualizability.TensDual.evaluation`,
`BraidedDualizability.TensDual.coevaluation`), the zigzag composites are the identity bimodule
category (`BraidedDualizability.TensDual.nonempty_composite_zigzag`,
`BraidedDualizability.TensDual.nonempty_composite_zigzagMirror`), recognised as relative
Deligne–Kelly products on dense generators
(`BraidedDualizability.TensDual.exists_isRelativeDeligneKellyProduct`); these are proved for
Mathlib's monoidal opposite and carried to the multiplication opposite
(`BraidedDualizability.TensDual.nonempty_composite_restrict`,
`BraidedDualizability.TensDual.nonempty_equivalence_restrict_regular`). -/
theorem tens_oneDualizable_proved (k : Type u) [Field k] :
    (∀ C D : TensCat k, ∃ E : TensCat k, Nonempty (TensCat.Product C D E)) ∧
      (∀ (A B C : TensCat k) (M : BimodCatB A B) (N : BimodCatB B C),
        ∃ Q : BimodCatB A C, Nonempty (BimodCatB.Composite M N Q)) ∧
      (∀ (A₁ A₂ A B₁ B₂ B : TensCat k) (M : BimodCatB A₁ B₁) (N : BimodCatB A₂ B₂)
        (TA : TensCat.Product A₁ A₂ A) (TB : TensCat.Product B₁ B₂ B),
        ∃ P : BimodCatB A B, Nonempty (BimodCatB.ExternalProduct M N TA TB P)) ∧
      (∀ C : TensCat k, Nonempty (TensCat.Product C (tensUnit k) C) ∧
        Nonempty (TensCat.Product (tensUnit k) C C)) ∧
      ∀ C : TensCat k, Nonempty (TensDuality C C.mulOpposite) :=
  ⟨exists_tensProduct, fun _ _ _ => exists_bimodComposite,
    fun _ _ _ _ _ _ => exists_externalProduct,
    fun C => ⟨⟨(exists_rightUnitProduct C).choose⟩, ⟨(exists_leftUnitProduct C).choose⟩⟩,
    TensDual.nonempty_tensDuality_mulOpposite⟩

end BraidedDualizability
