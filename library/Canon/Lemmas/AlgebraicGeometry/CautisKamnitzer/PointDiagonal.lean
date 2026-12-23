/-
The diagonal of the point `Y₀`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointVariety
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitSheaf

/-!
# The diagonal of the point

There is one chain of length zero, so the sheaf of the diagonal of `Y₀ × Y₀` is the structure
sheaf, no function being cut out, and it is the line of weight zero.

## Main results

* `CautisKamnitzer.diagonalSheafZeroIso`, `CautisKamnitzer.diagonalSheafZeroLineIso`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

open scoped TensorProduct

/-- Restriction to the zero ideals changes nothing. -/
theorem AlgebraicGeometry.GradedRingDiagram.Subquotient.restrictTo_eq_self {P : Type} [Preorder P]
    {X : GradedRingDiagram P} {ι : Type} (S : X.Subquotient ι) (I : ∀ U, Ideal (X.ring U))
    (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V) (h : ∀ U, I U = ⊥) :
    S.restrictTo I hI = S := by
  refine Prod.ext rfl (Subtype.ext (Prod.ext rfl (funext fun U => ?_)))
  simp [Subquotient.restrictTo, h U]

namespace CautisKamnitzer

variable (N : ℕ) (d : ℤ) (w : Fin 2 → ℤ)

/-- The equality of chains of length zero is no equation. -/
theorem locusIdeal_diagonal_zero (U : ChartSet 0 × ChartSet 0) :
    locusIdeal (Nat.zero_le N) (Nat.zero_le N) (fun _ _ M M' => M = M') U = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have := Chain.subsingleton_zero (A := chartOverlap (Nat.zero_le N) U.1 ⊗[ℂ]
    chartOverlap (Nat.zero_le N) U.2) (N := N)
  exact hx _ (AlgHom.id ℂ _) (Subsingleton.elim _ _)

/-- **The sheaf of the diagonal of the point is the structure sheaf.** -/
def diagonalSheafZeroIso : diagonalSheaf (Nat.zero_le N) d w ≅
    unitSheaf ((chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)) :=
  eqToIso (congrArg Subquotient.toModule
    (Subquotient.restrictTo_eq_self _ _ _ (locusIdeal_diagonal_zero N)))

/-- The sheaf of the diagonal of the point is the line of weight zero. -/
def diagonalSheafZeroLineIso : diagonalSheaf (Nat.zero_le N) d w ≅ pointLikeLine _ 0 :=
  (isoOfSiteValues (F := 𝟭 _)
      (G := ((chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)).twist 0)
      fun A => NatIso.ofComponents (fun M => valueIso _ M (A := A)
          (B := (⟨A.pos, A.wt - 0⟩ : Site _)) (sub_zero A.wt).symm)
        fun φ => valueIso_naturality _ φ _).app _ ≪≫
    (nonempty_twist_diagonalSheaf_iso_pointLikeLine N d w 0).some

end CautisKamnitzer

end
