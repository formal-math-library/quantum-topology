/-
Invariance of left Kan extensions from disks, and the factorization homology that they compute.
-/
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.FactorizationHomology.KanExtension

/-!
# Invariance of left Kan extensions from disks

A map naturally equivalent over finite pointed sets to a left Kan extension from disks is one,
and a left Kan extension from disks computes at every manifold the factorization homology with
coefficients in its restriction to disks.

## Main results

* `HomologyTheories.leftKanExtendedFromDisks_of_areNaturallyEquivalentOver`
* `HomologyTheories.isFactorizationHomology_of_restriction_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology

namespace HomologyTheories

noncomputable section

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- A map naturally equivalent over finite pointed sets to a left Kan extension from disks is
a left Kan extension from disks. -/
theorem leftKanExtendedFromDisks_of_areNaturallyEquivalentOver {F G : MfldOp.{u} n ⟶ V}
    (hF : LeftKanExtendedFromDisks n q F) (e : AreNaturallyEquivalentOver q F G) :
    LeftKanExtendedFromDisks n q G := by
  obtain ⟨H, h₀, h₁, hH, -⟩ := e.exists_invertibleTransformation
  refine ⟨?_, fun M => IsLeftKanExtendedAt.of_areNaturallyEquivalentOver hF.1 e
    (hF.2 M : IsLeftKanExtendedAt q (MfldOp.proj n) (DiskOp n) F
      (IsFactorizationHomology.mfldVertex n M))⟩
  rw [← h₁, Category.assoc, hH, ι₁_fst_assoc, hF.1]

/-- A left Kan extension from disks computes at every manifold the factorization homology with
coefficients in the disk algebra to which it restricts. -/
theorem isFactorizationHomology_of_restriction_eq {F : MfldOp.{u} n ⟶ V}
    (hF : LeftKanExtendedFromDisks n q F) (A : (AlgDisk n q).obj _⦋0⦌)
    (hA : AlgDisk.toHom n q A = (DiskOp.{u} n).ι ≫ F) (M : Mfld.{u} n) :
    IsFactorizationHomology n q A M F := by
  obtain ⟨h, x, he, hx, hcol⟩ := hF.2 M
  refine ⟨h, x, ?_, hx, hcol⟩
  rw [he, hA]
  show ι₀ ≫ ((IsFactorizationHomology.diskOver n M).ι ▷ Δ[1] ≫ altSliceOver.cocone _) ≫ _ = _
  rw [Category.assoc, ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone]
  rfl

end

end HomologyTheories
