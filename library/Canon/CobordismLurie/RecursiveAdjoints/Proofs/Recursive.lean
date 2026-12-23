import Canon.CobordismLurie.RecursiveAdjoints
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.HomotopyAdjoints
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Induction
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Objects

/-!
# The recursive adjoints and duals in every universe

For a complete n-fold Segal space in any universe the recursive adjoints for `k`-morphisms,
`0 < k < n`, are those of `HigherCat.AdmitsAdjoints`, and for a symmetric monoidal one, `n ≥ 0`,
duals in the recursive sense are those of `HigherCat.HasDuals`.

## Main results

* `CobordismLurie.admitsAdjointsRec_iff_admitsAdjoints`
* `CobordismLurie.hasDuals_iff_hasDualsRec'`, and `CobordismLurie.hasDuals_iff_hasDualsRec` for
  `n ≥ 1`
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

/-- Adjoints by recursion are adjoints read in the space of all morphisms of one dimension. -/
theorem admitsAdjointsRec_iff_admitsAdjoints {n k : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) (h : IsNFoldSegal X) (hk : 0 < k) (hkn : k < n) :
    AdmitsAdjointsRec k X h ↔ AdmitsAdjoints k X := by
  have key := RecursiveAdjoints.iff_admitsAdjoints_of_step
    (R := fun k _ X => ∀ h : IsNFoldSegal X, AdmitsAdjointsRec k X h)
    (fun {n} X hX => ?_) (fun {k n} X hX hk hkn => ?_) k X hX hk hkn
  · exact ⟨fun hR => key.1 fun _ => hR, fun hA => key.2 hA h⟩
  · have h₁ := RecursiveAdjoints.admitsAdjoints_one_iff_homotopyBicategory hX
    refine ⟨fun h => h₁.1 (by simpa only [AdmitsAdjointsRec] using h hX.1), fun h _ => ?_⟩
    simpa only [AdmitsAdjointsRec] using h₁.2 h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨fun h a b h' => ?_, fun h h' => ?_⟩
    · have := h hX.1
      simp only [AdmitsAdjointsRec] at this
      exact this a b
    · simp only [AdmitsAdjointsRec]
      exact fun a b => h a b _

/-- Duals in the sense of the bar construction are duals in the homotopy category with adjoints by
recursion. For `n = 0` there is no condition on adjoints, and both are duals in the fundamental
groupoid. -/
theorem hasDuals_iff_hasDualsRec' {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) : HasDuals C ↔ HasDualsRec C hC :=
  and_congr (admitsAdjoints_one_deloopingSpace_iff_isDualizable hC)
    ⟨fun h k hk hkn => (admitsAdjointsRec_iff_admitsAdjoints (hC.2 _) _ hk hkn).2 (h k hk hkn),
      fun h k hk hkn => (admitsAdjointsRec_iff_admitsAdjoints (hC.2 _) _ hk hkn).1 (h k hk hkn)⟩

/-- For `n ≥ 1`, duals in the sense of the bar construction are duals in the homotopy category with
adjoints by recursion. -/
theorem hasDuals_iff_hasDualsRec {n : ℕ} (_ : 1 ≤ n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : IsSymmetricMonoidalComplete C) :
    HasDuals C ↔ HasDualsRec C hC :=
  hasDuals_iff_hasDualsRec' hC

end CobordismLurie
