import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Completion
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.LastIndex
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Rectified
import Canon.Lemmas.HigherCat.AlgRowsTruncation

/-!
# Dualizability of Morita categories of rows from that of the Morita diagrams

Suppose that the Morita diagrams of the symmetric monoidal quasicategories with good relative
tensor products have duals for objects and, in their underlying fold Segal spaces, adjoints for
the cells of the degrees below `n`.  Then every Morita `Γ`-object of rows is `n`-dualizable: its
composite algebras with all last indices `0` are those of the row at `(0, …, 0)`, whose
rectification is such a quasicategory, and completions keep adjoints.

## Main results

* `HigherCat.Bridge.admitsAdjointCells_deloopingSpace_truncation_iff`
* `HigherCat.Bridge.isKDualizable_of_isMoritaRows`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open InfinityCat.Rectification (symmetricMonoidal)

namespace HigherCat.Bridge

/-- Deloopings do not see a discarded last direction at their cells of degree one. -/
theorem cells_deloopingSpace_dropLast {N : ℕ} (hN : 1 ≤ N)
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (N + 1)) :
    (deloopingSpace (Y ⋙ dropLast N)).cells 1 = (deloopingSpace Y).cells 1 :=
  cells_dropLast (n := N + 1) (Nat.lt_succ_of_le hN) (deloopingSpace Y)

/-- The truncation decides duals for objects up to paths. -/
theorem admitsAdjointCells_deloopingSpace_truncation_iff {n : ℕ} :
    ∀ (m : ℕ) (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)),
      (AdmitsAdjointCells ((deloopingSpace Y).cells 1) ↔
        AdmitsAdjointCells
          ((deloopingSpace (Y ⋙ NUpleSimplicialSpace.truncation (n + 1) m)).cells 1)) := by
  intro m
  induction m with
  | zero =>
    intro Y
    rw [truncation_zero]
    rfl
  | succ m ih =>
    intro Y
    rw [truncation_succ, ← Functor.assoc, ← ih, cells_deloopingSpace_dropLast]
    exact (Nat.le_add_left 1 n).trans (Nat.le_add_right _ m)

variable {n m : ℕ}

/-- A Morita `Γ`-object of rows is `n`-dualizable when the Morita diagrams of good symmetric
monoidal quasicategories have duals for objects and adjoints in their underlying fold Segal
spaces, up to paths, and composite algebras in the rows have Kan levels. -/
theorem isKDualizable_of_isMoritaRows (hn : 1 ≤ n)
    {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    (hπ : InfinityCat.IsSymmetricMonoidal (π.app (op (zeroIndex m))))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hB : IsMoritaRows π n B)
    (hkan : ∀ Y, IsAlgRows π n Y → ∀ k K, SSet.KanComplex ((Y.obj k).obj K))
    (hduals : ∀ S : Canon.SymmetricMonoidalQuasicategory.{u},
      (∀ p, Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn p)) →
        AdmitsAdjointCells ((deloopingSpace (ofGammaSpace (S.moritaGamma n))).cells 1))
    (hadj : ∀ S : Canon.SymmetricMonoidalQuasicategory.{u},
      (∀ p, Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn p)) →
        ∀ j, 0 < j → j < n → AdmitsAdjointCells
          (((underlyingSegal (n + 1)).obj
            ((ofGammaSpace (S.moritaGamma n)).obj (1 : ℕ))).cells j)) :
    IsKDualizable n B := by
  obtain ⟨hgood, Y, i, hY, hi⟩ := hB
  have kY := hkan Y hY
  have hY' := isAlgGamma_truncation_of_isAlgRows hY
  have hS := fun p => hasGoodEnRelativeTensorProducts_symmetricMonoidal hπ hgood (n := p)
  have h₀ : AdmitsAdjointCells
      ((deloopingSpace (Y ⋙ underlyingSegal (n + 1 + m))).cells 1) :=
    (admitsAdjointCells_deloopingSpace_comp_underlyingSegal_iff Y kY).2
      ((admitsAdjointCells_deloopingSpace_truncation_iff m Y).2
        ((admitsAdjointCells_deloopingSpace_iff_moritaGamma hπ hgood hn hY').2 (hduals _ hS)))
  have h : ∀ j, 0 < j → j < n →
      AdmitsAdjointCells (((underlyingSegal (n + 1 + m)).obj (Y.obj (1 : ℕ))).cells j) :=
    fun j hj hjn => (admitsAdjointCells_underlyingSegal_truncation_iff hjn.le m _ (kY _)).2
      ((admitsAdjointCells_underlyingSegal_iff_moritaGamma hπ hgood hn hY' (1 : ℕ) j).2
        (hadj _ hS j hj hjn))
  have hcast : ∀ {N M : ℕ} (_ : N + 1 = M) {P B : SegalGamma ⥤ NUpleSimplicialSpace.{u} M}
      (i : P ⟶ B), (∀ k, IsCompletion (i.app k)) →
      AdmitsAdjointCells ((deloopingSpace P).cells 1) →
      (∀ j, 0 < j → j < n → AdmitsAdjointCells ((P.obj (1 : ℕ)).cells j)) →
        IsKDualizable n B := by
    intro N M e P B i hi h₀ h
    subst e
    exact isKDualizable_of_isCompletion i hi h₀ h
  exact hcast (N := n + m) (by omega) i hi h₀ h

end HigherCat.Bridge
