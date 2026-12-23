import Canon.Lemmas.ComplementaryLemmas.TotTower.SpectrumFirstPage
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The second page of the spectral sequence of a cosimplicial spectrum

The second page of the spectral sequence of the tower of total spectra of a cosimplicial spectrum
`Y` is the cohomology of the alternating complexes of the cosimplicial abelian groups `π_t Y`.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped Simplicial

noncomputable section

namespace ComplementaryLemmas.TotStage

open SequentialTower AlgebraicTopology

variable (Y : CosimplicialObject SequentialSpectrum.{u}) (t : ℤ)

/-- The cosimplicial abelian group `π_t Y`. -/
abbrev cosimplicialGroup : CosimplicialObject AddCommGrpCat.{u} :=
  ((CosimplicialObject.whiskering _ _).obj (group t)).obj Y

/-- The alternating complex of the cosimplicial abelian group `π_t Y`. -/
abbrev groupComplex : CochainComplex AddCommGrpCat.{u} ℕ :=
  (alternatingCofaceMapComplex AddCommGrpCat).obj (cosimplicialGroup Y t)

/-- The differential of the alternating complex is the alternating sum of the cofaces. -/
theorem groupComplex_d (s : ℕ) : (groupComplex Y t).d s (s + 1) =
    ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • (group t).map (Y.δ i) :=
  CochainComplex.of_d (fun n => (cosimplicialGroup Y t).obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD (cosimplicialGroup Y t)) s

/-- The first page of the spectral sequence. -/
abbrev firstPage : HomologicalComplex AddCommGrpCat.{u} (ComplexShape.up' ((1, 1 - 1) : ℤ × ℤ)) :=
  (spectralSequence (totSpectrumTower Y)).page 1

/-- The first differential followed by the isomorphism with the alternating complex. -/
theorem firstPage_d_comp (s : ℕ) :
    (firstPage Y).d ((s : ℤ), -t) (((s + 1 : ℕ) : ℤ), -t) ≫ (firstPageIso Y (s + 1) t).hom =
      (firstPageIso Y s t).hom ≫ (groupComplex Y t).d s (s + 1) := by
  rw [groupComplex_d]
  exact firstPageIso_d Y s t

/-- Three neighbouring terms of the first page as three neighbouring terms of the alternating
complex. -/
def firstPageShortIso (s : ℕ) :
    (firstPage Y).sc' ((s : ℤ), -t) (((s + 1 : ℕ) : ℤ), -t) (((s + 1 + 1 : ℕ) : ℤ), -t) ≅
      (groupComplex Y t).sc' s (s + 1) (s + 1 + 1) :=
  ShortComplex.isoMk (firstPageIso Y s t) (firstPageIso Y (s + 1) t) (firstPageIso Y (s + 1 + 1) t)
    (firstPage_d_comp Y t s).symm (firstPage_d_comp Y t (s + 1)).symm

/-- The first two terms of the alternating complex, compared with the first page. -/
def zeroShortMap : (groupComplex Y t).sc' 0 0 1 ⟶
    (firstPage Y).sc' (-1, -t) (((0 : ℕ) : ℤ), -t) (((0 + 1 : ℕ) : ℤ), -t) where
  τ₁ := 0
  τ₂ := (firstPageIso Y 0 t).inv
  τ₃ := (firstPageIso Y (0 + 1) t).inv
  comm₁₂ := Limits.zero_comp.trans ((congrArg (· ≫ (firstPageIso Y 0 t).inv)
    ((groupComplex Y t).shape 0 0 (by simp))).trans Limits.zero_comp).symm
  comm₂₃ := (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (firstPage_d_comp Y t 0)).trans
    (Category.assoc _ _ _))

/-- The comparison of the first two terms preserves the cohomology in degree `0`. -/
theorem quasiIso_zeroShortMap : ShortComplex.QuasiIso (zeroShortMap Y t) := by
  have h₁ : Epi (zeroShortMap Y t).τ₁ :=
    ⟨fun _ _ _ => (isZero_firstPage Y (-1) (-t) (by omega)).eq_of_src _ _⟩
  have h₂ : IsIso (zeroShortMap Y t).τ₂ := inferInstanceAs (IsIso (firstPageIso Y 0 t).inv)
  have h₃ : IsIso (zeroShortMap Y t).τ₃ := inferInstanceAs (IsIso (firstPageIso Y (0 + 1) t).inv)
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono _

/-- The index after `(p, q)` on the first page. -/
theorem next_eq (p q : ℤ) : (ComplexShape.up' ((1, 1 - 1) : ℤ × ℤ)).next (p, q) = (p + 1, q) :=
  ComplexShape.next_eq' _ (Prod.ext rfl (add_zero q))

/-- The index before `(p + 1, q)` on the first page. -/
theorem prev_eq (p q : ℤ) : (ComplexShape.up' ((1, 1 - 1) : ℤ × ℤ)).prev (p + 1, q) = (p, q) :=
  ComplexShape.prev_eq' _ (Prod.ext rfl (add_zero q))

/-- The cohomology of the first page is the cohomology of the alternating complex. -/
def firstPageHomologyIso : (s : ℕ) →
    ((firstPage Y).homology ((s : ℤ), -t) ≅ (groupComplex Y t).homology s)
  | 0 => (firstPage Y).homologyIsoSc' (-1, -t) _ (((0 + 1 : ℕ) : ℤ), -t) (prev_eq (-1) (-t))
        (next_eq 0 (-t)) ≪≫
      (@asIso _ _ _ _ (ShortComplex.homologyMap (zeroShortMap Y t))
        (quasiIso_zeroShortMap Y t).1).symm ≪≫
      ((groupComplex Y t).homologyIsoSc' 0 0 1 (by simp) (by simp)).symm
  | s + 1 => (firstPage Y).homologyIsoSc' ((s : ℤ), -t) _ (((s + 1 + 1 : ℕ) : ℤ), -t)
        (prev_eq s (-t)) (next_eq (s + 1 : ℕ) (-t)) ≪≫
      ShortComplex.homologyMapIso (firstPageShortIso Y t s) ≪≫
      ((groupComplex Y t).homologyIsoSc' s (s + 1) (s + 1 + 1) (by simp) (by simp)).symm

/-- The second page: `E₂^{s,t}` is the `s`-th cohomology of the alternating complex of `π_t Y`. -/
def secondPageIso (s : ℕ) :
    ((spectralSequence (totSpectrumTower Y)).page 2).X ((s : ℤ), -t) ≅
      (groupComplex Y t).homology s :=
  ((spectralSequence (totSpectrumTower Y)).iso 1 2 ((s : ℤ), -t)).symm ≪≫
    firstPageHomologyIso Y t s

end ComplementaryLemmas.TotStage
