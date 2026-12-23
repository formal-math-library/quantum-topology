import Canon.CategoryTheory.Preadditive.Translation
import Canon.CategoryTheory.Preadditive.Translation.Sanity
import Mathlib.Algebra.Category.Grp.Biproducts

namespace HT.Witnesses.CategoryTheory.Preadditive.Translation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Endofunctor.Coalgebra

/-- The contracting homotopy `s = (p, q) ↦ (0, p)` from the identity to the zero morphism of the
contractible differential object `ℤ ⊞ ℤ` with differential `(p, q) ↦ (q, 0)`, in abelian groups
with the identity translation (Schwede, Symmetric spectra, Exercise E.IV.10). -/
noncomputable def homotopyIdZeroContractibleInt :
    Homotopy (𝟙 (contractible (AddCommGrpCat.of ℤ))) (zeroHom _ _) where
  hom := biprod.fst ≫ biprod.inr
  comm := by
    let P := AddCommGrpCat.of ℤ
    let i₁ : P ⟶ P ⊞ P := biprod.inl
    let i₂ : P ⟶ P ⊞ P := biprod.inr
    let p₁ : P ⊞ P ⟶ P := biprod.fst
    let p₂ : P ⊞ P ⟶ P := biprod.snd
    change (p₁ ≫ i₂) ≫ (p₂ ≫ i₁) + (p₂ ≫ i₁) ≫ (p₁ ≫ i₂) = 𝟙 (P ⊞ P) - 0
    simp only [i₁, i₂, p₁, p₂, Category.assoc, biprod.inr_snd_assoc, biprod.inl_fst_assoc,
      sub_zero]
    exact biprod.total

/-- The homotopy is not the zero morphism: it sends `(1, 0)` to `(0, 1)`. -/
theorem homotopyIdZeroContractibleInt_hom_ne_zero :
    homotopyIdZeroContractibleInt.hom ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ => biprod.inl ≫ φ ≫ biprod.snd) h
  simp only [homotopyIdZeroContractibleInt, Functor.id_obj, Category.assoc,
    biprod.inr_snd, Category.comp_id, biprod.inl_fst, zero_comp, comp_zero] at h1
  have h2 := congrArg (fun φ => φ.hom (1 : ℤ)) h1
  simp at h2

end HT.Witnesses.CategoryTheory.Preadditive.Translation

