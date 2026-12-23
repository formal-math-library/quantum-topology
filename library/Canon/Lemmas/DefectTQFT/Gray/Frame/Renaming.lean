/-
Structure morphisms before framed normal forms.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Rename

/-!
# Structure morphisms before framed normal forms

The associator, the unitors and the exchange of middle summands before a framed normal form rename
its places in space, as they do before a normal form.

## Main results

* `DefectTQFT.IsFramedNormal.associator`, `DefectTQFT.IsFramedNormal.leftUnitor`,
  `DefectTQFT.IsFramedNormal.rightUnitor`, `DefectTQFT.IsFramedNormal.leftUnitor_inv`,
  `DefectTQFT.IsFramedNormal.tensorμ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {M M' N P Q S T : DefectObj D} {ψ : N.complex.Space → Fin 3 → ℝ}
  {ν G : (Fin 3 → ℝ) → Mark D.Label} {lo hi : Fin 3 → ℝ} {R : Set (Fin 3 → ℝ)}

namespace IsFramedNormal

/-- A renaming before a normal form is one before a framed normal form. -/
theorem map_hom {g : M ⟶ N} {g' : M' ⟶ N} {π : M.complex.Space → Fin 3 → ℝ}
    {π' : M'.complex.Space → Fin 3 → ℝ} (h : IsFramedNormal g ψ ν lo hi G R π)
    (hmap : ∀ (H : (Fin 3 → ℝ) → Fin 3 → ℝ) (δ : ℝ) (X : Set (Fin 3 → ℝ))
      (μ : (Fin 3 → ℝ) → Mark D.Label), IsNormal g δ ψ X μ (fun x => H (π x)) →
        IsNormal g' δ ψ X μ fun x => H (π' x)) :
    IsFramedNormal g' ψ ν lo hi G R π' :=
  let ⟨F, hF, ⟨δ, hN⟩, hbd⟩ := h
  ⟨F, hF, ⟨δ, hmap F.symm δ _ _ hN⟩, hbd⟩

variable {a : M.complex.Space → Fin 3 → ℝ} {b : P.complex.Space → Fin 3 → ℝ}
  {c : Q.complex.Space → Fin 3 → ℝ} {d : T.complex.Space → Fin 3 → ℝ}

/-- The associator rebrackets the places. -/
theorem associator {g : M ⊗ (P ⊗ Q) ⟶ N}
    (h : IsFramedNormal g ψ ν lo hi G R (tensorPlace a (tensorPlace b c))) :
    IsFramedNormal ((α_ M P Q).hom ≫ g) ψ ν lo hi G R (tensorPlace (tensorPlace a b) c) :=
  h.map_hom fun H δ X μ h' => by
    have e₁ := (comp_tensorPlace H a (tensorPlace b c)).trans
      (congrArg (tensorPlace _) (comp_tensorPlace H b c))
    have e₂ := (comp_tensorPlace H (tensorPlace a b) c).trans
      (congrArg (fun r => tensorPlace r _) (comp_tensorPlace H a b))
    exact (congrArg (IsNormal _ δ ψ X μ) e₂).mpr
      ((congrArg (IsNormal g δ ψ X μ) e₁).mp h').associator

/-- The left unitor forgets the empty summand. -/
theorem leftUnitor {g : S ⟶ N} {ρ : S.complex.Space → Fin 3 → ℝ}
    (h : IsFramedNormal g ψ ν lo hi G R ρ) (e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsFramedNormal ((λ_ S).hom ≫ g) ψ ν lo hi G R (tensorPlace e ρ) :=
  let ⟨F, hF⟩ := h
  ⟨F, hF.leftUnitor⟩

/-- The right unitor forgets the empty summand. -/
theorem rightUnitor {g : S ⟶ N} {ρ : S.complex.Space → Fin 3 → ℝ}
    (h : IsFramedNormal g ψ ν lo hi G R ρ) (e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsFramedNormal ((ρ_ S).hom ≫ g) ψ ν lo hi G R (tensorPlace ρ e) :=
  h.map_hom fun H δ X μ h' => by
    erw [comp_tensorPlace H _ _]
    exact h'.rightUnitor _

/-- The inverse left unitor drops the places of the empty summand. -/
theorem leftUnitor_inv {g : 𝟙_ (DefectObj D) ⊗ S ⟶ N} {ρ : S.complex.Space → Fin 3 → ℝ}
    {e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ}
    (h : IsFramedNormal g ψ ν lo hi G R (tensorPlace e ρ)) :
    IsFramedNormal ((λ_ S).inv ≫ g) ψ ν lo hi G R ρ :=
  let ⟨F, hF⟩ := h
  ⟨F, hF.leftUnitor_inv⟩

/-- The exchange of the middle two of four summands exchanges their places. -/
theorem tensorμ {g : (M ⊗ Q) ⊗ (P ⊗ T) ⟶ N}
    (h : IsFramedNormal g ψ ν lo hi G R (tensorPlace (tensorPlace a c) (tensorPlace b d))) :
    IsFramedNormal (MonoidalCategory.tensorμ M P Q T ≫ g) ψ ν lo hi G R
      (tensorPlace (tensorPlace a b) (tensorPlace c d)) :=
  h.map_hom fun H δ X μ h' => by
    have e₁ := (comp_tensorPlace H (tensorPlace a c) (tensorPlace b d)).trans
      (congrArg₂ tensorPlace (comp_tensorPlace H a c) (comp_tensorPlace H b d))
    have e₂ := (comp_tensorPlace H (tensorPlace a b) (tensorPlace c d)).trans
      (congrArg₂ tensorPlace (comp_tensorPlace H a b) (comp_tensorPlace H c d))
    exact (congrArg (IsNormal _ δ ψ X μ) e₂).mpr
      ((congrArg (IsNormal g δ ψ X μ) e₁).mp h').tensorμ

end IsFramedNormal

end DefectTQFT

end
