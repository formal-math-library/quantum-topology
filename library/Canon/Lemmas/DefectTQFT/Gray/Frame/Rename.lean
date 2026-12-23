/-
Structure morphisms before framed normal forms.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Structure
import Canon.Lemmas.DefectTQFT.Gray.Frame.Framed
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Laws

/-!
# Structure morphisms before framed normal forms

Unitors and associators before a normal form along a frame only rename its places.

## Main results

* `DefectTQFT.IsFrameNormal.leftUnitor`, `DefectTQFT.IsFrameNormal.leftUnitor_inv`,
  `DefectTQFT.IsFrameNormal.rightUnitor_inv`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {S N : DefectObj D} {ψ : N.complex.Space → Fin 3 → ℝ}
  {ν : (Fin 3 → ℝ) → Mark D.Label} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ}
  {G : (Fin 3 → ℝ) → Mark D.Label} {R : Set (Fin 3 → ℝ)} {ρ : S.complex.Space → Fin 3 → ℝ}
  {e : (DefectObj.empty D).complex.Space → Fin 3 → ℝ}

/-- The left unitor before a normal form forgets the empty summand. -/
theorem IsFrameNormal.leftUnitor {g : S ⟶ N} (h : IsFrameNormal g ψ ν F lo hi G R ρ) :
    IsFrameNormal ((λ_ S).hom ≫ g) ψ ν F lo hi G R (tensorPlace e ρ) := by
  obtain ⟨δ, hn⟩ := h.normal
  refine ⟨h.frame, ⟨δ, ?_⟩, h.boundary⟩
  exact (congrArg (IsNormal _ δ ψ _ _) (comp_tensorPlace F.symm e ρ)).mpr (hn.leftUnitor _)

/-- The inverse left unitor before a normal form drops the places of the empty summand. -/
theorem IsFrameNormal.leftUnitor_inv {g : 𝟙_ (DefectObj D) ⊗ S ⟶ N}
    (h : IsFrameNormal g ψ ν F lo hi G R (tensorPlace e ρ)) :
    IsFrameNormal ((λ_ S).inv ≫ g) ψ ν F lo hi G R ρ := by
  obtain ⟨δ, hn⟩ := h.normal
  exact ⟨h.frame, ⟨δ, IsNormal.leftUnitor_inv
    ((congrArg (IsNormal _ δ ψ _ _) (comp_tensorPlace F.symm e ρ)).mp hn)⟩, h.boundary⟩

/-- The inverse right unitor before a normal form drops the places of the empty summand. -/
theorem IsFrameNormal.rightUnitor_inv {g : S ⊗ 𝟙_ (DefectObj D) ⟶ N}
    (h : IsFrameNormal g ψ ν F lo hi G R (tensorPlace ρ e)) :
    IsFrameNormal ((ρ_ S).inv ≫ g) ψ ν F lo hi G R ρ := by
  obtain ⟨δ, hn⟩ := h.normal
  exact ⟨h.frame, ⟨δ, IsNormal.rightUnitor_inv
    ((congrArg (IsNormal _ δ ψ _ _) (comp_tensorPlace F.symm ρ e)).mp hn)⟩, h.boundary⟩

end DefectTQFT

end
