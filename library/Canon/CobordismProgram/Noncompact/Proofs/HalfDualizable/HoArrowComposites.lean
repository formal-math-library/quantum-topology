import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Kernel

/-!
# Composites of classes of arrows

In a Segal space composites of classes of arrows are associative, and those of invertible ones
are invertible.

## Main results

* `CobordismProgram.Noncompact.isComposite_assoc`, `isIso_of_isComposite`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram.Noncompact

variable {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z) {u v w uv vw x : HoArrow Z}

include hZ in
/-- Composites are associative. -/
theorem isComposite_assoc (h₁ : HoArrow.IsComposite u v uv) (h₂ : HoArrow.IsComposite v w vw) :
    HoArrow.IsComposite uv w x ↔ HoArrow.IsComposite u vw x := by
  have e₁ := h₁.endpoints.1
  have e₄ := h₂.endpoints.1
  obtain ⟨x₀, x₁, c⟩ := u
  obtain ⟨x₁', x₂, d⟩ := v
  obtain ⟨x₂', x₃, k⟩ := w
  obtain rfl : x₁ = x₁' := e₁
  obtain rfl : x₂ = x₂' := e₄
  let f : (⟨x₀⟩ : HoPoint hZ) ⟶ ⟨x₁⟩ := c
  let g : (⟨x₁⟩ : HoPoint hZ) ⟶ ⟨x₂⟩ := d
  let l : (⟨x₂⟩ : HoPoint hZ) ⟶ ⟨x₃⟩ := k
  obtain rfl : uv = HoPoint.arrow (f ≫ g) := h₁.unique hZ (HoPoint.isComposite_arrow f g)
  obtain rfl : vw = HoPoint.arrow (g ≫ l) := h₂.unique hZ (HoPoint.isComposite_arrow g l)
  have h := HoPoint.isComposite_arrow (f ≫ g) l
  have h' := HoPoint.isComposite_arrow f (g ≫ l)
  rw [← Category.assoc] at h'
  exact ⟨fun e ↦ (HoArrow.IsComposite.unique hZ e h) ▸ h',
    fun e ↦ (HoArrow.IsComposite.unique hZ e h') ▸ h⟩

include hZ in
/-- Composites of invertible arrows are invertible. -/
theorem isIso_of_isComposite (h : HoArrow.IsComposite u v w) (hu : u.IsIso) (hv : v.IsIso) :
    w.IsIso := by
  have e₁ := h.endpoints.1
  obtain ⟨x₀, x₁, c⟩ := u
  obtain ⟨x₁', x₂, d⟩ := v
  obtain rfl : x₁ = x₁' := e₁
  let f : (⟨x₀⟩ : HoPoint hZ) ⟶ ⟨x₁⟩ := c
  let g : (⟨x₁⟩ : HoPoint hZ) ⟶ ⟨x₂⟩ := d
  obtain rfl : w = HoPoint.arrow (f ≫ g) := h.unique hZ (HoPoint.isComposite_arrow f g)
  have : IsIso f := (HoPoint.isIso_iff f).2 hu
  have : IsIso g := (HoPoint.isIso_iff g).2 hv
  exact (HoPoint.isIso_iff _).1 inferInstance

end CobordismProgram.Noncompact

end
