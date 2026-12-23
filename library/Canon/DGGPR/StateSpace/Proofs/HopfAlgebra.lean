import Canon.Lyubashenko.Proofs.MappingClass.LegAlgebra
import Canon.TensorCat.CoendComul

/-!
# The Hopf algebra structure of the coend

The coend `F = ∫ X ⊗ X∨` of a braided category with duals is a Hopf monoid.

## Main results

* `TensorCat.IsDualCoend.exists_hopfObj`: the multiplication, the counit and the comultiplication of
  the coend belong to a Hopf monoid.
* `TensorCat.IsDualCoendAntipode.exists_hopfObj`: its antipode is that of the coend.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The coend is a Hopf monoid with its multiplication, counit, comultiplication and antipode. -/
theorem IsDualCoendAntipode.exists_hopfObj {hF : IsDualCoend (𝟭 C) F i} {γ : F ⟶ F}
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m)
    {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε) {Δ : F ⟶ F ⊗ F}
    (hΔ : IsCoendComul (𝟭 C) F i Δ) :
    ∃ _ : HopfObj F, MonObj.mul = m ∧ ComonObj.counit = ε ∧ ComonObj.comul = Δ ∧
      HopfObj.antipode = γ :=
  hF.isLegFamily.exists_hopfObj hm.isLegMul (fun X => by simpa using hε.2 X)
    (fun X => by simpa using hΔ.2 X) fun X => by simpa using hγ.2 X

/-- **The coend is a Hopf monoid** with its multiplication, counit and comultiplication. -/
theorem IsDualCoend.exists_hopfObj (hF : IsDualCoend (𝟭 C) F i) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε)
    {Δ : F ⟶ F ⊗ F} (hΔ : IsCoendComul (𝟭 C) F i Δ) :
    ∃ _ : HopfObj F, MonObj.mul = m ∧ ComonObj.counit = ε ∧ ComonObj.comul = Δ := by
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  obtain ⟨H, h₁, h₂, h₃, -⟩ := hγ.exists_hopfObj hm hε hΔ
  exact ⟨H, h₁, h₂, h₃⟩

end TensorCat
