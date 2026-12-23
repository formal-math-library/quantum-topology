/-
Squares over equivalences whose mates are invertible.
-/
import Canon.Lemmas.Bicategory.MateEquivalence

/-!
# Squares with invertible mates over equivalences

* `CategoryTheory.Bicategory.isIso_of_isIso_mateEquiv`: a square whose vertical 1-cells are
  equivalences is invertible if its mate is.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 2-cell in a square whose two vertical 1-cells are equivalences is invertible if its mate
is. -/
theorem isIso_of_isIso_mateEquiv {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
    {l₂ : e ⟶ f} {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (hg : IsEquivalence g)
    (hh : IsEquivalence h) (σ : g ≫ l₂ ⟶ l₁ ≫ h) [IsIso (mateEquiv adj₁ adj₂ σ)] : IsIso σ := by
  obtain ⟨g', ⟨ηg⟩, ⟨εg⟩⟩ := hg
  obtain ⟨h', ⟨ηh⟩, ⟨εh⟩⟩ := hh
  let Eg := Equivalence.mkOfAdjointifyCounit ηg εg
  let Eh := Equivalence.mkOfAdjointifyCounit ηh εh
  let adj₃ : g ⊣ g' := ⟨Eg.unit.hom, Eg.counit.hom, Eg.left_triangle_hom, Eg.right_triangle_hom⟩
  let adj₄ : h ⊣ h' := ⟨Eh.unit.hom, Eh.counit.hom, Eh.left_triangle_hom, Eh.right_triangle_hom⟩
  have : IsIso adj₃.unit := inferInstanceAs (IsIso ηg.hom)
  have : IsIso adj₄.counit := inferInstanceAs (IsIso Eh.counit.hom)
  have i₁ : IsIso (mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ σ)) := by
    rw [mateEquiv_apply']
    unfold bicategoricalComp
    infer_instance
  rw [iterated_mateEquiv_conjugateEquiv adj₁ adj₂ adj₃ adj₄ σ] at i₁
  exact conjugateEquiv_of_iso (adj₁.comp adj₄) (adj₃.comp adj₂) σ

end CategoryTheory.Bicategory
