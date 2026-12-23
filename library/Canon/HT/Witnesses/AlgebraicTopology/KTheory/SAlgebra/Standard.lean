import Canon.AlgebraicTopology.KTheory.SAlgebra.Standard
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.LinearAlgebra.Dimension.Free

open CategoryTheory Limits

namespace HT.Witnesses.AlgebraicTopology.KTheory.SAlgebra.Standard

/-- The coordinate spaces `ℚⁿ`, `n : ℕ`, as objects of `ModuleCat ℚ`. -/
abbrev coordSpace (n : ℕ) : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin n → ℚ)

/-- The full subcategory of `ModuleCat ℚ` on the coordinate spaces `ℚⁿ`. -/
abbrev coordSpaces : ObjectProperty (ModuleCat.{0} ℚ) := ObjectProperty.ofObj coordSpace

/-- The pushout of two finite modules over a finite module is finite (it is a quotient
of `B' × B`). -/
theorem finite_pushout {A B B' : ModuleCat.{0} ℚ} (i : A ⟶ B) (f : A ⟶ B')
    [Module.Finite ℚ B] [Module.Finite ℚ B'] :
    Module.Finite ℚ (pushout f i : ModuleCat.{0} ℚ) := by
  let φ : (B' × B) →ₗ[ℚ] (pushout f i : ModuleCat.{0} ℚ) :=
    (pushout.inl f i).hom.coprod (pushout.inr f i).hom
  have : Epi (ModuleCat.ofHom φ) := ⟨fun {Z} g h hgh => by
    apply pushout.hom_ext
    · ext x
      simpa [φ] using congrArg (fun k => k.hom (x, 0)) hgh
    · ext x
      simpa [φ] using congrArg (fun k => k.hom (0, x)) hgh⟩
  exact Module.Finite.of_surjective φ ((ModuleCat.epi_iff_surjective _).1 this)

/-- The coordinate spaces are closed under pushouts in `ModuleCat ℚ` (along any map). -/
theorem coordSpaces_pushout {A B B' : ModuleCat.{0} ℚ} (i : A ⟶ B) (f : A ⟶ B')
    (hB : coordSpaces B) (hB' : coordSpaces B') :
    ∃ (Q : ModuleCat.{0} ℚ) (u : B ⟶ Q) (u' : B' ⟶ Q), IsPushout f i u' u ∧ coordSpaces Q := by
  obtain ⟨n⟩ := hB
  obtain ⟨n'⟩ := hB'
  have := finite_pushout i f
  let Q₀ : ModuleCat.{0} ℚ := pushout f i
  let e : Q₀ ≅ coordSpace (Module.finrank ℚ Q₀) := (Module.finBasis ℚ Q₀).equivFun.toModuleIso
  refine ⟨_, pushout.inr f i ≫ e.hom, pushout.inl f i ≫ e.hom, ?_, ⟨_⟩⟩
  exact (IsPushout.of_hasPushout f i).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp) (by simp) (by simp)

/-- The coordinate spaces `ℚⁿ` (`n : ℕ`) form a standard subcategory of `ℚ`-modules for the
injective linear maps (monomorphisms) as cofibrations: a small full subcategory containing the
trivial module `ℚ⁰`, closed under pushouts along cofibrations. A model, over the ring `ℚ`, of
EKMM's standard subcategories of `R`-modules (Rings, modules, and algebras in stable homotopy
theory, §VI.3, p. 111). -/
theorem coordSpaces_isStandardSubcategory :
    HomotopicalAlgebra.IsStandardSubcategory.{0}
      (MorphismProperty.monomorphisms (ModuleCat.{0} ℚ)) coordSpaces where
  small := inferInstance
  exists_isZero := ⟨coordSpace 0, ⟨0⟩, ModuleCat.isZero_of_subsingleton _⟩
  pushout_mem i f _ _ hB hB' := coordSpaces_pushout i f hB hB'

end HT.Witnesses.AlgebraicTopology.KTheory.SAlgebra.Standard
