import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric


open CategoryTheory MonoidalCategory Limits

namespace ExteriorPowerWidening

abbrev V : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Fin 2 → ℤ)

noncomputable abbrev wedgeTwo : ModuleCat.{0} ℤ := exteriorPower V 2

theorem exteriorPower_one_int : Nonempty (exteriorPower V 1 ≅ V) :=
  ⟨((cokernelIsoOfEq (Sigma.hom_ext _ 0 fun i => Fin.elim0 i)).trans cokernelZeroIsoTarget).trans
    (ρ_ V)⟩

theorem unit_endomorphism_not_invertible :
    ¬ ∀ f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ), f ≠ 0 → IsIso f := by
  intro h
  have h2 : (2 : ℤ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ≠ 0 := by
    intro e
    have := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) =>
      f.hom (1 : ℤ)) e
    simp at this
    change (2 : ℤ) = 0 at this
    omega
  have hi := h _ h2
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective ((2 : ℤ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)))).1
    inferInstance (1 : ℤ)
  have hb : ∃ b : ℤ, 2 * b = 1 := ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hb
  omega

end ExteriorPowerWidening
