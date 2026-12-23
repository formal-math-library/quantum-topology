import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Flat.Basic

/-!
# The Čech complex of a flat module

The Čech complex of a finite family of opens vanishes above the number of opens, and for an
affine cover of a separated scheme and a quasi-coherent module flat over the base its terms are
flat.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {ι : Type} [LinearOrder ι]
  [Fintype ι] (U : ι → X.Opens) (M : X.Modules)

/-- The Čech complex vanishes above the number of opens. -/
instance isStrictlyLE_cechModuleComplex :
    (cechModuleComplex f U M).IsStrictlyLE (Fintype.card ι : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = i := ⟨i.toNat, by lia⟩
  have : IsEmpty (FinsetComplex.Simplex ι k) := ⟨fun s ↦ by
    have := s.1.card_le_univ
    have := s.2
    lia⟩
  exact ((IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun s ↦ isEmptyElim s)).of_iso
    ((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso ComplexShape.embeddingUpNat rfl)

variable {U M}

omit [LinearOrder ι] [Fintype ι] in
/-- A component of the Čech complex of a flat module on an affine intersection is flat. -/
lemma flat_cechModuleSystem_obj [M.IsQuasicoherent] (hM : IsFlatOverSpec f M) {s : Finset ι}
    (hs : IsAffineOpen (s.inf U)) : Module.Flat A ((cechModuleSystem f U M).obj s) := by
  let := sectionsModuleOver f M (s.inf U)
  have := flat_sections_of_isFlatOver f hM hs
  exact Module.Flat.of_linearEquiv
    ({ cechTermEquiv f U M s with map_smul' := cechTermEquiv_smul f U M s } :
      (cechModuleSystem f U M).obj s ≃ₗ[A] Γ(M, s.inf U))

/-- The terms of the Čech complex of a flat quasi-coherent module are flat. -/
theorem flat_cechModuleComplex [X.IsSeparated] [M.IsQuasicoherent] (hM : IsFlatOverSpec f M)
    (haff : ∀ i, IsAffineOpen (U i)) (n : ℤ) :
    Module.Flat A ((cechModuleComplex f U M).X n) := by
  by_cases hn : ∃ k : ℕ, (k : ℤ) = n
  · obtain ⟨k, hk⟩ := hn
    have (s : FinsetComplex.Simplex ι k) : Module.Flat A ((cechModuleSystem f U M).obj s.1) :=
      flat_cechModuleSystem_obj f hM
        (isAffineOpen_finsetInf haff (Finset.card_pos.mp (by have := s.2; lia)))
    classical
    have : Module.Flat A
        (∀ s : FinsetComplex.Simplex ι k, (cechModuleSystem f U M).obj s.1) :=
      Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A (FinsetComplex.Simplex ι k)
        fun s ↦ (cechModuleSystem f U M).obj s.1).symm
    exact Module.Flat.of_linearEquiv
      (((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso ComplexShape.embeddingUpNat
        hk) ≪≫ ModuleCat.piIsoPi fun s : FinsetComplex.Simplex ι k ↦
          (cechModuleSystem f U M).obj s.1).toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero
      ((FinsetComplex.complex (cechModuleSystem f U M)).isZero_extend_X
        ComplexShape.embeddingUpNat n (fun k hk ↦ hn ⟨k, hk⟩))
    exact inferInstanceAs (Module.Flat A
      (((FinsetComplex.complex (cechModuleSystem f U M)).extend
        ComplexShape.embeddingUpNat).X n))

end AlgebraicGeometry.Scheme.Modules
