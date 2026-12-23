import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.SectionsModel
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Resolution

/-!
# Exactness of the Čech complex from vanishing of cohomology

On a separated scheme the Čech complex of a quasi-coherent module for a finite affine cover is
exact in every degree in which the cohomology of the module vanishes. In degree zero the
cohomology consists of the global sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exactAt_cechModuleComplex_of_forall_openCohomology_eq_zero`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {ι : Type} [LinearOrder ι]
  [Fintype ι] {U : ι → X.Opens} (M : X.Modules)

/-- The Čech complex lives in non-negative degrees. -/
lemma exactAt_cechModuleComplex_of_neg {i : ℤ} (hi : i < 0) :
    (cechModuleComplex f U M).ExactAt i :=
  (FinsetComplex.complex (cechModuleSystem f U M)).extend_exactAt _ i fun k hk ↦ by
    simp [ComplexShape.embeddingUpNat] at hk
    omega

/-- If a module has no global sections then its Čech complex is exact in degree zero. -/
lemma exactAt_cechModuleComplex_zero (hU : ⨆ i, U i = ⊤) (h : Subsingleton Γ(M, ⊤)) :
    (cechModuleComplex f U M).ExactAt 0 := by
  obtain ⟨e, -, -⟩ := exists_equiv_cechModuleComplex_cocycles f U M hU
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨0, (map_zero _).trans
    (congrArg Subtype.val (e.injective (Subsingleton.elim (e 0) (e ⟨x, hx⟩))))⟩

/-- The Čech complex of a quasi-coherent module on a separated scheme for a finite affine cover is
exact in each degree in which the cohomology of the module vanishes. -/
theorem exactAt_cechModuleComplex_of_forall_openCohomology_eq_zero [X.IsSeparated]
    [M.IsQuasicoherent] (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i)) {n : ℕ}
    (h : ∀ α : openCohomology (⊤ : X.Opens) M n, α = 0) :
    (cechModuleComplex f U M).ExactAt n := by
  cases n with
  | zero =>
    refine exactAt_cechModuleComplex_zero f M hU ⟨fun s t ↦ ?_⟩
    refine (freeOpenEquiv ⊤ M).symm.injective ((Abelian.Ext.mk₀_bijective _ _).1 ?_)
    exact (h _).trans (h _).symm
  | succ n =>
    have hterm (k : ℕ) : ((cechComplex U M).X k).IsAcyclicOn ⊤ :=
      isAcyclicOn_pi fun s : FinsetComplex.Simplex ι k ↦ by
        have hs := isAffineOpen_finsetInf haff (Finset.card_pos.mp (by omega : 0 < s.1.card))
        exact isAcyclicOn_extendOpen hs M (by simpa using hs)
    have := (exact_cechAugmentation M hU).2
    have hex := (forall_openCohomology_eq_zero_iff (cechAugmentation U M)
      (cechAugmentation_comp_d U M) (exact_cechAugmentation M hU).1 (exact_cechComplex M hU)
      hterm n).1 h
    have hS : (((sectionsFunctor f).mapHomologicalComplex _).obj (cechComplex U M)).ExactAt
        (n + 1) := by
      rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      exact fun x hx ↦ hex x hx
    exact ((HomologicalComplex.extend_exactAt_iff _ ComplexShape.embeddingUpNat rfl).2 hS).of_iso
      ((HomologicalComplex.mapExtendIso (sectionsFunctor f) (cechComplex U M)
        ComplexShape.embeddingUpNat).symm ≪≫ sectionsCechIso f U M)

end AlgebraicGeometry.Scheme.Modules
