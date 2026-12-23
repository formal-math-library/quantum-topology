import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Exactness of a sequence of sheaves of modules is local

A module is zero if its restrictions to the members of an open cover are, and restriction to an
open subscheme is exact; so a sequence of modules that is short exact on each member of a cover
is short exact. This is how a filtration of a representation gives one of associated bundles.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Restriction to an open subscheme preserves limits. -/
instance preservesLimits_restrictFunctor (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesLimits (restrictFunctor f) := by
  have : ReflectsLimits (toPresheaf X) := reflectsLimits_of_reflectsIsomorphisms
  let e : restrictFunctor f ⋙ toPresheaf X ≅
      toPresheaf Y ⋙ (Functor.whiskeringLeft _ _ Ab).obj f.opensFunctor.op :=
    NatIso.ofComponents (fun M ↦ NatIso.ofComponents (fun U ↦ M.restrictAppIso f U.unop)
      (fun _ ↦ by exact (Category.comp_id _).trans (Category.id_comp _).symm))
      (fun _ ↦ by ext; rfl)
  have hY : PreservesLimitsOfSize.{u, u} (toPresheaf Y) := inferInstance
  have hW : PreservesLimitsOfSize.{u, u}
      ((Functor.whiskeringLeft _ _ Ab.{u}).obj f.opensFunctor.op) := ⟨inferInstance⟩
  have : PreservesLimitsOfSize.{u, u}
      (toPresheaf Y ⋙ (Functor.whiskeringLeft _ _ Ab.{u}).obj f.opensFunctor.op) :=
    @comp_preservesLimits _ _ _ _ _ _ _ _ hY hW
  have : PreservesLimits (restrictFunctor f ⋙ toPresheaf X) := preservesLimits_of_natIso e.symm
  exact preservesLimits_of_reflects_of_preserves (restrictFunctor f) (toPresheaf X)

/-- A module whose restrictions to the members of an open cover are zero is zero. -/
theorem isZero_of_restrict (M : X.Modules) {ι : Type*} (U : ι → X.Opens)
    (hU : ∀ x : X, ∃ i, x ∈ U i) (h : ∀ i, IsZero (M.restrict (U i).ι)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext _ _ fun V ↦ AddCommGrpCat.ext fun s ↦ ?_
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun i ↦ V ⊓ U i) V
    (fun i ↦ homOfLE inf_le_left) (fun x hx ↦ ?_) _ _ fun i ↦ ?_
  · obtain ⟨i, hi⟩ := hU x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx, hi⟩
  · have hle : V ⊓ U i ≤ U i := inf_le_right
    have hVi : (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ (V ⊓ U i)) = V ⊓ U i := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
      exact hle
    have hzero : ∀ t : Γ(M, V ⊓ U i), t = 0 := by
      rw [← hVi]
      intro t
      have h0 := congrArg (fun φ : M.restrict (U i).ι ⟶ M.restrict (U i).ι ↦
        (φ.app ((U i).ι ⁻¹ᵁ (V ⊓ U i))).hom t) ((IsZero.iff_id_eq_zero _).mp (h i))
      exact h0
    exact (hzero _).trans (hzero _).symm

/-- A sequence of modules that is short exact on each member of an open cover is short exact. -/
theorem shortExact_of_restrict (S : ShortComplex X.Modules) {ι : Type*} (U : ι → X.Opens)
    (hU : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, (S.map (restrictFunctor (U i).ι)).ShortExact) : S.ShortExact := by
  have hz : ∀ (M : X.Modules), (∀ i, IsZero ((restrictFunctor (U i).ι).obj M)) → IsZero M :=
    fun M hM ↦ isZero_of_restrict M U hU hM
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.exact_iff_isZero_homology]
    refine hz _ fun i ↦ ((ShortComplex.exact_iff_isZero_homology _).mp (h i).exact).of_iso ?_
    exact (S.mapHomologyIso (restrictFunctor (U i).ι)).symm
  · refine Preadditive.mono_of_isZero_kernel _ (hz _ fun i ↦ ?_)
    have := (h i).mono_f
    exact (isZero_kernel_of_mono ((S.map (restrictFunctor (U i).ι)).f)).of_iso
      (PreservesKernel.iso (restrictFunctor (U i).ι) S.f)
  · refine Preadditive.epi_of_isZero_cokernel _ (hz _ fun i ↦ ?_)
    have := (h i).epi_g
    exact (isZero_cokernel_of_epi ((S.map (restrictFunctor (U i).ι)).g)).of_iso
      (PreservesCokernel.iso (restrictFunctor (U i).ι) S.g)

end AlgebraicGeometry.Scheme.Modules
