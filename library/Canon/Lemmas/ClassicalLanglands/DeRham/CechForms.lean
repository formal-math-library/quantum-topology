import Canon.Lemmas.ClassicalLanglands.DeRham.AcyclicResolution
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechDirectImage

/-!
# De Rham cohomology by Čech resolutions

On a smooth separated scheme over a field of characteristic zero the forms with values in the
Čech resolution of `O_X` for a finite affine cover have no higher cohomology, each term being a
product of extensions from affine opens of coherent sheaves. So the total complex of global forms
with values in this resolution computes de Rham cohomology.

## Main results

* `ClassicalLanglands.hasAcyclicForms_cech`
* `ClassicalLanglands.nonempty_ext_linearEquiv_cech`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open CategoryTheory.Abelian

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsSeparated X.hom] {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → X.left.Opens}

/-- The forms with values in the Čech resolution of `O_X` have no higher cohomology. -/
theorem hasAcyclicForms_cech (haff : ∀ i, IsAffineOpen (U i)) :
    HasAcyclicForms (cechPlus U (structureModule X)).obj := by
  intro j n
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec (structureMap X)
  let G := forgetAction X ⋙ relativeForms (𝟙 X) j
  change (G.obj ((cechPlus U (structureModule X)).obj.X n)).IsAcyclicOn ⊤
  by_cases hn : ∃ l : ℕ, (l : ℤ) = n
  · obtain ⟨l, hl⟩ := hn
    refine Scheme.Modules.IsAcyclicOn.of_iso
      (G.mapIso ((cech U (structureModule X)).extendXIso ComplexShape.embeddingUpNat hl).symm) ?_
    refine Scheme.Modules.IsAcyclicOn.of_iso (PreservesProduct.iso G
      (fun s : FinsetComplex.Simplex κ l => (cechSys U (structureModule X)).obj s.1)).symm
      (Scheme.Modules.isAcyclicOn_pi fun s => ?_)
    have hs : IsAffineOpen (s.1.inf U) :=
      Scheme.Modules.isAffineOpen_finsetInf haff (Finset.card_pos.mp (by have := s.2; omega))
    refine Scheme.Modules.IsAcyclicOn.of_iso
      (relativeFormsExtendIso (s.1.inf U) (structureModule X) j).symm ?_
    have := (coherent_relativeForms (i := j)
      (coherent_forgetAction_structureModule (X := X))).isQuasicoherent
    exact Scheme.Modules.isAcyclicOn_extendOpen hs _ (by simpa using hs)
  · exact Scheme.Modules.isAcyclicOn_of_isZero (G.map_isZero
      ((cech U (structureModule X)).isZero_extend_X ComplexShape.embeddingUpNat n
        fun l hl => hn ⟨l, hl⟩)) ⊤

attribute [local instance] hasExt_differentialOperatorSheaf

/-- **De Rham cohomology is the cohomology of the total Čech–de Rham complex.** -/
theorem nonempty_ext_linearEquiv_cech (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (m : ℕ) :
    Nonempty (Ext (structureModule X) (structureModule X) m ≃ₗ[k]
      ((globalDeRham X).obj (cechPlus U (structureModule X)).obj).homology (m : ℤ)) := by
  have := quasiIso_cechResolution (structureModule X) hU
  have : (cechPlus U (structureModule X)).obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE ((cech U (structureModule X)).extend
      ComplexShape.embeddingUpNat) 0)
  exact nonempty_ext_linearEquiv_homology (cechResolution U (structureModule X))
    (hasAcyclicForms_cech haff) m

end ClassicalLanglands

end
