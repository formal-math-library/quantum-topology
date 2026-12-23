import Canon.Lemmas.ClassicalLanglands.DeRham.ClosedFunctions
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# The amplitude of de Rham cohomology

Let `X` be smooth of relative dimension `d` over a field of characteristic zero and `M` a left
D-module. On an injective resolution of `M` the groups `Ext^m(O_X, M)` are computed by the closed
global forms of degree zero, and the short exact sequences of closed forms reduce their vanishing to
that of the cohomology of the sheaves of forms with values in `M`. If the latter have none above
degree `r`, then `Ext^m(O_X, M) = 0` for `m > d + r`. For quasi-coherent `M` this applies with
`r = 0` on an affine scheme and with `r = d` on a separated Noetherian one.

## Main results

* `ClassicalLanglands.subsingleton_ext_of_openCohomology_eq_zero`: the general bound.
* `ClassicalLanglands.subsingleton_ext_of_isAffine`: affine schemes.
* `ClassicalLanglands.subsingleton_ext_of_isSeparated`: separated Noetherian schemes.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open CategoryTheory.Abelian

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} (d : ℕ)
  [SmoothOfRelativeDimension d X.hom] [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (I : InjectiveResolution M)

include d in
/-- There are no closed forms of degree above the dimension. -/
theorem isZero_closedFormsComplex_X {j : ℕ} (hj : d < j) (m : ℕ) :
    IsZero ((closedFormsComplex I j).X m) := by
  have : Subsingleton ((formsComplex I j).X m) := ⟨fun η η' =>
    (relativeForm_eq_zero_of_lt (d := d) hj (ofGlobalForms η)).trans
      (relativeForm_eq_zero_of_lt (d := d) hj (ofGlobalForms η')).symm⟩
  have : Subsingleton ((closedFormsComplex I j).X m) :=
    ((ModuleCat.mono_iff_injective ((closedFormsι I j).f m)).1 inferInstance).subsingleton
  exact ModuleCat.isZero_of_subsingleton _

include d in
/-- The complexes of closed forms of degree above the dimension have no homology. -/
theorem isZero_homology_closedFormsComplex_of_lt {j : ℕ} (hj : d < j) (m : ℕ) :
    IsZero ((closedFormsComplex I j).homology m) :=
  ((closedFormsComplex I j).exactAt_iff_isZero_homology m).1
    (ShortComplex.exact_of_isZero_X₂ _ (isZero_closedFormsComplex_X d I hj m))

variable {r : ℕ} (h : ∀ j m : ℕ, r ≤ m → ∀ α : Scheme.Modules.openCohomology (⊤ : X.left.Opens)
  ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj M)) (m + 1), α = 0)

include h in
/-- The complexes of closed forms of degree `j` have no homology in degree `m` for
`d + r < m + j`. -/
theorem isZero_homology_closedFormsComplex : ∀ (e j : ℕ), d < j + e → ∀ m : ℕ, d + r < m + j →
    IsZero ((closedFormsComplex I j).homology m) := by
  intro e
  induction e with
  | zero => exact fun j hj m _ => isZero_homology_closedFormsComplex_of_lt d I hj m
  | succ e ih =>
    intro j hj m hm
    rcases lt_or_ge d j with hdj | hdj
    · exact isZero_homology_closedFormsComplex_of_lt d I hdj m
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hex := (closedFormsSequence_shortExact I j).homology_exact₁ m (m + 1) (by simp)
    refine hex.isZero_X₂ ?_ ?_
    · exact (ih (j + 1) (by omega) m (by omega)).eq_of_src _ _
    · exact (isZero_homology_formsComplex I j (h j m (by omega))).eq_of_tgt _ _

attribute [local instance] SheafOfModules.hasExt

include h in
/-- **`Ext^m(O_X, M)` vanishes for `m > d + r`** if the sheaves of forms with values in `M` have no
cohomology above degree `r`. -/
theorem subsingleton_ext_of_openCohomology_eq_zero {m : ℕ} (hm : d + r < m) :
    Subsingleton (Ext (structureModule X) M m) := by
  have := SheafOfModules.isGrothendieckAbelian.{u} (differentialOperatorSheaf X)
  let I : InjectiveResolution M := InjectiveResolution.of _
  exact I.subsingleton_ext_of_isZero_homology k _ m
    ((isZero_homology_closedFormsComplex d I h (d + 1) 0 (by omega) m hm).of_iso
      (HomologicalComplex.homologyMapIso (asIso (homComplexToClosedForms I)) m))

variable (hM : isQuasicoherentDModule X M)

include hM in
/-- **On an affine scheme of dimension `d` the groups `Ext^m(O_X, M)` vanish for `m > d`.** -/
theorem subsingleton_ext_of_isAffine [IsAffine X.left] {m : ℕ} (hm : d < m) :
    Subsingleton (Ext (structureModule X) M m) := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  refine subsingleton_ext_of_openCohomology_eq_zero d (r := 0) (fun j m _ α => ?_) hm
  have := isQuasicoherent_relativeForms_id (i := j) (N := (forgetAction X).obj M)
  exact Scheme.Modules.isAcyclicOn_of_isAffineOpen (isAffineOpen_top X.left) m α

include hM in
/-- **On a separated Noetherian scheme of dimension `d` the groups `Ext^m(O_X, M)` vanish for
`m > 2d`.** -/
theorem subsingleton_ext_of_isSeparated [X.left.IsSeparated] [IsNoetherian X.left] {m : ℕ}
    (hm : 2 * d < m) : Subsingleton (Ext (structureModule X) M m) := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  refine subsingleton_ext_of_openCohomology_eq_zero d (r := d) (fun j m hm α => ?_) (by omega)
  have := isQuasicoherent_relativeForms_id (i := j) (N := (forgetAction X).obj M)
  exact Scheme.Modules.openCohomology_top_eq_zero_of_topologicalKrullDim_le _
    (topologicalKrullDim_le_of_smoothOfRelativeDimension X d) hm α

end ClassicalLanglands

end
