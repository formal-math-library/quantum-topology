import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Dévissage along projective dimension

Let `Φ` be a functor from the modules over a Noetherian ring to complexes that keeps short exact
sequences short exact, for instance a bar complex that is exact in its first variable.  What holds
for the values at finitely generated projective modules holds for the values at finitely generated
modules of finite projective dimension, with the degrees widened by that dimension: finiteness
and bounds of cohomology, and invertibility in cohomology of a natural transformation.

## Main results

* `CochainComplex.finite_and_bounded_of_projectiveDimension`
* `CochainComplex.quasiIso_of_projectiveDimension`
-/

universe v u w w'

open CategoryTheory Limits

namespace CochainComplex

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [Small.{v} A]

/-- An induction along projective dimension for finitely generated modules over a Noetherian
ring. -/
theorem induction_projectiveDimension (motive : ℕ → ModuleCat.{v} A → Prop)
    (h0 : ∀ M : ModuleCat.{v} A, Module.Finite A M → Projective M → motive 0 M)
    (hstep : ∀ (d : ℕ) (S : ShortComplex (ModuleCat.{v} A)), S.ShortExact →
      Module.Finite A S.X₂ → Projective S.X₂ → motive d S.X₁ → motive (d + 1) S.X₃)
    (d : ℕ) (M : ModuleCat.{v} A) [Module.Finite A M] [HasProjectiveDimensionLE M d] :
    motive d M := by
  induction d generalizing M with
  | zero => exact h0 M ‹_› ((projective_iff_hasProjectiveDimensionLE_zero M).2 ‹_›)
  | succ d ih =>
    rcases Module.exists_finite_presentation A M with ⟨P, _, _, _, _, f, hf⟩
    let S : ShortComplex (ModuleCat.{v} A) := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hP : Projective S.X₂ := ModuleCat.projective_of_free (Module.Free.chooseBasis A P)
    have : HasProjectiveDimensionLE S.X₁ d := (hS.hasProjectiveDimensionLT_X₃_iff d hP).1 ‹_›
    have : Module.Finite A S.X₁ := inferInstanceAs (Module.Finite A (LinearMap.ker f))
    exact hstep d S hS (inferInstanceAs (Module.Finite A P)) hP (ih S.X₁)

variable {D : Type w'} [CommRing D] [IsNoetherianRing D]

/-- The middle of an exact sequence of modules with finitely generated ends is finitely
generated. -/
theorem finite_of_exact {S : ShortComplex (ModuleCat.{w} D)} (h : S.Exact)
    (h₁ : Module.Finite D S.X₁) (h₃ : Module.Finite D S.X₃) : Module.Finite D S.X₂ := by
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker S.g.hom ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, ← h.moduleCat_range_eq_ker, LinearMap.range_eq_map]
    exact h₁.fg_top.map _

variable (Φ : ModuleCat.{v} A ⥤ CochainComplex (ModuleCat.{w} D) ℤ)
  [Φ.PreservesZeroMorphisms]
  (hΦ : ∀ S : ShortComplex (ModuleCat.{v} A), S.ShortExact → (S.map Φ).ShortExact)

include hΦ in
/-- A functor exact on short exact sequences, with finitely generated cohomology in the degrees
`[a, b]` only at finitely generated projective modules, has finitely generated cohomology, in
degrees `[a - d, b]` only, at finitely generated modules of projective dimension at most `d`. -/
theorem finite_and_bounded_of_projectiveDimension (a b : ℤ)
    (hproj : ∀ P : ModuleCat.{v} A, Module.Finite A P → Projective P →
      ∀ i, Module.Finite D ((Φ.obj P).homology i) ∧
        (i < a ∨ b < i → IsZero ((Φ.obj P).homology i)))
    (d : ℕ) (M : ModuleCat.{v} A) [Module.Finite A M] [HasProjectiveDimensionLE M d] (i : ℤ) :
    Module.Finite D ((Φ.obj M).homology i) ∧
      (i < a - d ∨ b < i → IsZero ((Φ.obj M).homology i)) := by
  refine induction_projectiveDimension (fun d M => ∀ i, Module.Finite D ((Φ.obj M).homology i) ∧
      (i < a - d ∨ b < i → IsZero ((Φ.obj M).homology i))) ?_ ?_ d M i
  · intro P hfin hP i
    simpa using hproj P hfin hP i
  · intro d S hS hfin hP ih i
    have hT := hΦ S hS
    have hex := hT.homology_exact₃ i (i + 1) rfl
    obtain ⟨hfin₂, hzero₂⟩ := hproj S.X₂ hfin hP i
    obtain ⟨hfin₁, hzero₁⟩ := ih (i + 1)
    refine ⟨finite_of_exact hex hfin₂ hfin₁, fun h => ?_⟩
    rcases h with h | h
    · exact hex.isZero_X₂ ((hzero₂ (Or.inl (by omega))).eq_of_src _ _)
        ((hzero₁ (Or.inl (by omega))).eq_of_tgt _ _)
    · exact hex.isZero_X₂ ((hzero₂ (Or.inr h)).eq_of_src _ _)
        ((hzero₁ (Or.inr (by omega))).eq_of_tgt _ _)

omit [IsNoetherianRing D] in
include hΦ in
/-- A natural transformation of functors exact on short exact sequences that is a
quasi-isomorphism at finitely generated projective modules is one at finitely generated modules
of finite projective dimension. -/
theorem quasiIso_of_projectiveDimension {Ψ : ModuleCat.{v} A ⥤ CochainComplex (ModuleCat.{w} D) ℤ}
    [Ψ.PreservesZeroMorphisms]
    (hΨ : ∀ S : ShortComplex (ModuleCat.{v} A), S.ShortExact → (S.map Ψ).ShortExact)
    (τ : Φ ⟶ Ψ)
    (hproj : ∀ P : ModuleCat.{v} A, Module.Finite A P → Projective P → QuasiIso (τ.app P))
    (d : ℕ) (M : ModuleCat.{v} A) [Module.Finite A M] [HasProjectiveDimensionLE M d] :
    QuasiIso (τ.app M) := by
  refine induction_projectiveDimension (fun _ M => QuasiIso (τ.app M)) hproj ?_ d M
  intro d S hS hfin hP ih
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (S.mapNatTrans τ) (hΦ S hS) (hΨ S hS) ih
    (hproj S.X₂ hfin hP)

end CochainComplex
