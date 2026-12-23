import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.HomologyColimit
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.Monomorphisms
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

/-!
# Monomorphisms that are quasi-isomorphisms

The trivial cofibrations of the injective model structure on cochain complexes in an abelian
category: monomorphisms which are quasi-isomorphisms, equivalently monomorphisms with acyclic
cokernel. They are stable under pushouts, retracts, and, when filtered colimits are exact, under
coproducts and transfinite compositions.
-/

open CategoryTheory Category Limits MorphismProperty

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (C) in
/-- Monomorphisms of cochain complexes that are quasi-isomorphisms. -/
abbrev trivialCofibrations : MorphismProperty (CochainComplex C ℤ) :=
  monomorphisms (CochainComplex C ℤ) ⊓ HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

/-- In a short exact sequence of complexes, the first map is a quasi-isomorphism iff the third
complex is acyclic. -/
lemma quasiIso_f_iff_acyclic {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) :
    QuasiIso S.f ↔ S.X₃.Acyclic := by
  refine ⟨hS.acyclic_X₃, fun h ↦ ?_⟩
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz (i : ℤ) : IsZero (S.X₃.homology i) := (h i).isZero_homology
  have : Mono (HomologicalComplex.homologyMap S.f j) :=
    (hS.homology_exact₁ (j - 1) j (by simp)).mono_g ((hz _).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap S.f j) :=
    (hS.homology_exact₂ j).epi_f ((hz _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The short exact sequence of a monomorphism of complexes and its cokernel. -/
lemma shortExact_cokernelSequence {K L : CochainComplex C ℤ} (i : K ⟶ L) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
  .mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)) inferInstance inferInstance

/-- A monomorphism of complexes is a quasi-isomorphism iff its cokernel is acyclic. -/
lemma quasiIso_iff_acyclic_cokernel {K L : CochainComplex C ℤ} (i : K ⟶ L) [Mono i] :
    QuasiIso i ↔ (cokernel i).Acyclic :=
  quasiIso_f_iff_acyclic (shortExact_cokernelSequence i)

lemma trivialCofibrations_iff {K L : CochainComplex C ℤ} (i : K ⟶ L) :
    trivialCofibrations C i ↔ Mono i ∧ QuasiIso i :=
  Iff.rfl

instance : (trivialCofibrations C).IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} sq hf := by
    obtain ⟨hf₁, hf₂⟩ := hf
    have : Mono f := hf₁
    have : Mono f' := (monomorphisms (CochainComplex C ℤ)).of_isPushout sq hf₁
    refine ⟨this, ?_⟩
    rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff_acyclic_cokernel] at hf₂ ⊢
    intro n
    have := isIso_cokernel_map_of_isPushout sq.flip
    exact (hf₂ n).of_iso (asIso (cokernel.map f f' g g' sq.flip.w))

instance : (trivialCofibrations C).IsStableUnderRetracts where
  of_retract h hf := ⟨of_retract h hf.1, of_retract h hf.2⟩

instance : (trivialCofibrations C).IsMultiplicative where
  id_mem K := ⟨inferInstanceAs (Mono (𝟙 K)),
    (HomologicalComplex.mem_quasiIso_iff _).2 inferInstance⟩
  comp_mem f g hf hg := ⟨comp_mem _ f g hf.1 hg.1, comp_mem _ f g hf.2 hg.2⟩

instance : (trivialCofibrations C).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ e (_ : IsIso e) ↦
    ⟨inferInstanceAs (Mono e), (HomologicalComplex.mem_quasiIso_iff _).2 inferInstance⟩

/-- Trivial cofibrations are stable under exact colimits. -/
instance trivialCofibrations_isStableUnderColimitsOfShape (J : Type*) [Category J]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] :
    (trivialCofibrations C).IsStableUnderColimitsOfShape J where
  condition X₁ X₂ c₁ c₂ hc₁ hc₂ f hf φ hφ := by
    have := HasExactColimitsOfShape.preservesFiniteLimits (J := J) (C := C)
    refine ⟨?_, ?_⟩
    · have (j : J) : Mono (f.app j) := (hf j).1
      have (n : ℤ) : Mono (φ.f n) := by
        let ev := HomologicalComplex.eval C (ComplexShape.up ℤ) n
        have : ∀ j, Mono ((Functor.whiskerRight f ev).app j) := fun j ↦
          inferInstanceAs (Mono ((f.app j).f n))
        have := NatTrans.mono_of_mono_app (Functor.whiskerRight f ev)
        exact colim.map_mono' (Functor.whiskerRight f ev) (isColimitOfPreserves ev hc₁)
          (isColimitOfPreserves ev hc₂) (φ.f n)
          (fun j ↦ congrArg (fun g : X₁.obj j ⟶ c₂.pt ↦ g.f n) (hφ j))
      exact HomologicalComplex.mono_of_mono_f φ (by assumption)
    · have : ∀ j, QuasiIso (f.app j) := fun j ↦ (hf j).2
      exact (HomologicalComplex.mem_quasiIso_iff _).2
        (HomologicalComplex.quasiIso_of_isColimit f hc₁ hc₂ φ hφ)

variable [IsGrothendieckAbelian.{w} C]

instance : MorphismProperty.IsStableUnderFilteredColimits.{w, w} (trivialCofibrations C) where
  isStableUnderColimitsOfShape J _ _ := by
    have := IsGrothendieckAbelian.ab5OfSize (C := C) |>.ofShape J
    infer_instance

instance : MorphismProperty.IsStableUnderCoproducts.{w} (trivialCofibrations C) where

end CochainComplex
