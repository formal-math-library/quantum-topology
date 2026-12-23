import Canon.Lemmas.CategoryTheory.Abelian.NoetherianSigma
import Canon.Lemmas.StatementNotions.EtaleCohomology.DirectImageExt

/-!
# Functors that preserve coproducts

An additive functor to a locally noetherian category preserves coproducts if, locally, every element
of its value at a coproduct comes from a finite partial sum. For example, a right adjoint functor
between locally noetherian categories preserves coproducts if its left adjoint takes enough objects
to noetherian ones.
-/

universe w

open CategoryTheory Limits StatementNotions.EtaleCohomology

namespace EtaleDuality

/-- In a locally noetherian category the projections of a coproduct determine the morphisms to
it. -/
theorem sigma_hom_ext {C : Type*} [Category* C] [Abelian C] [IsGrothendieckAbelian.{w} C]
    (h : (isNoetherianObject (C := C)).IsSeparating) {J : Type w} [DecidableEq J]
    {Y : J → C} {X : C} {f g : X ⟶ ∐ Y} (hfg : ∀ j, f ≫ Sigma.π Y j = g ≫ Sigma.π Y j) : f = g := by
  refine h _ _ fun T hT t ↦ ?_
  have : IsNoetherianObject T := ⟨hT⟩
  obtain ⟨s, hs⟩ := exists_finset_sum_comp_eq Y h (t ≫ (f - g))
  rw [← sub_eq_zero, ← Preadditive.comp_sub, ← hs, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Category.assoc, ← Category.assoc (f - g), Preadditive.sub_comp, hfg, sub_self, zero_comp,
      comp_zero]

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  [IsGrothendieckAbelian.{w} C] {F : D ⥤ C} [F.Additive] {G : ObjectProperty C}

/-- An additive functor to a locally noetherian category preserves coproducts if, locally, every
element of its value at a coproduct comes from a finite partial sum. -/
theorem preservesCoproducts_of_finset {J : Type w} [DecidableEq J] [HasCoproductsOfShape J D]
    (hC : (isNoetherianObject (C := C)).IsSeparating) (hG : G.IsSeparating)
    (h : ∀ (Y : J → D) (T : C) (_ : G T) (f : T ⟶ F.obj (∐ Y)), ∃ (T' : C) (p : T' ⟶ T)
      (s : Finset J), Epi p ∧ p ≫ f ≫ F.map (∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i) = p ≫ f) :
    PreservesColimitsOfShape (Discrete J) F := by
  refine ⟨fun {K} ↦ ?_⟩
  let Y (j : J) : D := K.obj ⟨j⟩
  have hπ (j : J) :
      sigmaComparison F Y ≫ F.map (Sigma.π Y j) = Sigma.π (fun j ↦ F.obj (Y j)) j := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [ι_comp_sigmaComparison_assoc, ← F.map_comp]
    obtain rfl | h := eq_or_ne i j
    · rw [Sigma.ι_π_eq_id, Sigma.ι_π_eq_id, F.map_id]
    · rw [Sigma.ι_π_of_ne _ h, Sigma.ι_π_of_ne _ h, F.map_zero]
  have : Mono (sigmaComparison F Y) := ⟨fun f g hfg ↦ sigma_hom_ext hC fun j ↦ by
    rw [← hπ, ← Category.assoc, hfg, Category.assoc]⟩
  have : Epi (sigmaComparison F Y) := epi_of_isSeparating hG _ fun T hT f ↦ by
    obtain ⟨T', p, s, hp, hs⟩ := h Y T hT f
    refine ⟨T', p, ∑ i ∈ s, p ≫ f ≫ F.map (Sigma.π Y i) ≫ Sigma.ι (fun j ↦ F.obj (Y j)) i, hp, ?_⟩
    rw [← hs, F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Category.assoc, Category.assoc, Category.assoc, ι_comp_sigmaComparison, F.map_comp]
  have : IsIso (sigmaComparison F Y) := isIso_of_mono_of_epi _
  have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk)) F :=
    PreservesCoproduct.of_iso_comparison F Y
  exact preservesColimit_of_iso_diagram F (Discrete.natIsoFunctor (F := K)).symm

/-- A right adjoint functor between locally noetherian categories preserves coproducts if its left
adjoint takes enough objects to noetherian ones. -/
theorem preservesCoproducts_of_isNoetherianObject {D : Type*} [Category* D] [Abelian D]
    [IsGrothendieckAbelian.{w} D] {L : C ⥤ D} {F : D ⥤ C} [F.Additive] (adj : L ⊣ F)
    (hG : G.IsSeparating) (hL : ∀ T, G T → IsNoetherianObject (L.obj T))
    (hC : (isNoetherianObject (C := C)).IsSeparating)
    (hD : (isNoetherianObject (C := D)).IsSeparating) (J : Type w) :
    PreservesColimitsOfShape (Discrete J) F := by
  classical
  refine preservesCoproducts_of_finset hC hG fun Y T hT f ↦ ?_
  have := hL T hT
  obtain ⟨s, hs⟩ := exists_finset_sum_comp_eq Y hD ((adj.homEquiv _ _).symm f)
  refine ⟨T, 𝟙 T, s, inferInstance, congrArg (𝟙 T ≫ ·) ((adj.homEquiv _ _).symm.injective ?_)⟩
  rwa [adj.homEquiv_naturality_right_symm]

end EtaleDuality
