import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Equivalences between ind-completions of finite semisimple categories, detected on simples

* `BraidedDualizability.TwoCells.isEquivalence_of_simples`: an essentially surjective cocontinuous
  functor that carries simple objects to simple objects, injectively on classes and fully on their
  endomorphisms, is an equivalence.
* `BraidedDualizability.TwoCells.isEquivalence_of_surjective_on_simples`: a linear cocontinuous
  endofunctor whose image meets every class of simple objects is an equivalence.
* `BraidedDualizability.TwoCells.isEquivalence_of_comp_iso`: in particular one with a one-sided
  inverse up to natural isomorphism is.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory CategoryTheory.Limits

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (k : Type u) [Field k] {M N : Type (u + 1)} [Category.{u} M] [Abelian M] [Linear k M]
  [Canon.IsIndFiniteSemisimple k M] [Category.{u} N] [Abelian N] [Linear k N]
  [Canon.IsIndFiniteSemisimple k N]

include k in
/-- Every object is itself a coproduct of simple objects. -/
theorem exists_simple_cofan_on (X : M) : ∃ (ι : Type u) (f : ι → M) (inj : ∀ i, f i ⟶ X),
    (∀ i, Simple (f i)) ∧ Nonempty (IsColimit (Cofan.mk X inj)) := by
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  exact ⟨ι, f, fun i => c.inj i ≫ a.hom, hf,
    ⟨hc.ofIsoColimit (Cofan.ext a fun i => rfl)⟩⟩

/-- A linear map between simple objects is bijectively carried over by a functor that keeps them
simple, separates their classes and is full on their endomorphisms. -/
theorem bijective_map_simple (F : M ⥤ N) [F.Additive]
    (hs : ∀ S : M, Simple S → Simple (F.obj S))
    (hinj : ∀ S T : M, Simple S → Simple T → Nonempty (F.obj S ≅ F.obj T) → Nonempty (S ≅ T))
    (hfull : ∀ S : M, Simple S → Function.Surjective (F.map : (S ⟶ S) → _))
    (S T : M) [Simple S] [Simple T] : Function.Bijective (F.map : (S ⟶ T) → _) := by
  have := hs S ‹_›
  have := hs T ‹_›
  refine ⟨fun f g h => ?_, fun g => ?_⟩
  · by_contra hne
    have := isIso_of_hom_simple (sub_ne_zero.2 hne)
    exact (isIso_iff_nonzero (F.map (f - g))).1 inferInstance (by rw [F.map_sub, h, sub_self])
  · by_cases hg : g = 0
    · exact ⟨0, by rw [hg, F.map_zero]⟩
    have := isIso_of_hom_simple hg
    obtain ⟨e⟩ := hinj S T ‹_› ‹_› ⟨asIso g⟩
    obtain ⟨f, hf⟩ := hfull S ‹_› (g ≫ F.map e.inv)
    exact ⟨f ≫ e.hom, by rw [F.map_comp, hf, Category.assoc, ← F.map_comp, e.inv_hom_id,
      F.map_id, Category.comp_id]⟩

include k in
/-- An essentially surjective cocontinuous functor that keeps simple objects simple, separates
their classes and is full on their endomorphisms is an equivalence. -/
theorem isEquivalence_of_simples (F : M ⥤ N) [F.Additive] [PreservesColimitsOfSize.{u, u} F]
    [F.EssSurj] (hs : ∀ S : M, Simple S → Simple (F.obj S))
    (hinj : ∀ S T : M, Simple S → Simple T → Nonempty (F.obj S ≅ F.obj T) → Nonempty (S ≅ T))
    (hfull : ∀ S : M, Simple S → Function.Surjective (F.map : (S ⟶ S) → _)) :
    F.IsEquivalence := by
  classical
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := N)
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := N)
  have hS : ∀ (S : M) [Simple S] (Y : M), Function.Bijective (F.map : (S ⟶ Y) → _) := by
    intro S _ Y
    have := hs S ‹_›
    have := Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) S ‹_›
    have := Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) (F.obj S) ‹_›
    obtain ⟨ι, f, inj, hf, ⟨hc⟩⟩ := exists_simple_cofan_on k Y
    have hc' := isColimitCofanMkObjOfIsColimit F f inj hc
    have hb : ∀ i, Function.Bijective (F.map : (S ⟶ f i) → _) := fun i => by
      have := hf i
      exact bijective_map_simple F hs hinj hfull S (f i)
    refine ⟨fun g g' h => sub_eq_zero.1 (Canon.eq_zero_of_comp_cofanProj hc _ fun i =>
      (hb i).1 ?_), fun g => ?_⟩
    · rw [F.map_comp, F.map_sub, h, sub_self, zero_comp, F.map_zero]
    · choose h hh using fun i => (hb i).2 (g ≫ Canon.cofanProj hc' i)
      obtain ⟨s, hs'⟩ := Canon.exists_finset_eq_sum_cofanProj hc' g
      refine ⟨∑ i ∈ s, h i ≫ inj i, ?_⟩
      rw [F.map_sum, hs']
      exact Finset.sum_congr rfl fun i _ => by rw [F.map_comp, hh, Category.assoc]; rfl
  have hX : ∀ X Y : M, Function.Bijective (F.map : (X ⟶ Y) → _) := by
    intro X Y
    obtain ⟨ι, f, inj, hf, ⟨hc⟩⟩ := exists_simple_cofan_on k X
    have hc' := isColimitCofanMkObjOfIsColimit F f inj hc
    have hb : ∀ i, Function.Bijective (F.map : (f i ⟶ Y) → _) := fun i => by
      have := hf i
      exact hS (f i) Y
    refine ⟨fun g g' h => Cofan.IsColimit.hom_ext hc _ _ fun i => (hb i).1 ?_, fun g => ?_⟩
    · rw [F.map_comp, F.map_comp, h]
    · choose h hh using fun i => (hb i).2 (F.map (inj i) ≫ g)
      refine ⟨Cofan.IsColimit.desc hc h, Cofan.IsColimit.hom_ext hc' _ _ fun i => ?_⟩
      change F.map (inj i) ≫ F.map (Cofan.IsColimit.desc hc h) = F.map (inj i) ≫ g
      rw [← F.map_comp, ← hh i]
      congr 1
      exact Cofan.IsColimit.fac hc h i
  exact { faithful := ⟨fun h => (hX _ _).1 h⟩, full := ⟨fun g => (hX _ _).2 g⟩ }

omit [Linear k N] [Canon.IsIndFiniteSemisimple k N] in
include k in
/-- A functor from `M` that preserves coproducts and hits a simple object up to isomorphism hits
it on a simple object. -/
theorem exists_simple_preimage (F : M ⥤ N) [PreservesColimitsOfSize.{u, u} F]
    {S : N} [Simple S] {X : M} (e : F.obj X ≅ S) :
    ∃ T : M, Simple T ∧ Nonempty (F.obj T ≅ S) := by
  obtain ⟨ι, f, inj, hf, ⟨hc⟩⟩ := exists_simple_cofan_on k X
  have hc' := isColimitCofanMkObjOfIsColimit F f inj hc
  obtain ⟨i, hi⟩ : ∃ i, F.map (inj i) ≠ 0 := by
    by_contra! h0
    exact id_nonzero S (by
      rw [← cancel_epi e.hom]
      exact Cofan.IsColimit.hom_ext hc' _ _ fun i => by simp [h0 i])
  have : SplitMono (F.map (inj i)) :=
    { retraction := Canon.cofanProj hc' i, id := Canon.inj_cofanProj_self hc' i }
  have := this.mono
  have : Mono (F.map (inj i) ≫ e.hom) := mono_comp _ _
  have := isIso_of_mono_of_nonzero (f := F.map (inj i) ≫ e.hom) fun h0 => hi (by
    rw [← cancel_mono e.hom, h0, zero_comp])
  exact ⟨f i, hf i, ⟨asIso (F.map (inj i) ≫ e.hom)⟩⟩

/-- A linear cocontinuous endofunctor whose image meets every class of simple objects is an
equivalence: the classes are finite, so it permutes them, and the dimensions of their
endomorphisms, which cannot decrease along a permutation, are preserved. -/
theorem isEquivalence_of_surjective_on_simples (F : M ⥤ M) [F.Additive] [F.Linear k]
    [PreservesColimitsOfSize.{u, u} F]
    (h : ∀ S : M, Simple S → ∃ X : M, Nonempty (F.obj X ≅ S)) : F.IsEquivalence := by
  classical
  have := Canon.IsIndFiniteSemisimple.finite_simpleClass (k := k) (M := M)
  have := Fintype.ofFinite (Canon.SimpleClass M)
  have hpre : ∀ S : M, Simple S → ∃ T : M, Simple T ∧ Nonempty (F.obj T ≅ S) := fun S _ =>
    (h S ‹_›).elim fun X ⟨e⟩ => exists_simple_preimage k F e
  choose T hT hFT using fun c : Canon.SimpleClass M => hpre c.rep c.simple_rep
  let τ : Canon.SimpleClass M → Canon.SimpleClass M := fun c =>
    haveI := hT c
    Canon.SimpleClass.mk (T c)
  have hτ : Function.Injective τ := fun c d h => by
    have := hT c
    have := hT d
    obtain ⟨a⟩ := Canon.SimpleClass.mk_eq_mk_iff.1 h
    exact Canon.SimpleClass.eq_of_iso ((hFT c).some.symm ≪≫ F.mapIso a ≪≫ (hFT d).some)
  have hrep : ∀ S : M, Simple S → ∃ c, Nonempty (S ≅ T c) := by
    intro S _
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.1 hτ) (Canon.SimpleClass.mk S)
    have := hT c
    exact ⟨c, ⟨(Canon.SimpleClass.mk_eq_mk_iff.1 hc).some.symm⟩⟩
  have := Canon.IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have : F.EssSurj := ⟨fun Y => by
    obtain ⟨ι, f, inj, hf, ⟨hc⟩⟩ := exists_simple_cofan_on k Y
    choose U _ hU using fun i => hpre (f i) (hf i)
    exact ⟨∐ U, ⟨preservesColimitIso F (Discrete.functor U) ≪≫
      HasColimit.isoOfNatIso (Discrete.natIso fun i => (hU i.as).some :
        Discrete.functor U ⋙ F ≅ Discrete.functor f) ≪≫
      (colimit.isColimit (Discrete.functor f)).coconePointUniqueUpToIso hc⟩⟩⟩
  have hs : ∀ S : M, Simple S → Simple (F.obj S) := fun S _ => by
    obtain ⟨c, ⟨a⟩⟩ := hrep S ‹_›
    have := c.simple_rep
    exact Simple.of_iso (F.mapIso a ≪≫ (hFT c).some)
  have hinj : ∀ S S' : M, Simple S → Simple S' → Nonempty (F.obj S ≅ F.obj S') →
      Nonempty (S ≅ S') := by
    rintro S S' _ _ ⟨b⟩
    obtain ⟨c, ⟨a⟩⟩ := hrep S ‹_›
    obtain ⟨d, ⟨a'⟩⟩ := hrep S' ‹_›
    have := c.simple_rep
    have := d.simple_rep
    obtain rfl : c = d := Canon.SimpleClass.eq_of_iso ((hFT c).some.symm ≪≫ F.mapIso a.symm ≪≫
      b ≪≫ F.mapIso a' ≪≫ (hFT d).some)
    exact ⟨a ≪≫ a'.symm⟩
  have hfin : ∀ S : M, Simple S → FiniteDimensional k (S ⟶ S) := fun S hS =>
    Canon.IsIndFiniteSemisimple.finiteDimensional_hom (k := k) S S hS hS
  have hmap : ∀ S : M, Simple S → Function.Injective (F.mapLinearMap k : (S ⟶ S) →ₗ[k] _) :=
    fun S _ => (injective_iff_map_eq_zero _).2 fun f hf => by
      by_contra hne
      have := isIso_of_hom_simple hne
      have := hs S ‹_›
      exact (isIso_iff_nonzero (F.map f)).1 inferInstance hf
  let d : Canon.SimpleClass M → ℕ := fun c => Module.finrank k (c.rep ⟶ c.rep)
  have hdT : ∀ c, Module.finrank k (T c ⟶ T c) = d (τ c) := fun c => by
    have := hT c
    exact (Linear.homCongr k (Canon.IsIndFiniteSemisimple.nonempty_iso_rep (T c)).some.symm
      (Canon.IsIndFiniteSemisimple.nonempty_iso_rep (T c)).some.symm).finrank_eq
  have hle : ∀ c, d (τ c) ≤ d c := fun c => by
    have := hfin _ c.simple_rep
    rw [← hdT c]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (Linear.homCongr k (hFT c).some (hFT c).some).toLinearMap ∘ₗ F.mapLinearMap k)
      ((Linear.homCongr k (hFT c).some (hFT c).some).injective.comp (hmap _ (hT c)))
  have heq : ∀ c, d (τ c) = d c := fun c =>
    (Finset.sum_eq_sum_iff_of_le fun c _ => hle c).1
      (Equiv.sum_comp (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)) d) c
      (Finset.mem_univ c)
  refine isEquivalence_of_simples k F hs hinj fun S _ => ?_
  obtain ⟨c, ⟨a⟩⟩ := hrep S ‹_›
  have := hfin S ‹_›
  have := hfin _ (hs S ‹_›)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 (hmap S ‹_›)
  rw [(Linear.homCongr k a a).finrank_eq, hdT c, heq c]
  let b : F.obj S ≅ c.rep := F.mapIso a ≪≫ (hFT c).some
  exact (Linear.homCongr k b b).finrank_eq.symm

/-- A linear cocontinuous endofunctor with a right inverse up to natural isomorphism is an
equivalence. -/
theorem isEquivalence_of_comp_iso (F G : M ⥤ M) [F.Additive] [F.Linear k]
    [PreservesColimitsOfSize.{u, u} F] (e : G ⋙ F ≅ 𝟭 M) : F.IsEquivalence :=
  isEquivalence_of_surjective_on_simples k F fun S _ => ⟨G.obj S, ⟨e.app S⟩⟩

end BraidedDualizability.TwoCells
