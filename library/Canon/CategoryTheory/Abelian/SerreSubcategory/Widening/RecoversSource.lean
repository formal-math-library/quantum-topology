/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Triangulated/HomologicalFunctor.lean
  Copyright (c) 2024 Joël Riou. Authors: Joël Riou
-/
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Canon.CategoryTheory.Abelian.SerreSubcategory.Sanity

namespace CategoryTheory.SerreSubcategory.Sanity
open Limits Opposite TensorProduct
universe v u v' u'

/-- Between abelian categories, a functor preserving zero morphisms that is exact in the sense of
`Functor.IsLeftAndRightExact` is additive, so dropping EGNO's word ⸤additive⸥ admits no further
functor in EGNO's setting: left exactness on the split sequence `0 → X → X ⊞ Y → Y → 0` makes
`F(X ⊞ Y) → F X ⊞ F Y` a monomorphism, hence `F` preserves binary biproducts.
The instance `F.PreservesZeroMorphisms` is the definition's own binder (EGNO's additive functors
have it); outside abelian categories nothing is claimed here.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.6.1.
Catalogue: qt-def-exact-functor. -/
theorem additive_of_isLeftAndRightExact {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hF : F.IsLeftAndRightExact) : F.Additive := by
  have : PreservesLimitsOfShape (Discrete WalkingPair) F := by
    suffices ∀ (X₁ X₂ : C), PreservesLimit (pair X₁ X₂) F from
      ⟨fun {X} => preservesLimit_of_iso_diagram F (diagramIsoPair X).symm⟩
    intro X₁ X₂
    have : Mono (F.biprodComparison X₁ X₂) := by
      rw [Preadditive.mono_iff_cancel_zero]
      intro Z f hf
      let S := ShortComplex.mk _ _ (biprod.inl_snd (X := X₁) (Y := X₂))
      obtain ⟨hm, hex⟩ := hF.1 S (ShortComplex.Splitting.ofHasBinaryBiproduct X₁ X₂).shortExact
      have : Mono (S.map F).f := hm
      have h2 := hf =≫ biprod.snd
      simp only [Category.assoc, Functor.biprodComparison_snd, zero_comp] at h2
      obtain ⟨g, rfl⟩ := hex.lift' f h2
      have key : ∀ g' : Z ⟶ F.obj X₁,
          (g' ≫ F.map (biprod.inl (X := X₁) (Y := X₂))) ≫ F.biprodComparison X₁ X₂ = 0 →
            g' ≫ F.map (biprod.inl (X := X₁) (Y := X₂)) = 0 := by
        intro g' h
        have h' := h =≫ biprod.fst
        rw [zero_comp, Category.assoc, Functor.biprodComparison_fst, Category.assoc, ← F.map_comp,
          biprod.inl_fst, F.map_id, Category.comp_id] at h'
        rw [h', zero_comp]
      exact key g hf
    have : PreservesBinaryBiproduct X₁ X₂ F := preservesBinaryBiproduct_of_mono_biprodComparison _
    exact Limits.preservesBinaryProduct_of_preservesBinaryBiproduct _
  exact F.additive_of_preserves_binary_products

/-- EGNO's notion: between abelian categories, `Functor.IsLeftAndRightExact` holds
exactly for the functors that are additive and carry every short exact sequence
`0 → X → Y → Z → 0` to a short exact `0 → F X → F Y → F Z → 0` (left and right exact at once).
The instance `F.PreservesZeroMorphisms` is the definition's own binder (every additive functor
has it, so no functor that EGNO calls exact is left out).
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.6.1.
Catalogue: qt-def-exact-functor. -/
theorem isLeftAndRightExact_iff_additive_and_shortExact {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    F.IsLeftAndRightExact ↔
      F.Additive ∧ ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact := by
  refine ⟨fun h => ⟨additive_of_isLeftAndRightExact F h, fun S hS => ?_⟩,
    fun h => ⟨fun S hS => ⟨(h.2 S hS).mono_f, (h.2 S hS).exact⟩,
      fun S hS => ⟨(h.2 S hS).exact, (h.2 S hS).epi_g⟩⟩⟩
  have hl := h.1 S hS
  have hr := h.2 S hS
  have : Mono (S.map F).f := hl.1
  have : Epi (S.map F).g := hr.2
  exact { exact := hl.2 }

end CategoryTheory.SerreSubcategory.Sanity

namespace CategoryTheory.SerreSubcategory.Sanity
open Limits Opposite TensorProduct
universe v u v' u'
section Baer
variable {C : Type u} [Category.{v} C] [Abelian C] {Y X : C} (E E' : Extension Y X)

/-- `baerAntidiagonal` is EGNO's antidiagonal copy of `X`: into `Z ⊕ Z'` it is the image of
`(id_X, -id_X)` under `i ⊕ i'`; and its target `Z̃ = Z ×_Y Z'` is carried into `Y_antidiag` by
`Z ⊕ Z' → Y ⊕ Y`, `(z, z') ↦ (π z, -π' z')`, which reconciles the inverse-image clause (whose
bottom arrow EGNO leaves unlabelled) with the description of `Z̃` as a fibre product over `Y`
used here.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, §1.4, unnumbered, equation (1.5),
  p. 4.
Catalogue: qt-con-baer-sum. -/
theorem baerAntidiagonal_antidiag :
    E.baerAntidiagonal E' ≫ biprod.lift (pullback.fst E.p E'.p) (pullback.snd E.p E'.p) =
        biprod.lift (𝟙 X) (-𝟙 X) ≫ biprod.map E.i E'.i ∧
      biprod.lift (pullback.fst E.p E'.p) (pullback.snd E.p E'.p) ≫ biprod.map E.p (-E'.p) =
        (pullback.fst E.p E'.p ≫ E.p) ≫ biprod.lift (𝟙 Y) (-𝟙 Y) := by
  refine ⟨?_, ?_⟩
  · apply biprod.hom_ext <;>
      simp [Extension.baerAntidiagonal, pullback.lift_fst, pullback.lift_snd]
  · apply biprod.hom_ext
    · simp
    · simp [pullback.condition]

end Baer
end CategoryTheory.SerreSubcategory.Sanity

namespace CategoryTheory.SerreSubcategory.Sanity
open Limits Opposite TensorProduct
universe v u v' u'

end CategoryTheory.SerreSubcategory.Sanity

namespace CategoryTheory.SerreSubcategory.Sanity
open Limits Opposite TensorProduct
universe v u v' u'

/-- Auxiliary lemma: the functor `V ⊗_A -` sends a sum of maps to the sum of their images.
Catalogue: qt-def-tensor-representable-functor. -/
theorem balancedTensorLeft_map_add {A : Type u} {B : Type u'} [Ring A] [Ring B] (V : Type v)
    [AddCommGroup V] [Module B V] [Module Aᵐᵒᵖ V] [SMulCommClass B Aᵐᵒᵖ V]
    {M N : ModuleCat.{v} A} (f g : M ⟶ N) :
    (ModuleCat.balancedTensorLeft (A := A) (B := B) V).map (f + g) =
      (ModuleCat.balancedTensorLeft (A := A) (B := B) V).map f +
        (ModuleCat.balancedTensorLeft (A := A) (B := B) V).map g :=
  ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun v m => by
    change (Submodule.Quotient.mk (v ⊗ₜ[ℤ] (f.hom m + g.hom m)) :
        ModuleCat.BalancedTensor (A := A) (B := B) V N) =
      Submodule.Quotient.mk (v ⊗ₜ[ℤ] f.hom m) + Submodule.Quotient.mk (v ⊗ₜ[ℤ] g.hom m)
    rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]

/-- EGNO's ⸤additive⸥ on a ⊗-representable functor is forced: every `F` with
`F.IsFGTensorRepresentable k` is additive, since `F ⋙ ι ≅ ι ⋙ (V ⊗_A -)` and `V ⊗_A -` is.
So leaving the word out of the definition admits no functor that is not additive.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.8.8.
Catalogue: qt-def-tensor-representable-functor. -/
theorem additive_of_isFGTensorRepresentable {A : Type u} {B : Type u'} [Ring A] [Ring B]
    (k : Type*) [CommRing k] [Algebra k A] [Algebra k B]
    (F : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B) (h : F.IsFGTensorRepresentable k) :
    F.Additive := by
  obtain ⟨V, _, _, _, _, -, ⟨e⟩⟩ := h
  have : (ModuleCat.balancedTensorLeft (A := A) (B := B) V).Additive :=
    ⟨fun {_ _ f g} => balancedTensorLeft_map_add V f g⟩
  have : (F ⋙ (ModuleCat.isFG B).ι).Additive := Functor.additive_of_iso e.symm
  refine ⟨fun {X Y f g} => (ModuleCat.isFG B).ι.map_injective ?_⟩
  rw [(ModuleCat.isFG B).ι.map_add]
  exact (F ⋙ (ModuleCat.isFG B).ι).map_add

/-- For a `k`-central bimodule `V` (`k` a field,
acting on module categories through the algebra maps), `V ⊗_A -` sends `c • f` to
`c • (V ⊗_A f)`.
Catalogue: qt-def-tensor-representable-functor. -/
theorem balancedTensorLeft_map_smul {A : Type u} {B : Type u'} [Ring A] [Ring B] (k : Type*)
    [Field k] [Algebra k A] [Algebra k B]
    (V : Type v) [AddCommGroup V] [Module B V] [Module Aᵐᵒᵖ V] [SMulCommClass B Aᵐᵒᵖ V]
    (hc : ∀ (c : k) (v : V), algebraMap k B c • v = MulOpposite.op (algebraMap k A c) • v)
    {M N : ModuleCat.{v} A} (f : M ⟶ N) (c : k) :
    (ModuleCat.balancedTensorLeft (A := A) (B := B) V).map (c • f) =
      c • (ModuleCat.balancedTensorLeft (A := A) (B := B) V).map f :=
  ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun v m => by
    change (Submodule.Quotient.mk (v ⊗ₜ[ℤ] (algebraMap k A c • f.hom m)) :
        ModuleCat.BalancedTensor (A := A) (B := B) V N) =
      algebraMap k B c • Submodule.Quotient.mk (v ⊗ₜ[ℤ] f.hom m)
    rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', hc]
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    exact Submodule.subset_span ⟨v, algebraMap k A c, f.hom m, rfl⟩

/-- EGNO's ⸤`k`-linear⸥ on a ⊗-representable functor is forced: over a field `k` (EGNO's
regime), every `F` with `F.IsFGTensorRepresentable k` is `k`-linear, the `k`-structure on module
categories being Mathlib's `ModuleCat.linearOverField`; this is where the `k`-centrality of the
representing bimodule is used. So leaving the word out admits no functor that is not `k`-linear.
Where `k` is only a commutative ring Mathlib gives module categories no `k`-linear structure, and
nothing is claimed.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.8.8.
Catalogue: qt-def-tensor-representable-functor. -/
theorem linear_of_isFGTensorRepresentable {A : Type u} {B : Type u'} [Ring A] [Ring B]
    (k : Type*) [Field k] [Algebra k A] [Algebra k B]
    (F : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B) (h : F.IsFGTensorRepresentable k) :
    F.Linear k := by
  obtain ⟨V, _, _, _, _, hc, ⟨e⟩⟩ := h
  have : (ModuleCat.balancedTensorLeft (A := A) (B := B) V).Linear k :=
    ⟨fun f c => balancedTensorLeft_map_smul k V hc f c⟩
  have : (ModuleCat.isFG A).ι.Linear k := ⟨fun _ _ => rfl⟩
  have : (F ⋙ (ModuleCat.isFG B).ι).Linear k := Functor.linear_of_iso _ e.symm
  refine ⟨fun {X Y} f c => (ModuleCat.isFG B).ι.map_injective ?_⟩
  exact (F ⋙ (ModuleCat.isFG B).ι).map_smul c f

end CategoryTheory.SerreSubcategory.Sanity
