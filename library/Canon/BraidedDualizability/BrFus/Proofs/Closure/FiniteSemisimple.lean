import Canon.Lemmas.PrTensor.IndObjects
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.OfDetectors
import Canon.PrTensor.IndCompletion

/-!
# Ind-completions of finite semisimple categories as abelian categories

A category that is the ind-completion of a finite semisimple linear category has all small
colimits; the images of the simple objects are compact, orthogonal, have division rings of
endomorphisms and detect isomorphisms. So it is abelian, and it is generated under coproducts
by finitely many compact simple objects.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 4.8.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace BraidedDualizability.Closure

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

section Generators

variable {M₀ : Type (u + 1)} [Category.{u} M₀] {I : M₀ ⥤ M}

omit [Preadditive M] in
/-- An ind-completion of a category with finite colimits has all small colimits. -/
theorem hasColimits_of_isIndCompletion [HasFiniteColimits M₀]
    (hI : PrTensor.IsIndCompletion I) : HasColimitsOfSize.{u, u} M := by
  have := hI.full
  have := hI.faithful
  have := hI.hasFilteredColimits
  obtain ⟨E, -⟩ := PrTensorLemmas.exists_equivalence_ind hI.isFinitelyPresentable_obj
    hI.exists_isColimit
  exact Adjunction.has_colimits_of_equivalence E.functor

omit [Preadditive M] in
/-- The values of an ind-completion detect isomorphisms. -/
theorem isIso_of_bijective_of_isIndCompletion (hI : PrTensor.IsIndCompletion I) {X Y : M}
    (f : X ⟶ Y) (hf : ∀ B : M₀, Function.Bijective fun h : I.obj B ⟶ X ↦ h ≫ f) : IsIso f := by
  have := hI.full
  have := hI.faithful
  have := PrTensorLemmas.full_restrictedYoneda hI.isFinitelyPresentable_obj hI.exists_isColimit
  have := PrTensorLemmas.faithful_restrictedYoneda hI.exists_isColimit
  have : ∀ B, IsIso (((PrTensorLemmas.restrictedYoneda I).map f).app B) := fun B ↦
    (isIso_iff_bijective _).2 (hf B.unop)
  have := NatIso.isIso_of_isIso_app ((PrTensorLemmas.restrictedYoneda I).map f)
  exact isIso_of_reflects_iso f (PrTensorLemmas.restrictedYoneda I)

variable [Preadditive M₀] [I.Additive]

/-- If postcomposition with a morphism is bijective on the morphisms from the summands of a
finite direct sum, then it is bijective on the morphisms from the sum. -/
theorem bijective_comp_of_bicone {B : M₀} {n : ℕ} {T : Fin n → M₀} (b : Bicone T)
    (hb : b.IsBilimit) (e : B ≅ b.pt) {X Y : M} (f : X ⟶ Y)
    (hf : ∀ i, Function.Bijective fun h : I.obj (T i) ⟶ X ↦ h ≫ f) :
    Function.Bijective fun h : I.obj B ⟶ X ↦ h ≫ f := by
  have key : ∀ {Z : M} (h : I.obj B ⟶ Z),
      h = ∑ i, I.map (e.hom ≫ b.π i) ≫ I.map (b.ι i ≫ e.inv) ≫ h := fun {Z} h ↦ by
    simp only [← I.map_comp_assoc, Category.assoc]
    rw [← Preadditive.sum_comp, ← I.map_sum, ← Preadditive.comp_sum]
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp, e.hom_inv_id, I.map_id,
      Category.id_comp]
  refine ⟨fun h h' hh ↦ ?_, fun h ↦ ?_⟩
  · rw [key h, key h']
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ((hf i).1 ?_)
    simpa using congrArg (fun x ↦ I.map (b.ι i ≫ e.inv) ≫ x) hh
  · choose a ha using fun i ↦ (hf i).2 (I.map (b.ι i ≫ e.inv) ≫ h)
    refine ⟨∑ i, I.map (e.hom ≫ b.π i) ≫ a i, ?_⟩
    simp only [Preadditive.sum_comp, Category.assoc, ha]
    exact (key h).symm

omit [Preadditive M] in
/-- Postcomposition with a morphism that is bijective on the morphisms from an object is
bijective on the morphisms from every isomorphic object. -/
theorem bijective_comp_of_iso {Z Z' X Y : M} (e : Z ≅ Z') (f : X ⟶ Y)
    (hf : Function.Bijective fun h : Z' ⟶ X ↦ h ≫ f) :
    Function.Bijective fun h : Z ⟶ X ↦ h ≫ f := by
  refine ⟨fun h h' hh ↦ ?_, fun h ↦ ?_⟩
  · rw [← cancel_epi e.inv]
    exact hf.1 (by simpa using congrArg (fun x ↦ e.inv ≫ x) hh)
  · obtain ⟨a, ha⟩ := hf.2 (e.inv ≫ h)
    exact ⟨e.hom ≫ a, by simp [ha]⟩

end Generators

/-- The ind-completion of a finite semisimple category is abelian, has small coproducts and
finitely many simple objects, which are compact with finite-dimensional spaces of morphisms, and
each of its objects is a coproduct of simple objects. -/
theorem exists_isIndFiniteSemisimple (h : PrTensor.IsFiniteSemisimple k M) :
    ∃ h : Canon.IsAbelianCategory M, letI := h.abelian; Canon.IsIndFiniteSemisimple k M := by
  classical
  obtain ⟨M₀, _, _, _, I, _, hfin, hss, hlin, hI⟩ := h.exists_isIndCompletion
  have := hfin.toIsLocallyFinite
  have := TensorCat.IsLocallyFinite.hasKernels k M₀
  obtain ⟨hab, -⟩ := hfin.abelian
  have : HasFiniteColimits M₀ :=
    letI := hab
    inferInstance
  have := hI.full
  have := hI.faithful
  have := hasColimits_of_isIndCompletion hI
  obtain ⟨n, S, hS, hall⟩ := hfin.finite_simples
  have hiso : ∀ i j, ∀ t : S i ⟶ S j, t ≠ 0 → IsIso t := fun i j t ht ↦
    have := hS i
    have := hS j
    isIso_of_hom_simple ht
  -- the first occurrence of each isomorphism class in the list
  let J := {i : Fin n // ∀ j < i, IsEmpty (S j ≅ S i)}
  let G : J → M := fun j ↦ I.obj (S j.1)
  refine Canon.exists_isIndFiniteSemisimple_of_detectors k G
    (fun j ↦ hI.isFinitelyPresentable_obj _) (fun j h0 ↦ ?_) (fun j f hf ↦ ?_)
    (fun i j hij f ↦ ?_) (fun {X Y} f hf ↦ ?_) (fun i j ↦ ?_)
  · have := hS j.1
    exact id_nonzero (S j.1) (I.map_injective (by rw [I.map_id, I.map_zero]; exact h0))
  · obtain ⟨t, rfl⟩ := I.map_surjective f
    have := hiso _ _ t fun h0 ↦ hf (by rw [h0, I.map_zero])
    infer_instance
  · obtain ⟨t, rfl⟩ := I.map_surjective f
    by_contra hf
    have := hiso _ _ t fun h0 ↦ hf (by rw [h0, I.map_zero])
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (j.2 i.1 hlt).false (asIso t)
    · exact hij (Subtype.ext heq)
    · exact (i.2 j.1 hgt).false (asIso t).symm
  · refine isIso_of_bijective_of_isIndCompletion hI f fun B ↦ ?_
    obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.exists_bicone_simple k B
    refine bijective_comp_of_bicone b hb e f fun i ↦ ?_
    obtain ⟨l, hl⟩ := hall (T i) (hT i)
    obtain ⟨l₀, ⟨e₀⟩, hmin⟩ := wellFounded_lt.has_min {x | Nonempty (S x ≅ S l)}
      ⟨l, ⟨Iso.refl _⟩⟩
    have hl₀ : ∀ j < l₀, IsEmpty (S j ≅ S l₀) := fun j hj ↦
      ⟨fun e' ↦ hmin j ⟨e' ≪≫ e₀⟩ hj⟩
    exact bijective_comp_of_iso (I.mapIso (hl.some ≪≫ e₀.symm)) f (hf ⟨l₀, hl₀⟩)
  · have := hfin.finite_hom (S i.1) (S j.1)
    exact Module.Finite.of_surjective (I.mapLinearMap k) I.map_surjective

end BraidedDualizability.Closure
