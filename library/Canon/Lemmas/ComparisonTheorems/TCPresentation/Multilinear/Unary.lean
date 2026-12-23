/-
Universal functors of one variable.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Universal

/-!
# Universal functors of one variable

For a family with one category, a right exact linear equivalence is a universal functor.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.TCPresentation

open PrTensor (single single_comp_eval_self)
open TensorCat (rexFunctors rexFunctors_comp)

/-- A quasi-inverse of a right exact linear equivalence is right exact and linear. -/
theorem rexFunctors_inv {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] {F : A ⥤ B}
    [F.IsEquivalence] (hF : rexFunctors k A B F) : rexFunctors k B A F.inv := by
  obtain ⟨_, _, _⟩ := hF
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.asEquivalence.functor.Linear k := inferInstanceAs (F.Linear k)
  exact ⟨inferInstanceAs F.asEquivalence.inverse.Additive,
    inferInstanceAs (F.asEquivalence.inverse.Linear k), inferInstance⟩

variable {I : Type} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)] {a : I}

omit [DecidableEq I] in
/-- A family with one index is its value. -/
theorem isEquivalence_eval (h : ∀ i, i = a) : (Pi.eval C a).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} e => funext fun i => by
    obtain rfl := h i
    exact e⟩
  full := ⟨fun {_ _} f => ⟨fun i => h i ▸ f, rfl⟩⟩
  essSurj := ⟨fun z => ⟨fun i => h i ▸ z, ⟨Iso.refl _⟩⟩⟩

variable {k : Type w} [CommRing k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A right exact linear equivalence is a universal functor of one variable. -/
theorem isUniversalMultilinear_eval_comp (h : ∀ i, i = a) [Nonempty (C a)] (e : C a ⥤ P)
    [e.IsEquivalence] (he : rexFunctors k (C a) P e) :
    IsUniversalMultilinear k (Pi.eval C a ⋙ e) where
  isRightExactMultilinear i x := by
    obtain rfl := h i
    rw [← Functor.assoc, single_comp_eval_self]
    exact he
  exists_comp_iso E F hF := by
    have := isEquivalence_eval (C := C) h
    let F' : C a ⥤ E := (Pi.eval C a).inv ⋙ F
    let i : Pi.eval C a ⋙ F' ≅ F :=
      Functor.isoWhiskerRight (Pi.eval C a).asEquivalence.unitIso.symm F ≪≫ F.leftUnitor
    have hF' : rexFunctors k (C a) E F' := by
      have := hF.of_iso i.symm a fun i => h i ▸ Classical.arbitrary (C a)
      rwa [← Functor.assoc, single_comp_eval_self] at this
    exact ⟨e.inv ⋙ F', rexFunctors_comp k E (rexFunctors_inv he) hF',
      ⟨Functor.isoWhiskerLeft (Pi.eval C a)
        (Functor.isoWhiskerRight e.asEquivalence.unitIso.symm F' ≪≫ F'.leftUnitor) ≪≫ i⟩⟩
  bijective_whiskerLeft E G G' _ _ := by
    have := isEquivalence_eval (C := C) h
    exact (Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ E).obj (Pi.eval C a ⋙ e))).map_bijective G G'

end ComparisonTheorems.TCPresentation
