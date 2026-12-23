import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Testing a natural transformation into a right adjoint on sections

Let `L ⊣ R` and let `F` be abstractly isomorphic to `R`. A natural transformation `θ : F ⟶ R` is
an isomorphism as soon as it is one on the objects `s i N`, for functors `s i` with left adjoints
`S i` such that the family `L ⋙ S i` detects isomorphisms of the values of `L`. For a projection
`p` with many sections this compares two direct images.

## Main results

* `CategoryTheory.Adjunction.isIso_of_sections`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)

/-- An endomorphism of a right adjoint that is invertible on the image of `s` gives, after the
left adjoint of `s`, an invertible endomorphism of the left adjoint. -/
theorem isIso_whiskerRight_conjugateEquiv_symm {S : C ⥤ E} {s : E ⥤ C} (adjS : S ⊣ s)
    (ε : R ⟶ R) (h : ∀ N, IsIso (ε.app (s.obj N))) :
    IsIso (Functor.whiskerRight ((conjugateEquiv adj adj).symm ε) S) := by
  have : IsIso (conjugateEquiv (adj.comp adjS) (adj.comp adjS)
      (Functor.whiskerRight ((conjugateEquiv adj adj).symm ε) S)) := by
    rw [conjugateEquiv_whiskerRight, Equiv.apply_symm_apply]
    have : ∀ N, IsIso ((Functor.whiskerLeft s ε).app N) := h
    exact NatIso.isIso_of_isIso_app _
  exact conjugateEquiv_of_iso (adj.comp adjS) (adj.comp adjS) _

include adj in
/-- **The section criterion.** -/
theorem isIso_of_sections {F : C ⥤ D} (θ : F ⟶ R) (e : Nonempty (F ≅ R)) {ι : Type w}
    {S : ι → C ⥤ E} {s : ι → E ⥤ C} (adjS : ∀ i, S i ⊣ s i)
    (hθ : ∀ i N, IsIso (θ.app ((s i).obj N)))
    (hdetect : ∀ {N N' : D} (φ : L.obj N ⟶ L.obj N'), (∀ i, IsIso ((S i).map φ)) → IsIso φ) :
    IsIso θ := by
  obtain ⟨e⟩ := e
  let ε : R ⟶ R := e.inv ≫ θ
  have hε : ∀ i, IsIso (Functor.whiskerRight ((conjugateEquiv adj adj).symm ε) (S i)) := fun i =>
    adj.isIso_whiskerRight_conjugateEquiv_symm (adjS i) ε fun N => by
      have := hθ i N
      exact inferInstanceAs (IsIso (e.inv.app _ ≫ θ.app _))
  have : IsIso ((conjugateEquiv adj adj).symm ε) := by
    have : ∀ N, IsIso (((conjugateEquiv adj adj).symm ε).app N) := fun N =>
      hdetect _ fun i => by
        have := hε i
        exact inferInstanceAs (IsIso ((Functor.whiskerRight _ (S i)).app N))
    exact NatIso.isIso_of_isIso_app _
  have : IsIso ε := by
    rw [← (conjugateEquiv adj adj).apply_symm_apply ε]
    infer_instance
  rw [show θ = e.hom ≫ ε by simp [ε]]
  infer_instance

end CategoryTheory.Adjunction
