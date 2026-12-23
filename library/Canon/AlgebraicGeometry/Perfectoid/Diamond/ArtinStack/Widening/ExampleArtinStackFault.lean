import Canon.AlgebraicGeometry.Perfectoid.Diamond.ArtinStack.Sanity

universe w u v

namespace ArtinStackFault

open CategoryTheory Opposite Limits
open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData ComplementaryLemmas.Diamond

/-- Some smoothness datum (every map smooth) satisfies all the laws, and under it a chart is
just a locally spatial diamond `U` whose base changes are separated, v-locally surjective and
locally spatial diamonds: the cohomological smoothness clause of a chart asks nothing. -/
theorem exists_smoothness_isChart_iff (C : Type u) [Category.{v} C] :
    ∃ sm : CohomologicalSmoothness C, ∀ (P : PerfdData.{u, v, w} C) {X : Cᵒᵖ ⥤ Cat.{v, v}}
      {U : Cᵒᵖ ⥤ Type v} (f : U ⟶ X ⋙ Cat.objects), P.IsChart sm f ↔
        (IsLocallySpatialDiamond P U ∧ (∀ (T : C) (t : X.obj (op T)),
          IsLocallySpatialDiamond P (X.fiber f t) ∧ P.IsSeparated (X.fiberProj f t)) ∧
        ∀ (T : C) (t : X.obj (op T)),
          Presheaf.IsLocallySurjective P.vTopology (X.fiberProj f t)) := by
  refine ⟨⟨fun _ => True, fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩,
    fun P X U f => ?_⟩
  simp only [IsChart, IsSeparatedSmooth, and_true]

/-- On the one-object site of the empty perfectoid space, the constant presheaf of categories
with value the monoid `(ℕ, ·)` (one object, non-invertible endomorphisms) is an Artin v-stack for
no smoothness datum, yet its identity is cohomologically smooth for every smoothness datum. -/
theorem exists_not_isArtinVStack_isCohomologicallySmooth_id :
    ∃ (P : PerfdData.{0, 0, 0} (Discrete PUnit.{1}))
      (X : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0}),
      (∀ sm, ¬ P.IsArtinVStack sm X) ∧ ∀ sm, P.IsCohomologicallySmooth sm (𝟙 X) := by
  let X : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (SingleObj ℕ))
  have hobj : EmptySite.Triv (X ⋙ Cat.objects) := fun _ =>
    ⟨inferInstanceAs (Subsingleton (SingleObj ℕ)), ⟨SingleObj.star ℕ⟩⟩
  have key : ∀ e : SingleObj.star ℕ ≅ SingleObj.star ℕ, e.hom = (1 : ℕ) := fun e => by
    have h1 := e.hom_inv_id
    rw [SingleObj.comp_as_mul, SingleObj.id_as_one] at h1
    have h2 : @HMul.hMul ℕ ℕ ℕ _ e.inv e.hom = 1 := h1
    exact (mul_eq_one.1 h2).2
  have hisos : EmptySite.Triv X.isos := fun S => by
    refine ⟨⟨fun ⟨a, b, e⟩ ⟨a', b', e'⟩ => ?_⟩, ⟨⟨SingleObj.star ℕ, SingleObj.star ℕ, Iso.refl _⟩⟩⟩
    obtain rfl : a = SingleObj.star ℕ := Subsingleton.elim (α := SingleObj ℕ) _ _
    obtain rfl : b = SingleObj.star ℕ := Subsingleton.elim (α := SingleObj ℕ) _ _
    obtain rfl : a' = SingleObj.star ℕ := Subsingleton.elim (α := SingleObj ℕ) _ _
    obtain rfl : b' = SingleObj.star ℕ := Subsingleton.elim (α := SingleObj ℕ) _ _
    obtain rfl : e = e' := Iso.ext ((key e).trans (key e').symm)
    rfl
  have hfib : ∀ {T : Discrete PUnit.{1}} (t : X.obj (op T)),
      EmptySite.Triv (X.fiber (𝟙 (X ⋙ Cat.objects)) t) := fun {T} _ =>
    EmptySite.triv_pullback _ _ hisos (EmptySite.triv_prod hobj (EmptySite.triv_yoneda T))
      (EmptySite.triv_prod hobj hobj)
  have hchart : ∀ sm, EmptySite.emptyData.IsChart sm (𝟙 (X ⋙ Cat.objects)) := fun sm =>
    ⟨EmptySite.isLocallySpatialDiamond_of_triv hobj, fun _ t =>
      ⟨EmptySite.isLocallySpatialDiamond_of_triv (hfib t),
        EmptySite.isClosedImmersion_of_triv _ (hfib t)
          (EmptySite.triv_pullback _ _ (hfib t) (hfib t) (EmptySite.triv_yoneda _)),
        @CohomologicalSmoothness.isSmooth_of_isIso _ _ sm _ _ _
          (EmptySite.isIso_of_triv _ (hfib t) (EmptySite.triv_yoneda _))⟩,
      fun _ _ => EmptySite.isLocallySurjective _⟩
  refine ⟨EmptySite.emptyData, X, fun sm h => ?_, fun sm =>
    isCohomologicallySmooth_id _ (hchart sm)⟩
  have := h.isSmallVStack.1.1 (op ⟨⟨⟩⟩)
  let f : (SingleObj.star ℕ : SingleObj ℕ) ⟶ SingleObj.star ℕ := (0 : ℕ)
  have : IsIso f := IsGroupoid.all_isIso (C := X.obj (op ⟨⟨⟩⟩)) f
  have h1 := (asIso f).hom_inv_id
  rw [SingleObj.comp_as_mul, SingleObj.id_as_one] at h1
  have h2 : @HMul.hMul ℕ ℕ ℕ _ (inv f) 0 = 1 := h1
  simp at h2

end ArtinStackFault
