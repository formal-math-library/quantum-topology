import Canon.AlgebraicTopology.Quasicategory.Shape


universe v w

namespace ShapeWideningProbe.ConstantShape

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet

theorem subsingleton_stdSimplex_zero (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{w}).obj n) := by
  induction n using Opposite.rec with
  | op n => exact inferInstanceAs (Subsingleton (ULift (n ⟶ ⦋0⦌)))

theorem subsingleton_eHom {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n)) (n) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{w}) A B).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by ext a; exact (hB _).elim _ _⟩

theorem subsingleton_eHom_bot (B : SSet.{w}) (n) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{w})
      ((⊥ : (Δ[0] : SSet.{w}).Subcomplex) : SSet.{w}) B).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by ext a; exact absurd a.2 (by simp)⟩

theorem isIso_toUnit_of_subsingleton {A : SSet.{w}} (s : 𝟙_ SSet.{w} ⟶ A)
    (hA : ∀ n, Subsingleton (A.obj n)) : IsIso (toUnit A) :=
  ⟨⟨s, by ext n a; exact (hA n).elim _ _, toUnit_unique _ _⟩⟩

theorem isWeakEquivalence_of_isIso {A B : SSet.{w}} (f : A ⟶ B) [IsIso f] :
    SSet.IsWeakEquivalence f := by
  intro K _
  have key : ∀ a b : A ⟶ K,
      Relation.EqvGen (fun a b : A ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b →
      Relation.EqvGen (fun a b : B ⟶ K ↦ Nonempty (SSet.Homotopy a b))
        (inv f ≫ a) (inv f ≫ b) := by
    intro a b hab
    induction hab with
    | rel a b r =>
      obtain ⟨H⟩ := r
      exact Relation.EqvGen.rel _ _ ⟨RelativeMorphism.Homotopy.precomp H
        (RelativeMorphism.botEquiv.symm (inv f)) (Subcomplex.isInitialBot.hom_ext _ _)⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl g
  · simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

theorem isWeakEquivalence_of_subsingleton {A B : SSet.{w}} (f : A ⟶ B)
    (a : 𝟙_ SSet.{w} ⟶ A) (b : 𝟙_ SSet.{w} ⟶ B)
    (hA : ∀ n, Subsingleton (A.obj n)) (hB : ∀ n, Subsingleton (B.obj n)) :
    SSet.IsWeakEquivalence f := by
  have := isIso_toUnit_of_subsingleton a hA
  have := isIso_toUnit_of_subsingleton b hB
  have hf : f = toUnit A ≫ inv (toUnit B) := by
    rw [IsIso.eq_comp_inv]
    exact toUnit_unique _ _
  have : IsIso f := by
    rw [hf]
    infer_instance
  exact isWeakEquivalence_of_isIso f

theorem isWeakEquivalence_id (A : SSet.{w}) : SSet.IsWeakEquivalence (𝟙 A) := fun _ _ =>
  ⟨fun g => ⟨g, by rw [Category.id_comp]; exact Relation.EqvGen.refl g⟩,
    fun h h' hh => by simpa only [Category.id_comp] using hh⟩

theorem kanComplex_bot : SSet.KanComplex ((⊥ : (Δ[0] : SSet.{w}).Subcomplex) : SSet.{w}) := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  exfalso
  by_cases h : i = 0
  · exact absurd (yonedaEquiv (f 1 (by rw [h]; exact Fin.zero_lt_one.ne'))).2 (by simp)
  · exact absurd (yonedaEquiv (f 0 (Ne.symm h))).2 (by simp)

noncomputable def constPoint : EnrichedFunctor SSet.{w} SSet.{w} SSet.{w} where
  obj _ := Δ[0]
  map _ _ := toUnit _ ≫ eId SSet.{w} (Δ[0] : SSet.{w})
  map_id _ := by
    ext n a
    exact (subsingleton_eHom subsingleton_stdSimplex_zero n).elim _ _
  map_comp _ _ _ := by
    ext n a
    exact (subsingleton_eHom subsingleton_stdSimplex_zero n).elim _ _

theorem isOfConstantShape_constPoint (U : SSet.{w}) : IsOfConstantShape constPoint.{w} U := by
  refine ⟨((⊥ : (Δ[0] : SSet.{w}).Subcomplex) : SSet.{w}), kanComplex_bot,
    eHomEquiv SSet.{w} (SSet.const (yonedaEquiv (𝟙 (Δ[0] : SSet.{w})))), fun L _ => ?_⟩
  exact isWeakEquivalence_of_subsingleton _
    (eHomEquiv SSet.{w} ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{w}))).to L))
    (eHomEquiv SSet.{w} (SSet.const (yonedaEquiv (𝟙 (Δ[0] : SSet.{w})))))
    (subsingleton_eHom_bot L) (subsingleton_eHom subsingleton_stdSimplex_zero)

theorem not_isInitial_constPoint_obj_bot :
    ¬ Nonempty (IsInitial
      (constPoint.{w}.obj ((⊥ : (Δ[0] : SSet.{w}).Subcomplex) : SSet.{w}))) := by
  rintro ⟨h⟩
  have x := (h.to ((⊥ : (Δ[0] : SSet.{w}).Subcomplex) : SSet.{w})).app (Opposite.op ⦋0⦌)
    (yonedaEquiv (𝟙 (Δ[0] : SSet.{w})))
  exact absurd x.2 (by simp)

theorem isOfConstantShape_obj {X : Type v} [EnrichedCategory SSet.{w} X]
    (π : EnrichedFunctor SSet.{w} SSet.{w} X) (K : SSet.{w}) [SSet.KanComplex K]
    (hπ : ∀ (L : SSet.{w}) [SSet.KanComplex L], SSet.IsWeakEquivalence (π.map K L)) :
    IsOfConstantShape π (π.obj K) :=
  ⟨K, inferInstance, eId SSet.{w} (π.obj K), fun L _ => by
    rw [IsOfConstantShape.comparison, e_id_comp, Category.comp_id]
    exact hπ L⟩

theorem isOfConstantShape_id (U : SSet.{w}) [SSet.KanComplex U] :
    IsOfConstantShape (EnrichedFunctor.id SSet.{w} SSet.{w}) U :=
  isOfConstantShape_obj _ U fun _ _ => isWeakEquivalence_id _

end ShapeWideningProbe.ConstantShape
