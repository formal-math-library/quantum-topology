import Canon.AlgebraicTopology.Spectrum.Diagram.MonoidAxiom

universe t w v v₁ u u₁

open CategoryTheory Limits MonoidalCategory MorphismProperty

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T W : MorphismProperty C}

/-- Under the monoid axiom, `i ▷ Y : A ⊗ Y ⟶ X ⊗ Y` is a weak equivalence for every acyclic
cofibration `i` and every object `Y` (the generators themselves, smashed with `Y`).
Catalogue: ht-def-monoid-axiom. -/
theorem MonoidAxiom.whiskerRight_mem (h : MonoidAxiom.{w} T W) {A X : C} (i : A ⟶ X) (hi : T i)
    (Y : C) : W (i ▷ Y) :=
  h _ (le_transfiniteCompositions _ _ (le_pushouts _ _
    (ofHoms.mk (f := fun p : Σ _ : C, {i : Arrow C // T i.hom} => p.2.1.hom ▷ p.1)
      ⟨Y, ⟨Arrow.mk i, hi⟩⟩)))

/-- Under the monoid axiom, every cobase change of `i ▷ Y`, `i` an acyclic cofibration, is a weak
equivalence.
Catalogue: ht-def-monoid-axiom. -/
theorem MonoidAxiom.pushout_mem (h : MonoidAxiom.{w} T W) {A X : C} (i : A ⟶ X) (hi : T i)
    (Y : C) {P Q : C} {f : A ⊗ Y ⟶ P} {p : P ⟶ Q} {g : X ⊗ Y ⟶ Q} (sq : IsPushout f (i ▷ Y) p g) :
    W p :=
  h _ (le_transfiniteCompositions _ _ (pushouts_mk _ sq
    (ofHoms.mk (f := fun p : Σ _ : C, {i : Arrow C // T i.hom} => p.2.1.hom ▷ p.1)
      ⟨Y, ⟨Arrow.mk i, hi⟩⟩)))

/-- Under the monoid axiom, a composite `(i ≫ j) ▷ Y = (i ▷ Y) ≫ (j ▷ Y)` of two generators is a
weak equivalence, although it is in general not a cobase change of a single generator.
Catalogue: ht-def-monoid-axiom. -/
theorem MonoidAxiom.comp_whiskerRight_mem (h : MonoidAxiom.{w} T W) {A X Z : C} (i : A ⟶ X)
    (j : X ⟶ Z) (hi : T i) (hj : T j) (Y : C) : W ((i ≫ j) ▷ Y) := by
  have hi' := le_pushouts _ _
    (ofHoms.mk (f := fun p : Σ _ : C, {i : Arrow C // T i.hom} => p.2.1.hom ▷ p.1)
      ⟨Y, ⟨Arrow.mk i, hi⟩⟩)
  have hj' := le_pushouts _ _
    (ofHoms.mk (f := fun p : Σ _ : C, {i : Arrow C // T i.hom} => p.2.1.hom ▷ p.1)
      ⟨Y, ⟨Arrow.mk j, hj⟩⟩)
  rw [comp_whiskerRight]
  exact h _ (transfiniteCompositionsOfShape_le_transfiniteCompositions _ _ _
    ⟨(TransfiniteCompositionOfShape.ofComp _ _ hi' hj').ofOrderIso
      (orderIsoShrink.{w} (Fin 3)).symm⟩)

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

section Degenerate

variable {C : Type u} [Category.{v} C] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {D : Type w} (ev : D → E ⥤ C)

/-- Degenerate case: relative to the empty set of levels every map is a level equivalence, so
the level monoid axiom holds for every category of `D`-spaces.
Catalogue: ht-def-monoid-axiom. -/
theorem levelMonoidAxiom_empty [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] :
    LevelMonoidAxiom.{t} ev ∅ :=
  fun _ _ _ _ c => absurd c.2 (Set.notMem_empty _)

end Degenerate

section TypeExample

/-- Weak equivalences of types, the isomorphisms together with all maps to a
subsingleton. They are not stable under `- × Bool`: `PEmpty ⟶ PUnit` is one, its product with
`Bool` is not. -/
@[instance_reducible]
def isoOrSubsingletonW : CategoryWithWeakEquivalences (Type) :=
  ⟨fun _ Y f => IsIso f ∨ Subsingleton Y⟩

/-- Every map of types is a fibration. -/
@[instance_reducible]
def topFib : CategoryWithFibrations (Type) := ⟨⊤⟩

/-- Instance (one level, `D = PUnit`, `ev = 𝟭`, on `(Type, ×)`, weak equivalences
`isoOrSubsingletonW`, all maps fibrations): the level monoid axiom holds, because a level acyclic
q-cofibration lifts against itself and is an isomorphism. It would fail if the generators were all
level equivalences (`(PEmpty ⟶ PUnit) ▷ Bool` is not one).
Catalogue: ht-def-monoid-axiom. -/
theorem levelMonoidAxiom_isoOrSubsingleton :
    letI := isoOrSubsingletonW
    letI := topFib
    LevelMonoidAxiom.{0} (fun _ : PUnit.{1} => 𝟭 (Type)) Set.univ := by
  let := isoOrSubsingletonW
  let := topFib
  have hT : qCofibrationsOn (fun _ : PUnit.{1} => 𝟭 (Type)) Set.univ ⊓
      levelEquivalencesOn (fun _ : PUnit.{1} => 𝟭 (Type)) Set.univ ≤ isomorphisms (Type) := by
    rintro X Y f ⟨hc, hw⟩
    have : HasLiftingProperty f f := hc f ⟨fun _ => trivial, hw⟩
    let sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
    exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩
  have hG : (ofHoms fun p : Σ _ : Type, {i : Arrow (Type) // (qCofibrationsOn
      (fun _ : PUnit.{1} => 𝟭 (Type)) Set.univ ⊓ levelEquivalencesOn
      (fun _ : PUnit.{1} => 𝟭 (Type)) Set.univ) i.hom} => p.2.1.hom ▷ p.1) ≤
      isomorphisms (Type) := by
    rintro _ _ _ ⟨p⟩
    have : IsIso p.2.1.hom := hT _ p.2.2
    exact (isomorphisms.iff _).2 inferInstance
  intro X Y f hf
  have hiso : isomorphisms (Type) f :=
    (transfiniteCompositions_le_iff.{0}.2 (pushouts_le_iff.2 hG)) _ hf
  exact fun _ => Or.inl hiso

end TypeExample

end HomotopicalAlgebra
