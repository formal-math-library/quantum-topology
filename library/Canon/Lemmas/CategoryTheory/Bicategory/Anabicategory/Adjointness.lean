/-
Adjunctions whose units and counits have adjoints, in a bicategory whose composites are presented.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.Anabicategory.Adjunction

/-!
# Units and counits with adjoints

Let the 2-morphisms of an anabicategory be the isomorphism classes of those of a 3-category. They
can be adjoint to each other. If the unit and the counit of an adjunction have right adjoints, these
are the counit and the unit of an adjunction the other way round.

## Main definitions

* `CategoryTheory.Anabicategory.IsAdjointness R`: the relation `R` between opposite 2-morphisms has
  the properties of adjointness.

## Main results

* `CategoryTheory.Anabicategory.IsAdjunction.swap`: the adjunction of the adjoints.
* `CategoryTheory.Anabicategory.IsAdjunction.exists_iso_of_adjoints`: the right adjoints of the unit
  and of the counit differ from the left adjoints by automorphisms.
-/

universe w v u t

namespace CategoryTheory.Anabicategory

variable {B : Type t} {T : Anabicategory.{w, v, u} B}
  {R : ∀ ⦃a b : B⦄ ⦃f g : T.Hom a b⦄, (f ⟶ g) → (g ⟶ f) → Prop}

variable (T R) in
/-- The relation `R` between opposite 2-morphisms has the properties that "`φ` is left adjoint to
`ψ`" has for isomorphism classes of 2-morphisms of a 3-category. -/
structure IsAdjointness : Prop where
  inv {a b : B} {f g : T.Hom a b} (i : f ≅ g) : R i.hom i.inv
  comp {a b : B} {f g h : T.Hom a b} {φ : f ⟶ g} {φ' : g ⟶ f} {ψ : g ⟶ h} {ψ' : h ⟶ g} :
    R φ φ' → R ψ ψ' → R (φ ≫ ψ) (ψ' ≫ φ')
  map {a b c : B} {f f' : T.Hom a b} {g g' : T.Hom b c} {h h' : T.Hom a c} {φ : f ⟶ f'}
    {φ' : f' ⟶ f} {ψ : g ⟶ g'} {ψ' : g' ⟶ g} (p : T.Composite f g h) (p' : T.Composite f' g' h') :
      R φ φ' → R ψ ψ' → R (T.map p p' φ ψ) (T.map p' p φ' ψ')
  right_unique {a b : B} {f g : T.Hom a b} {φ : f ⟶ g} {ψ ψ' : g ⟶ f} : R φ ψ → R φ ψ' → ψ = ψ'
  left_unique {a b : B} {f g : T.Hom a b} {φ φ' : f ⟶ g} {ψ : g ⟶ f} : R φ ψ → R φ' ψ → φ = φ'

/-- Being right adjoint has the same properties. -/
theorem IsAdjointness.flip (hR : T.IsAdjointness R) :
    T.IsAdjointness fun _ _ _ _ φ ψ => R ψ φ where
  inv i := hR.inv i.symm
  comp h h' := hR.comp h' h
  map p p' h h' := hR.map p' p h h'
  right_unique := hR.left_unique
  left_unique := hR.right_unique

variable {a b : B} {f : T.Hom a b} {g : T.Hom b a} {gf : T.Hom a a} {fg : T.Hom b b}
  {c : T.Composite f g gf} {d : T.Composite g f fg} {η : T.one a ⟶ gf} {ε : fg ⟶ T.one b}
  {η' η'' : gf ⟶ T.one a} {ε' ε'' : T.one b ⟶ fg}

/-- **Turning an adjunction around.** Right adjoints of the unit and of the counit are the counit
and the unit of an adjunction the other way round. -/
theorem IsAdjunction.swap (h : T.IsAdjunction c d η ε) (hR : T.IsAdjointness R) (hη : R η η')
    (hε : R ε ε') : T.IsAdjunction d c ε' η' where
  left p q := by
    have e := hR.comp (hR.map (T.rightUnit g) q (hR.inv (Iso.refl g)) hη)
      (hR.comp (hR.inv (T.assoc d p c q).symm) (hR.map p (T.leftUnit g) hε (hR.inv (Iso.refl g))))
    have h' := h.right q p
    simp only [Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, h'] at e
    exact hR.right_unique e (hR.inv (Iso.refl g))
  right p q := by
    have e := hR.comp (hR.map (T.leftUnit f) q hη (hR.inv (Iso.refl f)))
      (hR.comp (hR.inv (T.assoc c q d p)) (hR.map p (T.rightUnit f) (hR.inv (Iso.refl f)) hε))
    have h' := h.left q p
    simp only [Iso.refl_hom, Iso.refl_inv, Category.assoc, h'] at e
    exact hR.right_unique e (hR.inv (Iso.refl f))

/-- The right adjoints of the unit and of the counit of an adjunction differ from the left adjoints
by automorphisms. -/
theorem IsAdjunction.exists_iso_of_adjoints (h : T.IsAdjunction c d η ε) (hR : T.IsAdjointness R)
    (hη : R η η') (hε : R ε ε') (hη' : R η'' η) (hε' : R ε'' ε) :
    ∃ (i : gf ≅ gf) (j : fg ≅ fg), η' = i.hom ≫ η'' ∧ ε' = ε'' ≫ j.hom := by
  obtain ⟨e, h₁, h₂⟩ := (h.swap hR.flip hη' hε').exists_iso (h.swap hR hη hε)
  exact ⟨⟨T.map c c (𝟙 f) e.inv, T.map c c (𝟙 f) e.hom, by simp, by simp⟩,
    ⟨T.map d d e.hom (𝟙 f), T.map d d e.inv (𝟙 f), by simp, by simp⟩, h₂, h₁⟩

end CategoryTheory.Anabicategory
