/-
Identities and composites of equivalences that are compatible with the trivialisations of
Calabi–Yau objects.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.SerreNatId

/-!
# Identities and composites of 1-morphisms of Calabi–Yau objects

A 1-cell of a bicategory is an equivalence exactly when it is the 1-cell of an adjoint
equivalence; identities are equivalences and composites of equivalences are equivalences.

The identity of the object under a Calabi–Yau object is compatible with its trivialisation, and
the composite of two 1-cells that are compatible with the trivialisations of Calabi–Yau objects
is compatible with them: the naturality 2-cells of the Serre automorphisms are compatible with
identities and with composition.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-cell `f` is an equivalence, with an inverse up to invertible 2-cells, exactly when it is
the 1-cell of an adjoint equivalence. -/
theorem isEquivalence_iff_exists_equivalence {a b : B} (f : a ⟶ b) :
    IsEquivalence f ↔ ∃ e : a ≌ b, e.hom = f := by
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    exact ⟨Equivalence.mkOfAdjointifyCounit η ε, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- The composite of the 1-cells of two adjoint equivalences is the 1-cell of an adjoint
equivalence. -/
theorem exists_equivalence_hom_eq_comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    (hf : ∃ e : a ≌ b, e.hom = f) (hg : ∃ e : b ≌ c, e.hom = g) :
    ∃ e : a ≌ c, e.hom = f ≫ g :=
  (isEquivalence_iff_exists_equivalence _).1
    (((isEquivalence_iff_exists_equivalence f).2 hf).comp
      ((isEquivalence_iff_exists_equivalence g).2 hg))

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat.CalabiYauObject

open AdjointDualPair

variable {C : SymMonBicat.{w, v, u}}

/-- An equivalence is compatible with the trivialisations when the equation between them holds
with the naturality 2-cell of one transport of the duality data along it. -/
theorem IsCompatible.of_transport {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (hf : IsEquivalence f)
    (T : X.dual.TransportAlong Y.dual f)
    (h : f ◁ Y.triv.hom ≫ (ρ_ f).hom = T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom) :
    X.IsCompatible Y f :=
  ⟨hf, by rwa [← T.serreNaturality_eq_serreNaturalityIso hf]⟩

/-- For a 1-cell that is compatible with the trivialisations, every transport of the duality
data along it satisfies the equation between them. -/
theorem IsCompatible.eq_of_transport {X Y : C.CalabiYauObject}
    {f : X.dual.pair.left ⟶ Y.dual.pair.left} (h : X.IsCompatible Y f)
    (T : X.dual.TransportAlong Y.dual f) :
    f ◁ Y.triv.hom ≫ (ρ_ f).hom = T.serreNaturality.hom ≫ X.triv.hom ▷ f ≫ (λ_ f).hom := by
  obtain ⟨hf, e⟩ := h
  rwa [T.serreNaturality_eq_serreNaturalityIso hf]

/-- The identity 1-cell of the object under a Calabi–Yau object is compatible with its
trivialisation. -/
theorem IsCompatible.id (X : C.CalabiYauObject) : X.IsCompatible X (𝟙 X.dual.pair.left) :=
  .of_transport (IsEquivalence.id _) (TransportAlong.id X.dual)
    (TransportAlong.serreNaturality_id_triv X.dual X.triv)

/-- The composite of two 1-cells that are compatible with the trivialisations of Calabi–Yau
objects is compatible with them. -/
theorem IsCompatible.comp {X Y Z : C.CalabiYauObject} {f : X.dual.pair.left ⟶ Y.dual.pair.left}
    {g : Y.dual.pair.left ⟶ Z.dual.pair.left} (hf : X.IsCompatible Y f)
    (hg : Y.IsCompatible Z g) : X.IsCompatible Z (f ≫ g) := by
  obtain ⟨T₁⟩ := nonempty_transportAlong (D := X.dual) (D' := Y.dual) hf.1
  obtain ⟨T₂⟩ := nonempty_transportAlong (D := Y.dual) (D' := Z.dual) hg.1
  exact .of_transport (hf.1.comp hg.1) (T₁.comp T₂)
    (TransportAlong.serreNaturality_comp_triv T₁ T₂ (hf.eq_of_transport T₁) (hg.eq_of_transport T₂))

end CategoryTheory.Bicategory.SymMonBicat.CalabiYauObject
