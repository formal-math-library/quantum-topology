/-
Calabi–Yau objects of a symmetric monoidal bicategory and the 1-cells compatible with their
trivialisations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SerreNaturality
import Canon.Lemmas.Bicategory.SerreNatTransport
import Canon.Lemmas.Bicategory.TransportExists

/-!
# Calabi–Yau objects and the 1-cells compatible with their trivialisations

A *Calabi–Yau object* of a symmetric monoidal bicategory `C` is a fully dualizable object `X`
with an invertible 2-cell `λ : S_X ⇒ 1_X` that trivialises its Serre automorphism.

The Serre automorphisms are natural for equivalences.  An equivalence `f : X → Y` carries the
dual of `X` to the dual of `Y`, the evaluation to the evaluation and the right adjoint to the
right adjoint; pasting these comparisons along the composite that defines the Serre
automorphism gives an invertible 2-cell `s_f : S_Y ∘ f ⇒ f ∘ S_X`, and every way of making the
comparisons gives the same one.  A 1-cell `f : X → Y` is compatible with the trivialisations of
Calabi–Yau objects `(X, λ)` and `(Y, λ')` when it is an equivalence for which `λ' * f` and
`(f * λ) ∘ s_f` agree; these are the 1-morphisms of Calabi–Yau objects.

## Main definitions

* `SymMonBicat.CalabiYauObject C`: a Calabi–Yau object of `C`.
* `SymMonBicat.AdjointDualPair.serreNaturalityIso D D' hf`: the 2-cell `s_f` of an equivalence.
* `SymMonBicat.CalabiYauObject.IsCompatible X Y f`: the 1-cell `f` is compatible with the
  trivialisations of `X` and `Y`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

open MonoidalBicategory

variable (C : SymMonBicat.{w, v, u})

/-- A *Calabi–Yau object* `(X, λ)` of a symmetric monoidal bicategory: a fully dualizable object
`X`, the left object of a dual pair whose evaluation has a chosen right adjoint, together with
an invertible 2-cell `λ : S_X ⇒ 1_X` from the Serre automorphism of `X` to the identity.  The
Serre automorphism is formed with these duality data; for other duality data, of `X` or of an
equivalent object, exactly one trivialisation is compatible with `λ` along the equivalence.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.1
See more: standard textbooks
Convention: the object carries the dual pair and the right adjoint of the evaluation from which its Serre automorphism `SymMonBicat.AdjointDualPair.serre` is formed. -/
structure CalabiYauObject where
  /-- The dual pair of `X` and the right adjoint of its evaluation. -/
  dual : C.AdjointDualPair
  /-- The object `X` is fully dualizable. -/
  fullyDualizable : C.monoidal.IsFullyDualizableObject dual.pair.left
  /-- The trivialisation `λ : S_X ⇒ 1_X` of the Serre automorphism. -/
  triv : dual.serre ≅ 𝟙 dual.pair.left

namespace AdjointDualPair

variable {C} (D D' : C.AdjointDualPair) {f : D.pair.left ⟶ D'.pair.left}

/-- Along an equivalence there is exactly one invertible 2-cell that is the naturality 2-cell of
the Serre automorphisms formed with every transport of the duality data: transports exist, and
all of them give the same cell. -/
theorem existsUnique_serreNaturality (hf : IsEquivalence f) :
    ∃! σ : f ≫ D'.serre ≅ D.serre ≫ f,
      ∀ T : D.TransportAlong D' f, T.serreNaturality = σ := by
  obtain ⟨T⟩ := nonempty_transportAlong (D := D) (D' := D') hf
  exact ⟨T.serreNaturality, fun T' => TransportAlong.serreNaturality_eq hf T' T,
    fun σ hσ => (hσ T).symm⟩

/-- The naturality 2-cell `s_f : S_Y ∘ f ⇒ f ∘ S_X` of the Serre automorphisms for an
equivalence `f : X → Y`: the one invertible 2-cell that every transport of the duality data of
`X` to those of `Y` along `f` gives. -/
noncomputable def serreNaturalityIso (hf : IsEquivalence f) :
    f ≫ D'.serre ≅ D.serre ≫ f :=
  (show ∃! σ : f ≫ D'.serre ≅ D.serre ≫ f,
      ∀ T : D.TransportAlong D' f, T.serreNaturality = σ
    from existsUnique_serreNaturality D D' hf).choose

variable {D D'}

/-- Every transport of the duality data along an equivalence has the naturality 2-cell `s_f`. -/
theorem TransportAlong.serreNaturality_eq_serreNaturalityIso (hf : IsEquivalence f)
    (T : D.TransportAlong D' f) : T.serreNaturality = serreNaturalityIso D D' hf :=
  (existsUnique_serreNaturality D D' hf).choose_spec.1 T

end AdjointDualPair

namespace CalabiYauObject

variable {C}

/-- The 1-cell `f : X → Y` of `C` is *compatible with the trivialisations* of the Calabi–Yau
objects `(X, λ)` and `(Y, λ')` when it is an equivalence and the two 2-cells `λ' * f` and
`(f * λ) ∘ s_f` from `S_Y ∘ f` to `f` agree up to the unitors, `s_f : S_Y ∘ f ⇒ f ∘ S_X` being
the naturality 2-cell of the Serre automorphisms at the equivalence `f`.  These 1-cells are the
1-morphisms of Calabi–Yau objects.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.1
See more: standard textbooks
Convention: composition is in diagrammatic order, so `S_Y ∘ f` is `f ≫ S_Y`. -/
def IsCompatible (X Y : C.CalabiYauObject) (f : X.dual.pair.left ⟶ Y.dual.pair.left) : Prop :=
  ∃ hf : IsEquivalence f,
    f ◁ Y.triv.hom ≫ (ρ_ f).hom =
      (AdjointDualPair.serreNaturalityIso X.dual Y.dual hf).hom ≫
        X.triv.hom ▷ f ≫ (λ_ f).hom

end CalabiYauObject

end CategoryTheory.Bicategory.SymMonBicat
