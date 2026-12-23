/-
Separability of an object whose duality data carry universal units.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DualityData
import Canon.FusionFieldTheory.Framed.Proofs.Converse.PairingSeparable
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalUnit
import Canon.Lemmas.TensorCat.Dual.ModuleRetractAdjunction

/-!
# From universal units to separability

Let a labelled object take part in an exact pairing in the homotopy category of a presentation,
with evaluation and coevaluation images of arrows under a map `f`.  If a bimodule category to
`Vect` whose class is such an image has a projective universal unit and one from `Vect` is
semisimple, then the tensor category of the label is separable.

* `FusionFieldTheory.isSeparable_of_universal`: the statement.
-/

universe w

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat

namespace FusionFieldTheory

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

/-- A labelled object in an exact pairing by images of arrows is that of a separable tensor
category when the labels of these images have projective universal units, for the evaluation,
and are semisimple, for the coevaluation. -/
theorem isSeparable_of_universal {X : NUpleSimplicialSpace.{w} 3} (f : X ⟶ A.obj (1 : ℕ))
    (hev : ∀ {E : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k E (FinTensorCat.vect k)),
      IsImageClass f (oneClass P M) →
        ∃ (L : FinBimodCat k (FinTensorCat.vect k) E)
          (GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k))
          (c : Composite L M GF) (ω : GF.carrier), Projective ω ∧ IsUniversalRight c ω)
    (hco : ∀ {E : FinTensorCat.{w, w, w + 1} k} (N : FinBimodCat k (FinTensorCat.vect k) E),
      IsImageClass f (oneClass P N) → IsSemisimple N.carrier)
    (C : FinTensorCat.{w, w, w + 1} k) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
      (segalDiagram_hoDiagram P.monoidal).monoidalCategory
    ∀ (y : hoCat (A.obj (1 : ℕ))) (p : ExactPairing y (hoCat.mk (P.obj C))),
      IsImageClass f p.evaluation' → IsImageClass f p.coevaluation' →
        IsSeparable k C.carrier := by
  let _ : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram P.monoidal).monoidalCategory
  intro y p hp hq
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 y
  obtain ⟨D, hD⟩ := P.obj_essSurj y
  obtain ⟨e⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj hD
  obtain ⟨c, hc, hU⟩ := exists_productIso P
  obtain ⟨u⟩ := nonempty_unitIso P
  obtain ⟨E, ⟨Q⟩⟩ := FinTensorCat.exists_product C D
  obtain ⟨E', ⟨Q'⟩⟩ := FinTensorCat.exists_product D C
  obtain ⟨ev, hev'⟩ :=
    exists_oneClass_eq P (((c Q).inv ≫ _ ◁ e.hom) ≫ p.evaluation' ≫ u.hom)
  obtain ⟨coev, hcoev'⟩ :=
    exists_oneClass_eq P (u.inv ≫ p.coevaluation' ≫ e.inv ▷ _ ≫ (c Q').hom)
  obtain ⟨L, GF, cL, ω, hω, hU'⟩ :=
    hev ev (hev' ▸ hp.comp_iso _ _ inferInstance inferInstance)
  have := hco coev (hcoev' ▸ hq.comp_iso _ _ inferInstance inferInstance)
  have := isSemisimple_right hω hU'
  obtain ⟨L₀, adj, hadj⟩ := exists_adjunction_projective_unit hω hU'
  obtain ⟨R, hR⟩ := adj.exists_leftModuleRetract hadj
  refine isSeparable_of_exactPairing P c hc hU u Q Q' (ev := ev) (coev := coev) R hR
    (@exactPairingCongrLeft _ _ _ _ _ _ p e) ?_ ?_
  · change _ ◁ e.hom ≫ p.evaluation' = _
    rw [hev']
    simp
  · change p.coevaluation' ≫ e.inv ▷ _ = _
    rw [hcoev']
    simp

end FusionFieldTheory
