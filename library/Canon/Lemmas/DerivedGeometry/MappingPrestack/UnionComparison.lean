import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent
import Canon.Lemmas.InfinityCat.EquivalencePreimage

/-!
# Descent to a union of two sieves, compared along a map

A map `σ : L' ⟶ L` over `B` that carries two sieves of `L'` to two sieves of `L` transports
descent to their unions, in both directions, when restriction along it is a weak equivalence on
maps into a left fibration out of the whole, out of the two sieves and out of their intersection.
This holds when the pieces have strongly initial vertices that correspond.

## Main results

* `InfinityCat.LeftLocalization.isWeakEquivalence_precomp_union`: maps out of the unions.
* `InfinityCat.LeftLocalization.restricts_union_iff_of_comparison`: the comparison.
* `InfinityCat.LeftLocalization.isWeakEquivalence_precomp_of_isStronglyInitial`: its hypotheses
  from strongly initial vertices.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B L L' : SSet.{u}} {W : Over B}

/-- A map that takes a strongly initial vertex to a strongly initial vertex gives a weak
equivalence on maps into a left fibration. -/
theorem isWeakEquivalence_precomp_of_isStronglyInitial (hW : SSet.leftFibrations W.hom)
    (φ : L' ⟶ L) {g : L ⟶ B} {f : L' ⟶ B} (e : φ ≫ g = f) {v : L' _⦋0⦌}
    (hv : IsStronglyInitial v) (hφ : IsStronglyInitial (φ.app _ v)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp φ e W.hom) :=
  isWeakEquivalence_precomp_of_comp_leftAnodyne hW (SSet.yonedaEquiv.symm v) φ hv.leftAnodyne
    (by rw [SSet.yonedaEquiv_symm_comp]; exact hφ.leftAnodyne) g e

/-- A map that carries two sieves to two sieves and is a weak equivalence on the maps out of both
and out of their intersection is one on the maps out of their unions. -/
theorem isWeakEquivalence_precomp_union (hW : SSet.leftFibrations W.hom) (p : L ⟶ B)
    (σ : L' ⟶ L) {P₁ P₂ : Set (L _⦋0⦌)} {Q₁ Q₂ : Set (L' _⦋0⦌)}
    (h₁ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₁ → b ∈ P₁)
    (h₂ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₂ → b ∈ P₂)
    (h₁' : ∀ {a b : L' _⦋0⦌}, SSet.Edge a b → a ∈ Q₁ → b ∈ Q₁)
    (h₂' : ∀ {a b : L' _⦋0⦌}, SSet.Edge a b → a ∈ Q₂ → b ∈ Q₂)
    (hQ₁ : ∀ z ∈ Q₁, σ.app _ z ∈ P₁) (hQ₂ : ∀ z ∈ Q₂, σ.app _ z ∈ P₂)
    (hσ₁ : HigherCat.IsWeakEquivalence (mapOver.precomp (fullMap σ hQ₁)
      (show fullMap σ hQ₁ ≫ (fullSubcomplex L P₁).ι ≫ p =
        (fullSubcomplex L' Q₁).ι ≫ σ ≫ p from rfl) W.hom))
    (hσ₂ : HigherCat.IsWeakEquivalence (mapOver.precomp (fullMap σ hQ₂)
      (show fullMap σ hQ₂ ≫ (fullSubcomplex L P₂).ι ≫ p =
        (fullSubcomplex L' Q₂).ι ≫ σ ≫ p from rfl) W.hom))
    (hσ₀ : HigherCat.IsWeakEquivalence (mapOver.precomp
      (fullMap (P := Q₁ ∩ Q₂) (Q := P₁ ∩ P₂) σ fun z hz => ⟨hQ₁ z hz.1, hQ₂ z hz.2⟩)
      (show _ ≫ (fullSubcomplex L (P₁ ∩ P₂)).ι ≫ p =
        (fullSubcomplex L' (Q₁ ∩ Q₂)).ι ≫ σ ≫ p from rfl) W.hom)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      (fullMap (P := Q₁ ∪ Q₂) (Q := P₁ ∪ P₂) σ fun z hz => hz.imp (hQ₁ z) (hQ₂ z))
      (show _ ≫ (fullSubcomplex L (P₁ ∪ P₂)).ι ≫ p =
        (fullSubcomplex L' (Q₁ ∪ Q₂)).ι ≫ σ ≫ p from rfl) W.hom) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  let sq := bicartSq_fullSubcomplex h₁ h₂
  let sq' := bicartSq_fullSubcomplex h₁' h₂'
  have : Fibration (sieveRes p W.hom sq.le₁₂) := hW.fibration_precomp _ rfl
  have : Fibration (sieveRes (σ ≫ p) W.hom sq'.le₁₂) := hW.fibration_precomp _ rfl
  refine Export.isWeakEquivalence_of_isPullback_cospan hσ₁ hσ₂ hσ₀ ?_ ?_
    (isPullback_precomp_union p (q := W.hom) sq)
    (isPullback_precomp_union (σ ≫ p) (q := W.hom) sq') ?_ ?_
  all_goals
    simp only [sieveRes, SSet.ArrowRetraction.precomp_comp]
    apply precomp_congr
    rfl

/-- **Comparison of descent to unions.** Descent to a union of two sieves may be tested after a
map that is a weak equivalence on the four pieces. -/
theorem restricts_union_iff_of_comparison (hW : SSet.leftFibrations W.hom) (p : L ⟶ B)
    (σ : L' ⟶ L) {P₁ P₂ : Set (L _⦋0⦌)} {Q₁ Q₂ : Set (L' _⦋0⦌)}
    (h₁ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₁ → b ∈ P₁)
    (h₂ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₂ → b ∈ P₂)
    (h₁' : ∀ {a b : L' _⦋0⦌}, SSet.Edge a b → a ∈ Q₁ → b ∈ Q₁)
    (h₂' : ∀ {a b : L' _⦋0⦌}, SSet.Edge a b → a ∈ Q₂ → b ∈ Q₂)
    (hQ₁ : ∀ z ∈ Q₁, σ.app _ z ∈ P₁) (hQ₂ : ∀ z ∈ Q₂, σ.app _ z ∈ P₂)
    (hσ : HigherCat.IsWeakEquivalence (mapOver.precomp σ (show σ ≫ p = _ from rfl) W.hom))
    (hσ₁ : HigherCat.IsWeakEquivalence (mapOver.precomp (fullMap σ hQ₁)
      (show fullMap σ hQ₁ ≫ (fullSubcomplex L P₁).ι ≫ p =
        (fullSubcomplex L' Q₁).ι ≫ σ ≫ p from rfl) W.hom))
    (hσ₂ : HigherCat.IsWeakEquivalence (mapOver.precomp (fullMap σ hQ₂)
      (show fullMap σ hQ₂ ≫ (fullSubcomplex L P₂).ι ≫ p =
        (fullSubcomplex L' Q₂).ι ≫ σ ≫ p from rfl) W.hom))
    (hσ₀ : HigherCat.IsWeakEquivalence (mapOver.precomp
      (fullMap (P := Q₁ ∩ Q₂) (Q := P₁ ∩ P₂) σ fun z hz => ⟨hQ₁ z hz.1, hQ₂ z hz.2⟩)
      (show _ ≫ (fullSubcomplex L (P₁ ∩ P₂)).ι ≫ p =
        (fullSubcomplex L' (Q₁ ∩ Q₂)).ι ≫ σ ≫ p from rfl) W.hom)) :
    Restricts (subι p (fullSubcomplex L (P₁ ∪ P₂))) W ↔
      Restricts (subι (σ ≫ p) (fullSubcomplex L' (Q₁ ∪ Q₂))) W := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have hQ : ∀ z ∈ Q₁ ∪ Q₂, σ.app _ z ∈ P₁ ∪ P₂ := fun z hz => hz.imp (hQ₁ z) (hQ₂ z)
  let ω := mapOver.precomp (fullMap σ hQ)
    (show fullMap σ hQ ≫ (fullSubcomplex L (P₁ ∪ P₂)).ι ≫ p =
      (fullSubcomplex L' (Q₁ ∪ Q₂)).ι ≫ σ ≫ p from rfl) W.hom
  have hω : HigherCat.IsWeakEquivalence ω :=
    isWeakEquivalence_precomp_union hW p σ h₁ h₂ h₁' h₂' hQ₁ hQ₂ hσ₁ hσ₂ hσ₀
  have e : restr (subι p (fullSubcomplex L (P₁ ∪ P₂))) W ≫ ω =
      mapOver.precomp σ (show σ ≫ p = _ from rfl) W.hom ≫
        restr (subι (σ ≫ p) (fullSubcomplex L' (Q₁ ∪ Q₂))) W := by
    simp only [ω, SSet.ArrowRetraction.precomp_comp]
    apply precomp_congr
    rfl
  constructor
  · intro h
    have : Fibration (restr (subι (σ ≫ p) (fullSubcomplex L' (Q₁ ∪ Q₂))) W) :=
      hW.fibration_precomp _ rfl
    refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
      (p := restr (subι (σ ≫ p) (fullSubcomplex L' (Q₁ ∪ Q₂))) W) ?_
    refine HigherCat.IsWeakEquivalence.of_comp_left hσ ?_
    rw [← e]
    exact (CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
      h a (MorphismProperty.monomorphisms.infer_property a)).comp hω
  · intro h
    have : Fibration (restr (subι p (fullSubcomplex L (P₁ ∪ P₂))) W) :=
      hW.fibration_precomp _ rfl
    refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
      (p := restr (subι p (fullSubcomplex L (P₁ ∪ P₂))) W) ?_
    refine HigherCat.IsWeakEquivalence.of_comp_right hω ?_
    rw [e]
    exact hσ.comp (CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
      h a (MorphismProperty.monomorphisms.infer_property a))

end InfinityCat.LeftLocalization
