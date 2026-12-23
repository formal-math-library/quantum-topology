import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses

/-!
# Coproducts of affines with base changes in a set of maps

Two affines over `Y` with base changes in `S` have a fibre product that is one, corepresented by
a coproduct of their vertices, and the leg from the second vertex lies over a map in `S`.

## Main results

* `DerivedGeometry.IsAffineMorphismWith.exists_coproduct_leg`: the coproduct with any
  corepresented left fibration.
* `DerivedGeometry.IsAffineMorphismWith.exists_coproduct`: that of two such affines.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {B Y U₁ U₂ : SSet.{u}} [Quasicategory B] {q : Y ⟶ B} {S : Set (B _⦋1⦌)}
  (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
  (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)

include hcomp hinv

/-- **An affine with base changes in `S` and any corepresented left fibration have a coproduct of
their vertices**, the vertex of their fibre product, with the leg from the second vertex over a
map in `S`. -/
theorem IsAffineMorphismWith.exists_coproduct_leg [Quasicategory Y] [Quasicategory U₁]
    [Quasicategory U₂] (hq : leftFibrations q) {f₁ : U₁ ⟶ Y} {f₂ : U₂ ⟶ Y}
    (hf₁ : leftFibrations f₁) (hf₂ : leftFibrations f₂) (h₁ : IsAffineMorphismWith q S f₁)
    {u₁ : U₁ _⦋0⦌} {u₂ : U₂ _⦋0⦌} (hu₁ : IsStronglyInitial u₁) (hu₂ : IsStronglyInitial u₂) :
    ∃ (v : (pullback f₂ f₁ : SSet.{u}) _⦋0⦌)
      (a : Edge (f₁.app _ u₁) (f₂.app _ ((pullback.fst f₂ f₁).app _ v)))
      (b : Edge (f₂.app _ u₂) (f₂.app _ ((pullback.fst f₂ f₁).app _ v))),
      IsStronglyInitial v ∧ q.app _ b.edge ∈ S ∧
      ∀ (z : Y _⦋0⦌) (p₁ : hoObj (f₁.app _ u₁) ⟶ hoObj z) (p₂ : hoObj (f₂.app _ u₂) ⟶ hoObj z),
        ∃! t, edgeClass a ≫ t = p₁ ∧ edgeClass b ≫ t = p₂ := by
  obtain ⟨v, e, hv, he⟩ := h₁.exists_edge_pullback hcomp hinv hq hf₂ hu₂
  obtain ⟨k⟩ := hu₁.nonempty_edge ((pullback.snd f₂ f₁).app _ v)
  let a : Edge (f₁.app _ u₁) (f₂.app _ ((pullback.fst f₂ f₁).app _ v)) :=
    (k.map f₁).ofEq rfl (snd_app_pullback v)
  have ha : imageClass f₁ (edgeClass k) ≫ eqToHom (congrArg hoObj (snd_app_pullback v)) =
      edgeClass a :=
    (edgeClass_comp_eqToHom (k.map f₁) a rfl rfl (snd_app_pullback v)).trans (Category.id_comp _)
  have hfst : leftFibrations (pullback.fst f₂ f₁) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) f₂ f₁ hf₁
  have := hfst.innerFibration
  have : Quasicategory (pullback f₂ f₁) := quasicategory_of_innerFibration (pullback.fst f₂ f₁)
  refine ⟨v, a, e.map f₂, hv, he, fun z p₁ p₂ => ?_⟩
  obtain ⟨t, ⟨h, h'⟩, hu⟩ := existsUnique_of_isStronglyInitial_pullback hf₂ hf₁ hu₂ hu₁ hv
    (edgeClass e) (edgeClass k) z p₂ p₁
  exact ⟨t, ⟨(congrArg (· ≫ t) ha).symm.trans h', h⟩,
    fun s hs => hu s ⟨hs.2, (congrArg (· ≫ s) ha).trans hs.1⟩⟩

/-- **Two affines with base changes in `S` have a coproduct of their vertices that is one**, with
the leg from the second over a map in `S`. -/
theorem IsAffineMorphismWith.exists_coproduct [Quasicategory Y] [Quasicategory U₁]
    [Quasicategory U₂] (hq : leftFibrations q) {f₁ : U₁ ⟶ Y} {f₂ : U₂ ⟶ Y}
    (hf₁ : leftFibrations f₁) (hf₂ : leftFibrations f₂) (h₁ : IsAffineMorphismWith q S f₁)
    (h₂ : IsAffineMorphismWith q S f₂) {u₁ : U₁ _⦋0⦌} {u₂ : U₂ _⦋0⦌} (hu₁ : IsStronglyInitial u₁)
    (hu₂ : IsStronglyInitial u₂) :
    ∃ (c : Y _⦋0⦌) (a : Edge (f₁.app _ u₁) c) (b : Edge (f₂.app _ u₂) c), q.app _ b.edge ∈ S ∧
      IsAffineMorphismWith q S (altSlice.forget (SSet.const c : Δ[0] ⟶ Y)) ∧
      ∀ (z : Y _⦋0⦌) (p₁ : hoObj (f₁.app _ u₁) ⟶ hoObj z) (p₂ : hoObj (f₂.app _ u₂) ⟶ hoObj z),
        ∃! t, edgeClass a ≫ t = p₁ ∧ edgeClass b ≫ t = p₂ := by
  obtain ⟨v, a, b, hv, hb, hab⟩ :=
    IsAffineMorphismWith.exists_coproduct_leg hcomp hinv hq hf₁ hf₂ h₁ hu₁ hu₂
  refine ⟨_, a, b, hb, ?_, hab⟩
  have hfst : leftFibrations (pullback.fst f₂ f₁) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) f₂ f₁ hf₁
  have := hfst.innerFibration
  have : Quasicategory (pullback f₂ f₁) := quasicategory_of_innerFibration (pullback.fst f₂ f₁)
  have hf := IsAffineMorphismWith.of_isPullback hcomp hinv hq rfl h₁
    (IsPullback.of_hasPullback f₂ f₁).flip hf₂
  have hπ := IsAffineMorphismWith.comp hcomp hinv hq
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hf₂ hq) rfl hf h₂
  exact IsAffineMorphismWith.of_isStronglyInitial hcomp hinv hq hπ
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hfst hf₂)
    (altSlice.leftFibrations_forget _) hv (HomInitial.isStronglyInitial_identity _)
    (SSet.yonedaEquiv_const _)

end DerivedGeometry

end
