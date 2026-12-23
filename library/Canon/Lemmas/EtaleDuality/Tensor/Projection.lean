import Canon.Lemmas.CategoryTheory.UniversalArrowExchange
import Canon.Lemmas.CategoryTheory.UniversalArrowSum
import Canon.Lemmas.EtaleDuality.Engine.SeparablyClosed
import Canon.Lemmas.EtaleDuality.EtaleBaseChange
import Canon.Lemmas.EtaleDuality.Tensor.Pull

/-!
# The projection formula for étale morphisms

Let `j : U ⟶ X` be étale and `κ` a field. Inverse images of sheaves of `κ`-modules along `j` satisfy
the projection formula: `j_! (j^* A ⊗ B)` is `A ⊗ j_! B`. It is checked at the geometric points of
`X`. Over a separably closed field every sheaf is a retract of a coproduct of copies of the unit,
for which the formula is clear.

## Main results

* `EtaleDuality.EtaleSheaf.isUniversalArrowTo_pull`: base change of extensions by zero, in terms of
  universal arrows.
* `EtaleDuality.EtaleSheaf.isUniversalArrowTo_tensor`: the projection formula, for any universal
  arrow.
* `EtaleDuality.EtaleSheaf.isUniversalArrowTo_whiskerLeft_unit`: the projection formula, for
  extensions by zero.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open MonoidalCategory Functor LaxMonoidal

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleSheaf

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory

section Ring

variable {κ : Type u} [CommRing κ] {X X' Y Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X}
  {f' : Y' ⟶ X'} {g : X' ⟶ X} [AlgebraicGeometry.Etale g] (sq : IsPullback g' f' f g)

/-- Inverse images keep universal arrows to inverse images along étale morphisms. -/
theorem isUniversalArrowTo_pull {A : EtaleSheaf κ X'} {R : EtaleSheaf κ X}
    {η : A ⟶ (pull κ g).obj R} (hη : (pull κ g).IsUniversalArrowTo η) :
    (pull κ g').IsUniversalArrowTo
      ((pull κ f').map η ≫ (pullSquareIso κ sq.w).hom.app R) := by
  have := isIso_baseChange_of_etale (κ := κ) sq
  have h := hη.map_of_mate (pullPushAdj κ f) (pullPushAdj κ f') (baseChange sq.w)
  have h' := iterated_mateEquiv_conjugateEquiv_symm (pullPushAdj κ f) (pullPushAdj κ f')
    (pullPushAdj κ g) (pullPushAdj κ g') (pushSquareIso sq.w).hom
  exact (congrArg (fun e : TwoSquare _ _ _ _ ↦ _ ≫ e.natTrans.app R) h') ▸ h

end Ring

variable {κ : Type u} [Field κ]

section Point

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

theorem not_isZero_tensorUnit : ¬ IsZero (𝟙_ (EtaleSheaf κ (Spec (.of Ω)))) := fun h ↦ by
  have h' := ((stalk κ (𝟙 (Spec (.of Ω)))).map_isZero h).of_iso
    (Functor.Monoidal.εIso (stalk κ (𝟙 (Spec (.of Ω)))))
  have : Subsingleton κ := ModuleCat.subsingleton_of_isZero h'
  exact false_of_nontrivial_of_subsingleton κ

/-- The projection formula over a separably closed field. -/
theorem isUniversalArrowTo_tensor_of_isSepClosed {U : Scheme.{u}} {j : U ⟶ Spec (.of Ω)}
    {A : EtaleSheaf κ U} {R : EtaleSheaf κ (Spec (.of Ω))} {η : A ⟶ (pull κ j).obj R}
    (hη : (pull κ j).IsUniversalArrowTo η) (B : EtaleSheaf κ (Spec (.of Ω))) :
    (pull κ j).IsUniversalArrowTo (η ▷ (pull κ j).obj B ≫ μ (pull κ j) R B) := by
  obtain ⟨J, ⟨s⟩⟩ := exists_retract_sigma_of_isSepClosed not_isZero_tensorUnit B
  exact (IsUniversalArrowTo.whiskerRight_iff η B).2 (hη.whiskerLeft_of_retract s)

end Point

variable {U X : Scheme.{u}} {j : U ⟶ X} [AlgebraicGeometry.Etale j]

/-- **The projection formula** for an étale morphism. -/
theorem isUniversalArrowTo_tensor {A : EtaleSheaf κ U} {R : EtaleSheaf κ X}
    {η : A ⟶ (pull κ j).obj R} (hη : (pull κ j).IsUniversalArrowTo η) (B : EtaleSheaf κ X) :
    (pull κ j).IsUniversalArrowTo (η ▷ (pull κ j).obj B ≫ μ (pull κ j) R B) := by
  obtain ⟨Ω, _, _, s, hs⟩ : ∃ (Ω : X → Type u) (_ : ∀ x, Field (Ω x)) (_ : ∀ x, IsSepClosed (Ω x))
      (s : ∀ x, Spec (.of (Ω x)) ⟶ X), ∀ x, x ∈ Set.range (s x) :=
    ⟨fun x ↦ SeparableClosure (X.residueField x), fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun x ↦ (SpecToEquivOfField _ _).2 ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩,
      fun x ↦ ⟨default, by simp [SpecToEquivOfField]⟩⟩
  choose V p q sq using fun x : X ↦ (⟨_, _, _, IsPullback.of_hasPullback (s x) j⟩ :
    ∃ (V : Scheme.{u}) (p : V ⟶ _) (q : V ⟶ U), IsPullback p q (s x) j)
  have (x : X) : (pullSquareIso κ (sq x).w).symm.hom.IsMonoidal :=
    inferInstanceAs (pullSquareIso κ (sq x).w).inv.IsMonoidal
  exact hη.whiskerRight_of_pointwise (fun x ↦ (pullSquareIso κ (sq x).w).symm)
    (fun d h ↦ ((jointlyReflectIsomorphisms_pull κ s fun x ↦ ⟨x, hs x⟩).isIso_iff d).2 h)
    (fun x _ _ _ h ↦ isUniversalArrowTo_pull (sq x) h)
    (fun x _ _ _ h B ↦ isUniversalArrowTo_tensor_of_isSepClosed h B)
    ((shriekPullAdj κ j).isUniversalArrowTo_unit _)

/-- **The projection formula** for the extension by zero along an étale morphism. -/
theorem isUniversalArrowTo_whiskerLeft_unit (A : EtaleSheaf κ X) (B : EtaleSheaf κ U) :
    (pull κ j).IsUniversalArrowTo
      ((pull κ j).obj A ◁ (shriekPullAdj κ j).unit.app B ≫
        μ (pull κ j) A ((shriek κ j).obj B)) :=
  (IsUniversalArrowTo.whiskerRight_iff _ _).1
    (isUniversalArrowTo_tensor ((shriekPullAdj κ j).isUniversalArrowTo_unit B) A)

end EtaleDuality.EtaleSheaf
