import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.DualisableDetecting
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible

/-!
# Dualisable generators of sheaves

The tensor product of sheaves preserves small colimits in each variable, and on a perfect Artin
stack a small family of dualisable sheaves detects zero objects in the monoidal homotopy category
of sheaves (Ben-Zvi, Francis and Nadler, Proposition 3.9).

The module family is assumed to be a coCartesian family of presentable stable symmetric monoidal
infinity-categories.

## Main results

* `DerivedGeometry.Prestack.preservesColimitsInEachVariable_qcoh`: tensoring preserves colimits.
* `DerivedGeometry.Prestack.IsPerfectArtinStack.exists_dualisable_detecting`: perfect stacks have
  such families.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hmod : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1}),
    (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
  (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)))

include hq hsm hpres hst hmod hadj in
/-- The tensor product of sheaves preserves small colimits in each variable. -/
theorem preservesColimitsInEachVariable_qcoh (Y : Prestack k) {T}
    (hT : (qcohMonoidal hq Y).IsTensorProduct T) : PreservesColimitsInEachVariable.{u} T := by
  obtain ⟨hY, hcol, hdet⟩ := qcoh_stable_cocomplete hq.1 hpres hst hadj Y
  have : Quasicategory (underlying (qcohMonoidal hq Y).proj : SSet.{u + 1}) := hY.quasicategory
  exact (qcohMonoidal hq Y).preservesColimitsInEachVariable_of_compatible hcol
    (fun K hK => isCompatibleWithColimitsOfShape_qcohProj hq Y K (fun R => hmod R K hK) hsm
      (hasColimitsOfShape_of_isCocomplete hcol hK) fun d x hx => hdet K hK d x hx) hT

include hq hsm hpres hst hmod hadj in
/-- On a perfect Artin stack a small family of dualisable sheaves detects zero objects. -/
theorem IsPerfectArtinStack.exists_dualisable_detecting {Y : Prestack k}
    (hY : IsPerfectArtinStack Y) :
    ∃ (ι : Type u) (G : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))),
      (∀ i, ∃ d, Nonempty (ExactPairing (G i) d)) ∧
        ∀ Z, (∀ i, Subsingleton (G i ⟶ Z)) → Limits.IsZero Z := by
  obtain ⟨hstY, hcol, -⟩ := qcoh_stable_cocomplete hq.1 hpres hst hadj Y
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := hY.2.1.1
  obtain ⟨S, _, hS, hSdet⟩ := hY.2.1.exists_detectsInvertible
  exact Operators.exists_dualisable_detecting (C := qcohMonoidal hq Y) hstY hcol
    (fun _ hT => preservesColimitsInEachVariable_qcoh hq hsm hpres hst hmod hadj Y hT) S
    (fun s hs => (hY.2.2 s).1 (hS s hs)) hSdet

end DerivedGeometry.Prestack
