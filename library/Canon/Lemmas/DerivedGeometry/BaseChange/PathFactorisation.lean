/-
The path replacement of a map is its factorisation as an equivalence followed by a left fibration.
-/
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Composites
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.IntegralTransform.TargetSquares
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.InverseOverBase

/-!
# The path replacement is determined by the factorisation

A map `g : U ⟶ V` of prestacks is the constant paths `U ⟶ pathReplacement g`, an equivalence,
followed by a left fibration to `V`.  Every other factorisation of `g` as an equivalence followed by
a left fibration `q` arises from this one by an equivalence over `V`.

## Main results

* `DerivedGeometry.Prestack.pathReplacement.exists_isEquivalence_iff`
-/

universe u

open CategoryTheory SSet

noncomputable section

namespace DerivedGeometry.Prestack.pathReplacement

variable {k : Type u} [CommRing k] {U V P : Prestack k}

/-- **The factorisation through the path replacement is unique.**  A left fibration `q` to `V` is
equivalent over `V` to the path replacement of `g : U ⟶ V` exactly when `g` is an equivalence
followed by `q`. -/
theorem exists_isEquivalence_iff (g : U ⟶ V) {q : P ⟶ V}
    (hq : SSet.leftFibrations (Hom.points q)) :
    (∃ e : pathReplacement g ⟶ P, InfinityCat.IsEquivalence (Hom.points e) ∧
      e ≫ q = pathReplacement.proj g) ↔
      ∃ i : U ⟶ P, InfinityCat.IsEquivalence (Hom.points i) ∧ i ≫ q = g := by
  constructor
  · rintro ⟨e, he, heq⟩
    exact ⟨pathReplacement.incl g ≫ e, (ComplementaryLemmas.DerivedArtin.isEquivalence_incl g).comp he,
      by rw [Category.assoc, heq, pathReplacement.incl_proj]⟩
  · rintro ⟨i, hi, rfl⟩
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations V.property
    have := quasicategory_of_leftFibrations (pathReplacement q).property
    have hp := pathReplacement.leftFibrations_points q
    have := hp.innerFibration
    have hc := ComplementaryLemmas.DerivedArtin.isEquivalence_incl q
    obtain ⟨G, -, K, hG, -, K₀, K₁, -, hK⟩ := hc.exists_inverse_over_isofibration
      (InfinityCat.isIsofibration_of_isCoCartesianFibration
        (leftFibrations.isCoCartesianFibration hq))
      (congrArg Hom.points (pathReplacement.incl_proj q))
    have hGe : InfinityCat.IsEquivalence G := hc.of_comp_right
      ((InfinityCat.isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent
        (InfinityCat.AreNaturallyEquivalent.symm ⟨K, K₀, K₁, hK⟩))
    have hGP : G ≫ P.proj = (pathReplacement q).proj := by
      rw [← Hom.points_proj q, reassoc_of% hG]
      exact Hom.points_proj _
    let r : pathReplacement q ⟶ P := ObjectProperty.homMk (Over.homMk G hGP)
    have hr : r ≫ q = pathReplacement.proj q :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext hG)
    let m : pathReplacement (i ≫ q) ⟶ pathReplacement q := fibreProduct.mapRight (𝟙 V) i rfl
    have hm : InfinityCat.IsEquivalence (Hom.points m) :=
      (ComplementaryLemmas.DerivedArtin.isEquivalence_incl (i ≫ q)).of_comp_left
        (Eq.subst (congrArg Hom.points (fibreProduct.incl_mapRight rfl)).symm (hi.comp hc))
    exact ⟨m ≫ r, hm.comp hGe, by rw [Category.assoc, hr, fibreProduct.mapRight_proj]⟩

end DerivedGeometry.Prestack.pathReplacement
