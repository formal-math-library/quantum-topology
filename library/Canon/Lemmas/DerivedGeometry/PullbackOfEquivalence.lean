import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PullbackHomotopyInverse

/-!
# Pullback along an equivalence of prestacks

A map of prestacks that is an equivalence on points has an inverse over animated algebras up to
homotopies over constant paths, so it is a weak equivalence on the points of every algebra and
pullback of sheaves along it is an equivalence.

## Main results

* `DerivedGeometry.Prestack.isWeakEquivalence_fibre_of_isEquivalence`: the fibres.
* `DerivedGeometry.Prestack.isEquivalence_underlyingPullback_of_isEquivalence`: the sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y Z : Prestack k} (f : Y ⟶ Z)

/-- An equivalence of prestacks is a weak equivalence on the points of every algebra. -/
theorem isWeakEquivalence_fibre_of_isEquivalence
    (hf : InfinityCat.IsEquivalence (Hom.points f)) (A : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (pullback.map Y.proj (SSet.const (X := Δ[0]) A) Z.proj (SSet.const A) (Hom.points f) (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans (Hom.points_proj f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.proj := Z.property.innerFibration
  obtain ⟨g, H, K, hg, ⟨hH₀, hH₁, hH, -⟩, hK₀, hK₁, hK, -⟩ :=
    hf.exists_inverse_over_isofibration (InfinityCat.isIsofibration_of_isCoCartesianFibration
      (leftFibrations.isCoCartesianFibration Y.property)) (Hom.points_proj f)
  let c : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const A
  have h := SSet.isWeakEquivalence_pullback_map_of_inverse c (Hom.points f) (Hom.points_proj f)
    g hg H hH₀ hH₁ hH K hK₀ hK₁ hK
  have h' := ((HigherCat.isWeakEquivalence_of_isIso (pullbackSymmetry Y.proj c).hom).comp h).comp
    (HigherCat.isWeakEquivalence_of_isIso (pullbackSymmetry c Z.proj).hom)
  refine (congrArg _ ?_).mp h'
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map]
    erw [pullbackSymmetry_hom_comp_fst, pullback.lift_snd, pullback.lift_fst]
    simp
    rfl
  · simp only [Category.assoc, pullback.map]
    erw [pullbackSymmetry_hom_comp_snd, pullback.lift_fst, pullback.lift_snd]
    simp
    rfl

/-- **Pullback of sheaves along an equivalence of prestacks is an equivalence.** -/
theorem isEquivalence_underlyingPullback_of_isEquivalence [Algebra ℚ k]
    [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    (hf : InfinityCat.IsEquivalence (Hom.points f)) :
    InfinityCat.IsEquivalence (underlyingPullback f) :=
  isEquivalence_underlying_pullback_of_fibrewise f (isWeakEquivalence_fibre_of_isEquivalence f hf)

end DerivedGeometry.Prestack
