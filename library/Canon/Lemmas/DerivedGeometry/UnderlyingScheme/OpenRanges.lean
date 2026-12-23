import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Opens of a prestack read on their underlying scheme

For a point function of an underlying scheme, the image of the spectrum at the initial point of a
Zariski open contains the image of a point over a discrete algebra exactly when the open contains
the point, and every point of the scheme is the image of such a point over a field.

## Main results

* `DerivedGeometry.Prestack.classicalPointVertex_mem_iff_range_subset`;
* `DerivedGeometry.Prestack.exists_fieldPoint_range_eq`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}
  {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {s : ∀ x, (algSpec (CommRingCat.of k)).obj
    (op (pointRing (animatedAlgebras.piZero k) Z.proj x)) ⟶ X₀}
  (hsurj : ∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
    ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
      (algSpec _).map j.hom.op ≫ s (Z.classicalPointVertex v) = σ)

include hsurj in
/-- **Every point of the scheme is the image of a point over a field.** -/
theorem exists_fieldPoint_range_eq (z : X₀.left) :
    ∃ v, IsField (pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)) ∧
      Set.range (s (Z.classicalPointVertex v)).left = {z} := by
  obtain ⟨alg, σ, hσ⟩ := Scheme.exists_point_left_eq (Z := X₀) (X₀.left.fromSpecResidueField z)
  obtain ⟨v, j, hj⟩ := hsurj _ σ
  refine ⟨v, MulEquiv.isField (Field.toIsField (X₀.left.residueField z))
    (CommAlgCat.algEquivOfIso j).toRingEquiv.toMulEquiv, ?_⟩
  rw [← Scheme.range_fromSpecResidueField (X := X₀.left) z, ← hσ, ← hj]
  refine Eq.trans ?_ (Set.range_comp ((s (Z.classicalPointVertex v)).left)
    ((algSpec (CommRingCat.of k)).map j.hom.op).left).symm
  have : IsIso ((algSpec (CommRingCat.of k)).map j.hom.op).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map j.hom.op)))
  exact (Set.image_univ.symm.trans (congrArg _ (Scheme.Hom.surjective _).range_eq.symm))

variable (hs : ∀ x y (c : SSet.Edge x y),
    (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ s x = s y)
  (hfull : ∀ x v (g : pointRing (animatedAlgebras.piZero k) Z.proj x ⟶
      pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)),
    (algSpec _).map g.op ≫ s x = s (Z.classicalPointVertex v) →
      ∃ b : SSet.Edge x (Z.classicalPointVertex v),
        pointMap (animatedAlgebras.piZero k) Z.proj b = g)

include hs hfull hsurj in
/-- **Membership in an open is inclusion of images.** -/
theorem classicalPointVertex_mem_iff_range_subset {P : Set (Z.points _⦋0⦌)} {y : Z.points _⦋0⦌}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P) (hy : y ∈ P)
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}))
      ⟨y, (vertex_mem_fullSubcomplex_iff y).2 hy⟩) (v) :
    Z.classicalPointVertex v ∈ P ↔
      Set.range (s (Z.classicalPointVertex v)).left ⊆ Set.range (s y).left := by
  obtain ⟨hF, hmem⟩ := isOpenImmersion_pointFunction hs hfull hsurj hy hP hinit
  refine (hmem v).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨g, hg⟩
    rw [← hg]
    exact Set.range_comp_subset_range ((algSpec (CommRingCat.of k)).map g.op).left (s y).left
  · let l : (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v))) ⟶
          (algSpec (CommRingCat.of k)).obj (op (pointRing (animatedAlgebras.piZero k) Z.proj y)) :=
      Over.homMk (IsOpenImmersion.lift (s y).left (s (Z.classicalPointVertex v)).left h) (by
        rw [← Over.w (s y), IsOpenImmersion.lift_fac_assoc, Over.w])
    refine ⟨(algSpec.fullyFaithful.preimage l).unop, ?_⟩
    rw [Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage]
    exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

end DerivedGeometry.Prestack

end
