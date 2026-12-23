/-
The `gl₂` skein lasagna module of the product of two 2-spheres vanishes: the proof.
-/
import Canon.Lasagna.SphereProduct.Proofs.Vanishing
import Canon.Lasagna.SphereProduct.Statements
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.Exists
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam
import Canon.Lemmas.FurtherNotions.FoamAlgebra.Proofs.SupportBound

/-!
# The skein lasagna module of `S² × S²` vanishes

The lasagna algebra of functorial `gl₂` Khovanov–Rozansky homology exists, and the vanishing holds
for every such algebra.

## Main results

* `Lasagna.skeinModule_sphereProduct_eq_zero_proved`: the theorem.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna

/-- The `gl₂` skein lasagna module of `S² × S²` vanishes.

Route: the source derives the vanishing from the Manolescu–Neithalath two-handle formula and the
nullity of the cabling system of the 0-framed Hopf link, by Kirby belts and projectors.  This proof
departs from it and needs neither.  Every filling has the class of a normal one
(`SphereSquare.exists_isNormalFilling_mk_eq`); dotted spheres through a fibre add two points, keep
the bidegree and multiply the class by a non-zero scalar (`SphereSquare.exists_dots_of_isDot`);
cutting along a bidisc gives a label on an end link (`SphereSquare.EndData.exists_endLink_mk_eq`);
the homology of end links vanishes in large `h + q`, since it does so where Khovanov cohomology
vanishes (`FurtherNotions.FoamAlgebra.subsingleton_space_of_khovanovCohomology`), by Ng's bound on
Thurston–Bennequin numbers (`Knot.Link.isThurstonBennequinNumber_le_khovanovCohomology_proved`) on a
Legendrian model (`SphereSquare.exists_endLink_legendrianModel`).  The algebra is
`KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra`. -/
theorem skeinModule_sphereProduct_eq_zero_proved (k : Type) [Field k] [CharZero k] :
    (∃ A : Theory.{0} k 2, FoamCat.IsFoamKhRAlgebra A) ∧
    Nonempty (Manifold.Orientation ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    ∀ (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A})
      (o : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
      (∀ α p, SkeinModule.classPiece o K.1 α ⊓
        SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty _ _) p = ⊥) ∧
      Subsingleton (SkeinModule K.1 o (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  refine ⟨KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra le_rfl,
    ⟨SphereSquare.productOrientation⟩, fun K o => ?_⟩
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isFoamKhRAlgebra two_pos K.2
  have h := SphereSquare.subsingleton_skeinModule_of_support hx (fun _ _ _ _ hK hw _ _ hKh =>
    FurtherNotions.FoamAlgebra.subsingleton_space_of_khovanovCohomology K.2 hK hw hKh) o
  exact ⟨SphereSquare.nonempty_homology_linearEquiv, fun _ _ => Submodule.eq_bot_of_subsingleton, h⟩

end Lasagna

end
