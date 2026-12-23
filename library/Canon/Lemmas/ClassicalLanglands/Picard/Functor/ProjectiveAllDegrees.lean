import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ProjectivePicard
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Translation

/-!
# Every degree of the Picard scheme is projective

Any two schemes representing degree pieces of the Picard functor are isomorphic, so when the one
of degree zero is proper and connected all are, and all are projective as the charts show this for
large degree.

## Main results

* `AlgebraicGeometry.IsProjectiveOver.of_iso`.
* `ClassicalLanglands.Picard.TwoChartCover.isProjectiveOver_toUnit`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AlgebraicGeometry

/-- Being projective over a scheme passes to isomorphic schemes over it. -/
theorem IsProjectiveOver.of_iso {k : CommRingCat.{u}} {Z Z' Y : Over (Spec k)} {q : Z ⟶ Y}
    (h : IsProjectiveOver q) (e : Z' ≅ Z) : IsProjectiveOver (e.hom ≫ q) := by
  obtain ⟨n, i, hi, hq⟩ := h
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  exact ⟨n, e.hom.left ≫ i, inferInstance, by rw [Category.assoc, hq]; rfl⟩

/-- Properness over the base passes to isomorphic schemes over it. -/
theorem isProper_of_iso_over {B : Scheme.{u}} {Z Z' : Over B} [IsProper Z.hom] (e : Z' ≅ Z) :
    IsProper Z'.hom := by
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  rw [← Over.w e.hom]
  infer_instance

/-- Connectedness passes to isomorphic schemes over the base. -/
theorem connectedSpace_of_iso_over {B : Scheme.{u}} {Z Z' : Over B} [ConnectedSpace Z.left]
    (e : Z' ≅ Z) : ConnectedSpace Z'.left :=
  let φ : Z.left ≅ Z'.left := (Over.forget _).mapIso e.symm
  φ.hom.homeomorph.surjective.connectedSpace φ.hom.homeomorph.continuous

end AlgebraicGeometry

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
  {P₀ P : Over (Spec (CommRingCat.of k))} {d : ℤ}
  (r₀ : (picardDegreeFunctor x 0).RepresentableBy P₀)
  (r : (picardDegreeFunctor x d).RepresentableBy P)

include C r₀ r

/-- If the Picard scheme of degree zero is connected, so is that of every degree. -/
theorem connectedSpace_of_representableBy [ConnectedSpace P₀.left] : ConnectedSpace P.left :=
  connectedSpace_of_iso_over (C.nonempty_iso_of_representableBy x r r₀).some

/-- If the Picard scheme of degree zero is proper, that of every degree is projective. -/
theorem isProjectiveOver_toUnit [IsProper P₀.hom] : IsProjectiveOver (toUnit P) := by
  obtain ⟨Q, s, j, hopen, hcover, hj, -⟩ := C.exists_picardScheme x
    (d := 3 * ((TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 : ℤ))
  have : IsProper Q.hom := isProper_of_iso_over (C.nonempty_iso_of_representableBy x s r₀).some
  rw [toUnit_unique (toUnit P) ((C.nonempty_iso_of_representableBy x r s).some.hom ≫ toUnit Q)]
  exact (C.isProjectiveOver_of_charts x le_rfl s j hopen hcover
    fun i ↦ congrArg Subtype.val (hj i)).of_iso _

end ClassicalLanglands.Picard.TwoChartCover
