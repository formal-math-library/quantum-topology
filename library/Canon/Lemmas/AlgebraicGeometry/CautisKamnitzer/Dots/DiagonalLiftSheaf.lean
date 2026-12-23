/-
The lift of the sheaf of the diagonal to deformed diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLiftData
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DiagonalLift

/-!
# The lift of the sheaf of the diagonal

On the product of the deformations in a direction `c` with itself the structure sheaf of the
deformed diagonal lifts the kernel of the identity: setting the parameters to zero is onto the
direct image of the sheaf of the diagonal and kills only the multiples of the parameter, which
kills only these, and the two parameters act alike.  So the identity carries every dot to itself.

## Main definitions and results

* `CautisKamnitzer.deformedDiagonalIdealFamily`, with the properties of a flat family.
* `CautisKamnitzer.diagonalSheafLift`, with its kernel
* `CautisKamnitzer.smulExact_tot_diagonalSheafLift`: flatness.
-/

noncomputable section

open CategoryTheory DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn : n < N) (d : ℤ) (w : Fin 2 → ℤ) (c : Fin n → ℂ)

/-- **The ideals of the deformed diagonal.** -/
abbrev deformedDiagonalIdealFamily (U : ChartSet n × ChartSet n) :
    Ideal ((deformedPair hn hn c c d w).ring U) :=
  deformedFamilyIdeal hn hn c c (deformedDiagonalRelation N n) U

/-- Restriction keeps them. -/
theorem res_mem_deformedDiagonalIdealFamily (U V : ChartSet n × ChartSet n) (h : U ≤ V)
    (x : (deformedPair hn hn c c d w).ring U) (hx : x ∈ deformedDiagonalIdealFamily hn d w c U) :
    GradedRingDiagram.res (deformedPair hn hn c c d w) h x ∈
      deformedDiagonalIdealFamily hn d w c V :=
  res_mem_deformedFamilyIdeal hn hn c c (isEquivariantRelation_deformedCrossing N n n) h hx

/-- They contain the weight components of their elements. -/
theorem hasComponents_deformedDiagonalIdealFamily (U : ChartSet n × ChartSet n) :
    HasComponents (deformedDiagonalIdealFamily hn d w c U) :=
  hasComponents_deformedFamilyIdeal hn hn c c d w (isEquivariantRelation_deformedCrossing N n n) U

/-- The two parameters agree on the deformed diagonal. -/
theorem productEps_sub_mem_deformedDiagonalIdealFamily (U : ChartSet n × ChartSet n) :
    productEps hn hn c c d w U - productEps' hn hn c c d w U ∈
      deformedDiagonalIdealFamily hn d w c U :=
  epsLeft_sub_epsRight_mem

/-- Its special fibre is the diagonal. -/
theorem map_productReduce_deformedDiagonalIdealFamily (U : ChartSet n × ChartSet n) :
    (deformedDiagonalIdealFamily hn d w c U).map (productReduce hn hn c c d w U) =
      locusIdeal hn.le hn.le (fun _ _ M M' => M = M') U :=
  (deformedDiagonalFamily_flat hn c U).1

/-- It is flat. -/
theorem mem_sup_of_productEps_mul_mem_deformedDiagonalIdealFamily (U : ChartSet n × ChartSet n)
    (g : (deformedPair hn hn c c d w).ring U)
    (hg : productEps hn hn c c d w U * g ∈ deformedDiagonalIdealFamily hn d w c U) :
    g ∈ deformedDiagonalIdealFamily hn d w c U ⊔ Ideal.span {productEps hn hn c c d w U} :=
  (deformedDiagonalFamily_flat hn c U).2 g hg

/-- **The lift of the sheaf of the diagonal**, onto its direct image. -/
def diagonalSheafLift :
    (deformedRestrict hn hn c c d w (Subquotient.unit _) (deformedDiagonalIdealFamily hn d w c)
        (res_mem_deformedDiagonalIdealFamily hn d w c)).toModule ⟶
      (deformedProductImage hn hn c c d w).directImage.obj (diagonalSheaf hn.le d w) :=
  deformedRestrictImage hn hn c c d w _ _ _ (pullback_deformedPairUnit hn hn c c d w)
    (map_productReduce_deformedDiagonalIdealFamily hn d w c)

/-- It is onto. -/
theorem surjective_diagonalSheafLift (B : (deformedPair hn hn c c d w).Site) :
    Function.Surjective ((diagonalSheafLift hn d w c).hom.app B) :=
  surjective_deformedRestrictImage hn hn c c d w _ _ _ (pullback_deformedPairUnit hn hn c c d w)
    (map_productReduce_deformedDiagonalIdealFamily hn d w c)
    (exists_isTrivialisedBy_deformedPairUnit hn hn c c d w)
    (hasComponents_deformedDiagonalIdealFamily hn d w c) B

/-- It kills only the multiples of the parameter. -/
theorem exists_map_eq_of_diagonalSheafLift_eq_zero (U : ChartSet n × ChartSet n) {j j' : ℤ}
    (hj : j' + -d = j)
    (x : (deformedRestrict hn hn c c d w (Subquotient.unit _)
        (deformedDiagonalIdealFamily hn d w c)
        (res_mem_deformedDiagonalIdealFamily hn d w c)).toModule.obj.obj
      (⟨U, j⟩ : (deformedPair hn hn c c d w).Site))
    (hx : (diagonalSheafLift hn d w c).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, (deformedRestrict hn hn c c d w (Subquotient.unit _)
        (deformedDiagonalIdealFamily hn d w c)
        (res_mem_deformedDiagonalIdealFamily hn d w c)).toModule.obj.map
      (Site.homMk (w := j') (A := (⟨U, j⟩ : (deformedPair hn hn c c d w).Site)) le_rfl
        (productEps_mem_piece hn hn c c d w U hj)) y = x :=
  exists_map_eq_of_deformedRestrictImage_eq_zero hn hn c c d w _ _ _
    (pullback_deformedPairUnit hn hn c c d w)
    (map_productReduce_deformedDiagonalIdealFamily hn d w c)
    (exists_isTrivialisedBy_deformedPairUnit hn hn c c d w)
    (hasComponents_deformedDiagonalIdealFamily hn d w c)
    (productEps_sub_mem_deformedDiagonalIdealFamily hn d w c) U hj x hx

/-- The lift is flat over the parameter. -/
theorem smulExact_tot_diagonalSheafLift (U : ChartSet n × ChartSet n) :
    Function.Exact
      (fun z : Tot (deformedRestrict hn hn c c d w (Subquotient.unit _)
          (deformedDiagonalIdealFamily hn d w c)
          (res_mem_deformedDiagonalIdealFamily hn d w c)).toModule U =>
        productEps hn hn c c d w U • z)
      fun z => productEps hn hn c c d w U • z :=
  smulExact_tot_deformedRestrict hn hn c c d w _ _ _ (pullback_deformedPairUnit hn hn c c d w)
    (map_productReduce_deformedDiagonalIdealFamily hn d w c)
    (exists_isTrivialisedBy_deformedPairUnit hn hn c c d w)
    (hasComponents_deformedDiagonalIdealFamily hn d w c)
    (mem_sup_of_productEps_mul_mem_deformedDiagonalIdealFamily hn d w c) U

/-- The two parameters act alike on the lift. -/
theorem productEps_smul_eq_diagonalSheafLift (U : ChartSet n × ChartSet n)
    (z : Tot (deformedRestrict hn hn c c d w (Subquotient.unit _)
      (deformedDiagonalIdealFamily hn d w c)
      (res_mem_deformedDiagonalIdealFamily hn d w c)).toModule U) :
    productEps hn hn c c d w U • z = productEps' hn hn c c d w U • z :=
  productEps_smul_eq hn hn c c d w _ _ _ (pullback_deformedPairUnit hn hn c c d w)
    (map_productReduce_deformedDiagonalIdealFamily hn d w c)
    (exists_isTrivialisedBy_deformedPairUnit hn hn c c d w)
    (hasComponents_deformedDiagonalIdealFamily hn d w c)
    (productEps_sub_mem_deformedDiagonalIdealFamily hn d w c) U z

end CautisKamnitzer

end
