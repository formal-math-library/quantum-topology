/-
Lifts of the sheaves of crossings to deformed diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingLiftDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLiftData
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLines
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositePairing

/-!
# Lifts of the sheaves of crossings to deformed diagrams

On the product of the deformations in the directions `c` and `c ∘ (i, i + 1)` the structure sheaf of
the deformed crossing, and its product with the dual of the line bundle of the step after the
crossing index on the first factor and the line bundle of the step at it on the second, lift the
two sheaves of a crossing: the two parameters agree on them, only their multiples are killed by
them, and setting them to zero gives the sheaves.

## Main definitions and results

* `CautisKamnitzer.deformedCrossingIdealFamily`, with the properties of a flat family.
* `CautisKamnitzer.pullback_deformedStepTwist`
* `CautisKamnitzer.crossingSheafLift`, `CautisKamnitzer.twistedCrossingSheafLift`: the maps onto
  the direct images of the two sheaves, killing only the multiples of the parameter.
* `CautisKamnitzer.smulExact_tot_crossingSheafLift` and its twisted form: flatness.
-/

noncomputable section

open CategoryTheory DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} (hn₂ : n + 2 < N) (d : ℤ) (w : Fin 2 → ℤ) (c : Fin (n + 2) → ℂ)
  (i : Fin (n + 1))

/-- **The ideals of the deformed crossing.** -/
abbrev deformedCrossingIdealFamily (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Ideal ((deformedPair hn₂ hn₂ c (swapDirection i c) d w).ring U) :=
  deformedFamilyIdeal hn₂ hn₂ c (swapDirection i c) (deformedCrossingRelation N (n + 2) i) U

/-- Restriction keeps them. -/
theorem res_mem_deformedCrossingIdealFamily (U V : ChartSet (n + 2) × ChartSet (n + 2)) (h : U ≤ V)
    (x : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).ring U)
    (hx : x ∈ deformedCrossingIdealFamily hn₂ d w c i U) :
    GradedRingDiagram.res (deformedPair hn₂ hn₂ c (swapDirection i c) d w) h x ∈
      deformedCrossingIdealFamily hn₂ d w c i V :=
  res_mem_deformedFamilyIdeal hn₂ hn₂ c (swapDirection i c)
    (isEquivariantRelation_deformedCrossing N (n + 2) i) h hx

/-- They contain the weight components of their elements. -/
theorem hasComponents_deformedCrossingIdealFamily (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    HasComponents (deformedCrossingIdealFamily hn₂ d w c i U) :=
  hasComponents_deformedFamilyIdeal hn₂ hn₂ c (swapDirection i c) d w
    (isEquivariantRelation_deformedCrossing N (n + 2) i) U

/-- The two parameters agree on the deformed crossing. -/
theorem productEps_sub_mem_deformedCrossingIdealFamily
    (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    productEps hn₂ hn₂ c (swapDirection i c) d w U -
        productEps' hn₂ hn₂ c (swapDirection i c) d w U ∈
      deformedCrossingIdealFamily hn₂ d w c i U :=
  epsLeft_sub_epsRight_mem

/-- Its special fibre is the crossing. -/
theorem map_productReduce_deformedCrossingIdealFamily
    (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    (deformedCrossingIdealFamily hn₂ d w c i U).map
        (productReduce hn₂ hn₂ c (swapDirection i c) d w U) =
      locusIdeal hn₂.le hn₂.le (fun _ _ L L' => InCrossingLocus i L L') U :=
  (deformedCrossingFamily_flat hn₂ i c U).1

/-- It is flat. -/
theorem mem_sup_of_productEps_mul_mem_deformedCrossingIdealFamily
    (U : ChartSet (n + 2) × ChartSet (n + 2))
    (g : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).ring U)
    (hg : productEps hn₂ hn₂ c (swapDirection i c) d w U * g ∈
      deformedCrossingIdealFamily hn₂ d w c i U) :
    g ∈ deformedCrossingIdealFamily hn₂ d w c i U ⊔
      Ideal.span {productEps hn₂ hn₂ c (swapDirection i c) d w U} :=
  (deformedCrossingFamily_flat hn₂ i c U).2 g hg

/-- The lift of `E_{i+1}^∨ ⊗ E'_i`, the second factor deformed in any direction. -/
def deformedStepTwist (c' : Fin (n + 2) → ℂ) :
    (deformedPair hn₂ hn₂ c c' d w).Subquotient
      ((Fin 2 × Fin N) × Fin 2 × Fin N) :=
  ((deformedDualLineData hn₂ c d w i.succ).pullbackSpan
      (Map.fst (chartDeformation hn₂ c d w) (chartDeformation hn₂ c' d w))).tensorSpan
    ((deformedLineData hn₂ c' d w i.castSucc).pullbackSpan
      (Map.snd (chartDeformation hn₂ c d w) (chartDeformation hn₂ c' d w)))

/-- **It is trivialised on every open.** -/
theorem exists_isTrivialisedBy_deformedStepTwist (c' : Fin (n + 2) → ℂ)
    (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    ∃ g φ η, (deformedStepTwist hn₂ d w c i c').IsTrivialisedBy U g φ η := by
  obtain ⟨g, φ, η, h⟩ := exists_isTrivialisedBy_deformedDualLineData hn₂ c d w U.1 i.succ
  obtain ⟨g', φ', η', h'⟩ :=
    exists_isTrivialisedBy_deformedLineData hn₂ c' d w U.2 i.castSucc
  exact ⟨_, _, _, (h.pullback (Map.fst _ _) (V := U)).tensor (h'.pullback (Map.snd _ _) (V := U))⟩

/-- **Setting the parameters to zero on the twist.** -/
theorem pullback_deformedStepTwist (c' : Fin (n + 2) → ℂ) :
    (deformedStepTwist hn₂ d w c i c').pullbackSpan
        (deformedPairIncl hn₂ hn₂ c c' d w) =
      ((dualLineData hn₂.le d w i.succ).pullbackSpan (Map.fst _ _)).tensorSpan
        ((lineData hn₂.le d w i.castSucc).pullbackSpan (Map.snd _ _)) :=
  (Subquotient.pullback_tensor _ _ _).symm.trans <| congrArg₂ Subquotient.tensorSpan
    ((pullback_fst_deformedPairIncl hn₂ hn₂ c c' d w _).trans
      (congrArg (fun S => Subquotient.pullbackSpan (Map.fst _ _) S)
        (pullback_deformedDualLineData hn₂ c d w i.succ)))
    ((pullback_snd_deformedPairIncl hn₂ hn₂ c c' d w _).trans
      (congrArg (fun S => Subquotient.pullbackSpan (Map.snd _ _) S)
        (pullback_deformedLineData hn₂ c' d w i.castSucc)))

/-- **The lift of the sheaf of a crossing**, onto its direct image. -/
def crossingSheafLift :
    (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w (Subquotient.unit _)
        (deformedCrossingIdealFamily hn₂ d w c i)
        (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule ⟶
      (deformedProductImage hn₂ hn₂ c (swapDirection i c) d w).directImage.obj
        (crossingSheaf d w hn₂.le i) :=
  deformedRestrictImage hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)

/-- **The lift of the twisted sheaf of a crossing**, onto its direct image. -/
def twistedCrossingSheafLift :
    (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w
        (deformedStepTwist hn₂ d w c i (swapDirection i c))
        (deformedCrossingIdealFamily hn₂ d w c i)
        (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule ⟶
      (deformedProductImage hn₂ hn₂ c (swapDirection i c) d w).directImage.obj
        (twistedCrossingSheaf d w hn₂.le i) :=
  deformedRestrictImage hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)

/-- It is onto. -/
theorem surjective_crossingSheafLift
    (B : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site) :
    Function.Surjective ((crossingSheafLift hn₂ d w c i).hom.app B) :=
  surjective_deformedRestrictImage hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)
    (exists_isTrivialisedBy_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (hasComponents_deformedCrossingIdealFamily hn₂ d w c i) B

/-- So is that of the twisted sheaf. -/
theorem surjective_twistedCrossingSheafLift
    (B : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site) :
    Function.Surjective ((twistedCrossingSheafLift hn₂ d w c i).hom.app B) :=
  surjective_deformedRestrictImage hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)
    (exists_isTrivialisedBy_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (hasComponents_deformedCrossingIdealFamily hn₂ d w c i) B

/-- The lift of the sheaf kills only the multiples of the parameter. -/
theorem exists_map_eq_of_crossingSheafLift_eq_zero
    (U : ChartSet (n + 2) × ChartSet (n + 2)) {j j' : ℤ}
    (hj : j' + -d = j)
    (x : (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w (Subquotient.unit _)
        (deformedCrossingIdealFamily hn₂ d w c i)
        (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule.obj.obj
      (⟨U, j⟩ : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site))
    (hx : (crossingSheafLift hn₂ d w c i).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w (Subquotient.unit _)
        (deformedCrossingIdealFamily hn₂ d w c i)
        (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule.obj.map
      (Site.homMk (w := j')
        (A := (⟨U, j⟩ : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site)) le_rfl
        (productEps_mem_piece hn₂ hn₂ c (swapDirection i c) d w U hj)) y = x :=
  exists_map_eq_of_deformedRestrictImage_eq_zero hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)
    (exists_isTrivialisedBy_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (hasComponents_deformedCrossingIdealFamily hn₂ d w c i)
    (productEps_sub_mem_deformedCrossingIdealFamily hn₂ d w c i) U hj x hx

/-- The lift of the sheaf is flat over the parameter. -/
theorem smulExact_tot_crossingSheafLift (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Function.Exact
      (fun z : Tot (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w (Subquotient.unit _)
          (deformedCrossingIdealFamily hn₂ d w c i)
          (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule U =>
        productEps hn₂ hn₂ c (swapDirection i c) d w U • z)
      fun z => productEps hn₂ hn₂ c (swapDirection i c) d w U • z :=
  smulExact_tot_deformedRestrict hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)
    (exists_isTrivialisedBy_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (hasComponents_deformedCrossingIdealFamily hn₂ d w c i)
    (mem_sup_of_productEps_mul_mem_deformedCrossingIdealFamily hn₂ d w c i) U

/-- The two parameters act alike on the lift of the sheaf. -/
theorem productEps_smul_eq_crossingSheafLift (U : ChartSet (n + 2) × ChartSet (n + 2))
    (z : Tot (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w (Subquotient.unit _)
      (deformedCrossingIdealFamily hn₂ d w c i)
      (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule U) :
    productEps hn₂ hn₂ c (swapDirection i c) d w U • z =
      productEps' hn₂ hn₂ c (swapDirection i c) d w U • z :=
  productEps_smul_eq hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)
    (exists_isTrivialisedBy_deformedPairUnit hn₂ hn₂ c (swapDirection i c) d w)
    (hasComponents_deformedCrossingIdealFamily hn₂ d w c i)
    (productEps_sub_mem_deformedCrossingIdealFamily hn₂ d w c i) U z

/-- The lift of the twisted sheaf kills only the multiples of the parameter. -/
theorem exists_map_eq_of_twistedCrossingSheafLift_eq_zero
    (U : ChartSet (n + 2) × ChartSet (n + 2)) {j j' : ℤ}
    (hj : j' + -d = j)
    (x : (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w
        (deformedStepTwist hn₂ d w c i (swapDirection i c))
        (deformedCrossingIdealFamily hn₂ d w c i)
        (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule.obj.obj
      (⟨U, j⟩ : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site))
    (hx : (twistedCrossingSheafLift hn₂ d w c i).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w
        (deformedStepTwist hn₂ d w c i (swapDirection i c))
        (deformedCrossingIdealFamily hn₂ d w c i)
        (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule.obj.map
      (Site.homMk (w := j')
        (A := (⟨U, j⟩ : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site)) le_rfl
        (productEps_mem_piece hn₂ hn₂ c (swapDirection i c) d w U hj)) y = x :=
  exists_map_eq_of_deformedRestrictImage_eq_zero hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)
    (exists_isTrivialisedBy_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (hasComponents_deformedCrossingIdealFamily hn₂ d w c i)
    (productEps_sub_mem_deformedCrossingIdealFamily hn₂ d w c i) U hj x hx

/-- The lift of the twisted sheaf is flat over the parameter. -/
theorem smulExact_tot_twistedCrossingSheafLift (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Function.Exact
      (fun z : Tot (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w
          (deformedStepTwist hn₂ d w c i (swapDirection i c))
          (deformedCrossingIdealFamily hn₂ d w c i)
          (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule U =>
        productEps hn₂ hn₂ c (swapDirection i c) d w U • z)
      fun z => productEps hn₂ hn₂ c (swapDirection i c) d w U • z :=
  smulExact_tot_deformedRestrict hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)
    (exists_isTrivialisedBy_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (hasComponents_deformedCrossingIdealFamily hn₂ d w c i)
    (mem_sup_of_productEps_mul_mem_deformedCrossingIdealFamily hn₂ d w c i) U

/-- The two parameters act alike on the lift of the twisted sheaf. -/
theorem productEps_smul_eq_twistedCrossingSheafLift (U : ChartSet (n + 2) × ChartSet (n + 2))
    (z : Tot (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w
        (deformedStepTwist hn₂ d w c i (swapDirection i c))
      (deformedCrossingIdealFamily hn₂ d w c i)
      (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule U) :
    productEps hn₂ hn₂ c (swapDirection i c) d w U • z =
      productEps' hn₂ hn₂ c (swapDirection i c) d w U • z :=
  productEps_smul_eq hn₂ hn₂ c (swapDirection i c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (map_productReduce_deformedCrossingIdealFamily hn₂ d w c i)
    (exists_isTrivialisedBy_deformedStepTwist hn₂ d w c i (swapDirection i c))
    (hasComponents_deformedCrossingIdealFamily hn₂ d w c i)
    (productEps_sub_mem_deformedCrossingIdealFamily hn₂ d w c i) U z

end CautisKamnitzer

end
