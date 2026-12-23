/-
Lifts of the sheaves of caps and cups to the deformed diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapLiftDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLines
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLiftData

/-!
# Lifts of the sheaves of caps and cups to the deformed diagrams

On the product of the deformations in the directions `c` and `capInsert i a c` the line bundle of
the longer chains and its dual are trivialised on every product of opens and reduce to the bundles
that twist the sheaves of caps and cups.  Restricted to the deformed correspondences they lift
these sheaves: the two parameters act alike, setting them to zero is onto with kernel the multiples
of the parameter, and the parameter kills only these.  So the dots pass caps and cups.

## Main definitions and results

* `CautisKamnitzer.deformedCapSheaf`, `CautisKamnitzer.deformedCupSheaf`: the lifts.
* `CautisKamnitzer.deformedCapSheafImage`, `CautisKamnitzer.deformedCupSheafImage`: onto the
  direct images of the sheaves of caps and cups, with their kernels.
* `CautisKamnitzer.smulExact_tot_deformedCapSheaf`, `CautisKamnitzer.smulExact_tot_deformedCupSheaf`
-/

noncomputable section

open CategoryTheory DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram Subquotient

open scoped TensorProduct

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n < N) (hn₂ : n + 2 < N) (i : Fin (n + 1)) (a : ℂ) (c : Fin n → ℂ)
  (d : ℤ) (w : Fin 2 → ℤ)

/-- The line bundle of the longer chains on the product of deformations. -/
def deformedCapTwist :
    ((chartDeformation hn c d w).prod (chartDeformation hn₂ (capInsert i a c) d w)).Subquotient
      (Fin 2 × Fin N) :=
  (deformedLineData hn₂ (capInsert i a c) d w i.castSucc).pullbackSpan (Map.snd _ _)

/-- The dual bundle of the longer chains, in the first factor. -/
def deformedCupTwist :
    ((chartDeformation hn₂ (capInsert i a c) d w).prod (chartDeformation hn c d w)).Subquotient
      (Fin 2 × Fin N) :=
  (deformedDualLineData hn₂ (capInsert i a c) d w i.succ).pullbackSpan (Map.fst _ _)

/-- It is trivialised on every open. -/
theorem exists_isTrivialisedBy_deformedCapTwist (U : ChartSet n × ChartSet (n + 2)) :
    ∃ g φ η, (deformedCapTwist hn hn₂ i a c d w).IsTrivialisedBy U g φ η := by
  obtain ⟨g, φ, η, h⟩ :=
    exists_isTrivialisedBy_deformedLineData hn₂ (capInsert i a c) d w U.2 i.castSucc
  exact ⟨_, _, η, IsTrivialisedBy.pullback
    (Map.snd (chartDeformation hn c d w) (chartDeformation hn₂ (capInsert i a c) d w)) (V := U) h⟩

/-- So is the dual. -/
theorem exists_isTrivialisedBy_deformedCupTwist (U : ChartSet (n + 2) × ChartSet n) :
    ∃ g φ η, (deformedCupTwist hn hn₂ i a c d w).IsTrivialisedBy U g φ η := by
  obtain ⟨g, φ, η, h⟩ :=
    exists_isTrivialisedBy_deformedDualLineData hn₂ (capInsert i a c) d w U.1 i.succ
  exact ⟨_, _, η, IsTrivialisedBy.pullback
    (Map.fst (chartDeformation hn₂ (capInsert i a c) d w) (chartDeformation hn c d w)) (V := U) h⟩

/-- **Setting the parameters to zero gives the bundle of the sheaf of a cap.** -/
theorem pullback_deformedCapTwist :
    (deformedCapTwist hn hn₂ i a c d w).pullbackSpan
        (Map.prodMap (chartDeformationIncl hn c d w)
          (chartDeformationIncl hn₂ (capInsert i a c) d w)) =
      (lineData hn₂.le d w i.castSucc).pullbackSpan
        (Map.snd (chartDiagram hn.le d w) (chartDiagram hn₂.le d w)) := by
  rw [deformedCapTwist, pullback_pullback, Map.prodMap_comp_snd, ← pullback_pullback,
    pullback_deformedLineData]

/-- **Setting the parameters to zero gives the bundle of the sheaf of a cup.** -/
theorem pullback_deformedCupTwist :
    (deformedCupTwist hn hn₂ i a c d w).pullbackSpan
        (Map.prodMap (chartDeformationIncl hn₂ (capInsert i a c) d w)
          (chartDeformationIncl hn c d w)) =
      (dualLineData hn₂.le d w i.succ).pullbackSpan
        (Map.fst (chartDiagram hn₂.le d w) (chartDiagram hn.le d w)) := by
  rw [deformedCupTwist, pullback_pullback, Map.prodMap_comp_fst, ← pullback_pullback,
    pullback_deformedDualLineData]

/-! ### The cap -/

/-- The ideals of the deformed correspondence. -/
abbrev deformedCapIdeal (U : ChartSet n × ChartSet (n + 2)) :
    Ideal ((deformedPair hn hn₂ c (capInsert i a c) d w).ring U) :=
  deformedFamilyIdeal hn hn₂ c (capInsert i a c) (deformedCapRelation N n i a) U

/-- Restriction keeps these ideals. -/
theorem res_mem_deformedCapIdeal (U V : ChartSet n × ChartSet (n + 2)) (h : U ≤ V)
    (x : (deformedPair hn hn₂ c (capInsert i a c) d w).ring U)
    (hx : x ∈ deformedCapIdeal hn hn₂ i a c d w U) :
    GradedRingDiagram.res (deformedPair hn hn₂ c (capInsert i a c) d w) h x ∈
      deformedCapIdeal hn hn₂ i a c d w V :=
  res_mem_deformedFamilyIdeal hn hn₂ c (capInsert i a c)
    (isEquivariantRelation_deformedCap N n i a (Nat.le_of_lt_succ i.2)) h hx

/-- They contain the weight components of their elements. -/
theorem hasComponents_deformedCapIdeal (U : ChartSet n × ChartSet (n + 2)) :
    HasComponents (deformedCapIdeal hn hn₂ i a c d w U) :=
  hasComponents_deformedFamilyIdeal hn hn₂ c (capInsert i a c) d w
    (isEquivariantRelation_deformedCap N n i a (Nat.le_of_lt_succ i.2)) U

/-- The two parameters agree modulo them. -/
theorem productEps_sub_mem_deformedCapIdeal (U : ChartSet n × ChartSet (n + 2)) :
    productEps hn hn₂ c (capInsert i a c) d w U -
        productEps' hn hn₂ c (capInsert i a c) d w U ∈
      deformedCapIdeal hn hn₂ i a c d w U :=
  epsLeft_sub_epsRight_mem

/-- **The lift of the sheaf of a cap.** -/
def deformedCapSheaf : (deformedPair hn hn₂ c (capInsert i a c) d w).Modules :=
  (deformedRestrict hn hn₂ c (capInsert i a c) d w (deformedCapTwist hn hn₂ i a c d w)
    (deformedCapIdeal hn hn₂ i a c d w) (res_mem_deformedCapIdeal hn hn₂ i a c d w)).toModule

/-- **Setting the parameters to zero**, onto the direct image of the sheaf of a cap. -/
def deformedCapSheafImage :
    deformedCapSheaf hn hn₂ i a c d w ⟶
      (deformedProductImage hn hn₂ c (capInsert i a c) d w).directImage.obj
        (capSheaf hn.le d w hn₂.le i) :=
  deformedRestrictImage hn hn₂ c (capInsert i a c) d w _ _
    (res_mem_deformedCapIdeal hn hn₂ i a c d w) (pullback_deformedCapTwist hn hn₂ i a c d w)
    fun U => (deformedCapFamily_flat hn hn₂ (Nat.le_of_lt_succ i.2) a c U).1

/-- It is onto. -/
theorem surjective_deformedCapSheafImage
    (B : (deformedPair hn hn₂ c (capInsert i a c) d w).Site) :
    Function.Surjective ((deformedCapSheafImage hn hn₂ i a c d w).hom.app B) :=
  surjective_deformedRestrictImage hn hn₂ c (capInsert i a c) d w _ _ _ _ _
    (exists_isTrivialisedBy_deformedCapTwist hn hn₂ i a c d w)
    (hasComponents_deformedCapIdeal hn hn₂ i a c d w) B

/-- It kills only the multiples of the parameter. -/
theorem exists_map_eq_of_deformedCapSheafImage_eq_zero (U : ChartSet n × ChartSet (n + 2))
    {j j' : ℤ} (hj : j' + -d = j)
    (x : (deformedCapSheaf hn hn₂ i a c d w).obj.obj
      (⟨U, j⟩ : (deformedPair hn hn₂ c (capInsert i a c) d w).Site))
    (hx : (deformedCapSheafImage hn hn₂ i a c d w).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, (deformedCapSheaf hn hn₂ i a c d w).obj.map
      (Site.homMk (w := j')
        (A := (⟨U, j⟩ : (deformedPair hn hn₂ c (capInsert i a c) d w).Site)) le_rfl
        (productEps_mem_piece hn hn₂ c (capInsert i a c) d w U hj)) y = x :=
  exists_map_eq_of_deformedRestrictImage_eq_zero hn hn₂ c (capInsert i a c) d w _ _ _ _ _
    (exists_isTrivialisedBy_deformedCapTwist hn hn₂ i a c d w)
    (hasComponents_deformedCapIdeal hn hn₂ i a c d w)
    (productEps_sub_mem_deformedCapIdeal hn hn₂ i a c d w) U hj x hx

/-- **The lift is flat**: the parameter kills only its multiples. -/
theorem smulExact_tot_deformedCapSheaf (U : ChartSet n × ChartSet (n + 2)) :
    Function.Exact
      (fun z : Tot (deformedCapSheaf hn hn₂ i a c d w) U =>
        productEps hn hn₂ c (capInsert i a c) d w U • z)
      fun z => productEps hn hn₂ c (capInsert i a c) d w U • z :=
  smulExact_tot_deformedRestrict hn hn₂ c (capInsert i a c) d w _ _ _
    (pullback_deformedCapTwist hn hn₂ i a c d w)
    (fun U => (deformedCapFamily_flat hn hn₂ (Nat.le_of_lt_succ i.2) a c U).1)
    (exists_isTrivialisedBy_deformedCapTwist hn hn₂ i a c d w)
    (hasComponents_deformedCapIdeal hn hn₂ i a c d w)
    (fun U g hg => (deformedCapFamily_flat hn hn₂ (Nat.le_of_lt_succ i.2) a c U).2 g hg) U

/-- The two parameters act alike. -/
theorem productEps_smul_eq_deformedCapSheaf (U : ChartSet n × ChartSet (n + 2))
    (z : Tot (deformedCapSheaf hn hn₂ i a c d w) U) :
    productEps hn hn₂ c (capInsert i a c) d w U • z =
      productEps' hn hn₂ c (capInsert i a c) d w U • z :=
  productEps_smul_eq hn hn₂ c (capInsert i a c) d w _ _ _
    (pullback_deformedCapTwist hn hn₂ i a c d w)
    (fun U => (deformedCapFamily_flat hn hn₂ (Nat.le_of_lt_succ i.2) a c U).1)
    (exists_isTrivialisedBy_deformedCapTwist hn hn₂ i a c d w)
    (hasComponents_deformedCapIdeal hn hn₂ i a c d w)
    (productEps_sub_mem_deformedCapIdeal hn hn₂ i a c d w) U z

/-! ### The cup -/

/-- The ideals of the deformed correspondence. -/
abbrev deformedCupIdeal (U : ChartSet (n + 2) × ChartSet n) :
    Ideal ((deformedPair hn₂ hn (capInsert i a c) c d w).ring U) :=
  deformedFamilyIdeal hn₂ hn (capInsert i a c) c (deformedCupRelation N n i a) U

/-- Restriction keeps these ideals. -/
theorem res_mem_deformedCupIdeal (U V : ChartSet (n + 2) × ChartSet n) (h : U ≤ V)
    (x : (deformedPair hn₂ hn (capInsert i a c) c d w).ring U)
    (hx : x ∈ deformedCupIdeal hn hn₂ i a c d w U) :
    GradedRingDiagram.res (deformedPair hn₂ hn (capInsert i a c) c d w) h x ∈
      deformedCupIdeal hn hn₂ i a c d w V :=
  res_mem_deformedFamilyIdeal hn₂ hn (capInsert i a c) c
    (isEquivariantRelation_deformedCup N n i a (Nat.le_of_lt_succ i.2)) h hx

/-- They contain the weight components of their elements. -/
theorem hasComponents_deformedCupIdeal (U : ChartSet (n + 2) × ChartSet n) :
    HasComponents (deformedCupIdeal hn hn₂ i a c d w U) :=
  hasComponents_deformedFamilyIdeal hn₂ hn (capInsert i a c) c d w
    (isEquivariantRelation_deformedCup N n i a (Nat.le_of_lt_succ i.2)) U

/-- The two parameters agree modulo them. -/
theorem productEps_sub_mem_deformedCupIdeal (U : ChartSet (n + 2) × ChartSet n) :
    productEps hn₂ hn (capInsert i a c) c d w U -
        productEps' hn₂ hn (capInsert i a c) c d w U ∈
      deformedCupIdeal hn hn₂ i a c d w U :=
  epsLeft_sub_epsRight_mem

/-- **The lift of the sheaf of a cup.** -/
def deformedCupSheaf : (deformedPair hn₂ hn (capInsert i a c) c d w).Modules :=
  (deformedRestrict hn₂ hn (capInsert i a c) c d w (deformedCupTwist hn hn₂ i a c d w)
    (deformedCupIdeal hn hn₂ i a c d w) (res_mem_deformedCupIdeal hn hn₂ i a c d w)).toModule

/-- **Setting the parameters to zero**, onto the direct image of the sheaf of a cup. -/
def deformedCupSheafImage :
    deformedCupSheaf hn hn₂ i a c d w ⟶
      (deformedProductImage hn₂ hn (capInsert i a c) c d w).directImage.obj
        (cupSheaf hn.le d w hn₂.le i) :=
  deformedRestrictImage hn₂ hn (capInsert i a c) c d w _ _
    (res_mem_deformedCupIdeal hn hn₂ i a c d w) (pullback_deformedCupTwist hn hn₂ i a c d w)
    fun U => (deformedCupFamily_flat hn hn₂ (Nat.le_of_lt_succ i.2) a c U).1

/-- It is onto. -/
theorem surjective_deformedCupSheafImage
    (B : (deformedPair hn₂ hn (capInsert i a c) c d w).Site) :
    Function.Surjective ((deformedCupSheafImage hn hn₂ i a c d w).hom.app B) :=
  surjective_deformedRestrictImage hn₂ hn (capInsert i a c) c d w _ _ _ _ _
    (exists_isTrivialisedBy_deformedCupTwist hn hn₂ i a c d w)
    (hasComponents_deformedCupIdeal hn hn₂ i a c d w) B

/-- It kills only the multiples of the parameter. -/
theorem exists_map_eq_of_deformedCupSheafImage_eq_zero (U : ChartSet (n + 2) × ChartSet n)
    {j j' : ℤ} (hj : j' + -d = j)
    (x : (deformedCupSheaf hn hn₂ i a c d w).obj.obj
      (⟨U, j⟩ : (deformedPair hn₂ hn (capInsert i a c) c d w).Site))
    (hx : (deformedCupSheafImage hn hn₂ i a c d w).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, (deformedCupSheaf hn hn₂ i a c d w).obj.map
      (Site.homMk (w := j')
        (A := (⟨U, j⟩ : (deformedPair hn₂ hn (capInsert i a c) c d w).Site)) le_rfl
        (productEps_mem_piece hn₂ hn (capInsert i a c) c d w U hj)) y = x :=
  exists_map_eq_of_deformedRestrictImage_eq_zero hn₂ hn (capInsert i a c) c d w _ _ _ _ _
    (exists_isTrivialisedBy_deformedCupTwist hn hn₂ i a c d w)
    (hasComponents_deformedCupIdeal hn hn₂ i a c d w)
    (productEps_sub_mem_deformedCupIdeal hn hn₂ i a c d w) U hj x hx

/-- **The lift is flat**: the parameter kills only its multiples. -/
theorem smulExact_tot_deformedCupSheaf (U : ChartSet (n + 2) × ChartSet n) :
    Function.Exact
      (fun z : Tot (deformedCupSheaf hn hn₂ i a c d w) U =>
        productEps hn₂ hn (capInsert i a c) c d w U • z)
      fun z => productEps hn₂ hn (capInsert i a c) c d w U • z :=
  smulExact_tot_deformedRestrict hn₂ hn (capInsert i a c) c d w _ _ _
    (pullback_deformedCupTwist hn hn₂ i a c d w)
    (fun U => (deformedCupFamily_flat hn hn₂ (Nat.le_of_lt_succ i.2) a c U).1)
    (exists_isTrivialisedBy_deformedCupTwist hn hn₂ i a c d w)
    (hasComponents_deformedCupIdeal hn hn₂ i a c d w)
    (fun U g hg => (deformedCupFamily_flat hn hn₂ (Nat.le_of_lt_succ i.2) a c U).2 g hg) U

/-- The two parameters act alike. -/
theorem productEps_smul_eq_deformedCupSheaf (U : ChartSet (n + 2) × ChartSet n)
    (z : Tot (deformedCupSheaf hn hn₂ i a c d w) U) :
    productEps hn₂ hn (capInsert i a c) c d w U • z =
      productEps' hn₂ hn (capInsert i a c) c d w U • z :=
  productEps_smul_eq hn₂ hn (capInsert i a c) c d w _ _ _
    (pullback_deformedCupTwist hn hn₂ i a c d w)
    (fun U => (deformedCupFamily_flat hn hn₂ (Nat.le_of_lt_succ i.2) a c U).1)
    (exists_isTrivialisedBy_deformedCupTwist hn hn₂ i a c d w)
    (hasComponents_deformedCupIdeal hn hn₂ i a c d w)
    (productEps_sub_mem_deformedCupIdeal hn hn₂ i a c d w) U z

end CautisKamnitzer

end
