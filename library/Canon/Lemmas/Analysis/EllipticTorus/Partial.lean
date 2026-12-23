/-
Iterated partial derivatives on `ι → ℝ`, by lists of coordinates and by multi-indices.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Canon.Lemmas.Analysis.EllipticTorus.Estimate

/-!
# Iterated partial derivatives

The shared convention for the local forms of differential operators on `ι → ℝ`: the partial
derivative along `Pi.single i 1`, its iterates along a list of coordinates, and the derivative
with a multi-index, which does not depend on the order of the coordinates on smooth functions.

## Main definitions

* `EllipticTorus.partialAlong`, `EllipticTorus.partialList`, `EllipticTorus.multiPartial`.
* `EllipticTorus.indexList`: the coordinates of a multi-index with multiplicity.

## Main results

* `EllipticTorus.contDiffOn_partialList`: iterated partials of a smooth function are smooth.
* `EllipticTorus.partialList_eqOn_of_perm`: independence of the order.
* `EllipticTorus.monomial_eq_prod`: the multiplier of a multi-index as a product along its list.
-/

open scoped ContDiff
open Set

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative along a coordinate. -/
def partialAlong [DecidableEq ι] (i : ι) (f : (ι → ℝ) → F) : (ι → ℝ) → F :=
  fun x => fderiv ℝ f x (Pi.single i 1)

/-- The iterated partial derivative along a list of coordinates, the head applied last. -/
def partialList [DecidableEq ι] : List ι → ((ι → ℝ) → F) → (ι → ℝ) → F
  | [], f => f
  | i :: l, f => partialAlong i (partialList l f)

/-- The coordinates of a multi-index with multiplicity. -/
def indexList (α : ι → ℕ) : List ι :=
  (Finset.univ : Finset ι).toList.flatMap fun i => List.replicate (α i) i

/-- The derivative with a multi-index. -/
def multiPartial [DecidableEq ι] (α : ι → ℕ) (f : (ι → ℝ) → F) : (ι → ℝ) → F :=
  partialList (indexList α) f

/-- A product along the coordinates of a multi-index is the product of the powers. -/
theorem prod_map_indexList {M : Type*} [CommMonoid M] (α : ι → ℕ) (g : ι → M) :
    ((indexList α).map g).prod = ∏ i, g i ^ α i := by
  rw [indexList, ← Finset.prod_map_toList Finset.univ fun i => g i ^ α i]
  induction (Finset.univ : Finset ι).toList with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, ih]

/-- The multiplier of a multi-index as a product along its list. -/
theorem monomial_eq_prod (α : ι → ℕ) (n : ι → ℤ) :
    monomial α n = ((indexList α).map fun i => 2 * Real.pi * Complex.I * (n i : ℂ)).prod :=
  (prod_map_indexList α _).symm

/-- The list of a multi-index has the degree as length. -/
theorem length_indexList (α : ι → ℕ) : (indexList α).length = degree α := by
  simp [indexList, degree, List.length_flatMap, ← Finset.sum_map_toList]

variable [DecidableEq ι]

/-- Iterated partials of a smooth function are smooth. -/
theorem contDiffOn_partialList {U : Set (ι → ℝ)} (hU : IsOpen U) {f : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) : ∀ l : List ι, ContDiffOn ℝ ∞ (partialList l f) U
  | [] => hf
  | _ :: l => ((contDiffOn_partialList hU hf l).fderiv_of_isOpen hU le_rfl).clm_apply
      contDiffOn_const

/-- The derivative with a multi-index of a smooth function is smooth. -/
theorem contDiffOn_multiPartial {U : Set (ι → ℝ)} (hU : IsOpen U) {f : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) (α : ι → ℕ) : ContDiffOn ℝ ∞ (multiPartial α f) U :=
  contDiffOn_partialList hU hf _

omit [Fintype ι] in
/-- Iterated partials only depend on the function near the point. -/
theorem partialList_congr {U : Set (ι → ℝ)} (hU : IsOpen U) {f g : (ι → ℝ) → F}
    (h : EqOn f g U) : ∀ l : List ι, EqOn (partialList l f) (partialList l g) U
  | [] => h
  | i :: l => fun x hx => by
      simp only [partialList, partialAlong]
      rw [Filter.EventuallyEq.fderiv_eq
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (partialList_congr hU h l))]

/-- On smooth functions the order of the coordinates does not matter. -/
theorem partialList_eqOn_of_perm {U : Set (ι → ℝ)} (hU : IsOpen U) {f : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) {l l' : List ι} (h : l.Perm l') :
    EqOn (partialList l f) (partialList l' f) U := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons a _ ih =>
    intro x hx
    simp only [partialList, partialAlong]
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) ih)]
  | swap a b l =>
    intro x hx
    have hg := contDiffOn_partialList hU hf l
    have hat : ContDiffAt ℝ ∞ (partialList l f) x := hg.contDiffAt (hU.mem_nhds hx)
    have hd : DifferentiableAt ℝ (fderiv ℝ (partialList l f)) x :=
      ((hat.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp))
    show fderiv ℝ (fun y => fderiv ℝ (partialList l f) y (Pi.single a 1)) x (Pi.single b 1) =
      fderiv ℝ (fun y => fderiv ℝ (partialList l f) y (Pi.single b 1)) x (Pi.single a 1)
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd
      (differentiableAt_const _)]
    simpa using (hat.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (OrderTop.le_top (2 : ℕ∞)))).eq (Pi.single b 1) (Pi.single a 1)
  | trans _ _ ih ih' => exact ih.trans ih'

end EllipticTorus
