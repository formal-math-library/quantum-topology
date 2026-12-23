import Canon.GaussDiagram.FormalSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The subdiagram map on formal sums of based Gauss diagrams

A subdiagram of a based Gauss diagram `D` is obtained by keeping some of the arrows of `D`, with
their signs and directions, and the basepoint. The subdiagram map `I : ℤGD → ℤGD` sends a diagram
to the sum of all its subdiagrams, one term for each set of arrows, and is extended to the formal
sums by linearity.

An arrow is named by its head. The points of the kept arrows are numbered again `0, 1, …` in the
order in which they are met from the basepoint.

## Main definitions

* `BasedGaussDiagram.restrict`: the subdiagram `D_S` of the arrows with heads in `S`.
* `BasedGaussDiagram.subdiagramMap`: the map `I`.
-/

namespace BasedGaussDiagram

variable (D : BasedGaussDiagram)

/-- The heads of the arrows of `D`; they stand for the arrows. -/
def heads : Finset (Fin (2 * D.arrows)) :=
  Finset.univ.filter fun i => D.isHead i = true

/-- The head of the arrow that ends at the point `i`. -/
def headOf (i : Fin (2 * D.arrows)) : Fin (2 * D.arrows) :=
  if D.isHead i = true then i else D.partner i

/-- The two ends of an arrow have the same head. -/
theorem headOf_partner (i : Fin (2 * D.arrows)) : D.headOf (D.partner i) = D.headOf i := by
  unfold headOf
  rw [D.isHead_partner, D.partner_partner]
  cases D.isHead i <;> simp

/-- The points of `D` that are ends of the arrows with heads in `S`. -/
def ends (S : Finset (Fin (2 * D.arrows))) : Finset (Fin (2 * D.arrows)) :=
  Finset.univ.filter fun i => D.headOf i ∈ S

/-- A point is an end of an arrow with head in `S` if the head of its arrow lies in `S`. -/
theorem mem_ends {S : Finset (Fin (2 * D.arrows))} {i : Fin (2 * D.arrows)} :
    i ∈ D.ends S ↔ D.headOf i ∈ S := by
  simp [ends]

/-- The ends of the arrows with heads in `S` come in pairs. -/
theorem partner_mem_ends (S : Finset (Fin (2 * D.arrows))) {i : Fin (2 * D.arrows)}
    (hi : i ∈ D.ends S) : D.partner i ∈ D.ends S := by
  rw [D.mem_ends] at hi ⊢
  rwa [D.headOf_partner]

/-- The arrows with heads in `S` have twice as many ends as there are heads in `S`. -/
theorem card_ends (S : Finset (Fin (2 * D.arrows))) :
    (D.ends S).card = 2 * (S.filter fun i => D.isHead i = true).card := by
  have h1 : (D.ends S).filter (fun i => D.isHead i = true) =
      S.filter fun i => D.isHead i = true := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, D.mem_ends]
    refine and_congr_left fun hi => ?_
    rw [headOf, if_pos hi]
  have h2 : ((D.ends S).filter fun i => ¬ D.isHead i = true).card =
      (S.filter fun i => D.isHead i = true).card := by
    refine Finset.card_bij (fun i _ => D.partner i) (fun i hi => ?_) (fun i _ j _ h => ?_)
      (fun j hj => ⟨D.partner j, ?_, D.partner_partner j⟩)
    · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      rw [D.mem_ends, headOf, if_neg hi2] at hi1
      exact Finset.mem_filter.2 ⟨hi1, by rw [D.isHead_partner]; simpa using hi2⟩
    · rw [← D.partner_partner i, h, D.partner_partner]
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      have hne : ¬ D.isHead (D.partner j) = true := by rw [D.isHead_partner, hj2]; simp
      refine Finset.mem_filter.2 ⟨?_, hne⟩
      rw [D.mem_ends, headOf, if_neg hne, D.partner_partner]
      exact hj1
  rw [← Finset.card_filter_add_card_filter_not (s := D.ends S) (fun i => D.isHead i = true),
    h1, h2]
  omega

/-- The subdiagram `D_S` of the based Gauss diagram `D`: the arrows of `D` whose heads lie in `S`
are kept, with their signs and directions, and so is the basepoint; the other arrows are removed.
The ends of the kept arrows are numbered again `0, 1, …` in the order in which they are met from
the basepoint. Points of `S` that are not heads play no role. -/
noncomputable def restrict (S : Finset (Fin (2 * D.arrows))) : BasedGaussDiagram where
  arrows := (S.filter fun i => D.isHead i = true).card
  partner j := ((D.ends S).orderIsoOfFin (D.card_ends S)).symm
    ⟨D.partner ((D.ends S).orderIsoOfFin (D.card_ends S) j),
      D.partner_mem_ends S ((D.ends S).orderIsoOfFin (D.card_ends S) j).2⟩
  isHead j := D.isHead ((D.ends S).orderIsoOfFin (D.card_ends S) j)
  sign j := D.sign ((D.ends S).orderIsoOfFin (D.card_ends S) j)
  partner_partner j := by
    simp only [OrderIso.apply_symm_apply, D.partner_partner, Subtype.coe_eta,
      OrderIso.symm_apply_apply]
  isHead_partner j := by simp only [OrderIso.apply_symm_apply, D.isHead_partner]
  sign_partner j := by simp only [OrderIso.apply_symm_apply, D.sign_partner]

/-- The subdiagram map `I : ℤGD → ℤGD`: the `ℤ`-linear map that sends a based Gauss diagram `D`
to the sum of all its subdiagrams, `I(D) = ∑_{S ⊆ Arr(D)} D_S`. The sum has one term for each set
`S` of arrows of `D`, the empty set and the set of all arrows included, so a diagram that is the
subdiagram of several sets of arrows is counted once for each of them.

See more: cdm-vassiliev-book p.383
See more: cdm-vassiliev-book p.384
See more: cdm-vassiliev-book p.383
Convention: the diagram `D`, as a formal sum, is `Finsupp.single D 1`. A set of arrows of `D` is given by the set of their heads, a subset of `D.heads`; `D.restrict S` is `D_S`, with the ends of the kept arrows numbered again in their order from the basepoint. -/
noncomputable def subdiagramMap : ZGD →ₗ[ℤ] ZGD :=
  Finsupp.linearCombination ℤ fun D : BasedGaussDiagram =>
    ∑ S ∈ D.heads.powerset, Finsupp.single (D.restrict S) (1 : ℤ)

end BasedGaussDiagram
