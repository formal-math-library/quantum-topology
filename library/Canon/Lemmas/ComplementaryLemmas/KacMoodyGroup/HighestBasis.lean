import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.LatticeBasis
import Mathlib.Data.Countable.Small
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval

/-!
# Bases of highest weight lattices

The basis of the lattice in a highest weight module contains the highest weight vector, up to a
sign, and only finitely many vectors of bounded height.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

/-- The height of a degree: the sum of its coefficients. -/
def height {I : Type*} : (I →₀ ℤ) →ₗ[ℤ] ℤ := linearCombination ℤ fun _ ↦ 1

variable {I : Type*}

/-- The coefficients of the degree of a list of divided powers lie between its height and zero. -/
lemma height_le_listDegree (w : List (I × ℕ)) (i : I) :
    height (listDegree w) ≤ listDegree w i ∧ listDegree w i ≤ 0 := by
  classical
  induction w with
  | nil => simp [listDegree, height]
  | cons p w ih =>
    rw [listDegree_cons, map_sub, Finsupp.sub_apply, height, linearCombination_single, smul_eq_mul,
      mul_one, single_apply]
    have h : height (listDegree w) ≤ listDegree w i ∧ listDegree w i ≤ 0 := ih
    rw [height] at h
    split_ifs <;> omega

variable [Finite I] [DecidableEq I] {A : Matrix I I ℤ} (l : I → ℤ) (hA : A.IsGeneralizedCartan)
  (hl : ∀ i, 0 ≤ l i)

/-- The basis of the lattice in a highest weight module, with indices in the lowest universe. -/
def highestBasis := (latticeBasis l hA hl).reindex (equivShrink.{0} _)

/-- The degrees of the basis vectors. -/
lemma highestBasis_mem (y) : ((highestBasis l hA hl).basis y).1 ∈
    degreePart A l ((highestBasis l hA hl).degree y) := by
  change (((latticeBasis l hA hl).basis.reindex (equivShrink.{0} _)) y).1 ∈ _
  rw [Module.Basis.reindex_apply]
  exact (isInternal_latticePart l hA).collectedBasis_mem _ _

/-- The degrees of the basis vectors are degrees of lists of divided powers. -/
lemma exists_listDegree_eq (y) : ∃ w, listDegree w = (highestBasis l hA hl).degree y := by
  by_contra! h
  have h1 := mem_span_of_mem_degreePart l hA ((highestBasis l hA hl).basis y).2
    (highestBasis_mem l hA hl y)
  rw [Set.eq_empty_of_forall_notMem (s := {w | listDegree w = _}) fun w hw ↦ h w hw,
    Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h1
  exact (highestBasis l hA hl).basis.ne_zero y (Subtype.ext h1)

/-- The highest weight vector is a basis vector, up to a sign. -/
lemma exists_highestBasis_eq_top : ∃ y, (highestBasis l hA hl).degree y = 0 ∧
    ∃ c : ℤˣ, ((highestBasis l hA hl).basis y).1 = (c : ℤ) • top A l := by
  obtain ⟨x, hx, c, hc⟩ := exists_latticeBasis_eq l hA hl (d := 0) (top_ne_zero A l)
    ⟨[], neg_zero, rfl⟩ fun w hw ↦ (dividedVector_of_sum_eq_zero l (by
      have h := linearCombination_listDegree w
      rw [hw, map_zero] at h
      omega)).2
  refine ⟨equivShrink.{0} _ x, ?_, c, ?_⟩
  · change (latticeBasis l hA hl).degree ((equivShrink.{0} _).symm (equivShrink.{0} _ x)) = 0
    rw [Equiv.symm_apply_apply, hx]
  · change (((latticeBasis l hA hl).basis.reindex (equivShrink.{0} _)) (equivShrink.{0} _ x)).1 = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, hc]

/-- Only finitely many basis vectors have bounded height. -/
lemma finite_height_le (t : ℤ) : {y | t ≤ height ((highestBasis l hA hl).degree y)}.Finite := by
  have h1 : {d : I →₀ ℤ | (∃ w, listDegree w = d) ∧ t ≤ height d}.Finite := by
    refine (Set.finite_Icc (equivFunOnFinite.symm fun _ ↦ t) 0).subset ?_
    rintro _ ⟨⟨w, rfl⟩, h⟩
    exact ⟨fun i ↦ h.trans (height_le_listDegree w i).1, fun i ↦ (height_le_listDegree w i).2⟩
  refine (h1.biUnion fun d _ ↦ Set.finite_range fun j ↦
    equivShrink.{0} (Σ d, Fin (Module.finrank ℤ (latticePart A l d))) ⟨d, j⟩).subset fun y hy ↦ ?_
  exact Set.mem_biUnion (x := (highestBasis l hA hl).degree y)
    ⟨exists_listDegree_eq l hA hl y, hy⟩ ⟨_, (equivShrink.{0} _).apply_symm_apply y⟩

end ComplementaryLemmas.KacMoodyGroup
