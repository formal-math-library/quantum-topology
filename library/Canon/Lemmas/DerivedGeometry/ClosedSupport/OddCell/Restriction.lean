import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Coefficients

/-!
# Restriction of semifree modules along an odd cell

For `A = R[e]` the restriction to `R` of a semifree `A`-module, shifted down by one, is semifree
on two generators `P i`, `Q i` for every generator `i`: they are the shifts of `e i` and `i`, of
degrees that of `i` and one less.

* `DerivedGeometry.IsOddCell.shiftedPair`: an element of the module as a combination of the new
  generators, shifted.
* `DerivedGeometry.IsOddCell.extendD_shiftedPair`: the shift anticommutes with differentials.
* `DerivedGeometry.IsOddCell.restriction`: the semifree `R`-module.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.IsOddCell

open Twist SemifreeModule

variable {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k} {φ : R ⟶ A} {f : R.carrier}
  {e : A.carrier} (h : IsOddCell φ f e) {ι : Type u}

/-- An element as a combination of the generators `P` and `Q`, shifted. -/
noncomputable def shiftedPair : (ι →₀ A.carrier) →+ (ι ⊕ ι →₀ R.carrier) :=
  AddMonoidHom.mk' (fun x => (h.sndMap x).sumElim (twistMap R ι (h.fstMap x))) fun x y => by
    rw [map_add, map_add, map_add, Finsupp.sumElim_add]

theorem shiftedPair_apply (x : ι →₀ A.carrier) :
    h.shiftedPair x = (h.sndMap x).sumElim (twistMap R ι (h.fstMap x)) := rfl

/-- The differentials of the new generators. -/
noncomputable def restrictionD (δ : ι → ι →₀ A.carrier) : ι ⊕ ι → (ι ⊕ ι →₀ R.carrier)
  | .inl i => (h.fstMap (δ i)).sumElim (Finsupp.single i (-f))
  | .inr i => -h.shiftedPair (δ i)

theorem sumElim_smul (a : R.carrier) (x y : ι →₀ R.carrier) :
    a • x.sumElim y = (a • x).sumElim (a • y) :=
  Finsupp.ext fun s => by cases s <;> rfl

theorem neg_sumElim (x y : ι →₀ R.carrier) : -x.sumElim y = (-x).sumElim (-y) :=
  Finsupp.ext fun s => by cases s <;> rfl

/-- The shift anticommutes with the differentials. -/
theorem extendD_shiftedPair (δ : ι → ι →₀ A.carrier) (x : ι →₀ A.carrier) :
    extendD R (h.restrictionD δ) (h.shiftedPair x) = -h.shiftedPair (extendD A δ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | single i c =>
    have lhs : extendD R (h.restrictionD δ) (h.shiftedPair (Finsupp.single i c)) =
        (Finsupp.single (Sum.inl i) (R.d (h.snd c)) + twist R (h.snd c) •
          (h.fstMap (δ i)).sumElim (Finsupp.single i (-f))) +
        (Finsupp.single (Sum.inr i) (R.d (twist R (h.fst c))) +
          h.fst c • -h.shiftedPair (δ i)) := by
      rw [shiftedPair_apply, h.sndMap_single, h.fstMap_single, twistMap_single,
        Finsupp.sumElim_single_single, map_add, extendD_single, extendD_single, twist_involutive]
      rfl
    rw [lhs, extendD_single, map_add, shiftedPair_apply h (Finsupp.single i (A.d c)),
      shiftedPair_apply h (twist A c • δ i), h.sndMap_single, h.fstMap_single, twistMap_single,
      h.sndMap_smul, h.fstMap_smul, twistMap_smul, h.snd_d, h.fst_d, h.snd_twist, h.fst_twist,
      twist_involutive, shiftedPair_apply]
    refine Finsupp.ext fun s => ?_
    rcases s with j | j
    · rcases eq_or_ne j i with rfl | hj
      · simp
        abel
      · simp [hj]
        abel
    · rcases eq_or_ne j i with rfl | hj
      · simp [twist_mul, twist_apply h.base_mem, d_twist, h.base_comm]
        abel
      · simp [hj]

variable (M : SemifreeModule A)

/-- The restriction to `R` of a semifree `A`-module, shifted down by one. -/
@[reducible] noncomputable def restriction : SemifreeModule R where
  basis := M.basis ⊕ M.basis
  degree := Sum.elim M.degree fun i => M.degree i - 1
  rank := Sum.elim (fun i => 2 * M.rank i + 1) fun i => 2 * M.rank i
  differential := h.restrictionD M.differential
  differential_mem s t := by
    rcases s with i | i <;> rcases t with j | j
    · exact h.fst_mem (M.differential_mem i j)
    · show Finsupp.single i (-f) j ∈ R.deg (M.degree i - 1 - (M.degree j - 1))
      rcases eq_or_ne j i with rfl | hj
      · rw [Finsupp.single_eq_same, sub_self]
        exact neg_mem h.base_mem
      · rw [Finsupp.single_eq_of_ne hj]
        exact zero_mem _
    · show -h.snd (M.differential i j) ∈ R.deg (M.degree i - 1 - 1 - M.degree j)
      convert neg_mem (h.snd_mem (M.differential_mem i j)) using 2
      ring
    · show -twist R (h.fst (M.differential i j)) ∈ R.deg (M.degree i - 1 - 1 - (M.degree j - 1))
      convert neg_mem (twist_mem (h.fst_mem (M.differential_mem i j))) using 2
      ring
  rank_lt s t hst := by
    rcases s with i | i <;> rcases t with j | j
    · have := M.rank_lt i j fun hz => hst ((congrArg h.fst hz).trans (map_zero _))
      simp only [Sum.elim_inl]
      omega
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · exact absurd (Finsupp.single_eq_of_ne hj) hst
    · have := M.rank_lt i j fun hz => hst
        (show -h.snd (M.differential i j) = 0 by rw [hz, map_zero, neg_zero])
      simp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · have := M.rank_lt i j fun hz => hst
        (show -twist R (h.fst (M.differential i j)) = 0 by rw [hz, map_zero, map_zero, neg_zero])
      simp only [Sum.elim_inr]
      omega
  differential_sq s := by
    rcases s with i | i
    · have key : (h.fstMap (M.differential i)).sumElim (Finsupp.single i (-f)) =
          -h.shiftedPair (extendD A M.differential (Finsupp.single i e)) := by
        rw [extendD_single, h.d_gen, twist_apply h.gen_mem, map_add, shiftedPair_apply,
          shiftedPair_apply, h.sndMap_single, h.fstMap_single, h.snd_map, h.fst_map,
          twistMap_single, twist_apply h.base_mem, h.sndMap_smul, h.fstMap_smul, map_zsmul,
          map_zsmul, show h.fst e = 0 by simpa using h.fst_gen_mul 1,
          show h.snd e = 1 by simpa using h.snd_gen_mul 1]
        refine Finsupp.ext fun t => ?_
        classical
        rcases t with j | j <;> simp [Finsupp.single_apply]
      show extendD R (h.restrictionD M.differential)
        ((h.fstMap (M.differential i)).sumElim (Finsupp.single i (-f))) = 0
      rw [key, map_neg, h.extendD_shiftedPair, M.extendD_extendD, map_zero, neg_zero, neg_zero]
    · show extendD R (h.restrictionD M.differential) (-h.shiftedPair (M.differential i)) = 0
      rw [map_neg, h.extendD_shiftedPair, M.differential_sq, map_zero, neg_zero, neg_zero]

end DerivedGeometry.IsOddCell
