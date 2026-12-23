/-
The signs of contracting one pair of seam insertions.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphSign

/-!
# Contracting a pair of seam insertions

A product of factors is described by the form degree and parameter of each factor and by the items
of the action that make it up.  When the pair of seam insertions standing first in the action
joins two neighbouring factors, both are replaced by what their fibre integral over the seam
point is.  The change of the sign, with the exchange of the seam point with the factors behind,
sees only the dimension, the items of the second factor and its parameter.

## Main definitions

* `BVBFV.ItemFactor`: a factor with its data and items.
* `BVBFV.itemSign`: the sign of sorting the action into the order of the factors.

## Main results

* `BVBFV.itemSign_mul_dataSign_contract`: **one pair contracted.**
* `BVBFV.dataSign_split`: the data of two residual fields paired along the seam.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

open Finset

/-- A factor: form degree and parameter, and its items. -/
abbrev ItemFactor (J : Type*) : Type _ :=
  (ℤ × Option (ℤ × ℕ)) × List J

variable {J : Type*} [DecidableEq J]

/-- The data of a list of factors. -/
abbrev factorsData (F : List (ItemFactor J)) : List (ℤ × Option (ℤ × ℕ)) :=
  F.map Prod.fst

/-- The items of a list of factors, in their order. -/
abbrev factorsItems (F : List (ItemFactor J)) : List J :=
  F.flatMap Prod.snd

/-- The sign of sorting the items `L` into the order of the factors. -/
def itemSign (deg : J → ℤ) (F : List (ItemFactor J)) (L : List J) : ℤˣ :=
  sortingSign (keyed deg (fun z => (factorsItems F).idxOf z) L)

/-- A factor whose items have the parity of its form and parameter. -/
def IsBalanced (deg : J → ℤ) (f : ItemFactor J) : Prop :=
  (((f.2.map deg).sum : ℤ) : ZMod 2) = f.1.1 + degreeTotal f.1.2.toList

omit [DecidableEq J] in
/-- The items of balanced factors. -/
theorem sum_items_of_isBalanced (deg : J → ℤ) :
    ∀ F : List (ItemFactor J), (∀ f ∈ F, IsBalanced deg f) →
      ((((factorsItems F).map deg).sum : ℤ) : ZMod 2) =
        ((factorsData F).map Prod.fst).sum + degreeTotal (dataItems (factorsData F))
  | [], _ => by simp [dataItems, degreeTotal]
  | f :: F, h => by
    have ih := sum_items_of_isBalanced deg F fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hf := h f List.mem_cons_self
    simp only [IsBalanced] at hf
    simp only [factorsItems, factorsData, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, dataItems_cons, degreeTotal_append, Int.cast_add] at ih ⊢
    rw [hf, ih]
    ring

/-- Two residual fields whose forms are paired along the seam keep only their parameters, the
first without a form. -/
theorem dataSign_split (dim n : ℤ) (pre post : List (ℤ × Option (ℤ × ℕ))) (qW qU : ℤ)
    (pW pU : Option (ℤ × ℕ)) :
    dataSign (dim + n) (pre ++ (qW, pW) :: (qU, pU) :: post) =
      (n * (degreeTotal (dataItems pre) + degreeTotal pW.toList + degreeTotal pU.toList) +
          qW * degreeTotal pU.toList).negOnePow *
        dataSign dim (pre ++ (0, pW) :: (qW + qU - n, pU) :: post) := by
  rw [dataSign_add_dim, dataSign_append_eq_sign_mul, dataSign_append_eq_sign_mul]
  simp only [dataSign, dataItems_cons, dataItems_append, degreeTotal_append,
    crossParity_append_right]
  obtain ⟨A, hA⟩ := exists_eq_negOnePow (dataSign dim pre)
  obtain ⟨B, hB⟩ := exists_eq_negOnePow (dataSign dim post)
  simp only [hA, hB, ← Int.negOnePow_add]
  refine negOnePow_congr_cast ?_
  push_cast
  ring_nf
  simp [CharTwo.sub_eq_add]

/-- **One pair contracted**: the items `g`, `h` first in the action, last in the first factor and
first in the second; `M` is what replaces the two factors. -/
theorem itemSign_mul_dataSign_contract (deg : J → ℤ) (dim n : ℤ) {pre post M : List (ItemFactor J)}
    {qW qU : ℤ} {pW pU : Option (ℤ × ℕ)} {a b L : List J} {g h : J}
    (hpre : ∀ f ∈ pre, IsBalanced deg f) (hW : IsBalanced deg ((qW, pW), a ++ [g]))
    (hU : IsBalanced deg ((qU, pU), h :: b)) (hgh : deg g + deg h = n)
    (hMi : factorsItems M = a ++ b)
    (hMd : ∀ (d : ℤ) (u v : List (ℤ × Option (ℤ × ℕ))),
      dataSign (d + n) (u ++ (qW, pW) :: (qU, pU) :: v) =
        (n * (degreeTotal (dataItems u) + degreeTotal pW.toList + degreeTotal pU.toList) +
            qW * degreeTotal pU.toList).negOnePow * dataSign d (u ++ factorsData M ++ v))
    (hnd : (factorsItems (pre ++ ((qW, pW), a ++ [g]) :: ((qU, pU), h :: b) :: post)).Nodup)
    (hL : (g :: h :: L).Perm
      (factorsItems (pre ++ ((qW, pW), a ++ [g]) :: ((qU, pU), h :: b) :: post)))
    (hdim : ((factorsData pre).map Prod.fst).sum + (qW + qU - n) +
      ((factorsData post).map Prod.fst).sum = dim) :
    (n * ((factorsData post).map Prod.fst).sum).negOnePow *
        (itemSign deg (pre ++ ((qW, pW), a ++ [g]) :: ((qU, pU), h :: b) :: post) (g :: h :: L) *
          dataSign (dim + n)
            (factorsData (pre ++ ((qW, pW), a ++ [g]) :: ((qU, pU), h :: b) :: post))) =
      (n * (dim + (b.map deg).sum) + qW * degreeTotal pU.toList).negOnePow *
        (itemSign deg (pre ++ M ++ post) L * dataSign dim (factorsData (pre ++ M ++ post))) := by
  set x := factorsItems pre ++ a
  set y := b ++ factorsItems post
  have hfull : factorsItems (pre ++ ((qW, pW), a ++ [g]) :: ((qU, pU), h :: b) :: post) =
      x ++ g :: h :: y := by
    simp [x, y, factorsItems]
  have hnew : factorsItems (pre ++ M ++ post) = x ++ y := by
    have := hMi
    simp only [factorsItems] at this
    simp [x, y, factorsItems, this]
  rw [hfull] at hnd hL
  have hperm : L.Perm (x ++ y) := by
    have := hL.trans (List.perm_middle.trans (List.perm_middle.cons g))
    exact (this.cons_inv).cons_inv
  obtain ⟨hndx, hndy, hdis⟩ := List.nodup_append.1 hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndy
  have hgx : g ∉ x := fun hm => hdis g hm g List.mem_cons_self rfl
  have hhx : h ∉ x := fun hm => hdis h hm h (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  set key := fun z => (x ++ g :: h :: y).idxOf z
  have kg : key g = x.length := by simp [key, List.idxOf_append, hgx]
  have kh : key h = x.length + 1 := by
    simp [key, List.idxOf_append, hhx, List.idxOf_cons_ne _ hndy.1.1]
    omega
  have kx : ∀ z ∈ x, key z = x.idxOf z ∧ x.idxOf z < x.length ∧ (x ++ y).idxOf z = x.idxOf z :=
    fun z hz => by simp [key, List.idxOf_append, hz, List.idxOf_lt_length_of_mem hz]
  have ky : ∀ z ∈ y, key z = x.length + 2 + y.idxOf z ∧ (x ++ y).idxOf z = x.length + y.idxOf z :=
    fun z hz => by
      have hzx : z ∉ x := fun hm =>
        hdis z hm z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) rfl
      have hzg : g ≠ z := fun e => hndy.1.2 (e ▸ hz)
      have hzh : h ≠ z := fun e => hndy.2.1 (e ▸ hz)
      simp [key, List.idxOf_append, hzx, List.idxOf_cons_ne _ hzg, List.idxOf_cons_ne _ hzh]
      omega
  have hmem : ∀ z ∈ L, z ∈ x ∨ z ∈ y := fun z hz => List.mem_append.1 (hperm.mem_iff.1 hz)
  have hpost : ∀ z ∈ keyed deg key L, z.2 < key g ∨ key h < z.2 := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    rcases hmem u hu with hu | hu
    · exact Or.inl (by rw [kg, (kx u hu).1]; exact (kx u hu).2.1)
    · exact Or.inr (by rw [kh, (ky u hu).1]; omega)
  have hbefore : degreeTotal ((keyed deg key L).filter fun z => z.2 < key g) = (x.map deg).sum := by
    rw [degreeTotal_perm ((hperm.map _).filter _)]
    rw [List.map_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
      List.append_nil]
    · simp [degreeTotal, Function.comp_def]
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      simp [kg, (ky u hu).1]
      omega
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      simp [kg, (kx u hu).1, (kx u hu).2.1]
  have hsort : itemSign deg (pre ++ ((qW, pW), a ++ [g]) :: ((qU, pU), h :: b) :: post)
      (g :: h :: L) = (n * (x.map deg).sum).negOnePow * itemSign deg (pre ++ M ++ post) L := by
    rw [itemSign, itemSign, hfull, hnew,
      show keyed deg (fun z => (x ++ g :: h :: y).idxOf z) (g :: h :: L) =
        [] ++ (deg g, key g) :: (deg h, key h) :: keyed deg key L from rfl,
      sortingSign_insert_pair [] _ (by omega) (by simp) hpost, hgh, hbefore, List.nil_append]
    congr 1
    refine sortingSign_congr_key _ _ fun u hu v hv => ?_
    rcases hmem u hu with hu | hu <;> rcases hmem v hv with hv | hv
    · rw [(kx u hu).1, (kx v hv).1, (kx u hu).2.2, (kx v hv).2.2]
    · have := (kx u hu).2.1
      rw [(kx u hu).1, (ky v hv).1, (kx u hu).2.2, (ky v hv).2]; omega
    · have := (kx v hv).2.1
      rw [(ky u hu).1, (kx v hv).1, (ky u hu).2, (kx v hv).2.2]; omega
    · rw [(ky u hu).1, (ky v hv).1, (ky u hu).2, (ky v hv).2]; omega
  have hdata : dataSign (dim + n)
      (factorsData (pre ++ ((qW, pW), a ++ [g]) :: ((qU, pU), h :: b) :: post)) =
      (n * (degreeTotal (dataItems (factorsData pre)) + degreeTotal pW.toList +
          degreeTotal pU.toList) + qW * degreeTotal pU.toList).negOnePow *
        dataSign dim (factorsData (pre ++ M ++ post)) := by
    have := hMd dim (factorsData pre) (factorsData post)
    simpa [factorsData] using this
  obtain ⟨A, hA⟩ := exists_eq_negOnePow (itemSign deg (pre ++ M ++ post) L)
  obtain ⟨B, hB⟩ := exists_eq_negOnePow (dataSign dim (factorsData (pre ++ M ++ post)))
  rw [hsort, hdata, hA, hB]
  simp only [← Int.negOnePow_add]
  refine negOnePow_congr_cast ?_
  have hpre' := sum_items_of_isBalanced deg pre hpre
  simp only [IsBalanced, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Int.cast_add, add_zero] at hW hU
  have hx : (((x.map deg).sum : ℤ) : ZMod 2) = (((factorsItems pre).map deg).sum : ℤ) +
      ((a.map deg).sum : ℤ) := by simp [x]
  have hgh2 : (deg g : ZMod 2) + deg h = n := by rw [← hgh]; push_cast; rfl
  have ha := eq_sub_of_add_eq hW
  have hb := eq_sub_of_add_eq' hU
  push_cast [← hdim]
  push_cast at hx hpre' hW hU ha hb
  rw [hx, hpre', ha, hb, ← hgh2]
  ring_nf
  simp [CharTwo.sub_eq_add, show (2 : ZMod 2) = 0 from rfl, show (3 : ZMod 2) = 1 from rfl]

end BVBFV
