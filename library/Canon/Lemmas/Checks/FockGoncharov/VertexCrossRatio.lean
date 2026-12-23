/-
The vertex function of three flags as the cross-ratio of four lines in a quotient plane.
-/
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.Lemmas.FockGoncharov.FrameDeterminant
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The vertex function as a cross-ratio

For flags `F`, `G`, `H` in generic position and positive `a + b + c = m` the vertex function is
the cross-ratio of four lines of the plane `F_{a+1} / F_{a-1}`: the line `F_a`, and the lines cut
out by `G_{b-1} ⊕ H_{c+1}`, `G_b ⊕ H_c` and `G_{b+1} ⊕ H_{c-1}`.

* `Checks.VertexCrossRatio.vertexCoordinate_eq`: the vertex function is this cross-ratio.
* `Checks.VertexCrossRatio.exists_isQuadruple`: the four lines exist.
* `Checks.VertexCrossRatio.exists_innerCoordinate_eq`: the coordinates of a framed local system at
  the vertices inside the triangles are such cross-ratios.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace Checks.VertexCrossRatio

open FockGoncharov HigherTeichmuller

variable {K : Type*} [Field K] {m : ℕ}

/-- The member of dimension `a` of a flag. -/
def member (F : Flag K m) (a : ℕ) : Submodule K (Fin m → K) :=
  Submodule.span K {v | ∃ j : Fin m, j.1 < a ∧ flagFrame F j = v}

/-- The determinant of a block `P`, a vector `u` and two blocks. -/
def slot (P B C : List (Fin m → K)) (u : Fin m → K) : K :=
  rowsDet (P ++ u :: (B ++ C))

/-- The three-term relation for the determinants in which the vector after the first block
varies. -/
theorem slot_mul_slot_sub {P B C : List (Fin m → K)} (h : P.length + B.length + C.length + 2 = m)
    {p p' q r : Fin m → K} (h0 : rowsDet (P ++ p :: p' :: (B ++ C)) ≠ 0) :
    slot P B (C ++ [r]) p * slot P (B ++ [q]) C p' -
        slot P B (C ++ [r]) p' * slot P (B ++ [q]) C p =
      -(rowsDet (P ++ p :: p' :: (B ++ C)) * rowsDet (P ++ ((B ++ [q]) ++ (C ++ [r])))) := by
  have sq : ∀ n : ℕ, (-1 : K) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  set s := (-1 : K) ^ (B ++ C).length
  set t := (-1 : K) ^ C.length
  have hs : s * s = 1 := sq _
  have ht : t * t = 1 := sq _
  let X (u v : Fin m → K) : K := rowsDet (P ++ (B ++ C) ++ [u, v])
  have e1 (u : Fin m → K) : slot P B (C ++ [r]) u = s * X u r := by
    have := rowsDet_move P (B ++ C) [r] u (by simp; omega)
    simpa [slot, X, s] using this
  have e2 (u : Fin m → K) : slot P (B ++ [q]) C u = t * s * X u q := by
    have h1 := rowsDet_move (P ++ u :: B) C [] q (by simp; omega)
    have h2 := rowsDet_move P (B ++ C) [q] u (by simp; omega)
    simp only [List.append_assoc, List.cons_append, List.append_nil] at h1 h2
    simp only [slot, X, List.append_assoc, List.cons_append, List.nil_append, h1, h2]
    ring
  have e3 : rowsDet (P ++ p :: p' :: (B ++ C)) = X p p' := by
    have h1 := rowsDet_move (P ++ [p]) (B ++ C) [] p' (by simp; omega)
    have h2 := rowsDet_move P (B ++ C) [p'] p (by simp; omega)
    simp only [List.append_assoc, List.cons_append, List.append_nil, List.nil_append] at h1 h2
    simp only [X, List.append_assoc, h1, h2]
    rw [← mul_assoc, hs, one_mul]
  have e4 : rowsDet (P ++ ((B ++ [q]) ++ (C ++ [r]))) = t * X q r := by
    have h1 := rowsDet_move (P ++ B) C [r] q (by simp; omega)
    simp only [List.append_assoc] at h1
    simp only [X, List.append_assoc, List.cons_append, List.nil_append, h1, t]
  have hX : X p p' ≠ 0 := e3 ▸ h0
  have hpl := rowsDet_plucker (P ++ (B ++ C)) (by simp; omega) p p' q r hX
  rw [rowsDet_swap _ [] q p (by simp; omega)] at hpl
  rw [e1, e1, e2, e2, e3, e4]
  change X p p' * X q r + X p' q * X p r + -X p q * X p' r = 0 at hpl
  linear_combination t * hpl + t * (X p r * X p' q - X p' r * X p q) * hs

/-- The determinant vanishes when the vector after the first block lies in the span of that
block. -/
theorem slot_eq_zero_of_mem_span {P B C : List (Fin m → K)} (h : P.length < m) {u : Fin m → K}
    (hu : u ∈ Submodule.span K {v | v ∈ P}) : slot P B C u = 0 := by
  have hle : Submodule.span K {v | v ∈ P} ≤ LinearMap.ker (rowsDetLinear P (B ++ C) h) :=
    Submodule.span_le.2 fun v hv => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, rowsDetLinear_apply]
      exact rowsDet_eq_zero_of_mem P _ hv h
  have := hle hu
  rwa [LinearMap.mem_ker, rowsDetLinear_apply] at this

/-- The determinant vanishes when the vector after the first block lies in the span of the other
two blocks. -/
theorem slot_eq_zero_of_mem_sup {P B C : List (Fin m → K)}
    (h : P.length + B.length + C.length < m) {u : Fin m → K}
    (hu : u ∈ Submodule.span K {v | v ∈ B} ⊔ Submodule.span K {v | v ∈ C}) :
    slot P B C u = 0 := by
  have hP : P.length < m := by omega
  have hv (v : Fin m → K) (hv : v ∈ B ++ C) : rowsDetLinear P (B ++ C) hP v = 0 := by
    have h1 := rowsDet_move P (B ++ C) [] v (by simp; omega)
    rw [List.append_nil] at h1
    rw [rowsDetLinear_apply, h1, ← List.append_assoc,
      rowsDet_eq_zero_of_mem (P ++ (B ++ C)) [] (List.mem_append_right _ hv) (by simp; omega),
      mul_zero]
  have hle : Submodule.span K {v | v ∈ B} ⊔ Submodule.span K {v | v ∈ C} ≤
      LinearMap.ker (rowsDetLinear P (B ++ C) hP) :=
    sup_le (Submodule.span_le.2 fun v h => hv v (List.mem_append_left _ h))
      (Submodule.span_le.2 fun v h => hv v (List.mem_append_right _ h))
  have := hle hu
  rwa [LinearMap.mem_ker, rowsDetLinear_apply] at this

/-- The determinant is linear in the vector after the first block. -/
theorem slot_combination {P B C : List (Fin m → K)} (h : P.length < m) {w p p' : Fin m → K}
    (hw : w ∈ Submodule.span K {v | v ∈ P}) (α β : K) :
    slot P B C (w + (α • p + β • p')) = α * slot P B C p + β * slot P B C p' := by
  have hl (u : Fin m → K) : slot P B C u = rowsDetLinear P (B ++ C) h u :=
    (rowsDetLinear_apply P _ h u).symm
  have h0 := slot_eq_zero_of_mem_span (B := B) (C := C) h hw
  rw [hl] at h0
  simp only [hl, map_add, map_smul, h0, smul_eq_mul, zero_add]

/-- The member of dimension `a` of a flag is spanned by the first `a` vectors of its frame. -/
theorem member_eq (F : Flag K m) {a : ℕ} (ha : a ≤ m) :
    member F a = Submodule.span K
      {v | v ∈ prefixCols ((Quotient.out F : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) a} := by
  refine congrArg (Submodule.span K) (Set.ext fun v => ?_)
  simp only [prefixCols, Set.mem_ofPred_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, dif_pos j.2⟩
  · rintro ⟨r, hr, rfl⟩
    have h : r < m := by omega
    exact ⟨⟨r, h⟩, hr, (show colVec _ r = _ from dif_pos h).symm⟩

/-- The minor of the frames of three flags as the determinant of a list. -/
theorem wedgeMinor_flagFrame (F : Fin 3 → Flag K m) (b : Fin 3 → ℕ) (h : b 0 + b 1 + b 2 = m) :
    wedgeMinor (fun i => flagFrame (F i)) b =
      rowsDet (prefixCols (Quotient.out (F 0) : GL (Fin m) K).1 (b 0) ++
        (prefixCols (Quotient.out (F 1) : GL (Fin m) K).1 (b 1) ++
          prefixCols (Quotient.out (F 2) : GL (Fin m) K).1 (b 2))) :=
  wedgeMinor_three (fun i => Quotient.out (F i)) b h

/-- The data of the cross-ratio of three flags `F`, `G`, `H` at the numbers `a`, `b`, `c`: vectors
`l₀`, `l₁`, `l₂`, `l₃` of `F_{a+1}` outside `F_{a-1}` which lie in `F_a`, `G_{b-1} ⊕ H_{c+1}`,
`G_b ⊕ H_c` and `G_{b+1} ⊕ H_{c-1}`, and an area form `ω` of the plane `F_{a+1} / F_{a-1}`. -/
structure IsQuadruple (F : Fin 3 → Flag K m) (a : Fin 3 → ℕ) (l : Fin 4 → Fin m → K)
    (ω : LinearMap.BilinForm K (Fin m → K)) : Prop where
  mem : ∀ i, l i ∈ member (F 0) (a 0 + 1) ∧ l i ∉ member (F 0) (a 0 - 1)
  mem_zero : l 0 ∈ member (F 0) (a 0)
  mem_one : l 1 ∈ member (F 1) (a 1 - 1) ⊔ member (F 2) (a 2 + 1)
  mem_two : l 2 ∈ member (F 1) (a 1) ⊔ member (F 2) (a 2)
  mem_three : l 3 ∈ member (F 1) (a 1 + 1) ⊔ member (F 2) (a 2 - 1)
  isAlt : ω.IsAlt
  eq_zero : ∀ x ∈ member (F 0) (a 0 - 1), ∀ y ∈ member (F 0) (a 0 + 1), ω x y = 0
  exists_ne_zero : ∃ x ∈ member (F 0) (a 0 + 1), ∃ y ∈ member (F 0) (a 0 + 1), ω x y ≠ 0

/-- **The vertex function is a cross-ratio.**  For flags in generic position and positive numbers
with sum `m` it is `ω(l₀, l₁) ω(l₂, l₃) / (ω(l₀, l₃) ω(l₁, l₂))` for the vectors and the area form
of `IsQuadruple`. -/
theorem vertexCoordinate_eq {F : Fin 3 → Flag K m} (hF : IsGenericTriple F) {a : Fin 3 → ℕ}
    (ha : ∑ i, a i = m) (hpos : ∀ i, a i ≠ 0) {l : Fin 4 → Fin m → K}
    {ω : LinearMap.BilinForm K (Fin m → K)} (h : IsQuadruple F a l ω) :
    vertexCoordinate F a = ω (l 0) (l 1) * ω (l 2) (l 3) / (ω (l 0) (l 3) * ω (l 1) (l 2)) := by
  obtain ⟨hl, h0, h1, h2, h3, hω, hω0, hω1⟩ := h
  obtain ⟨A, hA⟩ := Nat.exists_eq_succ_of_ne_zero (hpos 0)
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (hpos 1)
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (hpos 2)
  have hm : A + b + c + 3 = m := by
    rw [Fin.sum_univ_three] at ha
    omega
  simp only [hA, hb, hc, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hl h0 h1 h2 h3 hω0 hω1
  set g₀ := (Quotient.out (F 0) : GL (Fin m) K).1
  set g₁ := (Quotient.out (F 1) : GL (Fin m) K).1
  set g₂ := (Quotient.out (F 2) : GL (Fin m) K).1
  set P := prefixCols g₀ A
  set p := colVec g₀ A
  set p' := colVec g₀ (A + 1)
  have hP : P.length < m := by simp [P]; omega
  have Δ (i j k : ℕ) (h : i + j + k = m) :
      wedgeMinor (fun i => flagFrame (F i)) ![i, j, k] =
        rowsDet (prefixCols g₀ i ++ (prefixCols g₁ j ++ prefixCols g₂ k)) :=
    wedgeMinor_flagFrame F _ h
  have Δ0 (i j k : ℕ) (h : i + j + k = m) :
      rowsDet (prefixCols g₀ i ++ (prefixCols g₁ j ++ prefixCols g₂ k)) ≠ 0 := by
    rw [← Δ i j k h]
    exact hF _ (by simpa [Fin.sum_univ_three] using h)
  have hset : {v | v ∈ prefixCols g₀ (A + 1)} = insert p {v | v ∈ P} := by
    ext v
    simp [prefixCols_succ, P, p, or_comm]
  have hset' : {v | v ∈ prefixCols g₀ (A + 2)} = insert p' (insert p {v | v ∈ P}) := by
    ext v
    simp only [prefixCols_succ, List.append_assoc, List.mem_append, List.mem_singleton,
      Set.mem_ofPred_eq, Set.mem_insert_iff, P, p, p']
    tauto
  have hA0 : member (F 0) A = Submodule.span K {v | v ∈ P} := member_eq _ (by omega)
  have hA1 : member (F 0) (A + 1) = Submodule.span K (insert p {v | v ∈ P}) :=
    hset ▸ member_eq _ (by omega)
  have hA2 : member (F 0) (A + 2) = Submodule.span K (insert p' (insert p {v | v ∈ P})) :=
    hset' ▸ member_eq _ (by omega)
  have hsplit (x : Fin m → K) (hx : x ∈ member (F 0) (A + 2)) :
      ∃ w ∈ Submodule.span K {v | v ∈ P}, ∃ α β : K, x = w + (α • p + β • p') := by
    rw [hA2, Submodule.mem_span_insert] at hx
    obtain ⟨β, z, hz, rfl⟩ := hx
    obtain ⟨α, w, hw, rfl⟩ := Submodule.mem_span_insert.1 hz
    exact ⟨w, hw, α, β, by abel⟩
  have hp : p ∈ member (F 0) (A + 2) := hA2 ▸ Submodule.subset_span (by simp)
  have hp' : p' ∈ member (F 0) (A + 2) := hA2 ▸ Submodule.subset_span (by simp)
  have hle : Submodule.span K {v | v ∈ P} ≤ member (F 0) (A + 2) :=
    hA2 ▸ Submodule.span_mono fun v hv => by simp [hv]
  -- the area form in coordinates
  have hωe {w w' : Fin m → K} (hw : w ∈ Submodule.span K {v | v ∈ P})
      (hw' : w' ∈ Submodule.span K {v | v ∈ P}) (α β α' β' : K) :
      ω (w + (α • p + β • p')) (w' + (α' • p + β' • p')) = (α * β' - β * α') * ω p p' := by
    have e1 (y : Fin m → K) (hy : y ∈ member (F 0) (A + 2)) : ω w y = 0 := hω0 w (hA0 ▸ hw) y hy
    have e2 (y : Fin m → K) (hy : y ∈ member (F 0) (A + 2)) : ω y w' = 0 := by
      rw [← hω.neg_eq w' y, hω0 w' (hA0 ▸ hw') y hy, neg_zero]
    have e3 : ω p' p = -ω p p' := (hω.neg_eq p p').symm
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      e1 _ hp, e1 _ hp', e1 _ (hle hw'), e2 _ hp, e2 _ hp', e3, hω p, hω p']
    ring
  have hωp : ω p p' ≠ 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hω1
    obtain ⟨w, hw, α, β, rfl⟩ := hsplit x hx
    obtain ⟨w', hw', α', β', rfl⟩ := hsplit y hy
    rw [hωe hw hw'] at hxy
    exact right_ne_zero_of_mul hxy
  -- the linear forms that vanish on the sums of members of the other two flags
  have hform {j k : ℕ} (hjk : A + j + k + 1 = m) {w : Fin m → K}
      (hw : w ∈ Submodule.span K {v | v ∈ P}) {α β : K}
      (hx : w + (α • p + β • p') ∈ member (F 1) j ⊔ member (F 2) k)
      (hn : w + (α • p + β • p') ∉ member (F 0) A) :
      α * slot P (prefixCols g₁ j) (prefixCols g₂ k) p +
        β * slot P (prefixCols g₁ j) (prefixCols g₂ k) p' = 0 ∧ β ≠ 0 := by
    rw [member_eq _ (by omega), member_eq _ (by omega)] at hx
    have h := slot_eq_zero_of_mem_sup (P := P) (by simp [P]; omega) hx
    rw [slot_combination hP hw] at h
    refine ⟨h, fun hβ => hn ?_⟩
    have hD : slot P (prefixCols g₁ j) (prefixCols g₂ k) p ≠ 0 := by
      simpa [slot, prefixCols_succ, P, p] using Δ0 (A + 1) j k (by omega)
    rw [hβ, zero_mul, add_zero] at h
    rw [(mul_eq_zero.1 h).resolve_right hD, hβ, zero_smul, zero_smul, add_zero, add_zero, hA0]
    exact hw
  -- the three-term relations
  have hrel {j k : ℕ} (hjk : A + j + k + 2 = m) :
      slot P (prefixCols g₁ j) (prefixCols g₂ (k + 1)) p *
          slot P (prefixCols g₁ (j + 1)) (prefixCols g₂ k) p' -
        slot P (prefixCols g₁ j) (prefixCols g₂ (k + 1)) p' *
          slot P (prefixCols g₁ (j + 1)) (prefixCols g₂ k) p =
      -(wedgeMinor (fun i => flagFrame (F i)) ![A + 2, j, k] *
        wedgeMinor (fun i => flagFrame (F i)) ![A, j + 1, k + 1]) := by
    have hD := Δ0 (A + 2) j k (by omega)
    rw [Δ _ _ _ (by omega), Δ _ _ _ (by omega)]
    simp only [prefixCols_succ, List.append_assoc, List.cons_append, List.nil_append] at hD ⊢
    have := slot_mul_slot_sub (P := P) (B := prefixCols g₁ j) (C := prefixCols g₂ k)
      (by simp [P]; omega) (q := colVec g₁ j) (r := colVec g₂ k) hD
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
  have hval {j k : ℕ} (hjk : A + j + k + 1 = m) :
      slot P (prefixCols g₁ j) (prefixCols g₂ k) p =
        wedgeMinor (fun i => flagFrame (F i)) ![A + 1, j, k] := by
    rw [Δ _ _ _ (by omega)]
    simp [slot, prefixCols_succ, P, p]
  obtain ⟨α₀, w₀, hw₀, hl₀⟩ := Submodule.mem_span_insert.1 (hA1 ▸ h0)
  obtain ⟨w₁, hw₁, α₁, β₁, hl₁⟩ := hsplit _ (hl 1).1
  obtain ⟨w₂, hw₂, α₂, β₂, hl₂⟩ := hsplit _ (hl 2).1
  obtain ⟨w₃, hw₃, α₃, β₃, hl₃⟩ := hsplit _ (hl 3).1
  have hα₀ : α₀ ≠ 0 := fun h => (hl 0).2 (by rwa [hl₀, h, zero_smul, zero_add, hA0])
  replace hl₀ : l 0 = w₀ + (α₀ • p + (0 : K) • p') := by rw [hl₀, zero_smul, add_zero, add_comm]
  obtain ⟨r₁, hβ₁⟩ := hform (by omega) hw₁ (hl₁ ▸ h1) (hl₁ ▸ (hl 1).2)
  obtain ⟨r₂, hβ₂⟩ := hform (by omega) hw₂ (hl₂ ▸ h2) (hl₂ ▸ (hl 2).2)
  obtain ⟨r₃, hβ₃⟩ := hform (by omega) hw₃ (hl₃ ▸ h3) (hl₃ ▸ (hl 3).2)
  have r₁₂ := hrel (j := b) (k := c + 1) (by omega)
  have r₂₃ := hrel (j := b + 1) (k := c) (by omega)
  have hvert : vertexCoordinate F a =
      wedgeMinor (fun i => flagFrame (F i)) ![A, b + 2, c + 1] *
        wedgeMinor (fun i => flagFrame (F i)) ![A + 1, b, c + 2] *
        wedgeMinor (fun i => flagFrame (F i)) ![A + 2, b + 1, c] /
      (wedgeMinor (fun i => flagFrame (F i)) ![A + 2, b, c + 1] *
        wedgeMinor (fun i => flagFrame (F i)) ![A + 1, b + 2, c] *
        wedgeMinor (fun i => flagFrame (F i)) ![A, b + 1, c + 2]) := by
    unfold vertexCoordinate vertexXRatio
    congr! 4 <;> funext i <;> fin_cases i <;> simp [hA, hb, hc]
  have hne {i j k : ℕ} (h : i + j + k = m) :
      wedgeMinor (fun i => flagFrame (F i)) ![i, j, k] ≠ 0 := Δ i j k h ▸ Δ0 i j k h
  rw [hval (by omega)] at r₁ r₂ r₃
  rw [hval (by omega), hval (by omega)] at r₁₂ r₂₃
  rw [hvert, hl₀, hl₁, hl₂, hl₃, hωe hw₀ hw₁, hωe hw₂ hw₃, hωe hw₀ hw₃, hωe hw₁ hw₂, zero_mul,
    zero_mul, sub_zero, sub_zero]
  have n₁ := hne (i := A + 1) (j := b) (k := c + 2) (by omega)
  have n₂ := hne (i := A + 1) (j := b + 1) (k := c + 1) (by omega)
  have n₃ := hne (i := A + 1) (j := b + 2) (k := c) (by omega)
  have n₄ := hne (i := A + 2) (j := b) (k := c + 1) (by omega)
  have n₅ := hne (i := A) (j := b + 1) (k := c + 2) (by omega)
  generalize wedgeMinor (fun i => flagFrame (F i)) ![A + 1, b, c + 2] = D₁ at *
  generalize wedgeMinor (fun i => flagFrame (F i)) ![A + 1, b + 1, c + 1] = D₂ at *
  generalize wedgeMinor (fun i => flagFrame (F i)) ![A + 1, b + 2, c] = D₃ at *
  generalize wedgeMinor (fun i => flagFrame (F i)) ![A + 2, b, c + 1] = N₁ at *
  generalize wedgeMinor (fun i => flagFrame (F i)) ![A, b + 1, c + 2] = N₂ at *
  generalize wedgeMinor (fun i => flagFrame (F i)) ![A + 2, b + 1, c] = N₃ at *
  generalize wedgeMinor (fun i => flagFrame (F i)) ![A, b + 2, c + 1] = N₄ at *
  have k₁₂ : (α₁ * β₂ - β₁ * α₂) * (D₁ * D₂) = -(β₁ * β₂ * (N₁ * N₂)) := by
    linear_combination β₂ * D₂ * r₁ - β₁ * D₁ * r₂ + β₁ * β₂ * r₁₂
  have k₂₃ : (α₂ * β₃ - β₂ * α₃) * (D₂ * D₃) = -(β₂ * β₃ * (N₃ * N₄)) := by
    linear_combination β₃ * D₃ * r₂ - β₂ * D₂ * r₃ + β₂ * β₃ * r₂₃
  have hk : α₁ * β₂ - β₁ * α₂ ≠ 0 := fun h => by
    rw [h, zero_mul, zero_eq_neg] at k₁₂
    exact mul_ne_zero (mul_ne_zero hβ₁ hβ₂) (mul_ne_zero n₄ n₅) k₁₂
  rw [div_eq_div_iff (by positivity) (by positivity)]
  refine mul_left_cancel₀ n₂ ?_
  linear_combination N₃ * N₄ * α₀ * β₃ * ω p p' ^ 2 * k₁₂ -
    α₀ * β₁ * ω p p' ^ 2 * N₁ * N₂ * k₂₃

/-- The coordinate `i` of a vector in the frame of a flag. -/
def coord (F : Flag K m) (i : Fin m) : (Fin m → K) →ₗ[K] K :=
  LinearMap.proj i ∘ₗ Matrix.mulVecLin (Quotient.out F : GL (Fin m) K)⁻¹.1

/-- The coordinates of the vectors of the frame. -/
theorem coord_flagFrame (F : Flag K m) (i j : Fin m) :
    coord F i (flagFrame F j) = if i = j then 1 else 0 := by
  let g : GL (Fin m) K := Quotient.out F
  have h : (g⁻¹.1 * g.1) i j = (1 : Matrix (Fin m) (Fin m) K) i j := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-- The coordinates from `a` on vanish on the member of dimension `a`. -/
theorem coord_eq_zero (F : Flag K m) {a : ℕ} {i : Fin m} (h : a ≤ i) {x : Fin m → K}
    (hx : x ∈ member F a) : coord F i x = 0 := by
  have hle : member F a ≤ LinearMap.ker (coord F i) := Submodule.span_le.2 <| by
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, coord_flagFrame, if_neg]
    rintro rfl
    omega
  exact hle hx

/-- The area form exists: there is an alternating form on the plane `F_{a+1} / F_{a-1}`. -/
theorem exists_areaForm (F : Flag K m) {a : ℕ} (ha : a ≠ 0) (h : a < m) :
    ∃ ω : LinearMap.BilinForm K (Fin m → K), ω.IsAlt ∧
      (∀ x ∈ member F (a - 1), ∀ y ∈ member F (a + 1), ω x y = 0) ∧
      ∃ x ∈ member F (a + 1), ∃ y ∈ member F (a + 1), ω x y ≠ 0 := by
  let i : Fin m := ⟨a - 1, by omega⟩
  let j : Fin m := ⟨a, h⟩
  have hij : i ≠ j := fun e => by
    have := congrArg Fin.val e
    simp only [i, j] at this
    omega
  refine ⟨LinearMap.BilinForm.linMulLin (coord F i) (coord F j) -
    LinearMap.BilinForm.linMulLin (coord F j) (coord F i), fun x => ?_, fun x hx y _ => ?_,
    flagFrame F i, Submodule.subset_span ⟨i, by simp only [i]; omega, rfl⟩,
    flagFrame F j, Submodule.subset_span ⟨j, by simp [j], rfl⟩, ?_⟩
  · simp [mul_comm]
  · simp [coord_eq_zero F (i := i) le_rfl hx, coord_eq_zero F (i := j) (Nat.sub_le a 1) hx]
  · simp [coord_flagFrame, hij, hij.symm]

/-- The lines of the cross-ratio exist: for `a + j + k = m` the plane `F_{a+1} / F_{a-1}` contains
a nonzero vector of `G_j ⊕ H_k`. -/
theorem exists_line {F : Fin 3 → Flag K m} (hF : IsGenericTriple F) {a j k : ℕ}
    (h : a + j + k = m) (ha : a < m) :
    ∃ x ∈ member (F 0) (a + 1), x ∉ member (F 0) (a - 1) ∧
      x ∈ member (F 1) j ⊔ member (F 2) k := by
  set g₀ := (Quotient.out (F 0) : GL (Fin m) K).1
  set g₁ := (Quotient.out (F 1) : GL (Fin m) K).1
  set g₂ := (Quotient.out (F 2) : GL (Fin m) K).1
  have hdet : (rowsMatrix (prefixCols g₀ a ++ (prefixCols g₁ j ++ prefixCols g₂ k))).det ≠ 0 := by
    have := hF ![a, j, k] (by simpa [Fin.sum_univ_three] using h)
    rwa [wedgeMinor_flagFrame F _ h] at this
  have htop : member (F 0) a ⊔ (member (F 1) j ⊔ member (F 2) k) = ⊤ := by
    have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
    rw [eq_top_iff, ← hli.span_eq_top_of_card_eq_finrank' (by simp), Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have hr : rowsMatrix (prefixCols g₀ a ++ (prefixCols g₁ j ++ prefixCols g₂ k)) r ∈
        prefixCols g₀ a ++ (prefixCols g₁ j ++ prefixCols g₂ k) := by
      change List.getD _ _ _ ∈ _
      have hl : (r : ℕ) < (prefixCols g₀ a ++ (prefixCols g₁ j ++ prefixCols g₂ k)).length := by
        simp
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      exact List.getElem_mem hl
    rw [member_eq _ (by omega), member_eq _ (by omega), member_eq _ (by omega)]
    rcases List.mem_append.1 hr with hr | hr
    · exact Submodule.mem_sup_left (Submodule.subset_span hr)
    · refine Submodule.mem_sup_right ?_
      rcases List.mem_append.1 hr with hr | hr
      · exact Submodule.mem_sup_left (Submodule.subset_span hr)
      · exact Submodule.mem_sup_right (Submodule.subset_span hr)
  obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.1
    (htop ▸ Submodule.mem_top : flagFrame (F 0) ⟨a, ha⟩ ∈ _)
  have hmono {b c : ℕ} (hbc : b ≤ c) : member (F 0) b ≤ member (F 0) c :=
    Submodule.span_mono fun v ⟨i, hi, hv⟩ => ⟨i, hi.trans_le hbc, hv⟩
  have hy' : y = flagFrame (F 0) ⟨a, ha⟩ - z := eq_sub_of_add_eq' hzy
  refine ⟨y, ?_, fun hy0 => ?_, hy⟩
  · rw [hy']
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨a, ha⟩, Nat.lt_succ_self a, rfl⟩)
      (hmono (Nat.le_succ a) hz)
  · have h1 := coord_eq_zero (F 0) (i := ⟨a, ha⟩) le_rfl hz
    have h2 := coord_eq_zero (F 0) (i := ⟨a, ha⟩) (Nat.sub_le a 1) hy0
    rw [hy', map_sub, h1, coord_flagFrame, if_pos rfl, sub_zero] at h2
    exact one_ne_zero h2

/-- Flags in generic position have such vectors and such an area form. -/
theorem exists_isQuadruple {F : Fin 3 → Flag K m} (hF : IsGenericTriple F) {a : Fin 3 → ℕ}
    (ha : ∑ i, a i = m) (hpos : ∀ i, a i ≠ 0) : ∃ l ω, IsQuadruple F a l ω := by
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have hm : a 0 < m := by
    rw [Fin.sum_univ_three] at ha
    omega
  rw [Fin.sum_univ_three] at ha
  obtain ⟨ω, hω, hω0, hω1⟩ := exists_areaForm (F 0) h0 hm
  obtain ⟨x₁, hx₁, hx₁', hx₁''⟩ := exists_line hF (a := a 0) (j := a 1 - 1) (k := a 2 + 1)
    (by omega) hm
  obtain ⟨x₂, hx₂, hx₂', hx₂''⟩ := exists_line hF ha hm
  obtain ⟨x₃, hx₃, hx₃', hx₃''⟩ := exists_line hF (a := a 0) (j := a 1 + 1) (k := a 2 - 1)
    (by omega) hm
  let i : Fin m := ⟨a 0 - 1, by omega⟩
  have hi (b : ℕ) (hb : a 0 ≤ b) : flagFrame (F 0) i ∈ member (F 0) b :=
    Submodule.subset_span ⟨i, by simp only [i]; omega, rfl⟩
  have hi' : flagFrame (F 0) i ∉ member (F 0) (a 0 - 1) := fun h => by
    have := coord_eq_zero (F 0) (i := i) le_rfl h
    rw [coord_flagFrame, if_pos rfl] at this
    exact one_ne_zero this
  refine ⟨![flagFrame (F 0) i, x₁, x₂, x₃], ω, fun j => ?_, hi _ le_rfl, hx₁'', hx₂'', hx₃'', hω,
    hω0, hω1⟩
  fin_cases j
  exacts [⟨hi _ (Nat.le_succ _), hi'⟩, ⟨hx₁, hx₁'⟩, ⟨hx₂, hx₂'⟩, ⟨hx₃, hx₃'⟩]

/-- The coordinates of a framed local system at the vertices inside a triangle are cross-ratios of
lines: there are flags `G` at the corners, in generic position, such that the coordinate at the
vertex with the weights `a` is the cross-ratio of the four lines of `IsQuadruple`. -/
theorem exists_innerCoordinate_eq {M : Type*} [TopologicalSpace M] {P : Finset M} {Φ E : Type*}
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) Φ E} {L : FramedLocalSystem K m P}
    {x : Cluster.InnerVertex T.side m → K} (h : HasInnerCoordinates T L x) (f : Φ) :
    ∃ G : Fin 3 → Flag K m, (∀ i, IsCornerFlag T L f i triangleCentre (G i)) ∧
      IsGenericTriple G ∧
      ∀ (v : Cluster.InnerVertex T.side m) (p : Cluster.TriangleVertex m) l ω,
        v.1 = Quot.mk _ (f, p) → (∀ i, Cluster.faceWeight p i ≠ 0) →
          IsQuadruple G (Cluster.faceWeight p) l ω →
            x v = ω (l 0) (l 1) * ω (l 2) (l 3) / (ω (l 0) (l 3) * ω (l 1) (l 2)) := by
  obtain ⟨G, hG, hgen, hx⟩ := h.1 f
  refine ⟨G, hG, hgen, fun v p l ω hv hp hq => ?_⟩
  have hsum : ∑ i, Cluster.faceWeight p i = m := by
    have := p.valid.1
    simp only [Cluster.faceWeight, Fin.sum_univ_three, Matrix.cons_val]
    omega
  rw [hx v p hv hp, vertexCoordinate_eq hgen hsum hp hq]

end Checks.VertexCrossRatio

end
