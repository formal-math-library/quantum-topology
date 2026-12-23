import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequence
import Canon.Lemmas.InstantonFloer.CountedCube
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.Group.Int.Even
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for the cube of resolutions complex
-/

namespace InstantonFloer.CubeComplexSanity

open DirectSum

/-- The sign function written with `InstantonFloer.l1Norm`, the norm used by the cube. -/
theorem signFunction_eq_l1Norm {N : ℕ} (v u : Fin N → ℤ) :
    signFunction v u = l1Norm (v - u) * (l1Norm (v - u) - 1) / 2 + ∑ i, v i := by
  simp [signFunction, l1Norm]

section General

variable {N : ℕ} (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] (m : ∀ v u, Cc v →+ Cc u)

/-- The unit cube in `ℤ^N` has `2^N` corners. -/
theorem card_Icc_zero_one : (Finset.Icc (0 : Fin N → ℤ) 1).card = 2 ^ N := by
  rw [Pi.card_Icc]
  simp

/-- With a copy of `ℤ` at every corner, the chain group of the cube of resolutions is free of
rank `2^N`: each corner of the unit cube contributes one summand. -/
theorem finrank_fullCubeComplexGroup :
    Module.finrank ℤ (FullCubeComplexGroup fun _ : Fin N → ℤ => ℤ) = 2 ^ N := by
  rw [Module.finrank_directSum]
  simp [card_Icc_zero_one]

/-- With `ℤ/2` at both corners, the chain group of the one-dimensional cube has four elements:
a bare count, which sees only the index set `{0, 1}` of the direct sum. -/
theorem card_fullCubeComplexGroup_one :
    Nat.card (FullCubeComplexGroup fun _ : Fin 1 → ℤ => ZMod 2) = 4 := by
  have e : Nat.card (FullCubeComplexGroup fun _ : Fin 1 → ℤ => ZMod 2) =
      Nat.card (Finset.Icc (0 : Fin 1 → ℤ) 1 → ZMod 2) :=
    Nat.card_congr DFinsupp.equivFunOnFintype
  rw [e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
    Pi.card_Icc]
  simp

/-- The components of the image of a generator: the summand of the corner `v` is sent into the
summand of `u` by `(-1)^{s(v,u)} m_{vu}` when `u ≤ v`, and by zero otherwise. -/
theorem fullCubeDifferential_of_apply (v u : Finset.Icc (0 : Fin N → ℤ) 1) (x : Cc v) :
    fullCubeDifferential Cc m (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => Cc w) v x) u =
      if ∀ i, u.1 i ≤ v.1 i then ((signFunction v.1 u.1).negOnePow : ℤ) • m v u x else 0 :=
  cubeComplexMap_of_apply Cc (signAdjustedCubeMap m) v u x

/-- The differential is lower triangular: the summand of `v` is sent to zero in every summand
whose corner is not below `v`. -/
theorem fullCubeDifferential_of_apply_of_not_le (v u : Finset.Icc (0 : Fin N → ℤ) 1) (x : Cc v)
    (h : ¬ ∀ i, u.1 i ≤ v.1 i) :
    fullCubeDifferential Cc m (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => Cc w) v x) u = 0 := by
  rw [fullCubeDifferential_of_apply, if_neg h]

/-- The diagonal piece at the corner `v` is `(-1)^{|v|} m_{vv}`. -/
theorem fullCubeDifferential_of_apply_self (v : Finset.Icc (0 : Fin N → ℤ) 1) (x : Cc v) :
    fullCubeDifferential Cc m (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => Cc w) v x) v =
      ((∑ i, v.1 i).negOnePow : ℤ) • m v v x := by
  rw [fullCubeDifferential_of_apply, if_pos fun _ => le_rfl]
  simp [signFunction]

/-- `F ∘ F = 0` exactly when, for all corners `u` and `v`, the composites `f_{wu} ∘ f_{vw}` over
the corners `u ≤ w ≤ v` add up to zero: the relations that make `(C, F)` a complex. -/
theorem fullCubeDifferential_comp_self_eq_zero_iff :
    (fullCubeDifferential Cc m).comp (fullCubeDifferential Cc m) = 0 ↔
      ∀ (v u : Finset.Icc (0 : Fin N → ℤ) 1) (x : Cc v),
        ∑ w ∈ Finset.univ.filter (fun w : Finset.Icc (0 : Fin N → ℤ) 1 =>
            (∀ i, w.1 i ≤ v.1 i) ∧ ∀ i, u.1 i ≤ w.1 i),
          signAdjustedCubeMap m w u (signAdjustedCubeMap m v w x) = 0 :=
  cubeComplexMap_comp_self_eq_zero_iff Cc (signAdjustedCubeMap m)

end General

section One

variable (Cc : (Fin 1 → ℤ) → Type) [∀ w, AddCommGroup (Cc w)] (m : ∀ v u, Cc v →+ Cc u)

/-- The signs for `N = 1`: `s(1,1) = 1`, `s(1,0) = 1` and `s(0,0) = 0`. -/
theorem signFunction_one :
    signFunction (1 : Fin 1 → ℤ) 1 = 1 ∧ signFunction (1 : Fin 1 → ℤ) 0 = 1 ∧
      signFunction (0 : Fin 1 → ℤ) 0 = 0 := by
  simp [signFunction]

/-- The pieces for `N = 1`: `f₁₁ = -m₁₁`, `f₁₀ = -m₁₀` and `f₀₀ = m₀₀`. -/
theorem signAdjustedCubeMap_one :
    signAdjustedCubeMap m 1 1 = -m 1 1 ∧ signAdjustedCubeMap m 1 0 = -m 1 0 ∧
      signAdjustedCubeMap m 0 0 = m 0 0 := by
  simp [signAdjustedCubeMap, signFunction_one]

/-- For `N = 1` the differential sends `x ∈ C₁` to `-m₁₁ x ∈ C₁` plus `-m₁₀ x ∈ C₀`. -/
theorem fullCubeDifferential_of_corner1 (x : Cc 1) :
    fullCubeDifferential Cc m (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner1 x) =
      of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner1 (-m 1 1 x) +
        of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 (-m 1 0 x) := by
  have h := cubeComplexMap_of_corner1 Cc (signAdjustedCubeMap m) x
  rw [(signAdjustedCubeMap_one Cc m).1, (signAdjustedCubeMap_one Cc m).2.1] at h
  exact h

/-- For `N = 1` the differential sends `x ∈ C₀` to `m₀₀ x ∈ C₀`. -/
theorem fullCubeDifferential_of_corner0 (x : Cc 0) :
    fullCubeDifferential Cc m (of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 x) =
      of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => Cc w) corner0 (m 0 0 x) := by
  have h := cubeComplexMap_of_corner0 Cc (signAdjustedCubeMap m) x
  rw [(signAdjustedCubeMap_one Cc m).2.2] at h
  exact h

/-- For `N = 1` the cube complex is the mapping cone of `m₁₀`: `F ∘ F = 0` exactly when `m₁₁`
and `m₀₀` are differentials and `m₁₀` is a chain map between them. -/
theorem fullCubeDifferential_comp_self_one_iff :
    (fullCubeDifferential Cc m).comp (fullCubeDifferential Cc m) = 0 ↔
      (m 1 1).comp (m 1 1) = 0 ∧ (m 0 0).comp (m 0 0) = 0 ∧
        (m 1 0).comp (m 1 1) = (m 0 0).comp (m 1 0) := by
  refine (cubeComplexMap_comp_self_one_iff Cc (signAdjustedCubeMap m)).trans ?_
  rw [(signAdjustedCubeMap_one Cc m).1, (signAdjustedCubeMap_one Cc m).2.1,
    (signAdjustedCubeMap_one Cc m).2.2]
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · rw [show (-m 1 1).comp (-m 1 1) = (m 1 1).comp (m 1 1) from
      AddMonoidHom.ext fun x => by simp]
  · rw [show (-m 1 0).comp (-m 1 1) + (m 0 0).comp (-m 1 0) =
        (m 1 0).comp (m 1 1) - (m 0 0).comp (m 1 0) from
      AddMonoidHom.ext fun x => by simp [sub_eq_add_neg], sub_eq_zero]

end One

section Examples

/-- The map `(a, b) ↦ (b, 0)` of `ℤ × ℤ`, a differential: its square is zero. -/
def shift : ℤ × ℤ →+ ℤ × ℤ where
  toFun p := (p.2, 0)
  map_zero' := rfl
  map_add' p q := by simp

/-- The maps over the unit interval with `shift` at both corners and the identity along the
edge. -/
def shiftMaps (v u : Fin 1 → ℤ) : ℤ × ℤ →+ ℤ × ℤ :=
  if v = u then shift else AddMonoidHom.id _

/-- A cube of resolutions for `N = 1`: two copies of the complex `(ℤ × ℤ, shift)` joined by the
identity chain map. Its differential squares to zero. -/
theorem fullCubeDifferential_shiftMaps_comp_self :
    (fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ × ℤ) shiftMaps).comp
      (fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ × ℤ) shiftMaps) = 0 := by
  have h10 : (1 : Fin 1 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  rw [fullCubeDifferential_comp_self_one_iff]
  simp only [shiftMaps, if_true, if_neg h10]
  refine ⟨AddMonoidHom.ext fun p => rfl, AddMonoidHom.ext fun p => rfl, rfl⟩

/-- The differential of that complex is not zero: it sends `(0, 1)` at the corner `0` to
`(1, 0)`. -/
theorem fullCubeDifferential_shiftMaps_ne_zero :
    fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ × ℤ) shiftMaps ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h
    (of (fun _ : Finset.Icc (0 : Fin 1 → ℤ) 1 => ℤ × ℤ) corner0 ((0, 1) : ℤ × ℤ))
  rw [fullCubeDifferential_of_corner0] at h1
  have h2 := congrArg (fun y : FullCubeComplexGroup fun _ : Fin 1 → ℤ => ℤ × ℤ =>
    (y corner0).1) h1
  simp [shiftMaps, shift, of_eq_same] at h2

/-- Not every family of maps gives a complex: with the identity of `ℤ` for every pair of
corners, `F ∘ F` is not zero. -/
theorem fullCubeDifferential_id_comp_self_ne_zero :
    (fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ) fun _ _ => AddMonoidHom.id ℤ).comp
      (fullCubeDifferential (fun _ : Fin 1 → ℤ => ℤ) fun _ _ => AddMonoidHom.id ℤ) ≠ 0 := by
  rw [Ne, fullCubeDifferential_comp_self_one_iff]
  rintro ⟨h, -⟩
  simpa using DFunLike.congr_fun h (1 : ℤ)

/-- The signs for `N = 2`: out of the corner `(1,1)` the signs are `s = 2` for the diagonal
piece and for the two edges and `s = 3` for the face; the edges into `(0,0)` have `s = 1`. -/
theorem signFunction_two :
    signFunction ![1, 1] ![1, 1] = 2 ∧ signFunction ![1, 1] ![1, 0] = 2 ∧
      signFunction ![1, 1] ![0, 1] = 2 ∧ signFunction ![1, 1] ![0, 0] = 3 ∧
        signFunction ![1, 0] ![0, 0] = 1 ∧ signFunction ![0, 1] ![0, 0] = 1 ∧
          signFunction ![0, 0] ![0, 0] = 0 := by
  simp [signFunction, Fin.sum_univ_two]

/-- For `N = 2` the edge maps out of `(1,1)` keep their sign and the face map changes it. -/
theorem signAdjustedCubeMap_two (Cc : (Fin 2 → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (m : ∀ v u, Cc v →+ Cc u) :
    signAdjustedCubeMap m ![1, 1] ![1, 0] = m ![1, 1] ![1, 0] ∧
      signAdjustedCubeMap m ![1, 1] ![0, 1] = m ![1, 1] ![0, 1] ∧
        signAdjustedCubeMap m ![1, 1] ![0, 0] = -m ![1, 1] ![0, 0] := by
  have e2 : Int.negOnePow 2 = 1 := Int.negOnePow_even 2 (by decide)
  have e3 : Int.negOnePow 3 = -1 := Int.negOnePow_odd 3 (by decide)
  simp [signAdjustedCubeMap, signFunction_two, e2, e3]

end Examples

section SignAdjusted

variable {N : ℕ} {Cc : (Fin N → ℤ) → Type} [∀ w, AddCommGroup (Cc w)] (m : ∀ v u, Cc v →+ Cc u)

/-- The source's note on the case `v = u`: the diagonal piece is `f_vv = (-1)^{∑ v_i} m_vv`,
the differential of `C_v` up to the sign of the corner. -/
theorem signAdjustedCubeMap_self (v : Fin N → ℤ) :
    signAdjustedCubeMap m v v = ((∑ i, v i).negOnePow : ℤ) • m v v := by
  simp [signAdjustedCubeMap, signFunction]

/-- Along an edge of the cube, where `|v - u|₁ = 1`, the sign is that of the upper corner:
`f_vu = (-1)^{∑ v_i} m_vu`. -/
theorem signAdjustedCubeMap_of_l1Norm_eq_one (v u : Fin N → ℤ) (h : l1Norm (v - u) = 1) :
    signAdjustedCubeMap m v u = ((∑ i, v i).negOnePow : ℤ) • m v u := by
  simp [signAdjustedCubeMap, signFunction_eq_l1Norm, h]

/-- Across a square face, where `|v - u|₁ = 2`, the sign is opposite to that of the upper
corner: `f_vu = -(-1)^{∑ v_i} m_vu`. -/
theorem signAdjustedCubeMap_of_l1Norm_eq_two (v u : Fin N → ℤ) (h : l1Norm (v - u) = 2) :
    signAdjustedCubeMap m v u = -(((∑ i, v i).negOnePow : ℤ) • m v u) := by
  have h1 : signFunction v u = 1 + ∑ i, v i := by simp [signFunction_eq_l1Norm, h]
  rw [signAdjustedCubeMap, h1, Int.negOnePow_add, Int.negOnePow_one]
  simp

/-- Each piece is `m_vu` or `-m_vu`: the adjustment changes nothing but a sign. -/
theorem signAdjustedCubeMap_eq_or (v u : Fin N → ℤ) :
    signAdjustedCubeMap m v u = m v u ∨ signAdjustedCubeMap m v u = -m v u := by
  rcases Int.even_or_odd (signFunction v u) with h | h
  · left
    simp [signAdjustedCubeMap, Int.negOnePow_even _ h]
  · right
    simp [signAdjustedCubeMap, Int.negOnePow_odd _ h]

/-- Adjusting the signs twice gives the maps back. -/
theorem signAdjustedCubeMap_signAdjustedCubeMap (v u : Fin N → ℤ) :
    signAdjustedCubeMap (signAdjustedCubeMap m) v u = m v u := by
  rcases Int.even_or_odd (signFunction v u) with h | h
  · simp [signAdjustedCubeMap, Int.negOnePow_even _ h]
  · simp [signAdjustedCubeMap, Int.negOnePow_odd _ h]

/-- The adjustment is additive in the family of maps. -/
theorem signAdjustedCubeMap_add (m' : ∀ v u, Cc v →+ Cc u) (v u : Fin N → ℤ) :
    signAdjustedCubeMap (fun v u => m v u + m' v u) v u =
      signAdjustedCubeMap m v u + signAdjustedCubeMap m' v u := by
  simp [signAdjustedCubeMap]

/-- Twice the first term of the sign function is `|v - u|₁ (|v - u|₁ - 1)`. -/
theorem two_mul_signFunction_sub (v u : Fin N → ℤ) :
    2 * (signFunction v u - ∑ i, v i) = l1Norm (v - u) * (l1Norm (v - u) - 1) := by
  rw [signFunction_eq_l1Norm, add_sub_cancel_right]
  exact Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd

/-- For `u ≤ v` the `ℓ¹`-norm of `v - u` is the difference of the coordinate sums. -/
theorem l1Norm_sub_eq (v u : Fin N → ℤ) (h : u ≤ v) :
    l1Norm (v - u) = ∑ i, v i - ∑ i, u i := by
  rw [l1Norm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr (h i))

/-- The signs of a composite.  For `u ≤ v ≤ w` the composite `f_vu ∘ f_wv` is `m_vu ∘ m_wv` with
the sign `(-1)^{|v - u|₁ (|w - v|₁ - 1) + 1}` of Lemma 6.5 of the source, times a sign that
depends on `w` and `u` only. -/
theorem signAdjustedCubeMap_comp (w v u : Fin N → ℤ) (hvw : v ≤ w) (huv : u ≤ v) :
    (signAdjustedCubeMap m v u).comp (signAdjustedCubeMap m w v) =
      ((signFunction w u + ∑ i, w i + l1Norm (w - u) + 1).negOnePow : ℤ) •
        ((l1Norm (v - u) * (l1Norm (w - v) - 1) + 1).negOnePow : ℤ) •
          (m v u).comp (m w v) := by
  have key : Even (signFunction v u + signFunction w v -
      (signFunction w u + ∑ i, w i + l1Norm (w - u) + 1 +
        (l1Norm (v - u) * (l1Norm (w - v) - 1) + 1))) := by
    have h1 := two_mul_signFunction_sub v u
    have h2 := two_mul_signFunction_sub w v
    have h3 := two_mul_signFunction_sub w u
    have e1 := l1Norm_sub_eq v u huv
    have e2 := l1Norm_sub_eq w v hvw
    have e3 := l1Norm_sub_eq w u (huv.trans hvw)
    have e4 : l1Norm (w - u) = l1Norm (v - u) + l1Norm (w - v) := by rw [e1, e2, e3]; ring
    rw [e4] at h3
    refine ⟨-(l1Norm (w - v)) - l1Norm (v - u) * l1Norm (w - v) - 1, ?_⟩
    have h4 : 2 * (signFunction v u + signFunction w v -
        (signFunction w u + ∑ i, w i + l1Norm (w - u) + 1 +
          (l1Norm (v - u) * (l1Norm (w - v) - 1) + 1))) =
        2 * (-(l1Norm (w - v)) - l1Norm (v - u) * l1Norm (w - v) - 1 +
          (-(l1Norm (w - v)) - l1Norm (v - u) * l1Norm (w - v) - 1)) := by
      rw [e4]
      linear_combination h1 + h2 - h3 + 2 * e2
    exact mul_left_cancel₀ two_ne_zero h4
  have hs : ((signFunction v u).negOnePow : ℤ) * ((signFunction w v).negOnePow : ℤ) =
      ((signFunction w u + ∑ i, w i + l1Norm (w - u) + 1).negOnePow : ℤ) *
        ((l1Norm (v - u) * (l1Norm (w - v) - 1) + 1).negOnePow : ℤ) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    exact congrArg Units.val ((Int.negOnePow_eq_iff _ _).mpr key)
  ext x
  simp only [signAdjustedCubeMap, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, map_zsmul,
    smul_smul]
  rw [← hs, mul_comm]

/-- Lemma 6.5 of the source in the form of its Proposition 6.7: for `u ≤ w`, the sum of the
composites `f_vu ∘ f_wv` over the corners `u ≤ v ≤ w` vanishes exactly when the sum of the
`m_vu ∘ m_wv` with the signs `(-1)^{|v - u|₁ (|w - v|₁ - 1) + 1}` does.  The sign function is
made for this: it removes the signs from the relations among the maps. -/
theorem sum_signAdjustedCubeMap_comp_eq_zero_iff (w u : Fin N → ℤ) :
    ∑ v ∈ Finset.Icc u w, (signAdjustedCubeMap m v u).comp (signAdjustedCubeMap m w v) = 0 ↔
      ∑ v ∈ Finset.Icc u w, ((l1Norm (v - u) * (l1Norm (w - v) - 1) + 1).negOnePow : ℤ) •
        (m v u).comp (m w v) = 0 := by
  have h : ∑ v ∈ Finset.Icc u w, (signAdjustedCubeMap m v u).comp (signAdjustedCubeMap m w v) =
      (signFunction w u + ∑ i, w i + l1Norm (w - u) + 1).negOnePow •
        ∑ v ∈ Finset.Icc u w, ((l1Norm (v - u) * (l1Norm (w - v) - 1) + 1).negOnePow : ℤ) •
          (m v u).comp (m w v) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_Icc] at hv
    rw [signAdjustedCubeMap_comp m w v u hv.2 hv.1, Units.smul_def]
  rw [h, smul_eq_zero_iff_eq]

end SignAdjusted

section Square

/-- The corners of the unit square. -/
theorem Icc_square : Finset.Icc (![0, 0] : Fin 2 → ℤ) ![1, 1] =
    {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
  decide

/-- The relation for a square, `N = 2`, from the top corner `(1,1)` to the bottom corner
`(0,0)`: the sum of the four composites `f_vu ∘ f_wv` is, up to one overall sign, the sum of the
two ways around the square and of the two composites of the face map `m_{(1,1)(0,0)}` with the
diagonal maps.  So it vanishes exactly when the two ways around the square anticommute up to the
homotopy `m_{(1,1)(0,0)}`. -/
theorem sum_signAdjustedCubeMap_comp_square (Cc : (Fin 2 → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]
    (m : ∀ v u, Cc v →+ Cc u) :
    ∑ v ∈ Finset.Icc (![0, 0] : Fin 2 → ℤ) ![1, 1],
        (signAdjustedCubeMap m v ![0, 0]).comp (signAdjustedCubeMap m ![1, 1] v) =
      -((m ![1, 0] ![0, 0]).comp (m ![1, 1] ![1, 0]) +
        (m ![0, 1] ![0, 0]).comp (m ![1, 1] ![0, 1]) +
        (m ![1, 1] ![0, 0]).comp (m ![1, 1] ![1, 1]) +
        (m ![0, 0] ![0, 0]).comp (m ![1, 1] ![0, 0])) := by
  have e2 : Int.negOnePow 2 = 1 := Int.negOnePow_even 2 (by decide)
  have e3 : Int.negOnePow 3 = -1 := Int.negOnePow_odd 3 (by decide)
  have s1 : signFunction (![1, 1] : Fin 2 → ℤ) ![1, 1] = 2 := by decide
  have s2 : signFunction (![1, 1] : Fin 2 → ℤ) ![1, 0] = 2 := by decide
  have s3 : signFunction (![1, 1] : Fin 2 → ℤ) ![0, 1] = 2 := by decide
  have s4 : signFunction (![1, 1] : Fin 2 → ℤ) ![0, 0] = 3 := by decide
  have s5 : signFunction (![1, 0] : Fin 2 → ℤ) ![0, 0] = 1 := by decide
  have s6 : signFunction (![0, 1] : Fin 2 → ℤ) ![0, 0] = 1 := by decide
  have s7 : signFunction (![0, 0] : Fin 2 → ℤ) ![0, 0] = 0 := by decide
  have n1 : (![0, 0] : Fin 2 → ℤ) ≠ ![1, 0] := by decide
  have n2 : (![0, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by decide
  have n3 : (![0, 0] : Fin 2 → ℤ) ≠ ![1, 1] := by decide
  have n4 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1] := by decide
  have n5 : (![1, 0] : Fin 2 → ℤ) ≠ ![1, 1] := by decide
  have n6 : (![0, 1] : Fin 2 → ℤ) ≠ ![1, 1] := by decide
  rw [Icc_square, Finset.sum_insert (by simp [n1, n2, n3]), Finset.sum_insert (by simp [n4, n5]),
    Finset.sum_insert (by simp [n6]), Finset.sum_singleton]
  ext x
  simp only [signAdjustedCubeMap, s1, s2, s3, s4, s5, s6, s7, e2, e3, Int.negOnePow_zero,
    Int.negOnePow_one]
  simp
  abel

/-- Maps over the unit square with a copy of `ℤ` at each corner: zero on the diagonal and across
the face, multiplication by `ε` along the edge from `(1,1)` to `(1,0)` and the identity along
the other edges. -/
def squareMaps (ε : ℤ) (v u : Fin 2 → ℤ) : ℤ →+ ℤ :=
  if v = u then 0
  else if v = ![1, 1] ∧ u = ![0, 0] then 0
  else if v = ![1, 1] ∧ u = ![1, 0] then ε • AddMonoidHom.id ℤ
  else AddMonoidHom.id ℤ

/-- For the square with sides `ε`, `1`, `1`, `1` the sum of the composites from the top corner
to the bottom corner is `-(ε + 1)`. -/
theorem sum_signAdjustedCubeMap_comp_squareMaps (ε : ℤ) :
    ∑ v ∈ Finset.Icc (![0, 0] : Fin 2 → ℤ) ![1, 1],
        (signAdjustedCubeMap (squareMaps ε) v ![0, 0]).comp
          (signAdjustedCubeMap (squareMaps ε) ![1, 1] v) = -(ε + 1) • AddMonoidHom.id ℤ := by
  have v1 : squareMaps ε ![1, 1] ![1, 1] = 0 := by simp [squareMaps]
  have v2 : squareMaps ε ![0, 0] ![0, 0] = 0 := by simp [squareMaps]
  have v3 : squareMaps ε ![1, 1] ![0, 0] = 0 := by
    rw [squareMaps, if_neg (by decide), if_pos ⟨rfl, rfl⟩]
  have v4 : squareMaps ε ![1, 1] ![1, 0] = ε • AddMonoidHom.id ℤ := by
    rw [squareMaps, if_neg (by decide), if_neg (by decide), if_pos ⟨rfl, rfl⟩]
  have v5 : squareMaps ε ![1, 1] ![0, 1] = AddMonoidHom.id ℤ := by
    rw [squareMaps, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have v6 : squareMaps ε ![1, 0] ![0, 0] = AddMonoidHom.id ℤ := by
    rw [squareMaps, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have v7 : squareMaps ε ![0, 1] ![0, 0] = AddMonoidHom.id ℤ := by
    rw [squareMaps, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  rw [sum_signAdjustedCubeMap_comp_square, v1, v2, v3, v4, v5, v6, v7]
  ext
  simp

/-- The anticommuting square satisfies the relation of Proposition 6.7 of the source between
its top and bottom corners, and the commuting square does not: the sum of the composites
vanishes exactly for `ε = -1`. -/
theorem sum_signAdjustedCubeMap_comp_squareMaps_eq_zero_iff (ε : ℤ) :
    ∑ v ∈ Finset.Icc (![0, 0] : Fin 2 → ℤ) ![1, 1],
        (signAdjustedCubeMap (squareMaps ε) v ![0, 0]).comp
          (signAdjustedCubeMap (squareMaps ε) ![1, 1] v) = 0 ↔ ε = -1 := by
  rw [sum_signAdjustedCubeMap_comp_squareMaps]
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (1 : ℤ)
    simp at h1
    omega
  · rintro rfl
    simp

end Square

section Counted

open SingularInstanton CountedCube

/-- The source's complexes are a case of the full cube complex.  For the chain groups of the
vertices of a cube, their differentials and maps for the pairs of vertices, a filtered group is the
cube complex in the sense of `SingularInstanton.IsCubeComplexOf` exactly when it is the full cube
complex of these groups and maps, filtered by the sum of the coordinates. -/
theorem isCubeComplexOf_iff_fullCubeDifferential {N : ℕ} {M : (Fin N → Fin 2) → Type}
    [∀ v, AddCommGroup (M v)] (D : ∀ v, M v →+ M v)
    (m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u) {C : Type} [AddCommGroup C] (d : C →ₗ[ℤ] C)
    (F : ℤ → Submodule ℤ C) :
    IsCubeComplexOf D m d F ↔
      ∃ e : C ≃+ FullCubeComplexGroup fun w : Fin N → ℤ => M (corner w),
        (∀ x, e (d x) = fullCubeDifferential (fun w => M (corner w)) (maps D m) (e x)) ∧
          ∀ q x, x ∈ F q ↔ ∀ w : Finset.Icc (0 : Fin N → ℤ) 1, -q < ∑ k, w.1 k → e x w = 0 :=
  isCubeComplexOf_iff

/-- The source's maps `f_vu`: the part of the differential of such a complex from the vertex `v` to
a vertex `u ≤ v` is the map of the pair with its sign adjusted. -/
theorem exists_apply_eq_signAdjustedCubeMap {N : ℕ} {M : (Fin N → Fin 2) → Type}
    [∀ v, AddCommGroup (M v)] {D : ∀ v, M v →+ M v}
    {m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u} {C : Type} [AddCommGroup C] {d : C →ₗ[ℤ] C}
    {F : ℤ → Submodule ℤ C} (h : IsCubeComplexOf D m d F) :
    ∃ e : C ≃+ FullCubeComplexGroup fun w : Fin N → ℤ => M (corner w),
      ∀ v u : Finset.Icc (0 : Fin N → ℤ) 1, (∀ i, u.1 i ≤ v.1 i) → ∀ c : M (corner v.1),
        e (d (e.symm (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => M (corner w.1)) v c))) u =
          signAdjustedCubeMap (Cc := fun w => M (corner w)) (maps D m) v.1 u.1 c := by
  obtain ⟨e, he, -⟩ := isCubeComplexOf_iff.1 h
  refine ⟨e, fun v u hvu c => ?_⟩
  rw [he, AddEquiv.apply_symm_apply]
  exact (fullCubeDifferential_of_apply (fun w => M (corner w)) (maps D m) v u c).trans (if_pos hvu)

/-- The source's own complex: the cube complex of a link diagram, whose groups are the instanton
chain groups of the smoothings and whose maps count solutions on the cobordisms, is the full cube
complex of these groups and maps.  On the diagonal the maps are the Floer differentials, along the
edges they are the chain maps of the cobordisms, with the signs `ε` of the orientations of the
spaces of metrics. -/
theorem exists_equiv_fullCubeComplexGroup {P : Diagram.PD} {o : P.Orientation}
    (X : ResolutionCubeData P o) {C : Type} [AddCommGroup C] {d : C →ₗ[ℤ] C}
    {F : ℤ → Submodule ℤ C} (h : X.IsCubeComplex d F) :
    ∃ (ε : (Fin P.numCrossings → Fin 2) → (Fin P.numCrossings → Fin 2) → ℤ)
      (m : ∀ v u : Fin P.numCrossings → Fin 2, u < v →
        FloerChain (X.aux v) (X.field v) →+ FloerChain (X.aux u) (X.field u))
      (e : C ≃+ FullCubeComplexGroup fun w => FloerChain (X.aux (corner w)) (X.field (corner w))),
      IsMetricOrientation ε ∧
      (∀ v u (h : u < v), (differing v u).card = 1 → m v u h =
        cobordismChainMap (X.cobordism v u h.le) (X.complex v u h.le)
          (X.hasNoClosedComponent v u h.le) (X.isRegular v u h.le)
          ⟨X.base v, X.base_isFraming v⟩ ⟨X.base u, X.base_isFraming u⟩) ∧
      ∀ x, e (d x) = fullCubeDifferential
        (fun w => FloerChain (X.aux (corner w)) (X.field (corner w)))
        (maps (M := fun v => FloerChain (X.aux v) (X.field v))
          (fun v => SingularInstanton.floerDifferential (X.aux v) (X.field v))
          fun v u h => ε v u • m v u h)
        (e x) := by
  obtain ⟨-, ε, f, χ, hε, -, -, hc⟩ := h
  obtain ⟨e, he, -⟩ := isCubeComplexOf_iff.1 hc
  exact ⟨ε, _, e, hε, fun v u hvu h1 => if_pos h1, he⟩

end Counted

end InstantonFloer.CubeComplexSanity
