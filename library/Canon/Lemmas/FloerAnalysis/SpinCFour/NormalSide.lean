/-
The side of a hyperplane to which a complex structure turns its vectors.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Orientation

/-!
# Positive normals of complex tangencies as a half-space

Let `D : ℝ³ → ℝ⁴` be injective, with oriented source and target, and let `J` be a complex
structure of the target that induces its orientation.  A vector `v` is transverse to the complex
line of the image and `(v, e, J e)` is positive for `e` on it if and only if `J (D v)` is on the
positive side of the image, measured by a linear function that vanishes on it.  So these vectors
form a half-space of `ℝ³`, and one is found from any vector on the positive side.

## Main results

* `FloerAnalysis.NormalSide.side`: the linear function.
* `FloerAnalysis.NormalSide.isNormal_iff`: the criterion.
* `FloerAnalysis.NormalSide.side_apply_neg_snd`: a normal from a vector on the positive side.
-/

open Module Set

noncomputable section

namespace FloerAnalysis.NormalSide

variable (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
  (c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
  (B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))

/-- The side of the image of `D` on which a vector lies: minus the determinant of the vector and
the images of the basis `c`. -/
def side : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ where
  toFun w := -B.det.curryLeft w (fun i => D (c i))
  map_add' u w := by
    rw [map_add, AlternatingMap.add_apply]
    ring
  map_smul' r w := by
    rw [map_smul, AlternatingMap.smul_apply]
    simp

theorem side_apply (w : EuclideanSpace ℝ (Fin 4)) :
    side D c B w = -B.det (Matrix.vecCons w fun i => D (c i)) := rfl

variable {D c B}

/-- The image is on neither side. -/
theorem side_map (u : EuclideanSpace ℝ (Fin 3)) : side D c B (D u) = 0 := by
  rw [side_apply, show (Matrix.vecCons (D u) fun i => D (c i)) =
    fun i => D (Matrix.vecCons u c i) from funext fun i => by cases i using Fin.cases <;> simp]
  rw [neg_eq_zero]
  refine AlternatingMap.map_linearDependent (B.det.compLinearMap D) (Matrix.vecCons u c) fun h => ?_
  simpa using h.fintype_card_le_finrank

/-- A vector on neither side is in the image. -/
theorem mem_range_of_side_eq_zero (hD : Function.Injective D) {w : EuclideanSpace ℝ (Fin 4)}
    (hw : side D c B w = 0) : w ∈ LinearMap.range D := by
  by_contra hn
  have hli : LinearIndependent ℝ (fun i => D (c i)) :=
    c.linearIndependent.map' D (LinearMap.ker_eq_bot.2 hD)
  have h4 : LinearIndependent ℝ (Matrix.vecCons w fun i => D (c i)) :=
    linearIndependent_finCons.2 ⟨hli, fun h => hn (Submodule.span_le.2
      (range_subset_iff.2 fun i => LinearMap.mem_range_self D (c i)) h)⟩
  exact ((B.is_basis_iff_det).1 ⟨h4, h4.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
    (neg_eq_zero.1 hw)

/-- The frame of a vector, its image and a pair of vectors of the hyperplane. -/
theorem det_frame (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 4)) :
    B.det ![D (x 0), w, D (x 1), D (x 2)] = c.det x * side D c B w := by
  have h : (B.det.curryLeft w).compLinearMap D x =
      (B.det.curryLeft w).compLinearMap D c * c.det x := by
    conv_lhs => rw [((B.det.curryLeft w).compLinearMap D).eq_smul_basis_det c]
    rfl
  have e : ![D (x 0), w, D (x 1), D (x 2)] =
      (Matrix.vecCons w fun i => D (x i)) ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  rw [e, AlternatingMap.map_swap _ _ (by decide)]
  change -((B.det.curryLeft w).compLinearMap D x) = _
  rw [h, side_apply]
  change -((B.det.curryLeft w).compLinearMap D c * c.det x) =
    c.det x * -((B.det.curryLeft w).compLinearMap D c)
  ring

/-- **Positive normals form a half-space.** -/
theorem isNormal_iff (hD : Function.Injective D)
    {J : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)} (hJ : ∀ w, J (J w) = -w)
    (hJo : ∀ b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)), b 1 = J (b 0) → b 3 = J (b 2) →
      b.orientation = B.orientation)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ((∀ u, J (D v) ≠ D u) ∧ ∀ b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      b 0 = v → J (D (b 1)) = D (b 2) → b.orientation = c.orientation) ↔
    0 < side D c B (J (D v)) := by
  have key : ∀ b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), b 0 = v →
      J (D (b 1)) = D (b 2) → side D c B (J (D v)) ≠ 0 →
        0 < c.det b * side D c B (J (D v)) := by
    intro b h0 h12 hne
    let τ : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![D (b 0), J (D v), D (b 1), D (b 2)]
    have hτ : B.det τ = c.det b * side D c B (J (D v)) := det_frame b (J (D v))
    have hu : IsUnit (B.det τ) := isUnit_iff_ne_zero.2 <| hτ ▸ mul_ne_zero
      ((c.is_basis_iff_det).1 ⟨b.linearIndependent, b.span_eq⟩).ne_zero hne
    obtain ⟨hli, hsp⟩ := (B.is_basis_iff_det).2 hu
    let T : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := Basis.mk hli hsp.ge
    have hT : ⇑T = τ := Basis.coe_mk hli hsp.ge
    have ho := hJo T (by rw [hT]; simp [τ, h0]) (by rw [hT]; simp [τ, h12])
    rw [← hτ, ← hT]
    exact (B.orientation_eq_iff_det_pos T).1 ho.symm
  refine ⟨fun ⟨hv, hb⟩ => ?_, fun h => ⟨fun u e => ?_, fun b h0 h12 => ?_⟩⟩
  · let l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := side D c B ∘ₗ J ∘ₗ D
    have hl : l v ≠ 0 := fun h0 => by
      obtain ⟨u, hu⟩ := mem_range_of_side_eq_zero hD h0
      exact hv u hu.symm
    have hker : LinearMap.ker l ≠ ⊥ := fun hb => by
      have h1 := l.finrank_range_add_finrank_ker
      have h2 := Submodule.finrank_le (LinearMap.range l)
      rw [hb, finrank_bot, finrank_euclideanSpace_fin] at h1
      rw [finrank_self] at h2
      omega
    obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨f, hf⟩ := mem_range_of_side_eq_zero hD (LinearMap.mem_ker.1 he : l e = 0)
    replace hf : D f = J (D e) := hf
    have hf' : l f = 0 := by
      change side D c B (J (D f)) = 0
      rw [hf, hJ, map_neg, side_map, neg_zero]
    have hli : LinearIndependent ℝ ![v, e, f] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
      have g0 : g 0 = 0 := by
        have h1 := congrArg l hg
        rw [map_zero, map_add, map_add, map_smul, map_smul, map_smul, LinearMap.mem_ker.1 he,
          hf'] at h1
        simpa [hl] using h1
      rw [g0, zero_smul, zero_add] at hg
      have h2 := congrArg (fun u => J (D u)) hg
      simp only [map_add, map_smul, map_zero] at h2
      rw [hf, hJ, ← hf] at h2
      have h3 : g 1 • f - g 2 • e = 0 := hD <| by
        rw [map_sub, map_smul, map_smul, map_zero, ← h2, hf]
        module
      have h4 : (g 1 * g 1 + g 2 * g 2) • e = 0 := by
        linear_combination (norm := module) g 1 • hg - g 2 • h3
      have h5 := (smul_eq_zero.1 h4).resolve_right he0
      have g1 : g 1 = 0 := by nlinarith
      have g2 : g 2 = 0 := by nlinarith
      intro i
      fin_cases i
      exacts [g0, g1, g2]
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb' : ⇑b = ![v, e, f] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
    have h0 : b 0 = v := by rw [hb']; rfl
    have h12 : J (D (b 1)) = D (b 2) := by rw [hb']; exact hf.symm
    exact (mul_pos_iff_of_pos_left ((c.orientation_eq_iff_det_pos b).1 (hb b h0 h12).symm)).1
      (key b h0 h12 hl)
  · rw [e, side_map] at h
    exact lt_irrefl _ h
  · exact ((c.orientation_eq_iff_det_pos b).2
      (pos_of_mul_pos_left (key b h0 h12 h.ne') h.le)).symm

/-- If `J N = a N + D p` with `N` on the positive side, then `-p` is a normal. -/
theorem side_apply_neg_snd {J : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hJ : ∀ w, J (J w) = -w) {N : EuclideanSpace ℝ (Fin 4)} (hN : 0 < side D c B N) {a : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (h : J N = a • N + D p) :
    0 < side D c B (J (D (-p))) := by
  have e : J (D (-p)) = N + a • J N := by
    rw [map_neg, show D p = J N - a • N by rw [h, add_sub_cancel_left], map_neg, map_sub,
      map_smul, hJ]
    module
  rw [e, h]
  simp only [map_add, map_smul, side_map, smul_eq_mul, add_zero]
  nlinarith [mul_self_nonneg a]

end FloerAnalysis.NormalSide
