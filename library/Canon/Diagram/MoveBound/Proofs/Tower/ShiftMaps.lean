/-
Affine maps of space with bounded support.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Pieces
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Affine maps realised with bounded support

A shift along a coordinate axis by an affine function of slope above `-1` agrees on a given bounded
set with a piecewise affine homeomorphism of space with eighteen pieces that moves only a bounded
set: the function is cut off between plus and minus a tent.  Such shifts generate the affine maps
that preserve orientation, fourteen at a time.

## Main definitions

* `LowDimensionalTopology.Tower.IsRealisable`: on every bounded set a map agrees with a homeomorphism of
  bounded support with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.isRealisable_affine`.
-/

open Set Bornology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- On every bounded set the map agrees with a homeomorphism that is the identity near infinity
and has `M` pieces. -/
def IsRealisable (M : ℕ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsBounded K →
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), HasPieces M h ∧
      (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → h x = x) ∧ EqOn h f K

/-- A continuous bijection that is the identity near infinity is a homeomorphism. -/
theorem exists_homeomorph_of_id_near_infinity
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f)
    (hb : Function.Bijective f) {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → f x = x) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), ⇑h = f := by
  have hp : IsProperMap f := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hf, Filter.tendsto_id.congr' ?_⟩
    filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).compl_mem_cocompact]
      with x hx
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    exact (hR x hx.le).symm
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hp.isClosedMap, rfl⟩

/-- Realised maps compose. -/
theorem IsRealisable.comp {M N : ℕ} {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsRealisable M f) (hg : IsRealisable N g) : IsRealisable (M * N) (f ∘ g) := by
  intro K hK
  obtain ⟨b, hb, ⟨R, hR⟩, hbK⟩ := hg K hK
  obtain ⟨a, ha, ⟨S, hS⟩, haK⟩ :=
    hf (b '' K) (((hK.isCompact_closure.image b.continuous).isBounded).subset
      (image_mono subset_closure))
  refine ⟨b.trans a, ha.comp hb, ⟨max R S, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [Homeomorph.trans_apply, hR x (le_of_max_le_left hx), hS x (le_of_max_le_right hx)]
  · rw [Homeomorph.trans_apply, haK (mem_image_of_mem b hx), hbK hx]
    rfl

/-- More pieces may be allowed. -/
theorem IsRealisable.mono {M N : ℕ} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsRealisable M f) (h : M ≤ N) : IsRealisable N f := fun K hK =>
  let ⟨a, ha, hR, heq⟩ := hf K hK
  ⟨a, ha.mono h, hR, heq⟩

/-- **A shift along an axis** by an affine function of slope above `-1` is realised with eighteen
pieces. -/
theorem isRealisable_shift (i : Fin 3) (ℓ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ)
    (hℓ : -1 < ℓ.linear (EuclideanSpace.single i 1)) :
    IsRealisable 18 fun x => x + ℓ x • EuclideanSpace.single i (1 : ℝ) := by
  intro K hK
  set u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1 with hu
  have hc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  let ν : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => |x 0| + |x 1| + |x 2|
  obtain ⟨L, hL⟩ := (hK.isCompact_closure.image
    (f := fun x => |ℓ x| + ν x / 2) (by fun_prop)).bddAbove
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => max 0 (L - ν x / 2)
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => max (-ρ x) (min (ℓ x) (ρ x))
  have hφc : Continuous φ := by fun_prop
  have hstep : ∀ x (d : ℝ), 0 < d → φ x < φ (x + d • u) + d := by
    intro x d hd
    have hl : ℓ (x + d • u) = ℓ x + d * ℓ.linear u := by
      have := ℓ.map_vadd x (d • u)
      simp only [vadd_eq_add, map_smul, smul_eq_mul] at this
      rw [add_comm x, this]
      ring
    have hν : |ν (x + d • u) - ν x| ≤ d := by
      have h3 := fun j => abs_abs_sub_abs_le_abs_sub ((x + d • u) j) (x j)
      have h0 := h3 0
      have h1 := h3 1
      have h2 := h3 2
      simp only [hu, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] at h0 h1 h2
      fin_cases i <;> simp [ν, hu, abs_of_pos hd] at h0 h1 h2 ⊢ <;>
        (rw [abs_le] at *; constructor <;> linarith)
    have hρ : |ρ (x + d • u) - ρ x| ≤ d / 2 := by
      refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
      rw [abs_le] at hν
      rw [sub_self, abs_zero, max_le_iff, abs_le]
      constructor <;> [skip; constructor] <;> linarith
    rw [abs_le] at hρ
    show max _ (min _ _) < max _ (min _ _) + d
    rw [← max_add_add_right, ← min_add_add_right]
    refine max_lt_max (by linarith) (min_lt_min ?_ (by linarith))
    rw [hl]
    nlinarith [mul_pos hd (show (0 : ℝ) < 1 + ℓ.linear u by linarith)]
  have hbound : ∀ x, |φ x| ≤ |L| := fun x => by
    have h0 : 0 ≤ ρ x := le_max_left _ _
    have h1 : ρ x ≤ |L| := max_le (abs_nonneg L) (le_trans (by
      have : 0 ≤ ν x := by positivity
      linarith) (le_abs_self L))
    refine abs_le.2 ⟨le_trans (by linarith) (le_max_left _ _), max_le (by linarith) ?_⟩
    exact (min_le_right _ _).trans h1
  set f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => x + φ x • u
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have key : y = x + (φ x - φ y) • u := by
        simp only [f] at hxy
        rw [sub_smul, ← add_sub_assoc, hxy, add_sub_cancel_right]
      rcases lt_trichotomy (φ x - φ y) 0 with h | h | h
      · have := hstep y (φ y - φ x) (by linarith)
        rw [show y + (φ y - φ x) • u = x by linear_combination (norm := module) key] at this
        linarith
      · rw [key, h, zero_smul, add_zero]
      · have := hstep x _ h
        rw [← key] at this
        linarith
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show -|L| ≤ |L| by linarith [abs_nonneg L])
        (f := fun t => t + φ (y + t • u)) (by fun_prop)
        (show (0 : ℝ) ∈ Icc (-|L| + φ (y + -|L| • u)) (|L| + φ (y + |L| • u)) from
          ⟨by linarith [(abs_le.1 (hbound (y + -|L| • u))).2],
            by linarith [(abs_le.1 (hbound (y + |L| • u))).1]⟩)
      refine ⟨y + t • u, ?_⟩
      simp only [f] at ht ⊢
      rw [add_assoc, ← add_smul, ht, zero_smul, add_zero]
  have hfar : ∀ x, 2 * |L| ≤ ‖x‖ → f x = x := fun x hx => by
    have hν : ‖x‖ ≤ ν x := by
      refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).1 ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, ν]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
    have : ρ x = 0 := max_eq_left (by linarith [le_abs_self L])
    have : φ x = 0 := by simp [φ, this]
    simp [f, this]
  obtain ⟨h, hh⟩ := exists_homeomorph_of_id_near_infinity (f := f) (by fun_prop) hbij hfar
  refine ⟨h, ?_, ⟨2 * |L|, by rwa [hh]⟩, fun x hx => ?_⟩
  · -- the affine functions that the shift takes
    let c : Fin 3 → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.toAffineMap
    let sgn : Bool → ℝ := fun b => if b then 1 else -1
    let Φ : Fin 2 ⊕ Bool × (Fin 3 → Bool) → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
      Sum.elim ![ℓ, 0] fun p => sgn p.1 • (AffineMap.const ℝ _ L -
        (1 / 2 : ℝ) • (sgn (p.2 0) • c 0 + sgn (p.2 1) • c 1 + sgn (p.2 2) • c 2))
    have hcard : Fintype.card (Fin 2 ⊕ Bool × (Fin 3 → Bool)) = 18 := by simp
    refine ⟨fun q => AffineMap.id ℝ _ + (LinearMap.toSpanSingleton ℝ _ u).toAffineMap.comp
      (Φ ((Fintype.equivFinOfCardEq hcard).symm q)), fun x _ => ?_⟩
    suffices ∃ p, φ x = Φ p x by
      obtain ⟨p, hp⟩ := this
      exact ⟨Fintype.equivFinOfCardEq hcard p, by simp [hh, f, hp]⟩
    have habs : ∀ j, |x j| = sgn (decide (0 ≤ x j)) * x j := fun j => by
      by_cases hj : 0 ≤ x j <;> simp [sgn, hj, abs_of_nonneg, abs_of_nonpos, le_of_not_ge]
    have hρ : ρ x = 0 ∨ ρ x = L - ν x / 2 := max_choice _ _
    rcases max_choice (-ρ x) (min (ℓ x) (ρ x)) with e | e <;> rw [show φ x = _ from e]
    · rcases hρ with r | r <;> rw [r]
      · exact ⟨.inl 1, by simp [Φ]⟩
      · exact ⟨.inr (false, fun j => decide (0 ≤ x j)), by
          simp [Φ, ν, c, habs]; simp [sgn]; split_ifs <;> ring⟩
    · rcases min_choice (ℓ x) (ρ x) with m | m <;> rw [m]
      · exact ⟨.inl 0, by simp [Φ]⟩
      · rcases hρ with r | r <;> rw [r]
        · exact ⟨.inl 1, by simp [Φ]⟩
        · exact ⟨.inr (true, fun j => decide (0 ≤ x j)), by
          simp [Φ, ν, c, habs]; simp [sgn]; split_ifs <;> ring⟩
  · have hxL : |ℓ x| + ν x / 2 ≤ L := hL (mem_image_of_mem _ (subset_closure hx))
    have hρ : |ℓ x| ≤ ρ x := le_trans (by linarith) (le_max_right _ _)
    have hφ : φ x = ℓ x := by
      rw [abs_le] at hρ
      simp only [φ, min_eq_left hρ.2, max_eq_right (by linarith : -ρ x ≤ ℓ x)]
    simp [hh, f, hφ]

/-- A translation is realised by three shifts. -/
theorem isRealisable_translation (v : EuclideanSpace ℝ (Fin 3)) :
    IsRealisable (18 ^ 3) fun x => x + v := by
  have h : ∀ i c, IsRealisable 18 fun x => x + c • EuclideanSpace.single i (1 : ℝ) := fun i c =>
    isRealisable_shift i (AffineMap.const ℝ _ c) (by simp)
  convert ((h 0 (v 0)).comp ((h 1 (v 1)).comp (h 2 (v 2)))).mono (N := 18 ^ 3)
    (le_of_eq (by norm_num)) using 1
  funext x
  ext j
  fin_cases j <;> simp

/-- A transvection may be split off. -/
theorem IsRealisable.of_transvection_mul {k : ℕ} {M : Matrix (Fin 3) (Fin 3) ℝ} {i j : Fin 3}
    (hij : i ≠ j) (c : ℝ)
    (h : IsRealisable (18 ^ k) (Matrix.toEuclideanLin (Matrix.transvection i j c * M))) :
    IsRealisable (18 ^ (k + 1)) (Matrix.toEuclideanLin M) := by
  have hs := isRealisable_shift i
    ((-c) • (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.toAffineMap) (by simp [hij.symm])
  convert (hs.comp h).mono (le_of_eq (pow_succ' 18 k).symm) using 1
  funext x
  ext l
  have hv : ∀ w : Fin 3 → ℝ, (Matrix.single i j c * M).mulVec w =
      Pi.single i (c * M.mulVec w j) := fun w => by
    rw [← Matrix.mulVec_mulVec, Matrix.single_mulVec]
    ext a
    simp [Pi.single, Function.update_apply]
  simp [Matrix.transvection, Matrix.add_mul, Matrix.toEuclideanLin, hv, Pi.single_apply, hij.symm]

/-- A positive scaling of the last coordinate is realised by one shift. -/
theorem isRealisable_diagonal {d : ℝ} (hd : 0 < d) :
    IsRealisable 18 (Matrix.toEuclideanLin (Matrix.diagonal ![1, 1, d])) := by
  convert isRealisable_shift 2
    ((d - 1) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap.toAffineMap)
    (by simpa using hd) using 1
  funext x
  ext l
  fin_cases l <;> simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal, sub_mul]

/-- The first column can be cleared. -/
theorem exists_column_zero {k : ℕ} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0)
    (h : ∀ N : Matrix (Fin 3) (Fin 3) ℝ, N.det = M.det → (∀ i, N i 0 = if i = 0 then 1 else 0) →
      IsRealisable (18 ^ k) (Matrix.toEuclideanLin N)) :
    IsRealisable (18 ^ (k + 4)) (Matrix.toEuclideanLin M) := by
  have h1 : ∀ M' : Matrix (Fin 3) (Fin 3) ℝ, M'.det = M.det → M' 0 0 = 1 →
      IsRealisable (18 ^ (k + 2)) (Matrix.toEuclideanLin M') := fun M' hd h00 =>
    .of_transvection_mul (i := 1) (j := 0) (by decide) (-M' 1 0)
      (.of_transvection_mul (i := 2) (j := 0) (by decide) (-M' 2 0)
        (h _ (by simp [hd]) fun i => by fin_cases i <;> simp [h00]))
  have h2 : ∀ M' : Matrix (Fin 3) (Fin 3) ℝ, M'.det = M.det → (M' 1 0 ≠ 0 ∨ M' 2 0 ≠ 0) →
      IsRealisable (18 ^ (k + 3)) (Matrix.toEuclideanLin M') := by
    rintro M' hd (hne | hne)
    · exact .of_transvection_mul (i := 0) (j := 1) (by decide) ((1 - M' 0 0) / M' 1 0)
        (h1 _ (by simp [hd]) (by simp [div_mul_cancel₀ _ hne]))
    · exact .of_transvection_mul (i := 0) (j := 2) (by decide) ((1 - M' 0 0) / M' 2 0)
        (h1 _ (by simp [hd]) (by simp [div_mul_cancel₀ _ hne]))
  by_cases hne : M 1 0 ≠ 0 ∨ M 2 0 ≠ 0
  · exact (h2 M rfl hne).mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  · rw [not_or, not_not, not_not] at hne
    have h00 : M 0 0 ≠ 0 := fun h0 => hM (Matrix.det_eq_zero_of_column_eq_zero 0 fun i => by
      fin_cases i <;> simp [h0, hne])
    exact .of_transvection_mul (i := 1) (j := 0) (by decide) 1
      (h2 _ (by simp) (.inl (by simp [hne, h00])))

/-- The middle column can be cleared. -/
theorem exists_column_one {k : ℕ} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0)
    (h0 : ∀ i, M i 0 = if i = 0 then 1 else 0)
    (h : ∀ N : Matrix (Fin 3) (Fin 3) ℝ, N.det = M.det → (∀ i, N i 0 = if i = 0 then 1 else 0) →
      (∀ i, N i 1 = if i = 1 then 1 else 0) → IsRealisable (18 ^ k) (Matrix.toEuclideanLin N)) :
    IsRealisable (18 ^ (k + 4)) (Matrix.toEuclideanLin M) := by
  have h1 : ∀ M' : Matrix (Fin 3) (Fin 3) ℝ, M'.det = M.det →
      (∀ i, M' i 0 = if i = 0 then 1 else 0) → M' 1 1 = 1 →
      IsRealisable (18 ^ (k + 2)) (Matrix.toEuclideanLin M') := fun M' hd h0' h11 =>
    .of_transvection_mul (i := 2) (j := 1) (by decide) (-M' 2 1)
      (.of_transvection_mul (i := 0) (j := 1) (by decide) (-M' 0 1)
        (h _ (by simp [hd]) (fun i => by fin_cases i <;> simp [h0'])
          fun i => by fin_cases i <;> simp [h11]))
  have h2 : ∀ M' : Matrix (Fin 3) (Fin 3) ℝ, M'.det = M.det →
      (∀ i, M' i 0 = if i = 0 then 1 else 0) → M' 2 1 ≠ 0 →
      IsRealisable (18 ^ (k + 3)) (Matrix.toEuclideanLin M') := fun M' hd h0' hne =>
    .of_transvection_mul (i := 1) (j := 2) (by decide) ((1 - M' 1 1) / M' 2 1)
      (h1 _ (by simp [hd]) (fun i => by fin_cases i <;> simp [h0'])
        (by simp [div_mul_cancel₀ _ hne]))
  by_cases hne : M 2 1 ≠ 0
  · exact (h2 M rfl h0 hne).mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  · rw [not_not] at hne
    have h11 : M 1 1 ≠ 0 := fun h1' => hM (by simp [Matrix.det_fin_three, h0, hne, h1'])
    exact .of_transvection_mul (i := 2) (j := 1) (by decide) 1
      (h2 _ (by simp) (fun i => by fin_cases i <;> simp [h0]) (by simp [hne, h11]))

/-- A linear map of positive determinant is realised by eleven shifts. -/
theorem isRealisable_toEuclideanLin {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) :
    IsRealisable (18 ^ 11) (Matrix.toEuclideanLin M) := by
  refine exists_column_zero (k := 7) hM.ne' fun N hN h0 => ?_
  refine exists_column_one (k := 3) (hN ▸ hM.ne') h0 fun P hP h0' h1' => ?_
  have hd : P 2 2 = M.det := by
    rw [← hN, ← hP]
    simp [Matrix.det_fin_three, h0', h1']
  refine .of_transvection_mul (i := 0) (j := 2) (by decide) (-P 0 2 / P 2 2)
    (.of_transvection_mul (i := 1) (j := 2) (by decide) (-P 1 2 / P 2 2) ?_)
  have hd' : P 2 2 ≠ 0 := hd ▸ hM.ne'
  have he : Matrix.transvection 1 2 (-P 1 2 / P 2 2) *
      (Matrix.transvection 0 2 (-P 0 2 / P 2 2) * P) = Matrix.diagonal ![1, 1, P 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0', h1', div_mul_cancel₀ _ hd']
  rw [he, pow_one]
  exact isRealisable_diagonal (hd ▸ hM)

/-- **An affine map that preserves orientation is realised with bounded support.** -/
theorem isRealisable_affine
    (A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : 0 < LinearMap.det A.linear) : IsRealisable (18 ^ 14) A := by
  obtain ⟨M, hM⟩ := Matrix.toEuclideanLin.surjective A.linear
  rw [← hM, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin] at hA
  convert ((isRealisable_translation (A 0)).comp (isRealisable_toEuclideanLin hA)).mono
    (le_of_eq (pow_add 18 3 11).symm) using 1
  funext x
  rw [Function.comp_apply, hM]
  exact congrFun A.decomp x

end LowDimensionalTopology.Tower
