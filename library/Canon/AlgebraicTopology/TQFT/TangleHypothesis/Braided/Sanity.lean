/-
Tests for tangles in a cube.
-/
import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Braided
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.ComplementaryLemmas.CubeTangle.IntervalCurve

/-!
# Tests for `Manifold.CubeTangle`

A tangle is transverse, in the sense of `Manifold.IsTransverse`, to every face of the cube in the
last `n` directions. A straight strand and an arc with both ends on the bottom are `1`-tangles. A
curve which arrives at the top and at the bottom running along the face is none.
-/

noncomputable section

namespace ComplementaryLemmas.CubeTangle

open Set Topology Bordism.Corners Manifold
open scoped Manifold ContDiff

section Faces

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]

/-- The directions along the faces across the directions in `J`. -/
def faceDirections {m : ℕ} (J : Set (Fin m)) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {v | ∀ i ∈ J, v i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' c a ha i hi := by simp [ha i hi]

/-- The affine subspace through a face: the points `c + v`, `v` along the face. -/
def face {m : ℕ} (J : Set (Fin m)) (c : EuclideanSpace ℝ (Fin m)) (v : faceDirections J) :
    EuclideanSpace ℝ (Fin m) :=
  v + c

/-- The differential of the parametrisation of a face is the inclusion of its directions. -/
theorem mfderiv_face {m : ℕ} (J : Set (Fin m)) (c : EuclideanSpace ℝ (Fin m))
    (v : faceDirections J) :
    HasMFDerivAt 𝓘(ℝ, faceDirections J) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (face J c) v
      (faceDirections J).subtypeL :=
  ((faceDirections J).subtypeL.hasFDerivAt.add_const c).hasMFDerivAt

/-- A tangle is transverse to every face `xᵢ = cᵢ ∈ {0, 1}`, `i ∈ J`, across some of the last `n`
directions. -/
theorem isTransverse_face (T : CubeTangle n k M) (J : Set (Fin (n + k)))
    (c : EuclideanSpace ℝ (Fin (n + k))) (hJ : ∀ i ∈ J, k ≤ i.val ∧ (c i = 0 ∨ c i = 1)) :
    IsTransverse (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
      𝓘(ℝ, faceDirections J) T.toFun (face J c) := by
  classical
  intro p _ v hpv
  refine ⟨T.contMDiff.mdifferentiableAt (by simp), (mfderiv_face J c v).mdifferentiableAt, ?_⟩
  rw [(mfderiv_face J c v).mfderiv, eq_top_iff]
  intro w _
  have hp : ∀ i ∈ J, k ≤ i.val ∧ (T.toFun p i = 0 ∨ T.toFun p i = 1) := fun i hi => by
    have h : T.toFun p i = c i := by
      rw [hpv]
      simp [face, v.2 i hi]
    rw [h]
    exact hJ i hi
  obtain ⟨u, hu⟩ := T.transverse p fun i => w i.1
  let d : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (modelWithCornersEuclideanQuadrant n)
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) T.toFun p u
  refine Submodule.mem_sup.2 ⟨d, ⟨u, rfl⟩, w - d, ⟨⟨w - d, fun i hi => ?_⟩, rfl⟩,
    add_sub_cancel d w⟩
  exact sub_eq_zero.2 (congrFun hu ⟨i, hp i hi⟩).symm

end Faces

section Curves

attribute [local instance] halfSpaceCharted iccCharted isManifold_Icc

variable {k : ℕ}

/-- A curve in the cube, parametrised by `[0, 1]`, is a `1`-tangle when it is smooth, injective and
immersed, lies in the cube, off the faces of the first `k` directions, and reaches the bottom or the
top at its two ends only, with a last coordinate of non-vanishing derivative. -/
def ofCurve (γ γ' : ℝ → EuclideanSpace ℝ (Fin (1 + k))) (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ∀ t, HasDerivAt γ (γ' t) t) (hinj : InjOn γ (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ≠ 0)
    (hcube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, γ t i ∈ Icc 0 1)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, i.val < k → γ t i ≠ 0 ∧ γ t i ≠ 1)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ⟨k, by omega⟩ = 0 ∨ γ t ⟨k, by omega⟩ = 1) ↔ t = 0 ∨ t = 1)
    (hcross : ∀ t, t = 0 ∨ t = 1 → γ' t ⟨k, by omega⟩ ≠ 0) : CubeTangle 1 k (Icc (0 : ℝ) 1) where
  toFun z := γ z
  compactSpace := inferInstance
  contMDiff := IntervalCurve.contMDiff hγ
  isEmbedding := IntervalCurve.isEmbedding hγ.continuous hinj
  mfderiv_injective z := IntervalCurve.mfderiv_injective (hγ' z) (h0 z z.2)
  mem_cube z := hcube z z.2
  neat z := hside z z.2
  corner z := IntervalCurve.card_faces_eq_cornerIndex (fun i => γ z i = 0 ∨ γ z i = 1) z
    (hend z z.2)
  transverse z w := by
    by_cases hz : (z : ℝ) = 0 ∨ (z : ℝ) = 1
    · have hs : iccSign z ≠ 0 := by
        unfold iccSign
        split_ifs <;> norm_num
      let i₀ : {i : Fin (1 + k) // k ≤ i.val ∧ (γ z i = 0 ∨ γ z i = 1)} :=
        ⟨⟨k, by omega⟩, le_rfl, (hend z z.2).2 hz⟩
      refine ⟨EuclideanSpace.single 0 ((iccSign z)⁻¹ * (γ' z i₀)⁻¹ * w i₀), funext fun i => ?_⟩
      obtain rfl : i = i₀ := Subtype.ext ((IntervalCurve.le_val_iff i.1).1 i.2.1)
      have hc : γ' z i₀ ≠ 0 := hcross z hz
      rw [(IntervalCurve.hasMFDerivAt (hγ' z)).mfderiv]
      change (iccSign z * ((iccSign z)⁻¹ * (γ' z i₀)⁻¹ * w i₀)) * γ' z i₀ = w i₀
      field_simp
    · exact ⟨0, funext fun i =>
        absurd ((hend z z.2).1 ((IntervalCurve.le_val_iff i.1).1 i.2.1 ▸ i.2.2)) hz⟩

/-- The straight strand: the segment from the middle of the bottom to the middle of the top of the
cube is a `1`-tangle. -/
def strand (k : ℕ) : CubeTangle 1 k (Icc (0 : ℝ) 1) :=
  ofCurve (fun t => WithLp.toLp 2 fun i => if i.val < k then 1 / 2 else t)
    (fun _ => WithLp.toLp 2 fun i => if i.val < k then 0 else 1)
    (contDiff_euclidean.2 fun i => by
      dsimp only
      split_ifs <;> fun_prop)
    (fun t => IntervalCurve.hasDerivAt_of_forall fun i => by
      dsimp only
      split_ifs
      exacts [hasDerivAt_const _ _, hasDerivAt_id t])
    (fun s _ t _ h => by
      have h' := congrFun (congrArg WithLp.ofLp h) ⟨k, by omega⟩
      simpa using h')
    (fun _ _ h => by
      have h' := congrFun (congrArg WithLp.ofLp h) ⟨k, by omega⟩
      simp at h')
    (fun t ht i => by
      dsimp only
      split_ifs
      exacts [⟨by norm_num, by norm_num⟩, ht])
    (fun t _ i hi => by
      dsimp only
      rw [if_pos hi]
      norm_num)
    (fun t _ => by simp)
    (fun t _ => by simp)

/-- An arc over the bottom of the square: a `1`-tangle with both ends on the bottom. -/
def arch : CubeTangle 1 1 (Icc (0 : ℝ) 1) :=
  ofCurve (fun t => !₂[1 / 4 + t / 2, t * (1 - t)]) (fun t => !₂[1 / 2, 1 - 2 * t])
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (fun t => IntervalCurve.hasDerivAt_of_forall fun i => by
      fin_cases i
      · simpa using ((hasDerivAt_id t).div_const 2).const_add (1 / 4 : ℝ)
      · have h := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
        simp only [id_eq, one_mul, mul_neg, mul_one] at h
        exact h.congr_deriv (by simp; ring))
    (fun s _ t _ h => by
      have h' := congrFun (congrArg WithLp.ofLp h) 0
      simp at h'
      linarith)
    (fun _ _ h => by
      have h' := congrFun (congrArg WithLp.ofLp h) 0
      simp at h')
    (fun t ht i => by
      fin_cases i
      · exact ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
      · exact ⟨by simp; nlinarith [ht.1, ht.2], by simp; nlinarith [ht.1, ht.2]⟩)
    (fun t ht i hi => by
      obtain rfl : i = 0 := Fin.ext (by simpa using hi)
      constructor <;> simp <;> linarith [ht.1, ht.2])
    (fun t ht => by
      have h1 : t * (1 - t) ≠ 1 := by nlinarith [ht.1, ht.2, sq_nonneg (t - 1 / 2)]
      have h2 : t = 0 ∨ 1 - t = 0 ↔ t = 0 ∨ t = 1 :=
        or_congr_right (by rw [sub_eq_zero, eq_comm])
      simpa [h1] using h2)
    (fun t ht => by rcases ht with rfl | rfl <;> norm_num)

/-- At an end of a `1`-tangle parametrised by `[0, 1]` the last coordinate has a non-vanishing
derivative: the tangle does not run along the face. -/
theorem exists_mfderiv_last_ne_zero (T : CubeTangle 1 1 (Icc (0 : ℝ) 1)) (z : Icc (0 : ℝ) 1)
    (hz : (z : ℝ) = 0 ∨ (z : ℝ) = 1) : ∃ v : TangentSpace (modelWithCornersEuclideanQuadrant 1) z,
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (mfderiv (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) T.toFun z v) ≠ 0 := by
  have hc := T.corner z
  rw [show (chartAt (EuclideanQuadrant 1) z).cornerIndex z = 1 from
    (cornerIndex_Icc z).trans (if_pos hz), Finset.card_eq_one] at hc
  obtain ⟨i, hi⟩ := hc
  have hi' := (Finset.mem_filter.1 (hi ▸ Finset.mem_singleton_self i)).2
  obtain rfl : i = 1 := (IntervalCurve.le_val_iff i).1 hi'.1
  obtain ⟨v, hv⟩ := T.transverse z fun _ => 1
  exact ⟨v, fun h => one_ne_zero ((congrFun hv ⟨1, hi'⟩).symm.trans h)⟩

/-- The curve that runs along the face at its ends (`ComplementaryLemmas.IntervalCurve.flat`) is not a
tangle. -/
theorem toFun_ne_flat (T : CubeTangle 1 1 (Icc (0 : ℝ) 1)) :
    T.toFun ≠ fun z : Icc (0 : ℝ) 1 => IntervalCurve.flat z := by
  intro h
  obtain ⟨v, hv⟩ := exists_mfderiv_last_ne_zero T ⟨0, by simp⟩ (Or.inl rfl)
  rw [h, (IntervalCurve.hasMFDerivAt (IntervalCurve.hasDerivAt_flat _)).mfderiv, mul_zero,
    zero_mul] at hv
  exact hv (mul_zero _)

end Curves

end ComplementaryLemmas.CubeTangle

end
