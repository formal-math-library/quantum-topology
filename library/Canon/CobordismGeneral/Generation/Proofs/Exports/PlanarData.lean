import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarModel
import Canon.CobordismGeneral.Generation.Proofs.Models.MarkedData
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap

/-!
# The critical points of planar models

A planar model read along faces of its intervals is planar.  Its critical points, with the standard
frame, have as Hessian the second derivative of the function on the plane plus twice the form of
the vectors.  For orthonormal vectors such data are Morse of index `c + r` when the second
derivative has `r` orthonormal negative eigenvectors, is positive orthogonally to them, and the
label restricts to the plane as covectors independent on these.

## Main results

* `CobordismGeneral.Generation.IsPlanarModel.reindex`: faces of planar models.
* `CobordismGeneral.Generation.IsPlanarModel.hasCriticalPointsIn`: their critical points.
* `CobordismGeneral.Generation.isMorse_of_plane`: the index.
-/

open CategoryTheory Set Matrix Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {q : Coord 2 × P → ℝ}
  {B : C(P, FramingSpace (c + 2) (j + 3))} {k : Fin (j + 3) → ℕ} {D : MovingGrid P k}

/-- Planar models read along maps of vertices are planar. -/
theorem IsPlanarModel.reindex (h : IsPlanarModel D q B) {k' : Fin (j + 3) → ℕ}
    (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1)) : IsPlanarModel (D.reindex θ) q B := by
  have hlo : ∀ r p, D.lo r 0 p ≤ D.lo r (θ r 0) p := fun r p ↦
    D.monotone_lo r p (Fin.zero_le _)
  have hhi : ∀ r p, D.hi r (θ r (Fin.last _)) p ≤ D.hi r (Fin.last _) p := fun r p ↦
    D.monotone_hi r p (Fin.le_last _)
  have hz : ∀ p, planeSpan (D.reindex θ) p ⊆ planeSpan D p := fun p z hz s ↦
    ⟨(hlo _ p).trans_lt (hz s).1, (hz s).2.trans_le (hhi _ p)⟩
  have hl : ∀ p, lastSpan (D.reindex θ) p ⊆ lastSpan D p := fun p _ hx ↦
    ⟨(hlo _ p).trans_lt hx.1, hx.2.trans_le (hhi _ p)⟩
  exact
    { smooth := h.smooth
      le := h.le
      untimed := fun i hi y p ↦ h.untimed i hi (θ _ y) p
      timed := fun i hi hi' y p z hz' x hx ↦
        (h.timed i hi hi' (θ _ y) p z (hz p hz') x hx).trans (hlo _ p)
      first_plane := fun y p z hz' hy hq ↦ h.first_plane (θ _ y) p z (hz p hz') hy (hl p hq)
      second_plane := fun y p z hz' hy hd hq ↦
        h.second_plane (θ _ y) p z (hz p hz') hy hd (hl p hq)
      critical := fun y p z hz' hd ↦ h.critical (θ _ y) p z (hz p hz') hd }

/-- The Hessian of a planar model at a critical point over `z` of the plane. -/
def planeHessian (q : Coord 2 × P → ℝ) (B : C(P, FramingSpace (c + 2) (j + 3))) (z : Coord 2)
    (p : P) (x y : Coord (j + 3)) : ℝ :=
  fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z (plane j (timedRows B p x))
      (plane j (timedRows B p y)) +
    2 * modelBilin c (B p).1 x y

/-- **The critical points of the families of a planar model** with the standard frame lie in the
span of the vectors, over critical points of the function in the span of the plane, with critical
value in the span of the last time. -/
theorem IsPlanarModel.hasCriticalPointsIn [T2Space P] (h : IsPlanarModel D q B) {m : ℕ}
    {o : Option (Fin m)} {tag : Coord (j + 3) × P → Fin (j + 3) → Coord (j + 3)}
    (ha : ContinuousOn tag
      {x | profileTimes (timedRows B) (planeProfile q) (modelForm B c) x ∈ D.span x.2})
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    {Q : CriticalData (j + 3) → Prop}
    (hQ : ∀ (u : Coord (j + 3)) (p : P), p ∈ Set.range g → frameProjection (B p).1 u = u →
      (∀ l : Fin (c + 2), (l : ℕ) < c → (B p).1 l ⬝ᵥ u = 0) →
      plane j (timedRows B p u) ∈ planeSpan D p →
      q (plane j (timedRows B p u), p) ∈ lastSpan D p →
      fibreDeriv q (plane j (timedRows B p u), p) = 0 → ∀ J : CriticalData (j + 3),
      J.label = tag (u, p) →
      (∀ x y, J.hessian x y = planeHessian q B (plane j (timedRows B p u)) p x y) →
      (∀ x, (∀ y, J.hessian x y = 0) → J.cubic x = iteratedDeriv 3 (fun r : ℝ ↦
        q (plane j (timedRows B p u) + r • plane j (timedRows B p x), p)) 0) → Q J) :
    HasCriticalPointsIn Q ((h.isProfileModel (o := o) (standardFrame (j + 2) P).continuous
      linearIndependent_standardFrame).family ha g) := by
  refine IsProfileModel.hasCriticalPointsIn_range
    (h.isProfileModel (standardFrame (j + 2) P).continuous linearIndependent_standardFrame)
    (tag := fun _ ↦ tag) (fun _ ↦ ha) g fun _ u p hp hu hd J hl hJ hcub ↦ ?_
  obtain ⟨hproj, hlow, hd⟩ := (profileDeriv_planeProfile_eq_zero_iff h.smooth (u, p)).1 hd
  have hz : plane j (timedRows B p u) ∈ planeSpan D p := fun s ↦ by
    have := hu (planeDir j s).castSucc
    rwa [profileTimes_castSucc] at this
  have hlast : q (plane j (timedRows B p u), p) ∈ lastSpan D p := by
    have hB : modelBilin c (B p).1 u u = 0 := by
      rw [modelBilin_apply, hproj, sub_self, zero_dotProduct, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with hl
      · simp [show (B p).1 l ⬝ᵥ u = 0 from hlow l hl]
      · rfl
    simpa [planeProfile, hB] using hu (Fin.last (j + 2))
  have hf : ∀ v : Coord (j + 3), frameMap ((standardFrame (j + 2) P) (u, p)) v = v := fun v ↦ by
    rw [frameMap_apply]
    exact (pi_eq_sum_univ' v).symm
  refine hQ u p hp hproj hlow hz hlast hd J hl (fun x y ↦ ?_) fun x hx ↦ (hcub x hx).trans ?_
  swap
  · simp [planeProfile, hf]
  rw [hJ, hf, hf, show fderiv ℝ (fderiv ℝ fun t ↦ planeProfile (j := j) q (t, p))
      (timedRows B p u) (timedRows B p x) (timedRows B p y) =
      fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) (plane j (timedRows B p u)) (plane j (timedRows B p x))
        (plane j (timedRows B p y)) from ?_]
  · simp only [planeHessian, modelForm_apply, modelBilin_comm c _ y x]
    ring
  · have hc : ContDiffAt ℝ 3 (fun z ↦ q (z, p)) (plane j (timedRows B p u)) :=
      (h.smooth.1 (_, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
    rw [show (fun t ↦ planeProfile (j := j) q (t, p)) = (fun z ↦ q (z, p)) ∘ plane j from rfl,
      DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero hc (plane j).contDiff.contDiffAt hd]
    simp

/-- Orthonormal vectors project by their products. -/
theorem frameProjection_orthonormal {k n : ℕ} {B : Fin k → Coord n}
    (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0) (u : Coord n) :
    frameProjection B u = ∑ i, (B i ⬝ᵥ u) • B i := by
  have hG : gramMatrix B = 1 := by
    ext i l
    simpa [gramMatrix, Matrix.mul_apply, Matrix.one_apply, dotProduct] using hB i l
  simp only [frameProjection, mulVecLin_apply, projectionMatrix, hG, inv_one, Matrix.mul_one,
    ← mulVec_mulVec, mulVec_transpose, vecMul_eq_sum]
  rfl

/-- Orthonormal vectors are independent. -/
theorem linearIndependent_of_orthonormal {k n : ℕ} {B : Fin k → Coord n}
    (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0) : LinearIndependent ℝ B :=
  Fintype.linearIndependent_iff.2 fun g hg i ↦ by
    simpa [dotProduct_sum, dotProduct_smul, hB] using congrArg (B i ⬝ᵥ ·) hg

variable {r : ℕ}

/-- The combination of the last two of some vectors with given coefficients. -/
def planeVector {n : ℕ} (B : Fin (c + 2) → Coord n) (w : Coord 2) : Coord n :=
  ∑ s, w s • B (Fin.natAdd c s)

section Orthonormal

variable {n : ℕ} {B : Fin (c + 2) → Coord n} (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0)
include hB

/-- The first vectors are orthogonal to the combinations of the last two. -/
theorem dotProduct_planeVector_castAdd (i : Fin c) (v : Coord 2) :
    B (Fin.castAdd 2 i) ⬝ᵥ planeVector B v = 0 := by
  have hne : ∀ s : Fin 2, Fin.castAdd 2 i ≠ Fin.natAdd c s := fun s h ↦ by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  simp [planeVector, dotProduct_smul, hB, hne]

/-- The last two vectors read the coefficients of a combination of them. -/
theorem dotProduct_planeVector_natAdd (s : Fin 2) (v : Coord 2) :
    B (Fin.natAdd c s) ⬝ᵥ planeVector B v = v s := by
  fin_cases s <;> simp [planeVector, dotProduct_smul, hB, Fin.ext_iff]

/-- The combinations of the last two vectors have the products of their coefficients. -/
theorem planeVector_dotProduct_planeVector (v v' : Coord 2) :
    planeVector B v ⬝ᵥ planeVector B v' = v ⬝ᵥ v' := by
  rw [planeVector, sum_dotProduct]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_planeVector_natAdd hB]

/-- On one of the first vectors the form of the vectors is less the product with it. -/
theorem modelBilin_castAdd (i : Fin c) (x : Coord n) :
    modelBilin c B (B (Fin.castAdd 2 i)) x = -(B (Fin.castAdd 2 i) ⬝ᵥ x) := by
  rw [modelBilin_apply, frameProjection_framing (linearIndependent_of_orthonormal hB),
    sub_self, zero_dotProduct, zero_sub]
  congr 1
  rw [Finset.sum_eq_single (Fin.castAdd 2 i) (fun l _ hl ↦ by simp [hB, hl]) (by simp)]
  simp [hB]

/-- The form of the vectors vanishes on the combinations of the last two. -/
theorem modelBilin_planeVector (v : Coord 2) (x : Coord n) :
    modelBilin c B (planeVector B v) x = 0 := by
  have hfix : frameProjection B (planeVector B v) = planeVector B v := by
    rw [planeVector, map_sum]
    simp only [map_smul, frameProjection_framing (linearIndependent_of_orthonormal hB)]
  rw [modelBilin_apply, hfix, sub_self, zero_dotProduct, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  split_ifs with hl
  · rw [show l = Fin.castAdd 2 ⟨l, hl⟩ from Fin.ext rfl, dotProduct_planeVector_castAdd hB,
      zero_mul]
  · rfl

end Orthonormal

/-- Orthonormal vectors of which some are replaced by independent combinations of the others of
their block stay independent. -/
theorem linearIndependent_append_combination {n : ℕ} {N : Fin (c + r) → Coord n}
    (hN : ∀ a b, N a ⬝ᵥ N b = if a = b then 1 else 0) {A : Fin r → Fin r → ℝ}
    (hA : LinearIndependent ℝ A) :
    LinearIndependent ℝ (Fin.append (fun i : Fin c ↦ N (Fin.castAdd r i))
      fun s ↦ ∑ t, A s t • N (Fin.natAdd c t)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  have hc : ∀ b, ∑ a, g a • (N b ⬝ᵥ Fin.append (fun i : Fin c ↦ N (Fin.castAdd r i))
      (fun s ↦ ∑ t, A s t • N (Fin.natAdd c t)) a) = 0 := fun b ↦ by
    simpa [dotProduct_sum, dotProduct_smul] using congrArg (N b ⬝ᵥ ·) hg
  have hs : ∀ s, g (Fin.natAdd c s) = 0 := by
    refine Fintype.linearIndependent_iff.1 hA (fun s ↦ g (Fin.natAdd c s)) (funext fun t ↦ ?_)
    have h := hc (Fin.natAdd c t)
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, dotProduct_sum,
      dotProduct_smul, hN] at h
    simp [Fin.ext_iff, show ∀ i : Fin c, c + (t : ℕ) ≠ i from fun i ↦ by omega] at h
    simpa [Fin.val_inj] using h
  intro a
  induction a using Fin.addCases with
  | right s => exact hs s
  | left i =>
    have h := hc (Fin.castAdd r i)
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hN, hs, zero_smul,
      Finset.sum_const_zero, add_zero] at h
    simpa [Fin.ext_iff, ← Fin.ext_iff] using h

/-- The first vectors and the combinations of the last two by orthonormal coefficients are
orthonormal. -/
theorem dotProduct_append_planeVector {n : ℕ} {B : Fin (c + 2) → Coord n}
    (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0) {e : Fin r → Coord 2}
    (he : ∀ s t, e s ⬝ᵥ e t = if s = t then 1 else 0) (a b : Fin (c + r)) :
    Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun s ↦ planeVector B (e s)) a ⬝ᵥ
        Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun s ↦ planeVector B (e s)) b =
      if a = b then 1 else 0 := by
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left i' => simp [hB, Fin.ext_iff]
    | right s =>
      simp only [Fin.append_left, Fin.append_right, dotProduct_planeVector_castAdd hB]
      rw [if_neg fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
  | right s =>
    induction b using Fin.addCases with
    | left i' =>
      simp only [Fin.append_left, Fin.append_right]
      rw [dotProduct_comm, dotProduct_planeVector_castAdd hB,
        if_neg fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
    | right s' => simp [planeVector_dotProduct_planeVector hB, he, Fin.ext_iff]

/-- The combinations of the last two vectors see a point by the plane of its timed rows. -/
theorem planeVector_dotProduct (B : Fin (c + 2) → Coord (j + 3)) (v : Coord 2)
    (x : Coord (j + 3)) : planeVector B v ⬝ᵥ x = v ⬝ᵥ plane j (timedRow B x) := by
  rw [planeVector, sum_dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, plane_timedRow]

/-- Across the negative vectors the Hessian of a planar model is positive. -/
theorem pos_of_dotProduct_eq_zero {B : Fin (c + 2) → Coord (j + 3)}
    (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0) {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ}
    {e : Fin r → Coord 2} (hpos : ∀ y, (∀ s, e s ⬝ᵥ y = 0) → y ≠ 0 → 0 < G y y)
    {x : Coord (j + 3)} (hx0 : x ≠ 0) (hBx : ∀ i : Fin c, B (Fin.castAdd 2 i) ⬝ᵥ x = 0)
    (hex : ∀ s, planeVector B (e s) ⬝ᵥ x = 0) :
    0 < G (plane j (timedRow B x)) (plane j (timedRow B x)) + 2 * modelBilin c B x x := by
  have hBl : ∀ l : Fin (c + 2), (l : ℕ) < c → B l ⬝ᵥ x = 0 := fun l hl ↦ hBx ⟨l, hl⟩
  have hform : modelBilin c B x x = (x - frameProjection B x) ⬝ᵥ (x - frameProjection B x) := by
    rw [modelBilin_apply, Finset.sum_eq_zero fun l _ ↦ by
      split_ifs with hl
      · rw [hBl l hl, zero_mul]
      · rfl, sub_zero, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    have : x ⬝ᵥ frameProjection B x = frameProjection B x ⬝ᵥ frameProjection B x := by
      conv_rhs => rw [dotProduct_frameProjection B,
        frameProjection_idempotent (linearIndependent_of_orthonormal hB)]
    linarith
  rw [hform]
  by_cases hy : plane j (timedRow B x) = 0
  · have hP : frameProjection B x = 0 := by
      rw [frameProjection_orthonormal hB]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [show B l ⬝ᵥ x = 0 from ?_, zero_smul]
      induction l using Fin.addCases with
      | left i => exact hBx i
      | right s => rw [← plane_timedRow B, hy]; rfl
    rw [hy, hP, map_zero, sub_zero]
    have : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun h ↦
        hx0 (dotProduct_self_eq_zero.1 h.symm)
    simpa
  · refine add_pos_of_pos_of_nonneg (hpos _ (fun s ↦ ?_) hy)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
    rw [← planeVector_dotProduct]
    exact hex s

/-- The projections onto the first vectors and orthonormal combinations of the last two keep
independent combinations independent. -/
theorem linearIndependent_frameProjection_append {n : ℕ} {B : Fin (c + 2) → Coord n}
    (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0) {e : Fin r → Coord 2}
    (he : ∀ s t, e s ⬝ᵥ e t = if s = t then 1 else 0) {w : Fin r → Coord 2}
    (hw : LinearIndependent ℝ fun s t ↦ e t ⬝ᵥ w s) :
    LinearIndependent ℝ fun a ↦ frameProjection
      (Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) fun s ↦ planeVector B (e s))
      (Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun s ↦ planeVector B (w s)) a) := by
  set N := Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) fun s ↦ planeVector B (e s) with hNdef
  have hN : ∀ a b, N a ⬝ᵥ N b = if a = b then 1 else 0 := dotProduct_append_planeVector hB he
  convert linearIndependent_append_combination hN hw using 1
  funext a
  rw [frameProjection_orthonormal hN]
  induction a using Fin.addCases with
  | left i =>
    rw [Finset.sum_eq_single (Fin.castAdd r i) (fun b _ hb ↦ ?_) (by simp)]
    · simp [N, hB]
    · simp only [Fin.append_left]
      rw [show B (Fin.castAdd 2 i) = N (Fin.castAdd r i) by simp [N], hN, if_neg hb, zero_smul]
  | right s =>
    rw [Fin.sum_univ_add]
    simp [N, dotProduct_planeVector_castAdd hB, planeVector_dotProduct_planeVector hB]

/-- The first vectors and the combinations of the last two by eigenvectors in the plane are
eigenvectors of the Hessian of a planar model. -/
theorem hessian_append_planeVector {B : Fin (c + 2) → Coord (j + 3)}
    (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0) {J : CriticalData (j + 3)}
    {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ}
    (hH : ∀ x y, J.hessian x y = G (plane j (timedRow B x)) (plane j (timedRow B y)) +
      2 * modelBilin c B x y)
    {e : Fin r → Coord 2} {lam : Fin r → ℝ}
    (heig : ∀ s y, G (e s) y = lam s * (e s ⬝ᵥ y) ∧ G y (e s) = lam s * (e s ⬝ᵥ y))
    (a : Fin (c + r)) (x : Coord (j + 3)) :
    J.hessian (Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun s ↦ planeVector B (e s)) a) x =
        Fin.append (fun _ : Fin c ↦ (-2 : ℝ)) lam a *
          (Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun s ↦ planeVector B (e s)) a ⬝ᵥ x) ∧
      J.hessian x
          (Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun s ↦ planeVector B (e s)) a) =
        Fin.append (fun _ : Fin c ↦ (-2 : ℝ)) lam a *
          (Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun s ↦ planeVector B (e s)) a ⬝ᵥ
            x) := by
  induction a using Fin.addCases with
  | left i =>
    have hp : plane j (timedRow B (B (Fin.castAdd 2 i))) = 0 := funext fun s ↦ by
      rw [plane_timedRow, hB, if_neg fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
      rfl
    have hm := modelBilin_castAdd hB i x
    constructor
    · simp only [Fin.append_left, hH, hp, map_zero, _root_.zero_apply, zero_add, hm]
      ring
    · simp only [Fin.append_left, hH, hp, map_zero, zero_add, modelBilin_comm c B x, hm]
      ring
  | right s =>
    have hp : plane j (timedRow B (planeVector B (e s))) = e s := funext fun t ↦ by
      rw [plane_timedRow, dotProduct_planeVector_natAdd hB]
    have hm := modelBilin_planeVector hB (e s) x
    constructor
    · simp only [Fin.append_right, hH, hp, hm, mul_zero, add_zero,
        planeVector_dotProduct, (heig s _).1]
    · simp only [Fin.append_right, hH, hp, modelBilin_comm c B x, hm, mul_zero, add_zero,
        planeVector_dotProduct, (heig s _).2]

/-- **The index at a critical point of a planar model.** -/
theorem isMorse_of_plane {B : Fin (c + 2) → Coord (j + 3)}
    (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0) {J : CriticalData (j + 3)}
    {G : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ}
    (hH : ∀ x y, J.hessian x y = G (plane j (timedRow B x)) (plane j (timedRow B y)) +
      2 * modelBilin c B x y)
    {e : Fin r → Coord 2} (he : ∀ s t, e s ⬝ᵥ e t = if s = t then 1 else 0)
    {lam : Fin r → ℝ} (hlam : ∀ s, lam s < 0)
    (heig : ∀ s y, G (e s) y = lam s * (e s ⬝ᵥ y) ∧ G y (e s) = lam s * (e s ⬝ᵥ y))
    (hpos : ∀ y, (∀ s, e s ⬝ᵥ y = 0) → y ≠ 0 → 0 < G y y) {w : Fin r → Coord 2}
    (hw : LinearIndependent ℝ fun s t ↦ e t ⬝ᵥ w s)
    (hlabel : ∀ l : Fin (c + r), ∀ hl : (l : ℕ) < j + 3, J.label ⟨l, hl⟩ =
      Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) (fun s ↦ planeVector B (w s)) l) :
    J.IsMorse (c + r) := by
  let N : Fin (c + r) → Coord (j + 3) :=
    Fin.append (fun i : Fin c ↦ B (Fin.castAdd 2 i)) fun s ↦ planeVector B (e s)
  have hN : ∀ a b, N a ⬝ᵥ N b = if a = b then 1 else 0 := dotProduct_append_planeVector hB he
  let μ : Fin (c + r) → ℝ := Fin.append (fun _ : Fin c ↦ (-2 : ℝ)) lam
  have hμ : ∀ a, μ a < 0 := fun a ↦ by
    induction a using Fin.addCases with
    | left i => simp [μ]
    | right s => simpa [μ] using hlam s
  have heigN : ∀ a x, J.hessian (N a) x = μ a * (N a ⬝ᵥ x) ∧
      J.hessian x (N a) = μ a * (N a ⬝ᵥ x) := hessian_append_planeVector hB hH heig
  have hNi := linearIndependent_of_orthonormal hN
  have hk : c + r ≤ j + 3 := by simpa using hNi.fintype_card_le_finrank
  have hlin : ∀ x v, J.hessian (frameProjection N x) v = ∑ a, (N a ⬝ᵥ x) * J.hessian (N a) v ∧
      J.hessian v (frameProjection N x) = ∑ a, (N a ⬝ᵥ x) * J.hessian v (N a) := fun x v ↦ by
    simp only [hH, frameProjection_orthonormal hN, map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    constructor <;> congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hk, frameProjection N, ⟨frameProjection_idempotent hNi, dotProduct_frameProjection N,
    finrank_range_frameProjection hNi, fun x y ↦ ?_, fun x hx ↦ ?_⟩, fun x hx hx0 ↦ ?_, ?_⟩
  · have h0 : ∀ a, N a ⬝ᵥ (y - frameProjection N y) = 0 := fun a ↦ by
      rw [dotProduct_sub, sub_eq_zero]
      exact (congrFun (framingRows_frameProjection hNi y) a).symm
    rw [(hlin x _).1, (hlin x _).2]
    constructor <;> refine Finset.sum_eq_zero fun a _ ↦ ?_ <;>
      simp [(heigN a _).1, (heigN a _).2, h0]
  · have hexp : J.hessian (frameProjection N x) (frameProjection N x) =
        ∑ a, μ a * (N a ⬝ᵥ x) ^ 2 := by
      have hrows : ∀ a, N a ⬝ᵥ frameProjection N x = N a ⬝ᵥ x := fun a ↦
        congrFun (framingRows_frameProjection hNi x) a
      rw [(hlin x _).1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(heigN a _).1, hrows]
      ring
    rw [hexp]
    obtain ⟨a, ha⟩ : ∃ a, N a ⬝ᵥ x ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hx ((frameProjection_orthonormal hN x).trans (by simp [hne]))
    refine Finset.sum_neg' (fun b _ ↦ mul_nonpos_of_nonpos_of_nonneg (hμ b).le (sq_nonneg _))
      ⟨a, Finset.mem_univ a, mul_neg_of_neg_of_pos (hμ a) (pow_two_pos_of_ne_zero ha)⟩
  · have h0 : ∀ a, N a ⬝ᵥ x = 0 := congrFun ((frameProjection_eq_zero_iff hNi).1 hx)
    rw [hH]
    exact pos_of_dotProduct_eq_zero hB hpos hx0
      (fun i ↦ by simpa [N] using h0 (Fin.castAdd r i))
      fun s ↦ by simpa [N] using h0 (Fin.natAdd c s)
  · refine (funext fun a : Fin (c + r) ↦ ?_ : (fun a : Fin (c + r) ↦
      frameProjection N (J.label (a.castLE hk))) = _) ▸
        linearIndependent_frameProjection_append hB he hw
    exact congrArg _ (hlabel a (a.castLE hk).isLt)

end CobordismGeneral.Generation
