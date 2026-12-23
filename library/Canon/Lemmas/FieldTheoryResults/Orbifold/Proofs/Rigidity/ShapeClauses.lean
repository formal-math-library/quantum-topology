/-
The conditions of a dual graph as conditions on pieces.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Upright

/-!
# The conditions of a dual graph in the model

A tetrahedron of the system of a triangulation is read with the vertices in reversed order, so
the coordinate of the vertex `i` at the point `p` of the model is `bary p i.rev`, and the leg `j`
runs to the face without the vertex `j.rev`.  In these coordinates the conditions of a dual graph
say that a coupon is an upright square, read upside down for the sign `1`, and that a line is in
its quarter, falls in depth, passes beside the coupon and is framed as the legs of pieces are.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.revVector`: a vector in the coordinates of the vertices `1, 2, 3`.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.isUprightSquare_of_isAcross`: coupons are upright squares.
* `FieldTheoryResults.Orbifold.Rigidity.isTowardsFace_iff`: quarters and falling depths.
* `FieldTheoryResults.Orbifold.Rigidity.isBesideCoupon_iff`: passing beside in the front view.
* `FieldTheoryResults.Orbifold.Rigidity.IsFramedBySheets.framed`: framings never against that at the face.
-/

open Set Function RibbonGraphB DefectTQFT DefectTQFT.DualModel
  DefectTQFT.SpecialOrbifoldDatum
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A vector of the model in the coordinates of the vertices `1, 2, 3` of the reversed order. -/
def revVector (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.2.2 / 4 + v.2.1 / 2, -v.2.2 / 4 + v.1 / 2, v.2.2 / 4 - v.2.1 / 2)

/-- The direction in which the leg `j` of a tetrahedron of sign `ε` is run. -/
def legSign (ε : ℤˣ) (j : Fin 4) : ℝ :=
  outward ((ε == -1) == isUpper j)

variable {ε : ℤˣ} {j : Fin 4}

/-- The sign of a tetrahedron against that of the run of its legs. -/
theorem sign_mul_legSign (ε : ℤˣ) (j : Fin 4) :
    ((ε : ℤ) : ℝ) * legSign ε j = -outward (isUpper j) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> cases h : isUpper j <;>
    simp [legSign, h, outward]

/-- A coupon is seen from the front with acute angles where it is across a tetrahedron, read
upside down when the sign is `1`. -/
theorem upright_of_isAcross {π : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ}
    (hπ : DifferentiableAt ℝ π (q.1, if ε == -1 then q.2 else 1 - q.2))
    (h : ∀ z : ℝ × ℝ, z ≠ 0 →
      0 < z.1 * fderiv ℝ (fun q => bary (π q) (1 : Fin 4).rev + bary (π q) (2 : Fin 4).rev)
          (q.1, if ε == -1 then q.2 else 1 - q.2) z +
        ((ε : ℤ) : ℝ) * z.2 * fderiv ℝ (fun q => bary (π q) (0 : Fin 4).rev +
          bary (π q) (2 : Fin 4).rev) (q.1, if ε == -1 then q.2 else 1 - q.2) z)
    {z : ℝ × ℝ} (hz : z ≠ 0) :
    0 < z.1 * (frontView
        (fderiv ℝ (π ∘ fun q => (q.1, if ε == -1 then q.2 else 1 - q.2)) q z)).1 +
      z.2 * (frontView
        (fderiv ℝ (π ∘ fun q => (q.1, if ε == -1 then q.2 else 1 - q.2)) q z)).2 := by
  set σ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, if ε == -1 then q.2 else 1 - q.2) with hσ
  have hσd : HasFDerivAt σ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-((ε : ℤ) : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [hσ]
      exact (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_sub (1 : ℝ)))).congr_fderiv (by ext <;> simp)
    · simpa [hσ] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  set z' : ℝ × ℝ := (z.1, -(((ε : ℤ) : ℝ) * z.2))
  have hz' : z' ≠ 0 := fun e => hz <| by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine Prod.ext e1 ?_
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa [z'] using e2
  have hpd : HasFDerivAt π (fderiv ℝ π (σ q)) (σ q) := hπ.hasFDerivAt
  have e : fderiv ℝ (π ∘ σ) q z = fderiv ℝ π (σ q) z' := by
    rw [(hpd.comp q hσd).fderiv]
    simp [z']
  have key : ∀ (c : ℝ) (P : ℝ × ℝ →L[ℝ] ℝ),
      fderiv ℝ (fun q => c * P (frontView (π q)) + 1 / 2) (σ q) z' =
        c * P (frontView (fderiv ℝ π (σ q) z')) := fun c P => by
    rw [show fderiv ℝ (fun q => c * P (frontView (π q)) + 1 / 2) (σ q) = _ from
      (((P.comp frontView).hasFDerivAt.comp (σ q) hpd).const_mul c |>.add_const (1 / 2)).fderiv]
    simp
  have hX : (fun q => bary (π q) (1 : Fin 4).rev + bary (π q) (2 : Fin 4).rev) =
      fun q => 2⁻¹ * ContinuousLinearMap.fst ℝ ℝ ℝ (frontView (π q)) + 1 / 2 := by
    funext q
    simp [bary, frontView_apply, Fin.rev]
    ring
  have hY : (fun q => bary (π q) (0 : Fin 4).rev + bary (π q) (2 : Fin 4).rev) =
      fun q => -2⁻¹ * ContinuousLinearMap.snd ℝ ℝ ℝ (frontView (π q)) + 1 / 2 := by
    funext q
    simp [bary, frontView_apply, Fin.rev]
    ring
  have h3 := h z' hz'
  rw [hX, hY, key, key] at h3
  rw [e]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [z'] at h3 ⊢ <;> linarith

/-- **A coupon across a tetrahedron is an upright square**, read upside down when the sign is
`1`. -/
theorem isUprightSquare_of_isAcross {π : ℝ × ℝ → ℝ × ℝ × ℝ} (hπ : ContDiff ℝ ∞ π)
    (h : IsAcrossTetrahedron ε fun i q => bary (π q) i.rev) :
    IsUprightSquare fun q => π (q.1, if ε == -1 then q.2 else 1 - q.2) := by
  have hσc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, if ε == -1 then q.2 else 1 - q.2) := by
    split <;> fun_prop
  have hmem : ∀ q ∈ unitSquare,
      ((q.1, if ε == -1 then q.2 else 1 - q.2) : ℝ × ℝ) ∈ unitSquare := fun q hq => by
    split
    · exact hq
    · exact ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
  refine ⟨hπ.comp hσc, fun q hq i => ?_, fun q hq z hz =>
    upright_of_isAcross (hπ.differentiable (by simp) _) (h _ (hmem q hq)).2 hz⟩
  have := (h _ (hmem q hq)).1 i.rev
  simp only [Fin.rev_rev] at this
  exact this

/-- **A point on the line to a face with a velocity is in the quarter of the leg and falls in
depth.** -/
theorem isTowardsFace_iff (p : ℝ × ℝ × ℝ) (v : ℝ) :
    IsTowardsFace ε j.rev (fun i => bary p i.rev) (legSign ε j * v) ↔
      0 < (legCoord j p).1 ∧ 0 < (legCoord j p).2.1 ∧ v < 0 := by
  have hpar : ((ε : ℤ) : ℝ) * (-1) ^ (j.rev : ℕ) * (legSign ε j * v) = -v := by
    rw [show ((ε : ℤ) : ℝ) * (-1) ^ (j.rev : ℕ) * (legSign ε j * v) =
      ((ε : ℤ) : ℝ) * legSign ε j * (-1) ^ (j.rev : ℕ) * v by ring, sign_mul_legSign]
    fin_cases j <;> norm_num [isUpper, outward, Fin.rev]
  rw [IsTowardsFace, hpar, neg_pos]
  fin_cases j <;> simp [legCoord, bary, side, isUpper, outward, Fin.rev] <;>
    (constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, h3⟩ <;> linarith)

/-- **Passing beside a coupon is passing beside in the front view.** -/
theorem isBesideCoupon_iff (p m : ℝ × ℝ × ℝ) (meet : Prop) :
    IsBesideCoupon (fun i => bary p i.rev) (fun i => bary m i.rev) meet ↔
      (frontView p = frontView m → meet) := by
  constructor
  · intro h e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [frontView_apply] at e1 e2
    exact h (by simp [bary, Fin.rev]; linarith) (by simp [bary, Fin.rev]; linarith)
  · intro h e1 e2
    simp [bary, Fin.rev] at e1 e2
    exact h (Prod.ext (by simp [frontView_apply]; linarith) (by simp [frontView_apply]; linarith))

/-- The sheets in the two kinds of coordinates. -/
theorem det3_revVector_legVector (j : Fin 4) (a b : ℝ × ℝ × ℝ) (c : ℝ) :
    let r : Fin 4 → ℝ := j.rev.insertNth 0 ![1, -2, 1]
    det3 (c • revVector (legVector j a)) (r 1, r 2, r 3) (revVector (legVector j b)) =
      c / 4 * det3 a (sheet j) b := by
  intro r
  fin_cases j <;>
    simp [r, det3, revVector, legVector_apply, sheet, side, faceSide, isUpper, outward, Fin.rev,
      Fin.insertNth, Fin.succAboveCases, Fin.castPred, Fin.castLT] <;>
    ring

/-- The front in the coordinates of the vertices. -/
theorem revVector_front (j : Fin 4) :
    revVector (legVector j (0, 0, faceSide j / 4)) = ((-1 / 4 : ℝ), (1 / 4 : ℝ), (1 / 4 : ℝ)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
    norm_num [revVector, legVector_apply, side, faceSide, isUpper, outward]

/-- **A line framed by the sheets is framed as a leg**: its framing never points against that at
the face, and at the coupon the front is up. -/
theorem IsFramedBySheets.framed {δ f : ℝ × ℝ × ℝ} {atCoupon : Prop} (hδ : δ.2.2 < 0)
    (h : IsFramedBySheets ε j.rev atCoupon (legSign ε j • revVector (legVector j δ))
      (revVector (legVector j f))) :
    (∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![δ, (1 - r) • f + r • faceFraming j]) ∧
      (atCoupon → outward (isUpper j) * det3 δ (sheet j) (0, 0, faceSide j / 4) < 0) := by
  obtain ⟨h1, h2⟩ := h
  have hsign : ∀ x, ((ε : ℤ) : ℝ) * (legSign ε j / 4 * x) = -(outward (isUpper j) * x) / 4 :=
    fun x => by linear_combination (x / 4) * sign_mul_legSign ε j
  rw [det3_revVector_legVector, hsign] at h1
  refine ⟨fun r hr => ?_, fun hc => ?_⟩
  · have hF := det3_sheet_faceFraming j hδ
    rw [LinearIndependent.pair_iff' fun e => by simp [e] at hδ]
    intro l hl
    have h0 : outward (isUpper j) * det3 δ (sheet j) ((1 - r) • f + r • faceFraming j) = 0 := by
      rw [← hl, show det3 δ (sheet j) (l • δ) = 0 by simp [det3]; ring, mul_zero]
    have h3 := convex_Iio (0 : ℝ) (mem_Iio.2 (show outward (isUpper j) * det3 δ (sheet j) f < 0 by
      linarith)) (mem_Iio.2 hF) (sub_nonneg.2 hr.2) hr.1 (by ring)
    refine (lt_irrefl (0 : ℝ)) (lt_of_le_of_lt (le_of_eq ?_) (mem_Iio.1 h3))
    rw [← h0]
    simp [det3]
    ring
  · have h4 := h2 hc
    have e : ((-1 : ℝ), (1 : ℝ), (1 : ℝ)) =
        (4 : ℝ) • revVector (legVector j (0, 0, faceSide j / 4)) := by
      rw [revVector_front]
      norm_num
    have e2 : ∀ a b w : ℝ × ℝ × ℝ, det3 a b ((4 : ℝ) • w) = 4 * det3 a b w := fun a b w => by
      simp [det3]
      ring
    rw [e, e2, det3_revVector_legVector] at h4
    have h5 := hsign (det3 δ (sheet j) (0, 0, faceSide j / 4))
    linarith

end FieldTheoryResults.Orbifold.Rigidity

end
