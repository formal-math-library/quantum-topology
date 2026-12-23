/-
The signs of plumbings are intersection signs.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The signs of plumbings

Let plumbed discs in an oriented four-manifold have orientation preserving thickenings, `ℂ × ℂ`
carrying the square of an orientation of `ℂ`.  At a pair of the plumbing the sum of the
differentials of the two cores is the differential of the first thickened disc after
`(u, w) ↦ (u, sheetFlip b w)`, so the intersection sign of the cores is `1` for the sign `true`
and `-1` for `false`.

## Main results

* `DiscEmbedding.intersectionSign_pair`: the sign of a pair.
-/

open Set Metric Function Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M] {ι : Type*}

/-- The orientation of `ℂ × ℂ` by two copies of one orientation of `ℂ`. -/
def squareOrientation (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    Manifold.Orientation 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) (_root_.Orientation.prod oc oc)

/-- The change of coordinates at a double point, as a linear equivalence. -/
def sheetFlipEquiv (b : Bool) : ℂ ≃ₗ[ℝ] ℂ :=
  if b then LinearEquiv.refl ℝ ℂ else Complex.conjLIE.toLinearEquiv

theorem sheetFlipEquiv_apply (b : Bool) (z : ℂ) : sheetFlipEquiv b z = sheetFlip b z := by
  cases b <;> simp [sheetFlipEquiv, sheetFlip]

/-- Conjugation reverses the orientations of `ℂ`. -/
theorem congr_sheetFlipEquiv (b : Bool) (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    _root_.Orientation.congr (sheetFlipEquiv b) oc = if b then oc else -oc := by
  cases b
  · rw [_root_.Orientation.congr_self]
    refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).2 ?_
    simp [sheetFlipEquiv, Complex.det_conjLIE]
  · exact _root_.Orientation.congr_refl_apply _

omit [FiniteDimensional ℝ EM] in
/-- **The sign of a pair.** Where the first disc preserves orientation, the cores cross at a
pair of the plumbing with the sign of the pair. -/
theorem intersectionSign_pair (D : PlumbedDiscs J M ι) (o : Manifold.Orientation J M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) {pq : (ι × ℂ) × (ι × ℂ)}
    (hpq : pq ∈ D.pairs)
    (hpos : (squareOrientation oc).PreservesAt o (D.toFun pq.1.1) (pq.1.2, 0)) :
    intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc) o (fun x => D.toFun pq.1.1 (x, 0))
      (fun x => D.toFun pq.2.1 (x, 0)) pq.1.2 pq.2.2 = if D.sign pq then 1 else -1 := by
  classical
  obtain ⟨⟨⟨i, x⟩, j, y⟩, hz⟩ : ∃ z, pq = z := ⟨_, rfl⟩
  subst hz
  simp only at hpos ⊢
  set b := D.sign ((i, x), (j, y)) with hb
  have hr := D.radius_pos
  have hn := D.norm_pairs _ hpq
  have hdom : ∀ {q : ℂ}, ‖q‖ + D.radius < 1 →
      (q, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun hq =>
    ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self hr⟩
  have hd : ∀ (k : ι) {p : ℂ × ℂ}, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius →
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (D.toFun k) p := fun k _ hp =>
    ((D.contMDiffOn k).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).mdifferentiableAt
      (by simp)
  have hx := hdom hn.1
  have hy := hdom hn.2
  set LF : ℂ →L[ℝ] ℂ := (sheetFlipEquiv b).toContinuousLinearEquiv.toContinuousLinearMap
  have hLF : ∀ z, LF z = sheetFlip b z := sheetFlipEquiv_apply b
  -- the core of the second disc is the first thickened disc over the fibre
  have heq : (fun q => D.toFun j (q, (0 : ℂ))) =ᶠ[𝓝 y]
      fun q => D.toFun i (x, LF (q - y)) := by
    filter_upwards [ball_mem_nhds y hr] with q hq
    rw [mem_ball_iff_norm] at hq
    have h := D.plumbed _ hpq 0 (sheetFlip b (q - y)) (by simpa using hr)
      (by rwa [show ‖sheetFlip b (q - y)‖ = ‖q - y‖ by cases b <;> simp [sheetFlip, -map_sub]])
    rw [← hb] at h
    simp only [add_zero, sheetFlip_sheetFlip, add_sub_cancel] at h
    rw [hLF, h, show sheetFlip b 0 = 0 by cases b <;> simp [sheetFlip]]
  have hp0 : D.toFun i (x, 0) = D.toFun j (y, 0) := by
    have := heq.self_of_nhds
    simp only [sub_self, map_zero] at this
    exact this.symm
  set inl : ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.id ℝ ℂ).prod 0
  set inr : ℂ →L[ℝ] ℂ × ℂ := (0 : ℂ →L[ℝ] ℂ).prod LF
  have hsum : ∀ u : ℂ × ℂ,
      sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J (fun q => D.toFun i (q, 0)) (fun q => D.toFun j (q, 0)) x y u =
        (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, 0) (u.1, sheetFlip b u.2)) := by
    rintro ⟨u, w⟩
    rw [sumDeriv_apply]
    have h1 : HasFDerivAt (fun q : ℂ => (q, (0 : ℂ))) inl x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)
    have h2 : HasFDerivAt (fun q : ℂ => (x, LF (q - y))) inr y := by
      refine (hasFDerivAt_const x y).prodMk ?_
      have hsub : HasFDerivAt (fun q : ℂ => q - y) (ContinuousLinearMap.id ℝ ℂ) y :=
        (hasFDerivAt_id y).sub_const y
      exact LF.hasFDerivAt.comp y hsub
    have e1 := ((hd i hx).hasMFDerivAt.comp x h1.hasMFDerivAt).mfderiv
    have e2 := mfderiv_comp_of_eq (I := 𝓘(ℝ, ℂ)) (x := y) (hd i hx)
      h2.hasMFDerivAt.mdifferentiableAt (by simp : (x, LF (y - y)) = (x, (0 : ℂ)))
    rw [h2.hasMFDerivAt.mfderiv] at e2
    rw [comp_def] at e1 e2
    rw [e1, heq.mfderiv_eq, e2]
    have hcore : ∀ {p : ℂ × ℂ}, p = (x, 0) → ∀ v : ℂ × ℂ,
        (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) p v) =
          (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, 0) v) := by
      rintro p rfl v
      rfl
    show (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, 0) (u, 0)) +
      (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, LF (y - y)) (0, LF w)) = _
    rw [hcore (by simp : (x, LF (y - y)) = (x, 0))]
    let L : ℂ × ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ × ℂ) J (D.toFun i) (x, 0)
    rw [hLF]
    exact (L.map_add (u, 0) (0, sheetFlip b w)).symm.trans (congrArg L (by simp))
  obtain ⟨A, hA, hAo⟩ := hpos
  let A' : (ℂ × ℂ) ≃ₗ[ℝ] EM := A
  set T := (LinearEquiv.refl ℝ ℂ).prodCongr (sheetFlipEquiv b)
  have hL : ∀ u, sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J (fun q => D.toFun i (q, 0))
      (fun q => D.toFun j (q, 0)) x y u = (T.trans A') u := fun u => by
    rw [hsum]
    exact (hA _).symm.trans (congrArg A (Prod.ext rfl (sheetFlipEquiv_apply b u.2).symm))
  have hbij : Bijective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J (fun q => D.toFun i (q, 0))
      (fun q => D.toFun j (q, 0)) x y) := by
    rw [show (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J (fun q => D.toFun i (q, 0))
      (fun q => D.toFun j (q, 0)) x y : ℂ × ℂ → EM) = T.trans A' from funext hL]
    exact (T.trans A').bijective
  have hprod : _root_.Orientation.congr A' (_root_.Orientation.prod oc oc) =
      (show _root_.Orientation ℝ EM (Fin (finrank ℝ EM)) from o.toFun (D.toFun i (x, 0))) := hAo
  unfold intersectionSign
  rw [dif_pos ⟨hp0, hbij⟩]
  change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ hbij)
      (_root_.Orientation.prod oc oc) =
    (show _root_.Orientation ℝ EM (Fin (finrank ℝ EM)) from o.toFun (D.toFun i (x, 0)))
      then (1 : ℤ) else -1) = _
  rw [show LinearEquiv.ofBijective _ hbij = T.trans A' from LinearEquiv.ext hL,
    _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod,
    _root_.Orientation.congr_refl_apply, congr_sheetFlipEquiv, ← hprod]
  cases b
  · rw [if_neg (by decide : ¬(false = true)), if_neg (by decide : ¬(false = true)), if_neg]
    rw [_root_.Orientation.prod_neg_right, _root_.Orientation.congr_neg]
    exact (Ray.ne_neg_self _).symm
  · rw [if_pos rfl, if_pos rfl, if_pos rfl]

end DiscEmbedding
