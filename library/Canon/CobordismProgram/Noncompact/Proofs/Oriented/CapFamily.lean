import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Restriction
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Standard
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FrameParams

/-!
# Caps in moving planes

A frame `v` of a plane in `ℝ^∞` places a cap: the point `w` of the open disc of radius two goes to
the point `w₀ v₀ + w₁ v₁` of the plane, with times `(0, w₀ ^ 2 + w₁ ^ 2)` and framed by the images
of the coordinate vectors.  The times see the disc only through the squared length, so turning the
frame by an orthogonal matrix turns the framing of the cap and nothing else.  A cap is a minimum
in the slots of the standard extremum, and caps of simplices of frames form a family of such
minima, equivariantly.

## Main definitions

* `CobordismProgram.Oriented.capPoint`, `capFrame`: a point of a cap and the frame there.
* `CobordismProgram.Oriented.capLabelled`: the caps of a family of frames, with labels zero.

## Main results

* `CobordismProgram.Oriented.mem_total_capLabelled`, `value_capLabelled`: points and values.
* `CobordismProgram.Oriented.isExtremumAt_capLabelled`: caps are minima.
* `CobordismProgram.Oriented.capPoint_turn`, `capFrame_turn`: turning.
-/

open CategoryTheory Opposite Set Filter Function Canon Canon.Bordism
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.Sites (dotForm dotForm_apply dotForm_self_pos standardGrid IsExtremumAt
  IsExtremumForm IsExtremum IsCentre IsPatchOf)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Oriented

/-- The times of a point of a cap: zero and the squared length. -/
def capTimes (w : Fin 2 → ℝ) : Fin 2 → ℝ := ![0, dotForm w w]

/-- The point of the cap in the plane of a frame under a point of the disc. -/
def capPoint (v : StableTuple 2) (w : Fin 2 → ℝ) : Bordism.Ambient 2 :=
  (w 0 • v 0 + w 1 • v 1, capTimes w)

/-- The frame of the cap at the point under a point of the disc. -/
def capFrame (v : StableTuple 2) (w : Fin 2 → ℝ) (j : Fin 2) : Bordism.Ambient 2 :=
  (v j, ![0, 2 * w j])

/-- The slots of a cap: both spans contain the slots zero and one. -/
abbrev capSlots (r : Fin 2) : Fin ((fun _ : Fin 2 ↦ 1) r + 1) →o Fin 2 := OrderHom.id

section Family

variable {l : ℕ} (u : C(Canon.TopologicalSimplex l, StableTuple 2)) (N : ℕ)

/-- The coordinates of a point of a cap among the first `N`. -/
def capCoords (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) (r : Fin N) : ℝ :=
  q.1 0 * u q.2 0 r + q.1 1 * u q.2 1 r

/-- The caps of a family of frames as a patch. -/
abbrev capPatches : Patches (Canon.TopologicalSimplex l) 2 1 where
  num := 1
  coords := N
  label _ := 0
  dom _ := {q | dotForm q.1 q.1 < 4}
  param _ q := (capCoords u N q, capTimes q.1)
  frame _ _ j := Pi.single j 1

/-- The caps are smooth along fibres. -/
theorem isSmoothAlongFibres_capPatches (i : Fin 1) :
    IsSmoothAlongFibres ((capPatches u N).param i) univ := by
  let g : (Fin 2 → ℝ) × (Fin 2 → Fin N → ℝ) → (Fin N → ℝ) × (Fin 2 → ℝ) :=
    fun z ↦ (z.1 0 • z.2 0 + z.1 1 • z.2 1, capTimes z.1)
  have hdot : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × (Fin 2 → Fin N → ℝ) ↦ dotForm z.1 z.1 :=
    (dotForm.contDiff.comp contDiff_fst).clm_apply contDiff_fst
  have hg : ContDiff ℝ ∞ g :=
    ((((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst).smul
      ((contDiff_apply ℝ (Fin N → ℝ) (0 : Fin 2)).comp contDiff_snd)).add
      (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).smul
        ((contDiff_apply ℝ (Fin N → ℝ) (1 : Fin 2)).comp contDiff_snd))).prodMk
      (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨contDiff_const, hdot⟩))
  exact IsSmoothAlongFibres.of_contDiff_param hg
    (φ := fun s j (r : Fin N) ↦ u s j r) (by fun_prop) univ

/-- The derivative of a cap. -/
theorem deriv_capPatches (i : Fin 1) (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l)
    (v : Fin 2 → ℝ) :
    (capPatches u N).deriv i q v = (capCoords u N (v, q.2), ![0, 2 * dotForm q.1 v]) := by
  set a : Fin 2 → Fin N → ℝ := fun j r ↦ u q.2 j r
  let L : (Fin 2 → ℝ) →L[ℝ] Fin N → ℝ :=
    (ContinuousLinearMap.proj 0).smulRight (a 0) + (ContinuousLinearMap.proj 1).smulRight (a 1)
  have hform : HasFDerivAt (fun w : Fin 2 → ℝ ↦ dotForm w w)
      (dotForm q.1 + dotForm.flip q.1) q.1 :=
    (dotForm.hasFDerivAt.clm_apply (hasFDerivAt_id q.1)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have h : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (capPatches u N).param i (w, q.2))
      (L.prod (ContinuousLinearMap.pi ![0, dotForm q.1 + dotForm.flip q.1])) q.1 := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · refine L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      funext r
      simp [L, a, capCoords]
    · simpa [capTimes] using hasFDerivAt_const (0 : ℝ) q.1
    · simpa [capTimes] using hform
  show fibreDeriv ((capPatches u N).param i) q v = _
  rw [show fibreDeriv ((capPatches u N).param i) q = _ from h.fderiv]
  refine Prod.ext (funext fun r ↦ by simp [L, a, capCoords])
    (funext (Fin.forall_fin_two.2 ⟨by simp, ?_⟩))
  simp [dotForm_apply]
  ring

variable {u N} (hu : ∀ s, LinearIndependent ℝ (u s)) (hN : ∀ s j r, N ≤ r → u s j r = 0)
include hN

/-- The point of the patch is the point of the cap. -/
theorem point_capPatches (i : Fin 1) (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) :
    (capPatches u N).point i q = capPoint (u q.2) q.1 := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  by_cases hr : r < N
  · simp [Patches.point, inclLinear, capPoint, capCoords, hr]
  · simp [Patches.point, inclLinear, capPoint, hr, hN _ _ r (not_lt.1 hr)]

/-- The pushed coordinate vectors are the frame of the cap. -/
theorem inclLinear_deriv_capPatches (i : Fin 1) (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l)
    (j : Fin 2) :
    inclLinear 2 N ((capPatches u N).deriv i q (Pi.single j 1)) = capFrame (u q.2) q.1 j := by
  rw [deriv_capPatches]
  refine Prod.ext (funext fun r ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · by_cases hr : r < N
    · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
        simp [inclLinear, capFrame, capCoords, hr]
    · simp [inclLinear, capFrame, hr, hN _ _ r (not_lt.1 hr)]
  · simp [inclLinear, capFrame]
  · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
      simp [inclLinear, capFrame, dotForm_apply]

include hu

omit hN in
/-- Coefficients whose combination vanishes everywhere vanish. -/
theorem eq_zero_of_smul_add_eq_zero {s : Canon.TopologicalSimplex l} {v : Fin 2 → ℝ}
    (h : v 0 • u s 0 + v 1 • u s 1 = 0) : v = 0 :=
  funext (Fintype.linearIndependent_iff.1 (hu s) v (by simpa [Fin.sum_univ_two] using h))

/-- Coefficients whose combination has no first coordinates vanish. -/
theorem eq_zero_of_capCoords {s : Canon.TopologicalSimplex l} {v : Fin 2 → ℝ}
    (h : capCoords u N (v, s) = 0) : v = 0 := by
  refine eq_zero_of_smul_add_eq_zero hu (s := s) (funext fun r ↦ ?_)
  by_cases hr : r < N
  · simpa [capCoords] using congrFun h ⟨r, hr⟩
  · simp [hN _ _ r (not_lt.1 hr)]

/-- The caps are placed in the standard grid. -/
theorem isPlaced_capPatches :
    (capPatches u N).IsPlaced (standardGrid (Canon.TopologicalSimplex l) capSlots) := by
  have hdot : Continuous fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l ↦ dotForm q.1 q.1 :=
    (dotForm.continuous.comp continuous_fst).clm_apply continuous_fst
  have hspan : ∀ q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l,
      capTimes q.1 ∈ (standardGrid (Canon.TopologicalSimplex l) capSlots).span q.2 ↔
        dotForm q.1 q.1 < 4 := fun q ↦ by
    have h0 : 0 ≤ dotForm q.1 q.1 := by
      rw [dotForm_apply]
      nlinarith
    simp [MovingGrid.span, Fin.forall_fin_two, standardGrid, Sites.Exchange.boxGrid, capTimes,
      mem_Ioo]
    intro
    linarith
  have hbound : ∀ q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l, dotForm q.1 q.1 < 4 →
      q.1 ∈ Metric.closedBall (0 : Fin 2 → ℝ) 2 := fun q hq ↦ by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    rw [dotForm_apply] at hq
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;>
      nlinarith
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  have hcont : Continuous ((capPatches u N).param 0) :=
    (continuousOn_univ.1 (isSmoothAlongFibres_capPatches u N 0).continuousOn)
  refine
    { isOpen := fun _ ↦ isOpen_lt hdot continuous_const
      smooth := fun i ↦ (isSmoothAlongFibres_capPatches u N i).mono (subset_univ _)
      continuousOn_frame := fun _ ↦ continuousOn_const
      inj := fun {s i i' w w'} _ _ e ↦ ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
      injective_deriv := fun {i q} _ v w e ↦ ?_
      frame_indep := fun _ ↦ ?_
      mem_span := fun {_ q} hq ↦ (hspan q).2 hq
      proper := fun i K hK hKD ↦ ?_
      bounded := fun i ↦ ?_
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · refine sub_eq_zero.1 (eq_zero_of_capCoords hu hN (s := s) (funext fun r ↦ ?_))
    have := congrFun (congrArg Prod.fst e :) r
    simp only [capCoords, Pi.sub_apply, Pi.zero_apply] at this ⊢
    linarith
  · rw [deriv_capPatches, deriv_capPatches] at e
    refine sub_eq_zero.1 (eq_zero_of_capCoords hu hN (s := q.2) (funext fun r ↦ ?_))
    have := congrFun (congrArg Prod.fst e :) r
    simp only [capCoords, Pi.sub_apply, Pi.zero_apply] at this ⊢
    linarith
  · convert (Pi.basisFun ℝ (Fin 2)).linearIndependent using 1
    ext j
    simp
  · have hc : Continuous fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l ↦
        (capTimes q.1, q.2) := (continuous_snd.comp hcont).prodMk continuous_snd
    refine ((isCompact_closedBall (0 : Fin 2 → ℝ) 2).prod isCompact_univ).of_isClosed_subset ?_
      fun q hq ↦ ⟨hbound q hq.1, mem_univ _⟩
    convert hK.isClosed.preimage hc using 1
    ext q
    exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨(hspan q).1 (hKD _ hq), hq⟩⟩
  · refine (((isCompact_closedBall (0 : Fin 2 → ℝ) 2).prod isCompact_univ).image
      (continuous_fst.comp hcont)).isBounded.subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨hbound q hq, mem_univ _⟩, by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl⟩
  · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
        norm_num [Patches.time, capTimes, standardGrid, Sites.Exchange.boxGrid] at hj
    · have hw : q.1 ≠ 0 := fun e ↦ by
        rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
          norm_num [Patches.time, capTimes, standardGrid, Sites.Exchange.boxGrid, e] at hj
      have h2 : (2 : ℝ) * dotForm q.1 q.1 ≠ 0 :=
        mul_ne_zero two_ne_zero (dotForm_self_pos hw).ne'
      refine ⟨(w 1 / (2 * dotForm q.1 q.1)) • q.1, fun r' hr' ↦ ?_⟩
      obtain rfl : r' = 1 := le_antisymm (Fin.le_last r') hr'
      rw [map_smul, deriv_capPatches]
      simp [h2]

end Family

section Labelled

variable {a : SimplexCategory} {u : C(Canon.TopologicalSimplex a.len, StableTuple 2)}
  {N : ℕ} (hu : ∀ s, LinearIndependent ℝ (u s)) (hN : ∀ s j r, N ≤ r → u s j r = 0)

/-- The caps of a family of frames over a simplex, with labels zero. -/
def capLabelled :
    StructuredFamily (fieldStructure labelType) 1 (fun _ : Fin 2 ↦ 1) a :=
  (isPlaced_capPatches hu hN).labelled (tag := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
    (ContinuousMap.id _)

/-- The points of the caps. -/
theorem mem_total_capLabelled (p : Point 2 a.len) :
    p ∈ (capLabelled hu hN).family.total ↔
      ∃ w, dotForm w w < 4 ∧ capPoint (u p.2) w = p.1 :=
  ((isPlaced_capPatches hu hN).mem_total_family_iff _ p).trans
    ⟨fun ⟨i, w, hw, he⟩ ↦ ⟨w, hw, (point_capPatches hN i (w, p.2)).symm.trans he⟩,
      fun ⟨w, hw, he⟩ ↦ ⟨(0 : Fin 1), w, hw, (point_capPatches hN 0 (w, p.2)).trans he⟩⟩

/-- The values of the caps: their frames, with label zero. -/
theorem value_capLabelled (p : (capLabelled hu hN).family.total) {w : Fin 2 → ℝ}
    (hw : dotForm w w < 4) (he : capPoint (u p.1.2) w = p.1.1) :
    value (capLabelled hu hN) p = (capFrame (u p.1.2) w, 0) :=
  ((isPlaced_capPatches hu hN).value_labelled (tag := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
    (ContinuousMap.id _) p (i := (0 : Fin 1)) (u := w) hw
      ((point_capPatches hN 0 (w, p.1.2)).trans he)).trans
    (Prod.ext (funext fun j ↦ inclLinear_deriv_capPatches hN 0 (w, p.1.2) j) rfl)

/-- **Caps are minima** in the slots of the standard extremum. -/
theorem isExtremumAt_capLabelled :
    IsExtremumAt 1 univ (0 : Fin 1) capSlots (capLabelled hu hN) := by
  have hp := isPlaced_capPatches hu hN
  set σ := capLabelled hu hN
  let φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ) :=
    (capPatches u N).param 0
  let F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ := fun q ↦ dotForm q.1 q.1
  let dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) := {q | dotForm q.1 q.1 < 4}
  have hφ : IsPatchOf σ.family.total univ dom φ :=
    hp.isPatchOf_labelled (tag := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const) (ContinuousMap.id _)
      (0 : Fin 1) fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  have hF : IsSmoothAlongFibres F univ :=
    (isSmoothAlongFibres_capPatches u N 0).comp_left
      ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _))
  have hd : ∀ w : Fin 2 → ℝ,
      HasFDerivAt (fun w ↦ dotForm w w) (dotForm w + dotForm.flip w) w := fun w ↦
    (dotForm.hasFDerivAt.clm_apply (hasFDerivAt_id w)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have ht : ∀ q ∈ dom, (φ q).2 1 = F q := fun q _ ↦ rfl
  have hsign : ∀ q v, v ≠ 0 → 0 < (1 : ℝ) * fibreDeriv (fibreDeriv F) q v v := fun q v hv ↦ by
    show 0 < 1 * fderiv ℝ (fderiv ℝ fun w ↦ dotForm w w) q.1 v v
    rw [show fderiv ℝ (fun w ↦ dotForm w w) = fun w ↦ (dotForm + dotForm.flip) w from
      funext fun w ↦ (hd w).fderiv, (dotForm + dotForm.flip).hasFDerivAt.fderiv]
    simpa [← two_mul] using dotForm_self_pos hv
  have h0 : ∀ s, ((0 : Fin 2 → ℝ), s) ∈ dom := fun s ↦ by simp [dom]
  have hcentre : ∀ s, IsCentre σ (inclLinear 2 N (φ (0, s))) s := fun s ↦
    (Sites.isCentre_iff hφ hF ht (h0 s)).2
      (show fderiv ℝ (fun w ↦ dotForm w w) 0 = 0 by rw [(hd 0).fderiv]; simp)
  have hσ : IsExtremum σ 1 := ⟨⟨N, dom, φ, F, hφ, hF, hsign, ht⟩, fun s ↦ ⟨_, hcentre s⟩⟩
  have he : ∀ s, Sites.centre σ s = inclLinear 2 N (φ (0, s)) := fun s ↦
    (hσ.eq_centre (hcentre s)).symm
  refine ⟨hσ, fun _ _ _ _ ↦ trivial, fun s ↦ ?_, fun s r ↦ ?_⟩
  · rw [he]
    exact ((capPatches u N).mem_piece_iff (ContinuousMap.id _) (fun _ ↦ (0 : Fin 1) = 0) _).2
      ⟨(0 : Fin 1), 0, rfl, h0 s, rfl⟩
  · rw [he]
    have hz : (inclLinear 2 N (φ (0, s))).2 = (0 : Fin 2 → ℝ) := by
      show capTimes 0 = 0
      exact funext (Fin.forall_fin_two.2 ⟨rfl, by simp [capTimes]⟩)
    rw [hz]
    refine OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · refine (Sites.slot_eq_zero_iff _).2 ?_
      simp [σ, capLabelled, Patches.IsPlaced.labelled, Patches.IsPlaced.family, MovingGrid.grid,
        standardGrid, Sites.Exchange.boxGrid]
    · refine (Sites.slot_eq_one_iff _).2 ?_
      simp [σ, capLabelled, Patches.IsPlaced.labelled, Patches.IsPlaced.family, MovingGrid.grid,
        standardGrid, Sites.Exchange.boxGrid]

end Labelled

/-- A point of a turned cap is a point of the cap. -/
theorem capPoint_turn (g : Matrix.orthogonalGroup (Fin 2) ℝ) (v : StableTuple 2)
    (w : Fin 2 → ℝ) :
    capPoint (Canon.frameSMul g v) w =
      capPoint v (Matrix.vecMul w (g : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine Prod.ext (funext fun r ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩))
  · simp [capPoint, Canon.frameSMul, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring
  · have hg := (Matrix.mem_orthogonalGroup_iff _ _).mp g.2
    have h : ∀ i k, (g : Matrix (Fin 2) (Fin 2) ℝ) i 0 * g.1 k 0 + g.1 i 1 * g.1 k 1 =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i k := fun i k ↦ by
      have e := congrFun (congrFun (show (g : Matrix (Fin 2) (Fin 2) ℝ) *
        (g : Matrix (Fin 2) (Fin 2) ℝ).transpose = 1 from hg) i) k
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using e
    have h00 := h 0 0
    have h01 := h 0 1
    have h11 := h 1 1
    simp at h00 h01 h11
    simp [capPoint, capTimes, dotForm_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination -(w 0 * w 0) * h00 - (2 * w 0 * w 1) * h01 - (w 1 * w 1) * h11

/-- The frame of a turned cap is the turned frame of the cap. -/
theorem capFrame_turn (g : Matrix.orthogonalGroup (Fin 2) ℝ) (v : StableTuple 2)
    (w : Fin 2 → ℝ) :
    capFrame (Canon.frameSMul g v) w =
      Canon.frameSMul g (capFrame v (Matrix.vecMul w (g : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hg := (Matrix.mem_orthogonalGroup_iff _ _).mp g.2
  have h : ∀ i k, (g : Matrix (Fin 2) (Fin 2) ℝ) i 0 * g.1 k 0 + g.1 i 1 * g.1 k 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i k := fun i k ↦ by
    have e := congrFun (congrFun (show (g : Matrix (Fin 2) (Fin 2) ℝ) *
      (g : Matrix (Fin 2) (Fin 2) ℝ).transpose = 1 from hg) i) k
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using e
  funext j
  refine Prod.ext (funext fun r ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp [capFrame, Canon.frameSMul, Fin.sum_univ_two]
  · simp [capFrame, Canon.frameSMul, Fin.sum_univ_two]
  · have h0 := h j 0
    have h1 := h j 1
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    · simp at h0 h1
      simp [capFrame, Canon.frameSMul, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      linear_combination -(2 * w 0) * h0 - (2 * w 1) * h1

end CobordismProgram.Oriented
