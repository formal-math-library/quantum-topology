import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Part

/-!
# Lowering the square of a corner to a minimum

The square of the corner of a cancelling pair of sign one holds the lower critical point and the
inflection of the standard cubic.  Lowering its upper interval of the last time below the origin
keeps the square among bordisms with minima and its boundary without critical points, and ends at
a member with an extremum form: the last time is there a convex profile plus a square.

## Main definitions

* `CobordismLow.Sites.cornerGrid`: the moving intervals of the square.
* `CobordismLow.Sites.PairData.cornerPath`: the path of squares at a parameter of the pair data.
* `CobordismLow.Sites.PairData.cornerEnd`: the square at the end of the path.

## Main results

* `CobordismLow.Sites.PairData.cornerPath_mem_minimumSub`, `cornerPath_mem_noCriticalSub`.
* `CobordismLow.Sites.PairData.cornerPath_start`: the path starts at the square of the pair.
* `CobordismLow.Sites.PairData.isExtremumAt_cornerEnd`: the end is a minimum.
* `CobordismLow.Sites.PairData.pairMap_mem_noCriticalSub_cornerBoundary`: the boundary of the
  corner.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (Index unitIndex pairIndex vertexMap boundary part corep)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismLow.Sites

/-- A convex function on the line which is the standard cubic on the right of one quarter. -/
theorem exists_convexProfile :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ X, 0 < deriv (deriv G) X) ∧
      ∀ X, 1 / 4 < X → G X = pairProfile 0 X := by
  let h : ℝ → ℝ := fun X ↦
    3 * (Real.smoothTransition (8 * X - 1) * X + (1 - Real.smoothTransition (8 * X - 1)))
  have hh : ContDiff ℝ ∞ h := by
    have := Real.smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun X : ℝ ↦ 8 * X - 1)
    exact contDiff_const.mul ((this.mul contDiff_id).add (contDiff_const.sub this))
  have hpos : ∀ X, 0 < h X := fun X ↦ by
    have h0 := Real.smoothTransition.nonneg (8 * X - 1)
    have h1 := Real.smoothTransition.le_one (8 * X - 1)
    rcases le_or_gt X (1 / 8) with hX | hX
    · simp [h, Real.smoothTransition.zero_of_nonpos (show 8 * X - 1 ≤ 0 by linarith)]
    · simp only [h]
      nlinarith
  have heq : ∀ X, 1 / 4 < X → h X = 3 * X := fun X hX ↦ by
    simp [h, Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * X - 1 by linarith)]
  let G₁ : ℝ → ℝ := fun X ↦ ∫ t in (1 : ℝ)..X, h t
  have hG₁ : ∀ X, HasDerivAt G₁ (h X) X := fun X ↦
    (hh.continuous.integral_hasStrictDerivAt 1 X).hasDerivAt
  have hd₁ : deriv G₁ = h := funext fun X ↦ (hG₁ X).deriv
  have hG₁c : ContDiff ℝ ∞ G₁ :=
    contDiff_infty_iff_deriv.2 ⟨fun X ↦ (hG₁ X).differentiableAt, by rwa [hd₁]⟩
  let G : ℝ → ℝ := fun X ↦ -1 + ∫ t in (1 : ℝ)..X, G₁ t
  have hG : ∀ X, HasDerivAt G (G₁ X) X := fun X ↦
    (hG₁c.continuous.integral_hasStrictDerivAt 1 X).hasDerivAt.const_add _
  have hd : deriv G = G₁ := funext fun X ↦ (hG X).deriv
  refine ⟨G, contDiff_infty_iff_deriv.2 ⟨fun X ↦ (hG X).differentiableAt, by rwa [hd]⟩,
    fun X ↦ by rw [hd, hd₁]; exact hpos X, fun X hX ↦ ?_⟩
  have hS : _root_.IsPreconnected (Ioi (1 / 4 : ℝ)) := isPreconnected_Ioi
  have h1 : (1 : ℝ) ∈ Ioi (1 / 4 : ℝ) := by norm_num
  have e₁ : EqOn G₁ (fun X ↦ 3 * X ^ 2 / 2 - 3 / 2) (Ioi (1 / 4)) := by
    refine isOpen_Ioi.eqOn_of_deriv_eq hS
      (fun X _ ↦ (hG₁ X).differentiableAt.differentiableWithinAt)
      (fun X _ ↦ by fun_prop) (fun X hX ↦ ?_) h1 (by norm_num [G₁])
    rw [hd₁, heq X hX]
    rw [((((hasDerivAt_pow 2 X).const_mul 3).div_const 2).sub_const (3 / 2)).deriv]
    norm_num
    ring
  refine isOpen_Ioi.eqOn_of_deriv_eq hS (fun X _ ↦ (hG X).differentiableAt.differentiableWithinAt)
    (fun X _ ↦ (hasDerivAt_pairProfile 0 X).differentiableAt.differentiableWithinAt)
    (fun X hX ↦ ?_) h1 (by norm_num [G, pairProfile]) hX
  rw [hd, e₁ hX, (hasDerivAt_pairProfile 0 X).deriv]
  norm_num

/-- The fibre derivative of a profile plus a square. -/
theorem fibreDeriv_profile_add_sq {Q : Type*} {G : ℝ → ℝ}
    (hG : Differentiable ℝ G) (q : (Fin 2 → ℝ) × Q) (v : Fin 2 → ℝ) :
    fibreDeriv (fun q : (Fin 2 → ℝ) × Q ↦ G (q.1 0) + q.1 1 ^ 2) q v =
      deriv G (q.1 0) * v 0 + 2 * q.1 1 * v 1 := by
  have e := ((hG (q.1 0)).hasDerivAt.comp_hasFDerivAt q.1
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) q.1)).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) q.1).pow 2)
  rw [show fibreDeriv (fun q : (Fin 2 → ℝ) × Q ↦ G (q.1 0) + q.1 1 ^ 2) q = _ from e.fderiv]
  simp [mul_comm, mul_left_comm]

/-- A convex profile plus a square has a positive Hessian along the fibres. -/
theorem fibreDeriv_fibreDeriv_profile_add_sq_pos {Q : Type*} [TopologicalSpace Q] {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hG₂ : ∀ X, 0 < deriv (deriv G) X) (q : (Fin 2 → ℝ) × Q)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < fibreDeriv (fibreDeriv fun q : (Fin 2 → ℝ) × Q ↦ G (q.1 0) + q.1 1 ^ 2) q v v := by
  set F : (Fin 2 → ℝ) × Q → ℝ := fun q ↦ G (q.1 0) + q.1 1 ^ 2
  have hF : IsSmoothAlongFibres F univ := IsSmoothAlongFibres.of_contDiff
    (g := fun u : Fin 2 → ℝ ↦ G (u 0) + u 1 ^ 2)
    ((hG.comp (contDiff_apply ℝ ℝ 0)).add ((contDiff_apply ℝ ℝ 1).pow 2))
  have e₀ : (fun u : Fin 2 → ℝ ↦ fibreDeriv F (u, q.2) v) =
      fun u ↦ deriv G (u 0) * v 0 + 2 * u 1 * v 1 :=
    funext fun u ↦ fibreDeriv_profile_add_sq (hG.differentiable (by simp)) (u, q.2) v
  have hd₂ : HasDerivAt (deriv G) (deriv (deriv G) (q.1 0)) (q.1 0) :=
    ((contDiff_infty_iff_deriv.1 hG).2.differentiable (by simp) (q.1 0)).hasDerivAt
  have hd' := ((hd₂.comp_hasFDerivAt q.1 (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) q.1)).mul_const
    (v 0)).add (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) q.1).const_mul 2).mul_const (v 1))
  have hdiff : DifferentiableAt ℝ (fun u ↦ fibreDeriv F (u, q.2)) q.1 :=
    ((hF.fibreDeriv isOpen_univ).hasFDerivAt (q := q) trivial).differentiableAt
  have key : fibreDeriv (fibreDeriv F) q v v =
      fderiv ℝ (fun u : Fin 2 → ℝ ↦ fibreDeriv F (u, q.2) v) q.1 v := by
    rw [fderiv_clm_apply hdiff (differentiableAt_const v)]
    simp [fibreDeriv]
  rw [key, e₀, show fderiv ℝ (fun u : Fin 2 → ℝ ↦ deriv G (u 0) * v 0 + 2 * u 1 * v 1) q.1 =
    _ from hd'.fderiv]
  have h2 := hG₂ (q.1 0)
  simp
  rcases not_and_or.1 fun h' ↦ hv (funext (Fin.forall_fin_two.2 h')) with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 1)]
  · nlinarith [mul_self_nonneg (v 0), mul_self_pos.2 h]

/-- Below the upper time of the corner the standard cubic plus a square lies right of one
quarter. -/
theorem quarter_lt_of_pairProfile_add_sq_lt {X Y : ℝ} (hX : -5 / 8 < X)
    (h : pairProfile 0 X + Y ^ 2 < -3 / 8) : 1 / 4 < X := by
  by_contra hX'
  have hX' : X ≤ 1 / 4 := not_lt.1 hX'
  have hlo : -3 / 8 ≤ pairProfile 0 X := by
    rw [pairProfile]
    rcases le_or_gt X 0 with hn | hn
    · nlinarith [mul_self_nonneg X]
    · nlinarith [mul_pos (mul_pos hn hn) hn]
  nlinarith

/-- The left ends of the intervals of the square. -/
def cornerLo (t : ℝ) : Fin 2 → Fin 2 → ℝ := ![![-5 / 8, 3], ![-3, 1 / 16 - 9 / 16 * t]]

/-- The right ends of the intervals of the square. -/
def cornerHi (t : ℝ) : Fin 2 → Fin 2 → ℝ := ![![-3 / 8, 4], ![-2, 1 / 8 - t / 2]]

/-- The intervals of the square of the corner, the upper one lowered along the path. -/
def cornerGrid : MovingGrid I fun r ↦ (unitIndex r).len where
  lo r j := ⟨fun t ↦ cornerLo t r j, by
    change Fin 2 at j
    fin_cases r <;> fin_cases j <;> simp [cornerLo] <;> fun_prop⟩
  hi r j := ⟨fun t ↦ cornerHi t r j, by
    change Fin 2 at j
    fin_cases r <;> fin_cases j <;> simp [cornerHi] <;> fun_prop⟩
  lo_lt_hi r j t := by
    change Fin 2 at j
    show cornerLo t r j < cornerHi t r j
    have := t.2.1; have := t.2.2
    fin_cases r <;> fin_cases j <;> simp [cornerLo, cornerHi] <;> linarith
  monotone_lo r t := Fin.monotone_iff_le_succ.2 fun i ↦ by
    have := t.2.2
    fin_cases r <;> fin_cases i <;> simp [cornerLo] <;> linarith
  monotone_hi r t := Fin.monotone_iff_le_succ.2 fun i ↦ by
    have := t.2.2
    fin_cases r <;> fin_cases i <;> simp [cornerHi] <;> linarith

/-- The simplices of the interval read in the interval. -/
def intervalReading : DimensionOne.SimplexReading (Δ[1] : SSet.{0}) I where
  read _ x := edgeParam x
  read_map _ _ f x := edgeParam_map f x

/-- The standard cubic is above the lowered interval on the cut. -/
theorem cornerHi_lt_pairProfile {t X : ℝ} (h0 : 0 ≤ t) (b : Fin 2) (h1 : -5 / 8 ≤ X)
    (h2 : X ≤ -3 / 8) : cornerHi t 1 b < pairProfile 0 X := by
  have := (pairProfile_cut_left h1 h2).1
  fin_cases b <;> simp [cornerHi] <;> linarith

variable {P : Type} [TopologicalSpace P]

namespace PairData

variable (A : PairData P 1) (p : P)

/-- The profile of the square gives fold models on all faces of the square. -/
theorem isFoldModel_corner {d : Index 2} (z : Index.mk 1 unitIndex ⟶ d) :
    IsFoldModel (faceGrid cornerGrid z) (fun q ↦ pairProfile 0 q.1) 1
      (ContinuousMap.const ((Fin 2 → ℝ) × I) (A.frame p)) (colour z) where
  ne_zero := one_ne_zero
  smooth := IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop)
  continuousOn_frame := continuousOn_const
  frame_indep _ _ := linearIndependent_of_frameDet (A.aligned p 0).1
  first _ s X j ht hX := by
    have hμ : pairProfile 0 X ∈ Ioo (cornerLo s 1 (vertexMap z 1 0))
        (cornerHi s 1 (vertexMap z 1 (Fin.last _))) := ht 1
    have hX' : X ∈ Icc (cornerLo s 0 (vertexMap z 0 j)) (cornerHi s 0 (vertexMap z 0 j)) := hX
    generalize vertexMap z 0 j = c at hX'
    generalize vertexMap z 1 (Fin.last _) = b at hμ
    change Fin 2 at c b
    fin_cases c
    · exact absurd hμ.2 (cornerHi_lt_pairProfile s.2.1 b (by simpa [cornerLo] using hX'.1)
        (by simpa [cornerHi] using hX'.2)).not_gt
    · have := pairProfile_right (t := 0) le_rfl (by simpa [cornerLo] using hX'.1)
      have := s.2.1
      fin_cases b <;> simp [cornerHi] at hμ <;> linarith [hμ.2]
  last _ s X j _ hd hI := by
    have hI' : pairProfile 0 X ∈ Icc (cornerLo s 1 (vertexMap z 1 j))
        (cornerHi s 1 (vertexMap z 1 j)) := hI
    generalize vertexMap z 1 j = a at hI'
    change Fin 2 at a
    have := s.2.1
    have := s.2.2
    rcases pairProfile_zero_critical hd with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hI' <;>
      fin_cases a <;> simp [cornerLo, cornerHi] at hI' <;> linarith [hI'.1, hI'.2]

/-- The label of the squares of the path. -/
def cornerLabelAt : C((Fin 2 → ℝ) × I, ℝ × ℝ) :=
  ContinuousMap.const _ (A.label p)

/-- **The path of squares.** -/
def cornerPath : corep (Index.mk 1 unitIndex) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    Opens.fieldBord labelType :=
  foldMap (A.cornerLabelAt p) (𝟙 _) (fun x ↦ A.isFoldModel_corner p x) intervalReading

/-- A point of the fold over a face of the square which is critical is the minimum, and the face
has both vertices in both directions. -/
theorem critical_of_mem_span {d : Index 2} {z : Index.mk 1 unitIndex ⟶ d} {s : I} {X : ℝ}
    (ht : ![X, pairProfile 0 X] ∈ (faceGrid cornerGrid z).span s)
    (hd : deriv (pairProfile 0) X = 0) :
    X = 1 ∧ ∀ r : Fin 2, vertexMap z r 0 = (0 : Fin 2) ∧
      vertexMap z r (Fin.last _) = (1 : Fin 2) := by
  have h0 : X ∈ Ioo (cornerLo s 0 (vertexMap z 0 0))
      (cornerHi s 0 (vertexMap z 0 (Fin.last _))) := ht 0
  have h1 : pairProfile 0 X ∈ Ioo (cornerLo s 1 (vertexMap z 1 0))
      (cornerHi s 1 (vertexMap z 1 (Fin.last _))) := ht 1
  have := s.2.1
  have := s.2.2
  rcases pairProfile_zero_critical hd with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · rw [e] at h1
    refine ⟨rfl, Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · refine (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right fun h ↦ ?_
      rw [h] at h0
      simp [cornerLo] at h0
    · refine (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun h ↦ ?_
      rw [h] at h0
      simp [cornerHi] at h0
      linarith [h0.2]
    · refine (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right fun h ↦ ?_
      rw [h] at h1
      simp [cornerLo] at h1
      linarith [h1.1]
    · refine (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun h ↦ ?_
      rw [h] at h1
      simp [cornerHi] at h1
  · rw [e] at h1
    generalize vertexMap z 1 (Fin.last _) = b at h1
    change Fin 2 at b
    fin_cases b <;> simp [cornerHi] at h1 <;> linarith [h1.2]

/-- **The squares have only minima.** -/
theorem cornerPath_mem_minimumSub {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (y : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l) :
    Generation.minimumSub.Mem (((A.cornerPath p).app d).app l y) :=
  (A.isFoldModel_corner p y.1).hasCriticalPointsIn (A.cornerLabelAt p).continuous.continuousOn
    (intervalReading.read y.2) isOpenCondition_isMinimum.isKernelDetermined
    (fun _ _ ↦ (A.aligned p 0).1) fun _ s X ht hd J hJ ↦ by
      obtain ⟨rfl, -⟩ := critical_of_mem_span ht hd
      refine IsAligned.isMinimum (A.aligned p _) hJ.hessian ?_
      rw [(iteratedDeriv_pairProfile 0 1).2.1]
      norm_num

/-- **The boundary of the squares has no critical points.** -/
theorem cornerPath_mem_noCriticalSub {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (y : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)
    (hy : Local.face (y.1 : Index.mk 1 unitIndex ⟶ d) ∈ boundary 1 unitIndex) :
    Generation.noCriticalSub.Mem (((A.cornerPath p).app d).app l y) :=
  (A.isFoldModel_corner p y.1).hasCriticalPointsIn (A.cornerLabelAt p).continuous.continuousOn
    (intervalReading.read y.2) isOpenCondition_false.isKernelDetermined
    (fun _ _ ↦ (A.aligned p 0).1) fun hs s X ht hd J _ ↦ by
      obtain ⟨-, hv⟩ := critical_of_mem_span ht hd
      rw [Local.boundary_eq_hullBoundary] at hy
      refine hy ⟨fun r ↦ ?_, Finset.eq_univ_of_forall fun β ↦ ?_⟩
      · exact ⟨Finset.mem_image.2 ⟨0, Finset.mem_univ _, (hv r).1⟩,
          Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, (hv r).2⟩⟩
      · rw [Subsingleton.elim (α := Fin 1) β 0]
        exact (isSome_colour_iff _).1 hs

/-- The square at the end of the path. -/
def cornerEnd : ((Opens.fieldBord labelType).obj (Index.mk 1 unitIndex)).obj (op ⦋0⦌) :=
  (A.isFoldModel_corner p (𝟙 (Index.mk 1 unitIndex))).labelled
    (A.cornerLabelAt p).continuous.continuousOn (ContinuousMap.const _ 1) (a := ⦋0⦌)

/-- **The end of the path is a minimum.** -/
theorem isExtremumAt_cornerEnd :
    IsExtremumAt 1 univ (0 : Fin 1) (fun _ ↦ OrderHom.id)
      (A.cornerEnd p : StructuredFamily (fieldStructure labelType) _ _ _) := by
  obtain ⟨G, hG, hG₂, hGeq⟩ := exists_convexProfile
  set z : Index.mk 1 unitIndex ⟶ Index.mk 1 unitIndex := 𝟙 _
  set h := A.isFoldModel_corner p z
  set g : C(Canon.TopologicalSimplex 0, I) := ContinuousMap.const _ 1
  have hv : ∀ r x, vertexMap z r x = x := fun _ _ ↦ rfl
  have hsome : (colour z).isSome := (isSome_colour_iff z).2 (by
    rw [Local.face, Local.mem_labels]
    exact Fin.succ_ne_zero (0 : Fin 1))
  have hP := h.isPatchOf (A.cornerLabelAt p).continuous.continuousOn g (a := ⦋0⦌)
  let F : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0 → ℝ := fun q ↦ G (q.1 0) + q.1 1 ^ 2
  have hF : IsSmoothAlongFibres F univ := IsSmoothAlongFibres.of_contDiff
    (g := fun u : Fin 2 → ℝ ↦ G (u 0) + u 1 ^ 2)
    ((hG.comp (contDiff_apply ℝ ℝ 0)).add ((contDiff_apply ℝ ℝ 1).pow 2))
  have hfd := fibreDeriv_profile_add_sq (Q := Canon.TopologicalSimplex 0)
    (hG.differentiable (by simp))
  have hsign : ∀ q v, v ≠ 0 → 0 < (1 : ℝ) * fibreDeriv (fibreDeriv F) q v v := fun q v hv ↦ by
    simpa [F] using fibreDeriv_fibreDeriv_profile_add_sq_pos hG hG₂ q hv
  -- the patch lies on the right of one quarter
  have hdom : ∀ q : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0,
      foldTimes 1 (fun q ↦ pairProfile 0 q.1) (q.1, g q.2) ∈ (faceGrid cornerGrid z).span (g q.2) →
      1 / 4 < q.1 0 := fun q hq ↦ by
    have h0 : q.1 0 ∈ Ioo (-5 / 8 : ℝ) 4 := hq 0
    have h1 : foldTimes 1 (fun q ↦ pairProfile 0 q.1) (q.1, g q.2) 1 ∈
        Ioo (cornerLo 1 1 0) (cornerHi 1 1 1) := hq 1
    refine quarter_lt_of_pairProfile_add_sq_lt h0.1 (Y := q.1 1) ?_
    norm_num [foldTimes, cornerLo, cornerHi, g] at h1 ⊢
    linarith [h1.2]
  let φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0 → (Fin 3 → ℝ) × (Fin 2 → ℝ) := fun q ↦
    (Patches.markPoint 0 q.1, foldTimes 1 (fun q ↦ pairProfile 0 q.1) (q.1, g q.2))
  let U : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex 0) := {q | (colour z).isSome ∧
    foldTimes 1 (fun q ↦ pairProfile 0 q.1) (q.1, g q.2) ∈ (faceGrid cornerGrid z).span (g q.2)}
  have ht : ∀ q ∈ U, (φ q).2 1 = F q := fun q hq ↦ by
    simp [φ, F, foldTimes, hGeq _ (hdom q hq.2)]
  have hform : IsExtremumForm 1 (StructuredFamily.family
      (A.cornerEnd p : StructuredFamily (fieldStructure labelType) _ _ _)).total univ :=
    ⟨3, _, φ, F, hP, hF, hsign, ht⟩
  let u₀ : Fin 2 → ℝ := ![1, 0]
  have hval : ∀ s r, foldTimes 1 (fun q ↦ pairProfile 0 q.1) (u₀, g s) r = ![(1 : ℝ), -1] r :=
    fun s r ↦ by fin_cases r <;> norm_num [foldTimes, u₀, pairProfile]
  have hbox : ∀ r : Fin 2, ![(1 : ℝ), -1] r ∈ Ioo (cornerLo 1 r 0) (cornerHi 1 r 1) ∧
      ![(1 : ℝ), -1] r < cornerLo 1 r 1 := fun r ↦ by
    fin_cases r <;> norm_num [cornerLo, cornerHi]
  have hu₀ : ∀ s : Canon.TopologicalSimplex 0, foldTimes 1 (fun q ↦ pairProfile 0 q.1)
      (u₀, g s) ∈ (faceGrid cornerGrid z).span (g s) := fun s r ↦
    (hval s r).symm ▸ (hbox r).1
  have hG₁ : deriv G 1 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := pairProfile 0) (Filter.eventually_of_mem
      (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi (1 / 4 : ℝ) by norm_num)) fun X hX ↦ hGeq X hX),
      (iteratedDeriv_pairProfile 0 1).1]
    norm_num
  have hcentre : ∀ s, IsCentre (A.cornerEnd p : StructuredFamily (fieldStructure labelType) _ _ _)
      (inclLinear 2 3 (φ (u₀, s))) s := fun s ↦
    (isCentre_iff hP hF ht (q := (u₀, s)) ⟨hsome, hu₀ s⟩).2
      (ContinuousLinearMap.ext fun v ↦ by simp [F, hfd, u₀, hG₁])
  have hσ : IsExtremum (A.cornerEnd p : StructuredFamily (fieldStructure labelType) _ _ _) 1 :=
    ⟨hform, fun s ↦ ⟨_, hcentre s⟩⟩
  have he : ∀ s, Sites.centre (A.cornerEnd p : StructuredFamily (fieldStructure labelType) _ _ _)
      s = inclLinear 2 3 (φ (u₀, s)) := fun s ↦ (hσ.eq_centre (hcentre s)).symm
  refine ⟨hσ, fun _ _ _ _ ↦ trivial, fun s ↦ ?_, fun s r ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 (hσ.isCentre_centre s).1
    exact Subsingleton.elim (α := Fin 1) β 0 ▸ hβ
  · refine (congrArg (fun c ↦ slot _ (c.2 r) s) (he s)).trans
      (OrderHom.ext _ _ (funext fun j ↦ ?_))
    have hx : (inclLinear 2 3 (φ (u₀, s))).2 r = ![(1 : ℝ), -1] r := hval s r
    change Fin 2 at j
    fin_cases j
    · exact (slot_eq_zero_iff (0 : Fin 2)).2 ((hbox r).1.1.le.trans_eq hx.symm)
    · exact (slot_eq_one_iff (1 : Fin 2)).2 (hx.trans_lt (hbox r).2)

/-- **The path ends at the end square.** -/
theorem cornerPath_end :
    ((Local.insertParam (corep (Index.mk 1 unitIndex))
        ((SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫
          A.cornerPath p).app (Index.mk 1 unitIndex)).app (op ⦋0⦌) (𝟙 _) = A.cornerEnd p := by
  refine IsFoldModel.labelled_congr (A.isFoldModel_corner p (𝟙 (Index.mk 1 unitIndex)))
    (A.cornerLabelAt p).continuous.continuousOn _ (A.isFoldModel_corner p _)
    (A.cornerLabelAt p).continuous.continuousOn _ rfl (funext fun r ↦ ?_) (fun _ _ ↦ rfl)
    fun u s' _ ↦ ⟨rfl, rfl⟩
  have h1 : ∀ s', intervalReading.read ((Δ[1] : SSet.{0}).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 1)) s' = 1 :=
    fun s' ↦ by
      rw [intervalReading.read_map]
      exact Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 1 _).trans (by simp))
  refine IntervalFamily.ext (funext fun j ↦ funext fun s' ↦ ?_)
    (funext fun j ↦ funext fun s' ↦ ?_)
  all_goals
    simp only [MovingGrid.grid]
    exact congrArg _ (h1 s')

variable [T2Space P] {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The path starts at the square of the pair.** -/
theorem cornerPath_start (c : corep (Index.mk 1 unitIndex) ⟶
      (part Local.pairRegion).toDiagram)
    (hc : c ≫ (part Local.pairRegion).ι =
      Local.faceMap Local.cornerVertices (Function.Embedding.refl (Fin 1)))
    (s : S _⦋0⦌) (hs : Rd.read s = ContinuousMap.const _ p) :
    Local.insertParam (corep (Index.mk 1 unitIndex))
        ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ A.cornerPath p =
      c ≫ Local.insertParam (part Local.pairRegion).toDiagram s ≫ A.pairMap Rd := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  have hcz : ((c.app d).app l z).1 =
      Local.faceHom Local.cornerVertices (Function.Embedding.refl (Fin 1)) ≫ z := by
    have := congrArg (fun f : _ ⟶ _ ↦ (f.app d).app l) hc
    exact ConcreteCategory.congr_hom this z
  refine IsFoldModel.labelled_congr (A.isFoldModel_corner p z)
    (A.cornerLabelAt p).continuous.continuousOn _
    (A.isFoldModel_pair ((c.app d).app l z).1 ((c.app d).app l z).2)
    A.labelAt.continuous.continuousOn _ ?_ (funext fun r ↦ ?_) (fun _ _ ↦ rfl) fun u s' _ ↦ ?_
  · exact (colour_faceHom_comp _ z).symm.trans (congrArg colour hcz).symm
  · have hv : ∀ j, vertexMap (((c.app d).app l z).1 : Index.mk 1 pairIndex ⟶ d) r j =
        Local.cornerVertices r (vertexMap (z : Index.mk 1 unitIndex ⟶ d) r j) := fun j ↦ by
      rw [hcz]; rfl
    have h0 : ∀ s', (intervalReading.read ((Δ[1] : SSet.{0}).map
        (SimplexCategory.const l.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 0)) s' : ℝ) = 0 :=
      fun s' ↦ by
        rw [intervalReading.read_map]
        exact (edgeParam_const (L := op ⦋0⦌) 0 _).trans (by simp)
    refine IntervalFamily.ext (funext fun j ↦ funext fun s' ↦ ?_)
      (funext fun j ↦ funext fun s' ↦ ?_)
    all_goals
      simp only [MovingGrid.grid, MovingGrid.reindex]
      simp only [hv]
      generalize vertexMap (z : Index.mk 1 unitIndex ⟶ d) r j = a
      change Fin 2 at a
      fin_cases r <;> fin_cases a <;>
        simp [cornerGrid, cornerLo, cornerHi, pairGrid, Exchange.boxGrid,
          Local.boxVertices] <;>
        first
          | rfl
          | (erw [h0]; norm_num; rfl)
  · have hp : Rd.read (S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s) s' = p := by
      rw [Rd.read_map, hs]
      rfl
    exact ⟨congrArg A.frame hp, congrArg A.label hp⟩

/-- **The configuration has no critical points over the boundary of the corner.** -/
theorem pairMap_mem_noCriticalSub_cornerBoundary {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (y : (((part Local.pairRegion).toDiagram ⋙ tensorRight S).obj d).obj l)
    (hy : Local.face (y.1.1 : Index.mk 1 pairIndex ⟶ d) ∈ Local.cornerBoundary) :
    Generation.noCriticalSub.Mem (((A.pairMap Rd).app d).app l y) :=
  (A.isFoldModel_pair y.1.1 y.1.2).hasCriticalPointsIn A.labelAt.continuous.continuousOn
    (Rd.read y.2) isOpenCondition_false.isKernelDetermined (fun q _ ↦ (A.aligned q.2 0).1)
    fun hs _ X ht hd J _ ↦ by
      obtain ⟨⟨⟨ha, hb⟩, hno⟩, hsq⟩ := hy
      have hl := (isSome_colour_iff (d := d) y.1.1).1 hs
      have ht₀ : X ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (vertexMap y.1.1 0 0))
          ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (vertexMap y.1.1 0 (Fin.last _))) := ht 0
      have ht₁ : pairProfile 0 X ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (vertexMap y.1.1 1 0))
          ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (vertexMap y.1.1 1 (Fin.last _))) := ht 1
      have hmem : ∀ r j, vertexMap (d := d) y.1.1 r j ∈ (Local.face (d := d) y.1.1).1 r :=
        fun r j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have h₀ := hmem 0 0
      have h₀' := hmem 0 (Fin.last _)
      have h₁ := hmem 1 0
      have h₁' := hmem 1 (Fin.last _)
      generalize vertexMap (d := d) y.1.1 0 0 = a at ht₀ h₀
      generalize vertexMap (d := d) y.1.1 0 (Fin.last _) = b at ht₀ h₀'
      generalize vertexMap (d := d) y.1.1 1 0 = a' at ht₁ h₁
      generalize vertexMap (d := d) y.1.1 1 (Fin.last _) = b' at ht₁ h₁'
      change Fin 4 at a b
      change Fin 3 at a' b'
      have ha₁ : 1 ≤ a := (by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), 1 ≤ x) a (ha h₀)
      rcases pairProfile_zero_critical hd with ⟨rfl, e⟩ | ⟨rfl, -⟩
      · rw [e] at ht₁
        obtain rfl : b = 3 := by
          fin_cases b <;> first | rfl | (simp at ht₀; linarith [ht₀.2])
        obtain rfl : a' = 0 := by
          fin_cases a' <;> first | rfl | (simp at ht₁; linarith [ht₁.1])
        obtain rfl : b' = 1 := by
          rcases (by decide : ∀ x ∈ ({0, 1} : Finset (Fin 3)), x = 0 ∨ x = 1) b' (hb h₁')
            with rfl | rfl
          · simp at ht₁
          · rfl
        rcases (by decide : ∀ x : Fin 4, 1 ≤ x → x = 1 ∨ x = 2 ∨ x = 3) a ha₁
          with rfl | rfl | rfl
        · exact hsq ⟨hl, Finset.insert_subset h₀ (Finset.singleton_subset_iff.2 h₀'),
            Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₁')⟩
        · exact hno ⟨hl, Finset.singleton_subset_iff.2 h₀, Finset.singleton_subset_iff.2 h₁⟩
        · simp at ht₀
      · fin_cases a <;> simp at ht₀ ha₁ <;> linarith [ht₀.1]

end PairData

end CobordismLow.Sites
