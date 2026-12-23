import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ExchangePath
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Moved
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBoundary
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The top of the corner of a pair is the boundary of the cap

In a configuration of a birth of indices zero and one the triangle on the top edge of the lower
right box is an annulus about the minimum, cut between its crossings.  It is joined, without
critical points, to the cut edge of the standard minimum: the cubic moves to the parabola with the
intervals, the frame turns to the standard one, and the points move to their standard positions.
So with the boundary of the cap it lies in the component of the cut circle whose colour turns
once.

## Main definitions

* `CobordismLow.Slices.topTriangle`: the triangle on the top edge of the corner.

## Main results

* `CobordismLow.Slices.exists_π₀_mk_topTriangle`: it lies in the component of the boundary of the
  cap; `face_topTriangle_mem`: it is in the corner.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Framed (labelType HasCriticalPointsIn)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (pairProfile pairGrid foldPatches foldTimes IsFoldModel)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismLow.Slices

/-- The triangle on the top edge of the lower right box of a pair. -/
def topTriangle : Local.Index.mk 1 Local.pairIndex ⟶ Local.Index.mk 1 cutEdgeIndex :=
  (𝟙 _, Quiver.Hom.op fun i ↦ SimplexCategory.Hom.mk
    ⟨fun j ↦ ⟨min (j + 1) (3 - 2 * i.val), by
        fin_cases i <;> exact Nat.lt_succ_of_le (le_trans (min_le_right _ _) (by decide))⟩,
      fun _ _ h ↦ Fin.mk_le_mk.2 (min_le_min_right _ (Nat.add_le_add_right h 1))⟩)

/-- The share done of the first stage: the profile moves to the parabola. -/
def firstShare (u : I) : ℝ := min (2 * (u : ℝ)) 1

/-- The share done of the second stage: the intervals move to those of the edge of the minimum. -/
def secondShare (u : I) : ℝ := max (2 * (u : ℝ) - 1) 0

/-- The stages follow each other. -/
theorem shares_mem (u : I) : firstShare u ∈ Icc (0 : ℝ) 1 ∧ secondShare u ∈ Icc (0 : ℝ) 1 ∧
    (secondShare u = 0 ∨ firstShare u = 1) := by
  have h := u.2
  refine ⟨⟨le_min (by linarith [h.1]) zero_le_one, min_le_right _ _⟩,
    ⟨le_max_right _ _, max_le (by linarith [h.2]) zero_le_one⟩, ?_⟩
  rcases le_total (u : ℝ) (1 / 2) with h' | h'
  · exact Or.inl (max_eq_right (by linarith))
  · exact Or.inr (min_eq_right (by linarith))

/-- The shares are continuous. -/
theorem continuous_shares : Continuous firstShare ∧ Continuous secondShare :=
  ⟨by unfold firstShare; fun_prop, by unfold secondShare; fun_prop⟩

/-- The profile moving from the cubic to the parabola. -/
def triangleProfile (z : ℝ × I) : ℝ :=
  (1 - firstShare z.2) * (z.1 ^ 3 / 2 - 3 * z.1 / 2) + firstShare z.2 * z.1 ^ 2

/-- The derivative of the moving profile. -/
theorem deriv_triangleProfile (u : I) (X : ℝ) : deriv (fun x ↦ triangleProfile (x, u)) X =
    (1 - firstShare u) * (3 * X ^ 2 / 2 - 3 / 2) + firstShare u * (2 * X) := by
  refine HasDerivAt.deriv ((((((hasDerivAt_pow 3 X).div_const 2).sub
    (((hasDerivAt_id X).const_mul 3).div_const 2)).const_mul (1 - firstShare u)).add
      ((hasDerivAt_pow 2 X).const_mul (firstShare u))).congr_deriv ?_)
  norm_num

/-- The intervals moving from those of the triangle to those of the edge of the minimum. -/
def triangleGrid : MovingGrid I (fun i ↦ (cutEdgeIndex i).len) where
  lo r j := if r = 0
    then ⟨fun u ↦ (if (j : ℕ) = 0 then -5 / 8 - 27 / 8 * secondShare u else
      if (j : ℕ) = 1 then -1 / 32 - 31 / 32 * secondShare u else 3 - secondShare u), by
        have := continuous_shares.2
        split_ifs <;> fun_prop⟩
    else ⟨fun u ↦ 1 / 16 + 31 / 16 * secondShare u ^ 2, by
      have := continuous_shares.2
      fun_prop⟩
  hi r j := if r = 0
    then ⟨fun u ↦ (if (j : ℕ) = 0 then -3 / 8 - 13 / 8 * secondShare u else
      if (j : ℕ) = 1 then -1 / 64 + 65 / 64 * secondShare u else 4), by
        have := continuous_shares.2
        split_ifs <;> fun_prop⟩
    else ⟨fun u ↦ 1 / 8 + 31 / 8 * secondShare u ^ 2, by
      have := continuous_shares.2
      fun_prop⟩
  lo_lt_hi r j u := by
    obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := shares_mem u
    fin_cases r <;> fin_cases j <;> simp <;> nlinarith
  monotone_lo r u := Fin.monotone_iff_le_succ.2 fun j ↦ by
    obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := shares_mem u
    fin_cases r <;> fin_cases j <;> simp <;> linarith
  monotone_hi r u := Fin.monotone_iff_le_succ.2 fun j ↦ by
    obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := shares_mem u
    fin_cases r <;> fin_cases j <;> simp <;> linarith

/-- The times over the moving intervals. -/
theorem mem_span_triangle {u : I} {t : Fin 2 → ℝ} : t ∈ triangleGrid.span u ↔
    t 0 ∈ Ioo (-5 / 8 - 27 / 8 * secondShare u) 4 ∧
      t 1 ∈ Ioo (1 / 16 + 31 / 16 * secondShare u ^ 2)
        (1 / 8 + 31 / 8 * secondShare u ^ 2) := by
  simp only [MovingGrid.span, mem_ofPred_eq, Fin.forall_fin_two]
  exact Iff.rfl

/-- Inside the moving span the profile has no critical value. -/
theorem triangleProfile_critical {u : I} {X : ℝ} (h : ![X, triangleProfile (X, u)] ∈
    triangleGrid.span u) (hd : deriv (fun x ↦ triangleProfile (x, u)) X = 0) : False := by
  obtain ⟨⟨hX, -⟩, hμ, -⟩ := mem_span_triangle.1 h
  obtain ⟨⟨ha₀, ha₁⟩, -, hs⟩ := shares_mem u
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    triangleProfile] at hX hμ
  rw [deriv_triangleProfile] at hd
  generalize firstShare u = a at *
  generalize secondShare u = c at *
  rcases hs with rfl | rfl
  · rcases lt_or_ge X 0 with h' | h'
    · have : X ^ 2 < 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 ha₁) (sub_nonneg.2 this.le),
        mul_nonneg ha₀ (neg_nonneg.2 h'.le)]
    · rcases le_or_gt X 1 with h1 | h1
      · have e : (1 - a) * (X ^ 3 / 2 - 3 * X / 2) + a * X ^ 2 =
            -((1 - a) * X * (X ^ 2 / 4 + 3 / 4)) := by linear_combination (X / 2) * hd
        rw [e] at hμ
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ha₁) h') (by positivity : (0 : ℝ) ≤
          X ^ 2 / 4 + 3 / 4)]
      · have h2 : 0 < X ^ 2 - 1 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 ha₁) h2.le, mul_nonneg ha₀ h']
  · obtain rfl : X = 0 := by linarith
    nlinarith [sq_nonneg c]

/-- Over the outer intervals of the first time the profile is above the last interval. -/
theorem le_triangleProfile_ends {u : I} {X : ℝ} {j : Fin 3} (hj : j ≠ 1)
    (hX : X ∈ Icc (triangleGrid.lo 0 j u) (triangleGrid.hi 0 j u)) :
    triangleGrid.hi 1 0 u ≤ triangleProfile (X, u) := by
  obtain ⟨hl, hh⟩ := hX
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hc₀, hc₁⟩, hs⟩ := shares_mem u
  show 1 / 8 + 31 / 8 * secondShare u ^ 2 ≤ _
  simp only [triangleProfile]
  fin_cases j <;> simp [triangleGrid] at hl hh hj ⊢ <;> generalize firstShare u = a at * <;>
    generalize secondShare u = c at * <;> rcases hs with rfl | rfl
  · have := (Sites.pairProfile_cut_left (X := X) (by linarith) (by linarith)).1
    rw [pairProfile] at this
    nlinarith [mul_le_mul_of_nonneg_left this.le (sub_nonneg.2 ha₁),
      mul_nonneg ha₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ -3 / 8 - X)
        (by linarith : (0 : ℝ) ≤ -X))]
  · nlinarith [mul_le_mul_of_nonneg_left (by linarith : 3 / 8 + 13 / 8 * c ≤ -X)
      (by linarith : (0 : ℝ) ≤ 3 / 8 + 13 / 8 * c), mul_nonneg hc₀ (sub_nonneg.2 hc₁)]
  · have := Sites.pairProfile_right (t := 0) le_rfl (X := X) (by linarith)
    rw [pairProfile] at this
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 ha₁),
      mul_nonneg ha₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ X - 3) (by linarith : (0 : ℝ) ≤ X + 3))]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by linarith : (0 : ℝ) ≤ X + 2)]

/-- The crossings stay between the moving intervals. -/
theorem triangleProfile_cut {u : I} {X : ℝ} {j : Fin 3} (h : ![X, triangleProfile (X, u)] ∈
    triangleGrid.span u) :
    X ∉ Icc (triangleGrid.lo 0 j u) (triangleGrid.hi 0 j u) := by
  rintro ⟨hl, hh⟩
  obtain ⟨-, hμ₀, hμ₁⟩ := mem_span_triangle.1 h
  by_cases hj : j ≠ 1
  · exact (le_triangleProfile_ends hj ⟨hl, hh⟩).not_gt hμ₁
  obtain rfl := not_not.1 hj
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hc₀, hc₁⟩, hs⟩ := shares_mem u
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, triangleProfile] at hμ₀ hμ₁
  simp [triangleGrid] at hl hh
  generalize firstShare u = a at *
  generalize secondShare u = c at *
  rcases hs with rfl | rfl
  · have := (Sites.pairProfile_cut_right (X := X) (by linarith) (by linarith)).2
    rw [pairProfile] at this
    nlinarith [mul_le_mul_of_nonneg_left this.le (sub_nonneg.2 ha₁),
      mul_nonneg ha₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ X + 1 / 32)
        (by linarith : (0 : ℝ) ≤ -X))]
  · have hsq : X ^ 2 ≤ (1 / 32 + 31 / 32 * c) ^ 2 := by
      rcases le_total X 0 with h' | h'
      · nlinarith
      · nlinarith [mul_le_mul hh hh h' (by linarith : (0 : ℝ) ≤ -1 / 64 + 65 / 64 * c)]
    nlinarith [sq_nonneg (c - 1 / 31), sq_nonneg (c - 1)]

/-- The vector of the standard frame. -/
def straight : Directions := ⟨![1, 0], fun h ↦ by simpa using congrFun h 0⟩

/-- The nonzero vectors of the plane are joined. -/
theorem joined_straight (b : Directions) : Joined b straight := by
  have h : IsPathConnected ({0}ᶜ : Set (Fin 2 → ℝ)) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0
  exact (h.joinedIn b.1 b.2 straight.1 straight.2).joined_subtype

variable (γ : C(I, Directions))

/-- The moving frames. -/
def triangleFrame (q : (Fin 2 → ℝ) × I) : Fin 2 → Fin 2 → ℝ :=
  Sites.rotatedFrames.frame (γ q.2)

/-- The labels moving to zero. -/
def triangleLabel (q : (Fin 2 → ℝ) × I) : ℝ × ℝ :=
  (1 - (q.2 : ℝ)) • Sites.rotatedFrames.label (γ q.2)

/-- The triangle moving to the parabola is a fold model. -/
theorem isFoldModel_triangle :
    IsFoldModel triangleGrid triangleProfile 1 (triangleFrame γ) (some (0 : Fin 1)) where
  ne_zero := one_ne_zero
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ ↦ (1 - z.2) * (z.1 ^ 3 / 2 - 3 * z.1 / 2) + z.2 * z.1 ^ 2) (by fun_prop)
    (φ := firstShare) continuous_shares.1 univ
  continuousOn_frame :=
    (Sites.rotatedFrames.frame.continuous.comp (γ.continuous.comp continuous_snd)).continuousOn
  frame_indep q _ :=
    Sites.linearIndependent_of_frameDet (Sites.rotatedFrames.aligned (γ q.2) 0).1
  first _ _ _ _ h := triangleProfile_cut h
  last _ _ _ _ h hd := (triangleProfile_critical h hd).elim

/-- The labels are continuous. -/
theorem continuousOn_triangleLabel :
    ContinuousOn (triangleLabel γ) {q | foldTimes 1 triangleProfile q ∈ triangleGrid.span q.2} := by
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    (Sites.rotatedFrames.label.continuous.comp (γ.continuous.comp continuous_snd))).continuousOn

variable {a : SimplexCategory}

/-- The triangle moving to the parabola, over a simplex of the interval. -/
def triangleFamily (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure labelType) 1 (fun i ↦ (cutEdgeIndex i).len) a :=
  (isFoldModel_triangle γ).labelled (continuousOn_triangleLabel γ) g

/-- It has no critical points. -/
theorem hasCriticalPointsIn_triangle (g : C(Canon.TopologicalSimplex a.len, I)) :
    HasCriticalPointsIn (fun _ ↦ False) (triangleFamily γ g) :=
  (isFoldModel_triangle γ).hasCriticalPointsIn _ g (fun _ _ _ _ _ _ h ↦ h)
    (fun q _ ↦ (Sites.rotatedFrames.aligned (γ q.2) 0).1)
    fun _ _ _ h hd _ _ ↦ triangleProfile_critical h hd

/-- The annuli moving to their standard positions. -/
abbrev movedCollar : Patches (I × I) 2 1 :=
  collarPatches.moved fun i q ↦ collarPatches.frame i (q.1, q.2.1)

/-- They are placed. -/
theorem isPlaced_movedCollar :
    movedCollar.IsPlaced (collarGrid.comap ⟨Prod.fst, continuous_fst⟩) :=
  isPlaced_collar.moved (fun _ _ _ ↦ by simp [Patches.time, collarTimes])
    (fun _ ↦ continuousOn_const)
    fun {i q} hq ↦ isPlaced_collar.frame_indep (i := i) (q := (q.1, q.2.1)) hq

/-- The label of the moving annuli. -/
theorem continuousOn_movedTag (i : Fin 1) :
    ContinuousOn (fun _ : (Fin 2 → ℝ) × I × I ↦ ((0, 0) : ℝ × ℝ)) (movedCollar.dom i) :=
  continuousOn_const

/-- The moving annuli have no critical points of the last time. -/
theorem isRegular_movedCollar (g : C(Canon.TopologicalSimplex a.len, I × I)) :
    IsRegular (isPlaced_movedCollar.labelled (tag := fun _ _ ↦ (0, 0)) continuousOn_movedTag
      g).family := by
  intro p hp w
  obtain ⟨i, v, hv, he⟩ := (isPlaced_movedCollar.mem_total_family_iff g p).1 hp
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨x, hx⟩ := exists_deriv_collar (q := (v, (g p.2).1)) hv w
  have ht : (movedCollar.deriv (0 : Fin 1) (v, g p.2) x).2 =
      (collarPatches.deriv (0 : Fin 1) (v, (g p.2).1) x).2 :=
    congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L x)
      ((((isPlaced_movedCollar.smooth (0 : Fin 1)).hasFDerivAt hv).snd).unique
        ((isPlaced_collar.smooth (0 : Fin 1)).hasFDerivAt (q := (v, (g p.2).1)) hv).snd)
  refine ⟨inclLinear 2 _ (movedCollar.deriv (0 : Fin 1) (v, g p.2) x), ?_,
    fun r hr ↦ (congrFun ht r).trans (hx r hr)⟩
  show _ ∈ verticalTangent (isPlaced_movedCollar.family g).total p
  rw [isPlaced_movedCollar.total_family, isPlaced_movedCollar.verticalTangent_piece g _ trivial
    hv he]
  exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)

/-- The first stage ends where the annuli at their standard positions are. -/
theorem triangleFamily_one (hγ : γ 1 = straight) :
    triangleFamily γ (a := ⦋0⦌) (ContinuousMap.const _ 1) =
      isPlaced_movedCollar.labelled (tag := fun _ _ ↦ (0, 0)) continuousOn_movedTag
        (a := ⦋0⦌) (ContinuousMap.const _ (0, 1)) := by
  have e₁ : firstShare 1 = 1 := by norm_num [firstShare]
  have e₂ : secondShare 1 = 1 := by norm_num [secondShare]
  have htimes : ∀ w : Fin 2 → ℝ,
      collarTimes (w, 0) = foldTimes 1 triangleProfile (w, 1) := fun w ↦
    funext (Fin.forall_fin_two.2 ⟨by simp [collarTimes, foldTimes], by
      simp [collarTimes, foldTimes, triangleProfile, e₁]; ring⟩)
  have hgrid : ∀ (r : Fin 2) (j : Fin ((cutEdgeIndex r).len + 1)),
      collarGrid.lo r j 0 = triangleGrid.lo r j 1 ∧ collarGrid.hi r j 0 = triangleGrid.hi r j 1 :=
    fun r j ↦ by fin_cases r <;> fin_cases j <;> norm_num [collarGrid, triangleGrid, e₂]
  have hI : triangleGrid.grid (ContinuousMap.const (Canon.TopologicalSimplex 0) (1 : I)) =
      (collarGrid.comap ⟨Prod.fst, continuous_fst⟩).grid
        (ContinuousMap.const (Canon.TopologicalSimplex 0) ((0 : I), (1 : I))) :=
    funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun _ ↦ (hgrid r j).1.symm)
      (funext fun j ↦ funext fun _ ↦ (hgrid r j).2.symm)
  have hspan : ∀ t, t ∈ collarGrid.span 0 ↔ t ∈ triangleGrid.span 1 := fun t ↦
    forall_congr' fun r ↦
      Iff.of_eq (congrArg₂ (fun x y ↦ t r ∈ Ioo x y) (hgrid r 0).1 (hgrid r _).2)
  refine (isFoldModel_triangle γ).isPlaced.labelled_congr_point
    (fun _ ↦ continuousOn_triangleLabel γ) _ isPlaced_movedCollar continuousOn_movedTag _
    (Equiv.refl (Fin 1)) (fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) (fun i u _ ↦ ?_) hI
    (Fin.forall_fin_one.2 fun u _ _ ↦ ?_) (fun i u _ _ ↦ ?_) fun i u _ _ ↦ by simp [triangleLabel]
  · show collarTimes (u, 0) ∈ collarGrid.span 0 ↔
      foldTimes 1 triangleProfile (u, 1) ∈ triangleGrid.span 1
    rw [htimes, hspan]
  · refine (Patches.point_moved_one collarPatches _ _ u 0).trans ?_
    show inclLinear 2 3 (_, collarTimes (u, 0)) = _
    rw [htimes]
    rfl
  · show (fun j ↦ Pi.single j 1) = triangleFrame γ (u, 1)
    funext j k
    fin_cases j <;> fin_cases k <;> simp [triangleFrame, Sites.rotatedFrames, hγ, straight]

/-- The unmoved annulus is the edge of the standard minimum. -/
theorem movedCollar_zero :
    isPlaced_movedCollar.labelled (tag := fun _ _ ↦ (0, 0)) continuousOn_movedTag
      (a := ⦋0⦌) (ContinuousMap.const _ ((0 : I), (0 : I))) =
      collarFamily (a := ⦋0⦌) (ContinuousMap.const _ 0) := by
  refine isPlaced_movedCollar.labelled_congr_point continuousOn_movedTag _ isPlaced_collar
    continuousOn_collarTag _ (Equiv.refl (Fin 1)) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl
    (fun i u _ _ ↦ ?_) (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  exact (Patches.point_moved_zero collarPatches _ i u 0).symm

/-- The triangle lies in the boundary of the corner. -/
theorem face_topTriangle_mem : Local.face topTriangle ∈ Local.cornerBoundary := by
  have e₀ : (Local.face topTriangle).1 0 = ({1, 2, 3} : Finset (Fin 4)) := rfl
  have e₁ : (Local.face topTriangle).1 1 = ({1} : Finset (Fin 3)) := rfl
  refine ⟨⟨⟨e₀.subset, e₁.subset.trans (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1})⟩, ?_⟩, ?_⟩
  · exact fun h ↦ (by decide : ¬ ({0} : Finset (Fin 3)) ⊆ {1}) (h.2.2.trans e₁.subset)
  · exact fun h ↦ (by decide : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1}) (h.2.2.trans e₁.subset)

/-- The colour of the triangle. -/
theorem colour_topTriangle : Sites.colour topTriangle = some (0 : Fin 1) := rfl

/-- The triangle has the intervals of the configuration. -/
theorem pairGrid_topTriangle {P : Type} [TopologicalSpace P] (r : Fin 2)
    (j : Fin ((cutEdgeIndex r).len + 1)) (u : P) :
    (pairGrid P).lo r (Local.vertexMap topTriangle r j) u = triangleGrid.lo r j 0 ∧
      (pairGrid P).hi r (Local.vertexMap topTriangle r j) u = triangleGrid.hi r j 0 := by
  fin_cases r <;> fin_cases j <;> refine ⟨?_, ?_⟩ <;>
    norm_num [pairGrid, Sites.Exchange.boxGrid, triangleGrid, secondShare, topTriangle,
      Local.vertexMap] <;> rfl

/-- The triangle of the configuration starts the first stage. -/
theorem birthZeroOneOld_topTriangle (hz : Local.face topTriangle ∈ Local.pairOld)
    (s : directionSimplices _⦋0⦌) (γ : C(I, Directions))
    (hb : ∀ x, (Sites.stdReading Directions).read (L := op ⦋0⦌) s x = γ 0) :
    ((Sites.birthZeroOneOld.app (Local.Index.mk 1 cutEdgeIndex)).app (op ⦋0⦌)
      (⟨topTriangle, hz⟩, s)).1 = triangleFamily γ (a := ⦋0⦌) (ContinuousMap.const _ 0) := by
  refine (Sites.rotatedFrames.isFoldModel_pair topTriangle
    (Local.pairCell_le (Local.pairOld_le hz))).labelled_congr
      Sites.rotatedFrames.labelAt.continuous.continuousOn _
      (isFoldModel_triangle _) (continuousOn_triangleLabel _) _ colour_topTriangle ?_
      (fun x _ ↦ ?_) fun u x _ ↦ ⟨?_, ?_⟩
  · refine funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_)
    · exact (pairGrid_topTriangle r j _).1
    · exact (pairGrid_topTriangle r j _).2
  · simp [triangleProfile, firstShare, pairProfile]
  · exact congrArg Sites.rotatedFrames.frame (hb x).symm
  · show (1 - ((0 : I) : ℝ)) • Sites.rotatedFrames.label (γ 0) = _
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
    exact congrArg Sites.rotatedFrames.label (hb x).symm

/-- The annuli over a simplex of stages, as members without critical points. -/
def movedVertex {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, I × I)) :
    (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 cutEdgeIndex)).obj L :=
  ⟨isPlaced_movedCollar.labelled (a := L.unop) (tag := fun _ _ ↦ (0, 0)) continuousOn_movedTag g,
    (hasCriticalPointsIn_false_iff _).2 (isRegular_movedCollar g)⟩

/-- The faces of the annuli over the stages. -/
theorem map_movedVertex (i : Fin 2) (g : C(Canon.TopologicalSimplex 1, I × I)) :
    (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 cutEdgeIndex)).map
        (SimplexCategory.δ i).op (movedVertex (L := op ⦋1⦌) g) =
      movedVertex (L := op ⦋0⦌) (g.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i))) :=
  Subtype.ext (isPlaced_movedCollar.labelled_comp_map continuousOn_movedTag g
    (SimplexCategory.δ i)).symm

/-- The annulus at its standard positions is joined to the edge of the standard minimum. -/
theorem π₀_mk_movedVertex_one :
    SSet.π₀.mk (movedVertex (L := op ⦋0⦌) (ContinuousMap.const _ (0, 1))) =
      SSet.π₀.mk capEdge := by
  let g : C(Canon.TopologicalSimplex 1, I × I) :=
    (ContinuousMap.const _ 0).prodMk Sites.BirthPath.share
  have hg : ∀ (i : Fin 2), g.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i)) =
      ContinuousMap.const _ ((0 : I), if i = 0 then (1 : I) else 0) := fun i ↦
    ContinuousMap.ext fun x ↦ Prod.ext rfl (Sites.BirthPath.share_map_δ i x)
  have h₀ : movedVertex (L := op ⦋0⦌) (ContinuousMap.const _ ((0 : I), (0 : I))) = capEdge :=
    Subtype.ext movedCollar_zero
  rw [← h₀]
  refine (SSet.π₀.sound (SSet.Edge.mk (movedVertex (L := op ⦋1⦌) g) ?_ ?_)).symm
  · exact (map_movedVertex 1 g).trans (congrArg (movedVertex (L := op ⦋0⦌)) (hg 1))
  · exact (map_movedVertex 0 g).trans (congrArg (movedVertex (L := op ⦋0⦌)) (hg 0))

/-- The first stage joins its ends. -/
theorem exists_π₀_mk_triangleFamily :
    ∃ h h', SSet.π₀.mk (X := Generation.noCriticalSub.toDiagram.obj
      (Local.Index.mk 1 cutEdgeIndex))
      ⟨(triangleFamily γ (a := ⦋0⦌) (ContinuousMap.const _ 0) :
        ((fieldBord labelType).obj (Local.Index.mk 1 cutEdgeIndex)) _⦋0⦌), h⟩ =
      SSet.π₀.mk (X := Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 cutEdgeIndex))
        ⟨(triangleFamily γ (a := ⦋0⦌) (ContinuousMap.const _ 1) :
        ((fieldBord labelType).obj (Local.Index.mk 1 cutEdgeIndex)) _⦋0⦌), h'⟩ :=
  Sites.BirthPath.mk_eq_mk_of_edge (Q := fun _ ↦ False) (d := Local.Index.mk 1 cutEdgeIndex)
    (z := (triangleFamily γ (a := ⦋1⦌) Sites.BirthPath.share :
      ((fieldBord labelType).obj (Local.Index.mk 1 cutEdgeIndex)) _⦋1⦌))
    (hasCriticalPointsIn_triangle _ _)
    (((isFoldModel_triangle _).isPlaced.labelled_comp_map _ _ _).symm.trans
      (congrArg (triangleFamily γ (a := ⦋0⦌)) Sites.BirthPath.share_comp_map_zero))
    (((isFoldModel_triangle _).isPlaced.labelled_comp_map _ _ _).symm.trans
      (congrArg (triangleFamily γ (a := ⦋0⦌)) Sites.BirthPath.share_comp_map_one))

/-- **The top of the corner of a pair is the boundary of the cap.** At every parameter of the
data of the births of indices zero and one the triangle on the top edge of the lower right box has
no critical points and lies in the component of the cut edge of the standard minimum. -/
theorem exists_π₀_mk_topTriangle (hz : Local.face topTriangle ∈ Local.pairOld)
    (s : directionSimplices _⦋0⦌) :
    ∃ h, SSet.π₀.mk (X := Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 cutEdgeIndex))
      ⟨((Sites.birthZeroOneOld.app (Local.Index.mk 1 cutEdgeIndex)).app (op ⦋0⦌)
        (⟨topTriangle, hz⟩, s)).1, h⟩ = SSet.π₀.mk capEdge := by
  let x₀ : Canon.TopologicalSimplex 0 := stdSimplex.vertex (S := ℝ) (0 : Fin 1)
  obtain ⟨γ⟩ := joined_straight ((Sites.stdReading Directions).read (L := op ⦋0⦌) s x₀)
  have hb : ∀ x, (Sites.stdReading Directions).read (L := op ⦋0⦌) s x = γ.toContinuousMap 0 :=
    fun x ↦ by
      rw [show x = x₀ from Subtype.ext (funext fun i ↦ by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        simpa [x₀] using x.2.2)]
      exact γ.source.symm
  have hstart := birthZeroOneOld_topTriangle hz s γ.toContinuousMap hb
  obtain ⟨h, h', e⟩ := exists_π₀_mk_triangleFamily γ.toContinuousMap
  refine ⟨hstart.symm ▸ h, (congrArg SSet.π₀.mk (Subtype.ext hstart)).trans (e.trans
    ((congrArg SSet.π₀.mk (Subtype.ext (triangleFamily_one _ γ.target))).trans
      π₀_mk_movedVertex_one))⟩

end CobordismLow.Slices
