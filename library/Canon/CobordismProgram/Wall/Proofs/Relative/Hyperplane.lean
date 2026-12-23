import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached
import Canon.CobordismProgram.Wall.Proofs.Relative.MorseStep

/-!
# The rows of Morse points on the wall lie in its hyperplane

When at the critical points on the wall the last vector of the frame is orthogonal for the Hessian
to the first ones and positive, the nonpositive directions of a Morse point there lie in the
hyperplane of the first ones.  So its rows are framings of the wall, framings with last
coordinate zero.

## Main definitions

* `CobordismProgram.Relative.IsWallSplit J`: the Hessian splits off the last vector, positive, which
  does not move the times.
* `CobordismProgram.Relative.HasWallSplit C`: so it does at the points of the wall in the class.
* `CobordismProgram.Relative.WallFramingSpace k n`: the framings with last coordinate zero.
* `CobordismProgram.Relative.wallFramingEquiv`: they are the framings of one dimension less.

## Main results

* `CobordismProgram.Relative.IsWallSplit.mulVec_single_last`: negative projections kill the last
  vector.
* `CobordismProgram.Relative.IsWallSplit.framingRows_last`: the rows have last coordinate zero.
* `CobordismProgram.Relative.isReadable_wallRows`: they are read at such Morse points.
-/

open CategoryTheory Opposite Set Matrix Canon Canon.Bordism
open CobordismLow (Opens.fieldBord)
open CobordismGeneral (CriticalData labelType IsCriticalIn ofJet)
open CobordismGeneral.CriticalData (IsRegular framingProjection_eq framingRows_eq isMorse_iff
  apply_eq_dotProduct)
open CobordismGeneral.Generation (Coord FramingSpace IsReadable family isReadable_framingRows
  isContinuousFamily_ofJet)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Relative

open CobordismLow

variable {n k : ℕ}

/-- The last vector is orthogonal to the first ones for the Hessian and positive, and the times
do not change along it. -/
def IsWallSplit (J : CriticalData (n + 1)) : Prop :=
  (∀ u : Coord (n + 1), u (Fin.last n) = 0 → J.hessian (Pi.single (Fin.last n) 1) u = 0) ∧
    0 < J.hessian (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1) ∧
      J.slope (Pi.single (Fin.last n) 1) = 0

/-- **Every negative projection of split data kills the last vector**: the form on its image would
be positive. -/
theorem IsWallSplit.mulVec_single_last {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (h : IsWallSplit J) {r : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : CobordismGeneral.IsNegativeProjection J.hessianMatrix r M) :
    M *ᵥ (Pi.single (Fin.last n) 1 : Coord (n + 1)) = 0 := by
  set e : Coord (n + 1) := Pi.single (Fin.last n) 1 with he
  by_contra hv
  have hle := hM.nonpos e
  -- the form on the image of the last vector is that of the vector and its image
  have hcomm : Mᵀ * J.hessianMatrix * M = J.hessianMatrix * M := by
    rw [hM.transpose_eq, ← hM.commute, Matrix.mul_assoc, hM.mul_self]
  have hval : (M *ᵥ e) ⬝ᵥ J.hessianMatrix *ᵥ (M *ᵥ e) = J.hessian e (M *ᵥ e) := by
    rw [← hJ.hessian_eq, hJ.hessian_mulVec, hcomm, hJ.hessian_eq, ← mulVec_mulVec]
  -- whose rest is orthogonal to the last vector
  have hrest : J.hessian e (M *ᵥ e - (M *ᵥ e) (Fin.last n) • e) = 0 :=
    h.1 _ (by simp [he])
  rw [hJ.hessian_eq, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← hJ.hessian_eq,
    ← hJ.hessian_eq, sub_eq_zero] at hrest
  have hpos : 0 < (M *ᵥ e) (Fin.last n) := by
    rw [← one_mul ((M *ᵥ e) (Fin.last n)), ← single_dotProduct, ← he, ← hM.mul_self,
      ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hM.transpose_eq]
    exact lt_of_le_of_ne' (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
      fun h₀ ↦ hv (dotProduct_self_eq_zero.1 h₀)
  rw [hval, hrest] at hle
  exact (mul_pos hpos h.2.1).not_ge hle

/-- **The rows of a split Morse point lie in the hyperplane** of the first vectors. -/
theorem IsWallSplit.framingRows_last {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (h : IsWallSplit J) (hm : J.IsMorse k) (i : Fin k) :
    J.framingRows k i (Fin.last n) = 0 := by
  obtain ⟨hk, M, hM, hneg, -, -⟩ := (isMorse_iff hJ).1 hm
  rw [framingRows_eq hk, framingProjection_eq hM (Or.inl hneg)]
  rw [← one_mul ((M *ᵥ _) (Fin.last n)), ← single_dotProduct, dotProduct_mulVec,
    ← mulVec_transpose, hM.transpose_eq, h.mulVec_single_last hJ hM, zero_dotProduct]

/-- In the families of the class the Hessian at the critical points on the wall splits off the last
vector. -/
def HasWallSplit (C : Local.Sub (Opens.fieldBord (labelType (n + 1)))) : Prop :=
  ∀ {d : Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {z : ((Opens.fieldBord (labelType (n + 1))).obj d).obj L}, C.Mem z →
    ∀ p : (family z).total, p.1.1.1 0 = 0 →
      IsCriticalIn IsWallSplit (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p

/-- The framings with last coordinate zero. -/
abbrev WallFramingSpace (k n : ℕ) : Type :=
  {y : Fin k → Coord (n + 1) // LinearIndependent ℝ y ∧ ∀ i, y i (Fin.last n) = 0}

/-- They are the framings of one dimension less, padded by zero. -/
def wallFramingEquiv (k n : ℕ) : FramingSpace k n ≃ₜ WallFramingSpace k n where
  toFun y := ⟨fun i ↦ Fin.snoc (y.1 i) 0, by
    refine ⟨?_, fun i ↦ Fin.snoc_last _ _⟩
    refine LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ Fin.castSucc) ?_
    convert y.2 using 1
    funext i j
    simp⟩
  invFun y := ⟨fun i j ↦ y.1 i j.castSucc, by
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ Fintype.linearIndependent_iff.1 y.2.1 g
      (funext (Fin.lastCases ?_ fun j ↦ ?_))
    · simp [Finset.sum_apply, y.2.2]
    · simpa [Finset.sum_apply] using congrFun hg j⟩
  left_inv y := Subtype.ext <| funext fun i ↦ by simp
  right_inv y := Subtype.ext <| funext fun i ↦ funext (Fin.lastCases (by simp [y.2.2]) (by simp))
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi
    (Fin.lastCases (by simpa using continuous_const) fun j ↦ by
      simpa [Function.comp_def] using ((continuous_apply j).comp ((continuous_apply i).comp
        continuous_subtype_val)))) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j.castSucc).comp ((continuous_apply i).comp continuous_subtype_val)) _

/-- The condition under which the rows of the wall are read. -/
abbrev IsWallMorse (k : ℕ) (J : CriticalData (n + 1)) : Prop :=
  J.IsMorse k ∧ ∀ i, J.framingRows k i (Fin.last n) = 0

/-- **The rows are read at Morse points with rows in the hyperplane.** -/
theorem isReadable_wallRows (k : ℕ) :
    IsReadable (IsWallMorse (n := n) k) fun J ↦ J.framingRows k where
  isKernelDetermined := (isReadable_framingRows k).isKernelDetermined.and fun z z' a b c d h ↦ by
    rw [(isReadable_framingRows k).isKernelDetermined_value _ z z' a b c d rfl]
    exact h
  isKernelDetermined_value := (isReadable_framingRows k).isKernelDetermined_value
  continuousOn := (isReadable_framingRows k).continuousOn.mono fun _ h ↦ h.1

end CobordismProgram.Relative
