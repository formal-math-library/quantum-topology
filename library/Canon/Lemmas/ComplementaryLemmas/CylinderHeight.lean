/-
Arrows of time and the heights of cylinders.
-/
import Canon.Geometry.Manifold.Bordism.Reflection

/-!
# Arrows of time and the heights of cylinders

The sign of the arrow of time and of its opposite, and the changes of the height and of the time
function under which a cylinder over the zero set of the time function stays one.
-/

noncomputable section

open Set Function Manifold MulOpposite
open scoped ContDiff HnManifold Bundle Topology

universe u

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}

namespace ComplementaryLemmas

/-- Of an orientation of the line and its opposite one is standard. -/
theorem neg_eq_standard_iff (o : Orientation ℝ ℝ (Fin 1)) :
    -o = Bordism.ArrowsOfTime.standard ↔ ¬ o = Bordism.ArrowsOfTime.standard := by
  rcases Orientation.eq_or_eq_neg o Bordism.ArrowsOfTime.standard (by simp) with h | h
  · exact iff_of_false (fun e ↦ Module.Ray.ne_neg_self _ (h.trans e.symm)) (not_not_intro h)
  · exact iff_of_true (by rw [h]; exact neg_neg Bordism.ArrowsOfTime.standard)
      fun e ↦ Module.Ray.ne_neg_self _ (e.symm.trans h)

/-- A vector points forward in the dual exactly when it does not point forward in the object. -/
theorem pointsForward_dual_iff (Y : Bordism.HnObject.{u} ρ) (y : Y.time ⁻¹' {0})
    (v : TangentSpace (𝓡 n) y.1) : Y.dual.PointsForward y v ↔ ¬ Y.PointsForward y v := by
  have key := neg_eq_standard_iff (Y.arrow.orientation y)
  change (-Y.arrow.orientation y = Bordism.ArrowsOfTime.standard ↔ _) ↔
    ¬ (Y.arrow.orientation y = Bordism.ArrowsOfTime.standard ↔ _)
  rw [key]
  tauto

/-- The unit vector that is positive for the arrow of the dual is the opposite one. -/
theorem positive_dual (Y : Bordism.HnObject.{u} ρ) (y : Y.time ⁻¹' {0}) :
    Y.dual.arrow.positive y = -Y.arrow.positive y := by
  have key := neg_eq_standard_iff (Y.arrow.orientation y)
  by_cases h : Y.arrow.orientation y = Bordism.ArrowsOfTime.standard
  · exact (if_neg fun h' ↦ key.1 h' h).trans (congrArg Neg.neg (if_pos h)).symm
  · exact (if_pos (key.2 h)).trans ((congrArg Neg.neg (if_neg h)).trans (neg_neg 1)).symm

/-- The unit vector that is positive for an arrow of time is locally constant. -/
theorem isLocallyConstant_positive {Y : Type*} [TopologicalSpace Y] (a : Bordism.ArrowOfTime Y) :
    IsLocallyConstant a.positive := by
  classical
  exact a.isLocallyConstant.comp fun o ↦ if o = Bordism.ArrowsOfTime.standard then (1 : ℝ) else -1

/-- The unit vector that is positive for an arrow of time has square one. -/
theorem positive_mul_self {Y : Type*} [TopologicalSpace Y] (a : Bordism.ArrowOfTime Y) (y : Y) :
    a.positive y * a.positive y = 1 := by
  rw [Bordism.ArrowOfTime.positive]
  split_ifs <;> norm_num

/-- The unit vector that is positive for an arrow of time is `1` where the arrow is standard. -/
theorem positive_eq_one_iff {Y : Type*} [TopologicalSpace Y] (a : Bordism.ArrowOfTime Y) (y : Y) :
    a.positive y = 1 ↔ a.orientation y = Bordism.ArrowsOfTime.standard := by
  rw [Bordism.ArrowOfTime.positive]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

/-- Only the differential of the height of a cylinder matters: a locally constant function may be
added to it. -/
theorem isCylinderLift_add {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} {W : HnManifold.{u} I ρ}
    {Z : HnManifold.{u} I' ρ} {t : Z.carrier → ℝ} {τ : W.carrier → ℝ} {q : W.carrier → Z.carrier}
    {Φ : W.hnStructure.bundle.E → Z.hnStructure.bundle.E} (h : W.IsCylinderLift Z t τ q Φ)
    {c : W.carrier → ℝ} (hc : IsLocallyConstant c) :
    W.IsCylinderLift Z t (fun x ↦ τ x + c x) q Φ := by
  have he : ∀ x, (fun y ↦ τ y + c y) =ᶠ[𝓝 x] fun y ↦ τ y + c x := fun x ↦
    (hc.eventually_eq x).mono fun y hy ↦ congrArg (τ y + ·) hy
  have hd : ∀ x, mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ τ y + c y) x = mfderiv I 𝓘(ℝ, ℝ) τ x := fun x ↦ by
    refine (he x).mfderiv_eq.trans ?_
    refine (mfderiv_add (g := fun _ ↦ c x) ((h.contMDiff_height x).mdifferentiableAt (by simp))
      mdifferentiableAt_const).trans ?_
    rw [mfderiv_const]
    exact add_zero _
  refine { h with
    contMDiff_height := fun x ↦ ?_
    exists_frame := fun x e p k hp ↦ ?_ }
  · exact (ContMDiffAt.add (h.contMDiff_height x) contMDiffAt_const).congr_of_eventuallyEq (he x)
  · rw [hd]
    exact h.exists_frame x e p k hp

/-- A cylinder stays one when the time function and the height are both reversed. -/
theorem isCylinderLift_neg {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} {W : HnManifold.{u} I ρ}
    {Z : HnManifold.{u} I' ρ} {t : Z.carrier → ℝ} {τ : W.carrier → ℝ} {q : W.carrier → Z.carrier}
    {Φ : W.hnStructure.bundle.E → Z.hnStructure.bundle.E} (h : W.IsCylinderLift Z t τ q Φ) :
    W.IsCylinderLift Z (fun z ↦ -t z) (fun x ↦ -τ x) q Φ :=
  { h with
    contMDiff_time := h.contMDiff_time.neg
    contMDiff_height := h.contMDiff_height.neg
    exists_frame := fun x e p k hp ↦ by
      have ht : mfderiv I' 𝓘(ℝ, ℝ) (fun z ↦ -t z) (q x) = -mfderiv I' 𝓘(ℝ, ℝ) t (q x) :=
        mfderiv_neg
      have hτ : mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ -τ x) x = -mfderiv I 𝓘(ℝ, ℝ) τ x := mfderiv_neg
      obtain ⟨v, e', hv, he⟩ := h.exists_frame x e p k hp
      refine ⟨v, e', fun j ↦ ⟨?_, fun w hw ↦ (hv j).2 w ?_⟩, he⟩
      · rw [ht, hτ]
        exact congrArg Neg.neg (hv j).1
      · rw [ht] at hw
        exact neg_eq_zero.1 hw }

end ComplementaryLemmas
