/-
The homology of the double branched covering of a radially conical plane.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedHomology
import Canon.Lemmas.CassonGordon.SliceCover.CompactRetract
import Canon.Lemmas.CassonGordon.SliceCover.RadialHomotopy

/-!
# The double covering branched along a conical plane

For a closed flat plane `Z` in `ℝ⁴` that is a cone outside the open unit ball, the completion `U`
of the connected double covering of its complement deforms into the compact preimage of the ball
of radius two.  Its integral homology of positive degree is therefore finitely generated and, as
it is divisible by two, killed by an odd number.

## Main results

* `CassonGordon.exists_deformation_completion`.
* `CassonGordon.finite_homology_completion`, `CassonGordon.exists_odd_zsmul_eq_zero_completion`.
-/

open Set Metric TopManifold Topology CategoryTheory AlgebraicTopology unitInterval

noncomputable section

namespace CassonGordon

/-- The radial homotopy of `ℝ⁴` into the ball of radius two. -/
def radialSqueeze : C(I × EuclideanSpace ℝ (Fin 4), EuclideanSpace ℝ (Fin 4)) :=
  ⟨fun a => (1 - (a.1 : ℝ) + a.1 * (2 / max 2 ‖a.2‖)) • a.2, by
    have h : ∀ a : I × EuclideanSpace ℝ (Fin 4), max 2 ‖a.2‖ ≠ 0 := fun a =>
      (two_pos.trans_le (le_max_left _ _)).ne'
    fun_prop (disch := exact h)⟩

theorem radialSqueeze_zero (x : EuclideanSpace ℝ (Fin 4)) : radialSqueeze (0, x) = x := by
  simp [radialSqueeze]

theorem norm_radialSqueeze_one_le (x : EuclideanSpace ℝ (Fin 4)) :
    ‖radialSqueeze (1, x)‖ ≤ 2 := by
  have h : 0 < max 2 ‖x‖ := two_pos.trans_le (le_max_left _ _)
  simp only [radialSqueeze, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_add, one_mul,
    norm_smul, norm_div, RCLike.norm_ofNat, Real.norm_of_nonneg h.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le

/-- A set that is a cone outside the open unit ball is kept by the radial homotopy. -/
theorem radialSqueeze_mem_iff {Z : Set (EuclideanSpace ℝ (Fin 4))}
    (hZ : ∀ x (c : ℝ), 1 ≤ ‖x‖ → 0 < c → 1 ≤ ‖c • x‖ → (c • x ∈ Z ↔ x ∈ Z)) (t : I)
    (x : EuclideanSpace ℝ (Fin 4)) : radialSqueeze (t, x) ∈ Z ↔ x ∈ Z := by
  show (1 - (t : ℝ) + t * (2 / max 2 ‖x‖)) • x ∈ Z ↔ x ∈ Z
  rcases le_total ‖x‖ 2 with h | h
  · rw [max_eq_left h, div_self (two_ne_zero' ℝ), mul_one, sub_add_cancel, one_smul]
  · rw [max_eq_right h]
    have hx : 0 < ‖x‖ := two_pos.trans_le h
    have hd : 2 / ‖x‖ ≤ 1 := (div_le_one hx).2 h
    have hle : 2 / ‖x‖ ≤ 1 - (t : ℝ) + t * (2 / ‖x‖) := by nlinarith [t.2.1, t.2.2]
    refine hZ x (1 - (t : ℝ) + t * (2 / ‖x‖)) (by linarith) ((div_pos two_pos hx).trans_le hle) ?_
    rw [norm_smul, Real.norm_of_nonneg ((div_pos two_pos hx).trans_le hle).le]
    nlinarith [div_mul_cancel₀ 2 hx.ne']

variable {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hcone : ∀ x (c : ℝ), 1 ≤ ‖x‖ → 0 < c → 1 ≤ ‖c • x‖ → (c • x ∈ range f ↔ x ∈ range f))
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : E → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)

omit [PathConnectedSpace E] in
include hf hp h2 in
/-- The preimage of a closed ball in the completion is compact. -/
theorem isCompact_preimage_closedBall (R : ℝ) :
    IsCompact (Completion.proj (p := p) ⁻¹' closedBall 0 R) :=
  (Completion.isProperMap_proj hp hf.isClosed_range fun x =>
    Nat.finite_of_card_ne_zero (by rw [h2 x]; norm_num)).isCompact_preimage
      (isCompact_closedBall _ _)

omit [PathConnectedSpace E] in
include hcone hp in
/-- The completion deforms into the preimage of the ball of radius two. -/
theorem exists_deformation_completion :
    ∃ H : C(I × Completion p, Completion p), (∀ u, H (0, u) = u) ∧
      ∀ u, H (1, u) ∈ Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 := by
  obtain ⟨H, h0, hH⟩ := Completion.exists_liftHomotopy hp radialSqueeze radialSqueeze_zero
    (radialSqueeze_mem_iff hcone)
  refine ⟨H, h0, fun u => ?_⟩
  rw [mem_preimage, hH, mem_closedBall_zero_iff]
  exact norm_radialSqueeze_one_le _

include hf hflat hcone hp h2 in
/-- The homology of the completion is finitely generated. -/
theorem finite_homology_completion (k : ℕ) :
    Module.Finite ℤ ((chainHomology k).obj (TopCat.of (Completion p))) := by
  have := hp.t2Space
  have := Completion.t2Space (p := p)
  let := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 4)) (Completion p)
    (exists_chart_completion hf hflat isAcyclic_univ_of_contractibleSpace hp h2)
  obtain ⟨H, h0, h1⟩ := exists_deformation_completion hcone hp
  exact finite_homology_of_deformation (n := 4) _ (isCompact_preimage_closedBall hf hp h2 2) H h0
    h1 k

include hf hflat hcone hp h2 in
/-- **The homology of the completion is finite of odd order** in positive degrees: an odd number
kills it. -/
theorem exists_odd_zsmul_eq_zero_completion (hs : Function.Surjective p) (T : E ≃ₜ E)
    (hT : ∀ a, T (T a) = a) (hfree : ∀ a, T a ≠ a) (hpT : ∀ a, p (T a) = p a)
    (hfib : ∀ a b, p a = p b → b = a ∨ b = T a) (k : ℕ) :
    ∃ m : ℤ, Odd m ∧ ∀ x : (chainHomology (k + 1)).obj (TopCat.of (Completion p)), m • x = 0 :=
  have h := finite_homology_completion hf hflat hcone hp h2 (k + 1)
  have : @Module.Finite ℤ ((chainHomology (k + 1)).obj (TopCat.of (Completion p))) _ _
      (AddCommGroup.toIntModule _) := by
    convert h
    exact Subsingleton.elim _ _
  exists_odd_zsmul_eq_zero
    (exists_two_nsmul_eq_completion hf hflat hp hs h2 T hT hfree hpT hfib k)

end CassonGordon
