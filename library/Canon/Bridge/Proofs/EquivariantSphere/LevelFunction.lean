/-
A global height across a collar in a simply connected space.
-/
import Canon.Bridge.Proofs.EquivariantSphere.LevelCorrection
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Heights across collars

An open copy of punctured space in a simply connected space gives a continuous height on the whole
space: on the copy it is the supremum norm less one, cut off at one half, and off a compact part
of the copy it is one half more than an integer.

## Main results

* `EquivariantSphere.exists_levelFunction`
-/

noncomputable section

open Set Topology

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The height less one, cut off at one half on either side. -/
def cutHeight (x : E3) : ℝ :=
  max (-(1 / 2)) (min (1 / 2) (supNorm x - 1))

/-- The cut height is continuous. -/
theorem continuous_cutHeight : Continuous cutHeight :=
  continuous_const.max (continuous_const.min (continuous_supNorm.sub continuous_const))

/-- Off the middle shell the cut height is one half up to sign. -/
theorem cutHeight_of_notMem {x : E3} (hx : supNorm x ∉ Icc (1 / 2 : ℝ) (3 / 2)) :
    cutHeight x = -(1 / 2) ∨ cutHeight x = 1 / 2 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · left
    rw [cutHeight, min_eq_right (by linarith), max_eq_left (by linarith)]
  · right
    rw [cutHeight, min_eq_left (by linarith), max_eq_right (by norm_num)]

variable {X : Type*} [TopologicalSpace X] {W : Set X}

/-- The compact middle shell of a copy of punctured space. -/
theorem isCompact_shell (ψ : W ≃ₜ {x : E3 // x ≠ 0}) {a b : ℝ} (ha : 0 < a) :
    IsCompact (Subtype.val '' {w : W | supNorm (ψ w : E3) ∈ Icc a b}) := by
  have hpre : IsCompact {x : E3 | supNorm x ∈ Icc a b} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_supNorm) ?_
    let L := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ
    refine (L.symm.lipschitz.isBounded_image
      (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := b))).subset fun x hx =>
        ⟨L x, mem_closedBall_zero_iff.2 hx.2, L.symm_apply_apply x⟩
  have hsub : {x : E3 | supNorm x ∈ Icc a b} ⊆ range (Subtype.val : {x : E3 // x ≠ 0} → E3) :=
    fun x hx => ⟨⟨x, fun h => by
      subst h
      have := hx.1
      simp [supNorm] at this
      linarith⟩, rfl⟩
  exact ((ψ.isCompact_preimage).2
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hpre hsub)).image continuous_subtype_val

/-- **Heights across collars**: the cut height of a copy of punctured space extends continuously
over a simply connected space with values one half more than integers off the middle shell. -/
theorem exists_levelFunction [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hW : IsOpen W) (ψ : W ≃ₜ {x : E3 // x ≠ 0}) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ w : W, g w = cutHeight (ψ w)) ∧
      ∀ x, x ∉ Subtype.val '' {w : W | supNorm (ψ w : E3) ∈ Icc (1 / 2 : ℝ) (3 / 2)} →
        ∃ n : ℤ, g x = n + 1 / 2 := by
  classical
  set C := Subtype.val '' {w : W | supNorm (ψ w : E3) ∈ Icc (1 / 2 : ℝ) (3 / 2)} with hC
  let θ : X → AddCircle (1 : ℝ) := fun x =>
    if h : x ∈ W then ((cutHeight (ψ ⟨x, h⟩) : ℝ) : AddCircle (1 : ℝ))
    else ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hθout : ∀ x ∉ C, θ x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := fun x hx => by
    by_cases h : x ∈ W
    · simp only [θ, dif_pos h]
      rcases cutHeight_of_notMem (x := (ψ ⟨x, h⟩ : E3))
        (fun hm => hx ⟨⟨x, h⟩, hm, rfl⟩) with he | he <;> rw [he]
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨-1, by norm_num⟩
    · exact dif_neg h
  have hθ : Continuous θ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ W
    · have hfun : θ ∘ (Subtype.val : W → X) =
          fun w => ((cutHeight (ψ w) : ℝ) : AddCircle (1 : ℝ)) := funext fun w => dif_pos w.2
      refine (hW.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨x, hx⟩ : W))).1 ?_
      rw [hfun]
      exact ((AddCircle.isCoveringMap_coe 1).continuous.comp
        (continuous_cutHeight.comp (continuous_subtype_val.comp ψ.continuous))).continuousAt
    · refine (continuousAt_const (y := ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))).congr ?_
      exact Filter.eventually_of_mem
        ((isCompact_shell ψ (by norm_num)).isClosed.isOpen_compl.mem_nhds
          fun ⟨w, _, hw⟩ => hx (hw ▸ w.2)) fun y hy => (hθout y hy).symm
  -- the lift, normalised at one point of the copy
  let x₁ : {x : E3 // x ≠ 0} :=
    ⟨EuclideanSpace.single 0 1, fun h => by simpa using congrFun (congrArg WithLp.ofLp h) 0⟩
  set w₀ := ψ.symm x₁
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨θ, hθ⟩ (w₀ : X) (cutHeight (ψ w₀))
    (show θ w₀ = ((cutHeight (ψ w₀) : ℝ) : AddCircle (1 : ℝ)) from dif_pos w₀.2).symm
  have hgθ : ∀ x, ((g x : ℝ) : AddCircle (1 : ℝ)) = θ x := congrFun hg
  have : ConnectedSpace {x : E3 // x ≠ 0} := isConnected_iff_connectedSpace.1 (by
    have h := isConnected_compl_singleton_of_one_lt_rank
      (Manifold3.one_lt_rank_euclidean) (0 : E3)
    exact h)
  have : ConnectedSpace W := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  refine ⟨g, g.continuous, fun w => ?_, fun x hx => ?_⟩
  · have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (g.continuous.comp continuous_subtype_val)
      (continuous_cutHeight.comp (continuous_subtype_val.comp ψ.continuous))
      (funext fun v : W => (hgθ v).trans (dif_pos v.2)) w₀ hg0
    exact congrFun h w
  · have h := (hgθ x).trans (hθout x hx)
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith

end EquivariantSphere
