import Canon.Lemmas.ComplementaryLemmas.DiskBundle.TotalSpace

/-!
# Disk bundles with a global coordinate

A family `h i` of diffeomorphisms of the disk, one for each set of an open cover of `B`, gives a
disk bundle over `B` with the constant coordinate changes `h j (h i)⁻¹`. The maps `(h i)⁻¹` fit
together to a global coordinate on the fibres.

## Main definitions and results

* `ComplementaryLemmas.DiskBundle.flat`: the bundle of the family `h`.
* `ComplementaryLemmas.DiskBundle.flatDiffeomorph`: its total space is `B × ℝ^d`, by the global coordinate.
* `ComplementaryLemmas.DiskBundle.clutched`: the bundle over an interval clutched by one diffeomorphism.
-/

open Set Filter Metric Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.DiskBundle

/-- A diffeomorphism of the disk is the identity outside a smaller disk. -/
theorem exists_radius {d : ℕ} (g : diffDiskBoundary d) :
    ∃ r < 1, ∀ v, r < ‖v‖ → (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v = v := by
  obtain ⟨U, hU, hs, hg⟩ := eventually_nhdsSet_iff_exists.1 g.2.2
  have hb : Uᶜ ⊆ ball 0 1 := compl_subset_comm.1 hs
  have hc : IsCompact Uᶜ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
      hU.isClosed_compl (hb.trans ball_subset_closedBall)
  rcases Uᶜ.eq_empty_or_nonempty with h | h
  · exact ⟨0, zero_lt_one, fun v _ ↦ hg v (by rw [compl_empty_iff.1 h]; trivial)⟩
  · obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn h continuous_norm.continuousOn
    exact ⟨‖w‖, mem_ball_zero_iff.1 (hb hw), fun v hv ↦
      hg v (by_contra fun hvU ↦ hv.not_ge (hmax hvU))⟩

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (J : ModelWithCorners ℝ EB HB) {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {d : ℕ}
  {ι : Type} (U : ι → TopologicalSpace.Opens B) (indexAt : B → ι) (mem_at : ∀ b, b ∈ U (indexAt b))
  (h : ι → diffDiskBoundary d)

/-- The disk bundle over `B` with the constant coordinate changes `h j (h i)⁻¹`. -/
def flat : _root_.DiskBundle J B d where
  ι := ι
  baseSet i := U i
  isOpen_baseSet i := (U i).isOpen
  indexAt := indexAt
  mem_baseSet_at := mem_at
  coordChange i j _ := h j * (h i)⁻¹
  coordChange_self i _ _ := mul_inv_cancel (h i)
  coordChange_comp i j k _ _ := by group
  contMDiffOn_coordChange i j := by
    obtain ⟨φ, hφ⟩ := (h j * (h i)⁻¹).2.1
    rw [← hφ]
    exact (φ.contMDiff.comp contMDiff_snd).contMDiffOn
  collarRadius i := (exists_radius (h i)).choose
  collarRadius_lt_one i := (exists_radius (h i)).choose_spec.1
  coordChange_collar i j b _ v hv := by
    have hi := (exists_radius (h i)).choose_spec.2 v ((le_max_left _ _).trans_lt hv)
    have hj := (exists_radius (h j)).choose_spec.2 v ((le_max_right _ _).trans_lt hv)
    have hi' : ((h i)⁻¹ : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v = v :=
      Equiv.Perm.inv_eq_iff_eq.2 hi.symm
    exact (congrArg _ hi').trans hj

/-- The total space of the bundle is `B × ℝ^d`, by the global coordinate on the fibres. -/
def flatDiffeomorph : Diffeomorph (J.prod (𝓡 d)) (J.prod (𝓡 d)) (B × EuclideanSpace ℝ (Fin d))
    (flat J U indexAt mem_at h).toFiberBundleCore.TotalSpace ∞ where
  toFun p := ⟨p.1, (h (indexAt p.1) : Equiv.Perm (EuclideanSpace ℝ (Fin d))) p.2⟩
  invFun x := (x.proj, ((h (indexAt x.proj))⁻¹ : Equiv.Perm (EuclideanSpace ℝ (Fin d))) x.2)
  left_inv p := Prod.ext rfl (Equiv.symm_apply_apply _ _)
  right_inv x := congrArg (TotalSpace.mk x.proj) (Equiv.apply_symm_apply _ _)
  contMDiff_toFun p := by
    refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst, ?_⟩
    obtain ⟨φ, hφ⟩ := (h (indexAt p.1)).2.1
    refine (φ.contMDiff.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards with q
    rw [Function.comp_apply, hφ]
    exact congrArg (h (indexAt p.1) : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
      (Equiv.symm_apply_apply (h (indexAt q.1) : Equiv.Perm (EuclideanSpace ℝ (Fin d))) _)
  contMDiff_invFun x := by
    refine (Bundle.contMDiff_proj _ x).prodMk ?_
    obtain ⟨φ, hφ⟩ := (h (indexAt x.proj)).2.1
    have h1 := (Bundle.contMDiffAt_totalSpace.1 (contMDiffAt_id (n := ∞) (x := x) (I := J.prod (𝓡 d)))).2
    refine (φ.symm.contMDiff.contMDiffAt.comp x h1).congr_of_eventuallyEq ?_
    filter_upwards with y
    refine φ.injective (Eq.trans ?_ (φ.apply_symm_apply _).symm)
    exact congrFun hφ _

/-- The bundle over a space over `[0, 1]` that is trivial over the parts left of `2/3` and right of
`1/3`, with the coordinate change `g` from the left to the right. Over `[0, 1]` itself it represents
the class of `g` in `π₁ BDiff(D^d, ∂) = π₀ Diff(D^d, ∂)`. -/
def clutched (p : C(B, unitInterval)) (g : diffDiskBoundary d) : _root_.DiskBundle J B d :=
  flat J (fun i : Bool ↦ if i then
      ⟨{b | 1 / 3 < (p b : ℝ)}, isOpen_lt continuous_const (by fun_prop)⟩
    else ⟨{b | (p b : ℝ) < 2 / 3}, isOpen_lt (by fun_prop) continuous_const⟩)
    (fun b ↦ decide (1 / 2 ≤ (p b : ℝ)))
    (fun b ↦ by
      by_cases hb : 1 / 2 ≤ (p b : ℝ)
      · simp only [hb, decide_true, if_true]
        exact lt_of_lt_of_le (by norm_num) hb
      · simp only [hb, decide_false]
        exact lt_trans (not_le.1 hb) (by norm_num))
    fun i ↦ if i then g else 1

/-- The total space of a clutched bundle is `B × ℝ^d`, by the coordinate on the left. -/
def clutchedDiffeomorph (p : C(B, unitInterval)) (g : diffDiskBoundary d) :
    Diffeomorph (J.prod (𝓡 d)) (J.prod (𝓡 d)) (B × EuclideanSpace ℝ (Fin d))
      (clutched J p g).toFiberBundleCore.TotalSpace ∞ :=
  flatDiffeomorph J _ _ _ _

/-- The two local trivialisations of a clutched bundle. -/
theorem mem_baseSet_clutched {p : C(B, unitInterval)} {g : diffDiskBoundary d} {i : Bool} {b : B} :
    b ∈ (clutched J p g).baseSet i ↔ if i then 1 / 3 < (p b : ℝ) else (p b : ℝ) < 2 / 3 := by
  cases i <;> rfl

end ComplementaryLemmas.DiskBundle
