import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagBoxes
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagCharts
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagHalfSpheres
import Canon.Lemmas.Topology.StratifiedExamples

/-!
# Euclidean spaces with a flag are stratified spaces

The space `ℝⁿ`, stratified by the flag of the subspaces on which the first `r` coordinates vanish,
`r ≤ k`, is a stratified space, and so is the unit sphere of `ℝᵏ`, stratified by the flag.

## Main results

* `Topology.IsBasicNbhd.of_homeomorph`: basic neighbourhoods are carried back along a
  homeomorphism from an open subset.
* `Topology.exists_isBasicNbhd_flag`: small basic neighbourhoods in Euclidean space with a flag.
* `Topology.isFilteredStratification_link`: the links of a flag are stratified spaces.
* `Topology.isFilteredStratification_flag`: Euclidean space with a flag is a stratified space.
-/

universe u

open TopologicalSpace

namespace Topology

/-- Basic neighbourhoods depend only on the strata of their points. -/
theorem IsBasicNbhd.congr {X : Type u} [TopologicalSpace X]
    {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop} {s s' : X → ℕ} {U : Opens X}
    {x : X} (h : IsBasicNbhd P s U x) (hs : ∀ y ∈ U, s' y = s y) : IsBasicNbhd P s' U x := by
  obtain ⟨hx, h⟩ := h
  refine ⟨hx, ?_⟩
  rw [hs x hx]
  obtain ⟨L, t, c, sL, e, hP, he, h₀⟩ := h
  exact ⟨L, t, c, sL, e, hP, fun y => (hs y.1 y.2).trans (he y), h₀⟩

/-- A homeomorphism from an open subset `H` of a filtered space to another filtered space carries
basic neighbourhoods back to basic neighbourhoods, if it preserves the strata. -/
theorem IsBasicNbhd.of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop} {s : X → ℕ} {t : Y → ℕ}
    {H : Opens X} (e : H ≃ₜ Y) (hs : ∀ z : H, s z = t (e z)) {U : Opens Y} {y : H}
    (h : IsBasicNbhd P t U (e y)) {W : Opens X} (hW : ∀ x, x ∈ W ↔ ∃ hx : x ∈ H, e ⟨x, hx⟩ ∈ U) :
    IsBasicNbhd P s W y := by
  obtain ⟨hx, L, tL, cL, sL, f, hP, hl, h₀⟩ := h
  have hyW : (y : X) ∈ W := (hW y).2 ⟨y.2, hx⟩
  obtain ⟨g, hg⟩ : ∃ g : W ≃ₜ U, ∀ w : W, (g w : Y) = e ⟨w, ((hW w).1 w.2).1⟩ :=
    ⟨{  toFun := fun w => ⟨e ⟨w, ((hW w).1 w.2).1⟩, ((hW w).1 w.2).2⟩
        invFun := fun u => ⟨(e.symm u : H), (hW _).2 ⟨(e.symm u).2, by simp⟩⟩
        left_inv := fun w => by simp
        right_inv := fun u => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun _ => rfl⟩
  have key : ∀ p, s y = p → ∀ f : U ≃ₜ EuclideanSpace ℝ (Fin p) × OpenCone L, P p L sL →
      (∀ u : U, t u = coneLevel p sL (f u).2) → f ⟨e y, hx⟩ = (0, OpenCone.apex) →
        IsBasicNbhd P s W y := by
    rintro p rfl f hP hl h₀
    refine ⟨hyW, L, tL, cL, sL, g.trans f, hP, fun w => ?_, ?_⟩
    · rw [Homeomorph.trans_apply, ← hl, hg]
      exact hs ⟨w, ((hW w).1 w.2).1⟩
    · rw [Homeomorph.trans_apply, ← h₀]
      exact congrArg f (Subtype.ext (hg _))
  exact key _ (hs y) f hP hl h₀

/-- The subspaces of a flag are closed. -/
theorem isClosed_le_flagDepth (n k r : ℕ) : IsClosed {x : Fin n → ℝ | r ≤ flagDepth k x} := by
  by_cases hr : r ≤ k
  · have h : {x : Fin n → ℝ | r ≤ flagDepth k x} = {x | ∀ d : Fin n, (d : ℕ) < r → x d = 0} :=
      Set.ext fun x => ⟨fun h d hd => apply_eq_zero_of_lt_flagDepth (hd.trans_le h),
        le_flagDepth hr⟩
    rw [h]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply d) continuous_const
  · convert isClosed_empty
    exact Set.eq_empty_of_forall_notMem fun x h => hr (le_trans h (flagDepth_le k x))

/-- Every neighbourhood of a point of Euclidean space with a flag contains a basic neighbourhood,
whose link is the unit sphere of some `ℝʲ`. -/
theorem exists_isBasicNbhd_flag {n k : ℕ} (hk : k ≤ n)
    {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop}
    (hP : ∀ j ≤ k, P (n - j) (FlagLink.{u} j) (linkStrata j)) (x : ULift.{u} (Fin n → ℝ))
    {V : Set (ULift.{u} (Fin n → ℝ))} (hV : V ∈ nhds x) :
    ∃ U : Opens (ULift.{u} (Fin n → ℝ)), (U : Set _) ⊆ V ∧
      IsBasicNbhd P (flagStrata n k) U x := by
  let j := flagDepth k x.down
  have hj : j ≤ k := flagDepth_le k _
  -- Near `x` no point lies in more subspaces of the flag than `x`.
  have hN : ∀ᶠ z in nhds x.down, ¬j + 1 ≤ flagDepth k z :=
    (isClosed_le_flagDepth n k (j + 1)).isOpen_compl.mem_nhds (Nat.lt_succ_self j).not_ge
  obtain ⟨ε, hε, hN⟩ := Metric.eventually_nhds_iff.1
    ((continuous_uliftUp.continuousAt.eventually_mem hV).and hN)
  let U : Opens (ULift.{u} (Fin n → ℝ)) :=
    ⟨ULift.down ⁻¹' Metric.ball x.down ε, Metric.isOpen_ball.preimage continuous_uliftDown⟩
  have hU (z : ULift.{u} (Fin n → ℝ)) :
      z ∈ U ↔ ∀ d, x.down d - ε < z.down d ∧ z.down d < x.down d + ε := by
    refine (dist_pi_lt_iff hε).trans (forall_congr' fun d => ?_)
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  refine ⟨U, fun z hz => (hN hz).1, (isBasicNbhd_box_flag (hj.trans hk) (hP j hj) hU
    (Metric.mem_ball_self hε) fun d => apply_eq_zero_of_lt_flagDepth).congr fun z hz => ?_⟩
  exact congrArg (n - ·) (le_antisymm
    (le_flagDepth (not_lt.1 (hN hz).2) fun _ => apply_eq_zero_of_lt_flagDepth)
    (le_flagDepth ((flagDepth_le j _).trans hj) fun _ => apply_eq_zero_of_lt_flagDepth))

/-- The unit sphere of `ℝᵏ` is a stratified space for the flag. -/
theorem isFilteredStratification_link (k : ℕ) :
    IsFilteredStratification k (FlagLink.{u} k) (linkStrata k) := by
  induction k using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | k
    · have : IsEmpty (FlagLink.{u} 0) :=
        ⟨fun y => zero_ne_one ((by
          rw [Subsingleton.elim y.down.1 0, norm_zero] :
            ‖y.down.1‖ = 0).symm.trans (mem_sphere_zero_iff_norm.1 y.down.2))⟩
      exact isFilteredStratification_isEmpty _ _
    have nb (y : FlagLink.{u} (k + 1)) (V : Set (FlagLink.{u} (k + 1))) (hV : V ∈ nhds y) :
        ∃ U : Opens (FlagLink.{u} (k + 1)), (U : Set _) ⊆ V ∧
          IsBasicNbhd (fun p L _ sL => ∃ _ : p < k + 1,
            IsFilteredStratification (k + 1 - (p + 1)) L sL) (linkStrata (k + 1)) U y := by
      obtain ⟨H, e, hy, hs⟩ := exists_homeomorph_halfSphere y
      have hjk : flagDepth (k + 1) y.down.1 ≤ k := by
        obtain ⟨j, hj, -⟩ := exists_eq_flagDepth (x := y.down.1) (norm_ne_zero_iff.1
          ((mem_sphere_zero_iff_norm.1 y.down.2).trans_ne one_ne_zero))
        exact hj ▸ Nat.lt_succ_iff.1 j.2
      have hV' : (fun z => (e.symm z : FlagLink.{u} (k + 1))) ⁻¹' V ∈ nhds (e ⟨y, hy⟩) := by
        refine (continuous_subtype_val.comp e.symm.continuous).continuousAt.preimage_mem_nhds ?_
        rwa [Function.comp_apply, e.symm_apply_apply]
      obtain ⟨U, hUV, hU⟩ := exists_isBasicNbhd_flag hjk
        (P := fun p L _ sL => ∃ _ : p < k + 1, IsFilteredStratification (k + 1 - (p + 1)) L sL)
        (fun j hj => ⟨by omega, by
          rw [show k + 1 - (k - j + 1) = j by omega]
          exact ih j (by omega)⟩) (e ⟨y, hy⟩) hV'
      let W : Opens (FlagLink.{u} (k + 1)) :=
        ⟨Subtype.val '' (e ⁻¹' U),
          H.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage e.continuous)⟩
      have hW : ∀ x, x ∈ W ↔ ∃ hx : x ∈ H, e ⟨x, hx⟩ ∈ U := fun x =>
        ⟨fun ⟨z, hz, h⟩ => h ▸ ⟨z.2, hz⟩, fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, h, rfl⟩⟩
      refine ⟨W, fun x hx => ?_, hU.of_homeomorph e hs hW⟩
      obtain ⟨hH, hx⟩ := (hW x).1 hx
      simpa using hUV hx
    rw [IsFilteredStratification]
    refine ⟨inferInstance, inferInstance, fun y => ?_, fun p => ?_,
      nonempty_chartedSpace_of_isBasicNbhd
        fun y => (nb y Set.univ Filter.univ_mem).imp fun _ h => h.2, nb⟩
    · exact Nat.lt_succ_iff.2 (Nat.sub_le _ _)
    · convert (isClosed_le_flagDepth (k + 1) (k + 1) (k - p)).preimage
        (continuous_subtype_val.comp continuous_uliftDown) using 1
      ext y
      exact tsub_le_iff_tsub_le (α := ℕ)

/-- **Euclidean space with a flag** is a stratified space. -/
theorem isFilteredStratification_flag {n k : ℕ} (hk : k ≤ n) :
    IsFilteredStratification (n + 1) (ULift.{u} (Fin n → ℝ)) (flagStrata n k) := by
  have nb := exists_isBasicNbhd_flag.{u} hk
    (P := fun p L _ sL => ∃ _ : p < n + 1, IsFilteredStratification (n + 1 - (p + 1)) L sL)
    fun j hj => ⟨by omega, by
      rw [show n + 1 - (n - j + 1) = j by omega]
      exact isFilteredStratification_link j⟩
  rw [IsFilteredStratification]
  refine ⟨inferInstance, inferInstance, fun x => Nat.lt_succ_iff.2 (Nat.sub_le _ _), fun p => ?_,
    nonempty_chartedSpace_of_isBasicNbhd
      fun x => (nb x Filter.univ_mem).imp fun _ h => h.2, fun x V => nb x⟩
  convert (isClosed_le_flagDepth n k (n - p)).preimage continuous_uliftDown using 1
  ext x
  exact tsub_le_iff_tsub_le (α := ℕ)

end Topology
