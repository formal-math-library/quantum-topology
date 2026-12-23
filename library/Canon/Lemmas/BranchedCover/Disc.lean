/-
Discs in a double branched covering over discs of the base.
-/
import Canon.Lemmas.BranchedCover.Sheets
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Discs over discs

A half disc of the base which meets the branch set exactly in its diameter lifts to a disc: its
two sheets glued along the diameter.  A disc which misses the branch set lifts to two discs.  A
disc passes to every embedded circle with the image of its boundary.

## Main results

* `BranchedCover.exists_disc_of_halfDisc`: the doubled half disc.
* `BranchedCover.exists_discs_of_disc`: the two lifts of a disc.
* `BranchedCover.exists_disc_of_range_subset`: another parametrisation of the boundary.
-/

open Set Metric Topology Manifold3 Filter

noncomputable section

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- The closed upper half of the unit disc. -/
def halfDisc : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

/-- The folding of the plane onto the closed upper half plane. -/
def fold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem fold_eq_ite (z : ℂ) : fold z = if 0 ≤ z.im then z else (starRingEnd ℂ) z := by
  rcases le_or_gt 0 z.im with h | h
  · rw [if_pos h]; exact Complex.ext rfl (abs_of_nonneg h)
  · rw [if_neg h.not_ge]; exact Complex.ext rfl (abs_of_neg h)

theorem norm_fold (z : ℂ) : ‖fold z‖ = ‖z‖ := by
  rw [fold_eq_ite]
  split_ifs <;> simp

theorem fold_mem_halfDisc {z : ℂ} (hz : ‖z‖ ≤ 1) : fold z ∈ halfDisc :=
  ⟨(norm_fold z).le.trans hz, abs_nonneg _⟩

theorem continuous_fold : Continuous fold :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk Complex.continuous_im.abs)

/-- **The doubled half disc.**  A half disc of the base which meets the branch set exactly in its
diameter lifts to a disc, which is the whole preimage of the half disc. -/
theorem exists_disc_of_halfDisc [T2Space M] (h : IsDoubleBranchedCover p B) {φ : ℂ → X}
    (hφ : ContinuousOn φ halfDisc) (hinj : InjOn φ halfDisc)
    (hB : ∀ z ∈ halfDisc, φ z ∈ B ↔ z.im = 0) :
    ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ (∀ z, p (F z) = φ (fold z)) ∧
      range F = p ⁻¹' (φ '' halfDisc) := by
  classical
  let A : Set ℂ := halfDisc ∩ {z | 0 < z.im}
  have hA : Convex ℝ A := by
    have : A = closedBall (0 : ℂ) 1 ∩ {z | 0 < z.im} := by
      ext z
      simp only [A, halfDisc, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
      exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, b.le⟩, b⟩⟩
    rw [this]
    exact (convex_closedBall _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hne : A.Nonempty := ⟨Complex.I, ⟨by simp, by simp⟩, by simp⟩
  have : ContractibleSpace A := hA.contractibleSpace hne
  have : LocallyPathConnectedSpace A := Convex.locallyPathConnectedSpace ℂ hA
  obtain ⟨s, hs, hsne, hall⟩ := exists_sheets_of_map h
    (⟨fun a : A => φ a, hφ.comp_continuous continuous_subtype_val fun a => a.2.1⟩ : C(A, X))
    fun a hb => (a.2.2 : 0 < (a : ℂ).im).ne' ((hB _ a.2.1).1 hb)
  have hmem : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z.im ≠ 0 → fold z ∈ A := fun hz hne =>
    ⟨fold_mem_halfDisc hz, abs_pos.2 hne⟩
  have hzero : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z.im = 0 → φ (fold z) ∈ B := fun hz hzi =>
    (hB _ (fold_mem_halfDisc hz)).2 (by simp [fold, hzi])
  let F : closedBall (0 : ℂ) 1 → M := fun z =>
    if hz : (z : ℂ).im = 0 then
      (existsUnique_of_mem h (hzero (mem_closedBall_zero_iff.1 z.2) hz)).exists.choose
    else s (if 0 < (z : ℂ).im then 0 else 1) ⟨fold z, hmem (mem_closedBall_zero_iff.1 z.2) hz⟩
  have hpF : ∀ z, p (F z) = φ (fold z) := fun z => by
    by_cases hz : (z : ℂ).im = 0
    · simp only [F, dif_pos hz]
      exact (existsUnique_of_mem h (hzero (mem_closedBall_zero_iff.1 z.2) hz)).exists.choose_spec
    · simp only [F, dif_neg hz]
      exact hs _ _
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : (z : ℂ).im = 0
    · have hy : p (F z) ∈ B := by
        rw [hpF]
        exact hzero (mem_closedBall_zero_iff.1 z.2) hz
      intro V hV
      obtain ⟨W, hW, hWV⟩ := exists_nhds_preimage_subset h hy hV
      have hc : Continuous fun w : closedBall (0 : ℂ) 1 => φ (fold w) :=
        hφ.comp_continuous (continuous_fold.comp continuous_subtype_val)
          fun w => fold_mem_halfDisc (mem_closedBall_zero_iff.1 w.2)
      rw [hpF] at hW
      refine mem_map.2 (mem_of_superset (hc.continuousAt.preimage_mem_nhds hW) fun w hw => hWV ?_)
      rw [mem_preimage, hpF]
      exact hw
    · have hopen : IsOpen {w : closedBall (0 : ℂ) 1 | (w : ℂ).im ≠ 0 ∧
          (0 < (w : ℂ).im ↔ 0 < (z : ℂ).im)} := by
        have hc : Continuous fun w : closedBall (0 : ℂ) 1 => (w : ℂ).im :=
          Complex.continuous_im.comp continuous_subtype_val
        rcases lt_or_gt_of_ne hz with hn | hp'
        · have : {w : closedBall (0 : ℂ) 1 | (w : ℂ).im ≠ 0 ∧
              (0 < (w : ℂ).im ↔ 0 < (z : ℂ).im)} =
              {w : closedBall (0 : ℂ) 1 | (w : ℂ).im < 0} := by
            ext w
            simp only [mem_ofPred_eq, iff_false_intro hn.not_gt, iff_false, not_lt]
            exact ⟨fun ⟨a, b⟩ => b.lt_of_ne a, fun a => ⟨a.ne, a.le⟩⟩
          rw [this]
          exact isOpen_lt hc continuous_const
        · have : {w : closedBall (0 : ℂ) 1 | (w : ℂ).im ≠ 0 ∧
              (0 < (w : ℂ).im ↔ 0 < (z : ℂ).im)} =
              {w : closedBall (0 : ℂ) 1 | 0 < (w : ℂ).im} := by
            ext w
            simp only [mem_ofPred_eq, iff_true_intro hp', iff_true]
            exact ⟨fun ⟨_, b⟩ => b, fun a => ⟨a.ne', a⟩⟩
          rw [this]
          exact isOpen_lt continuous_const hc
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨hz, Iff.rfl⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun w : {w : closedBall (0 : ℂ) 1 | (w : ℂ).im ≠ 0 ∧
          (0 < (w : ℂ).im ↔ 0 < (z : ℂ).im)} => s (if 0 < (z : ℂ).im then 0 else 1)
          ⟨fold (w.1 : ℂ), hmem (mem_closedBall_zero_iff.1 w.1.2) w.2.1⟩) ?_ fun w => ?_
      · exact (s _).continuous.comp
          ((continuous_fold.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
      · show _ = F w.1
        simp only [F, dif_neg w.2.1, w.2.2]
  have hFi : Function.Injective F := by
    intro z w e
    have hf : fold (z : ℂ) = fold (w : ℂ) := hinj (fold_mem_halfDisc (mem_closedBall_zero_iff.1 z.2))
      (fold_mem_halfDisc (mem_closedBall_zero_iff.1 w.2)) (by rw [← hpF, ← hpF, e])
    obtain ⟨hre, him⟩ : (z : ℂ).re = (w : ℂ).re ∧ |(z : ℂ).im| = |(w : ℂ).im| := by
      simpa [fold, Complex.ext_iff] using hf
    refine Subtype.ext (Complex.ext hre ?_)
    by_cases hz : (z : ℂ).im = 0
    · rw [hz, abs_zero, eq_comm, abs_eq_zero] at him
      rw [hz, him]
    have hw : (w : ℂ).im ≠ 0 := fun h0 => hz (abs_eq_zero.1 (by rw [him, h0, abs_zero]))
    simp only [F, dif_neg hz, dif_neg hw, hf] at e
    rcases abs_eq_abs.1 him with h' | h'
    · exact h'
    · exfalso
      rcases lt_or_gt_of_ne hw with hn | hp'
      · rw [if_pos (show 0 < (z : ℂ).im by linarith), if_neg hn.not_gt] at e
        exact hsne _ e
      · rw [if_pos hp', if_neg (show ¬ 0 < (z : ℂ).im by linarith)] at e
        exact hsne _ e.symm
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨F, (hFc.isClosedEmbedding hFi).isEmbedding, hpF, ?_⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨fold z, fold_mem_halfDisc (mem_closedBall_zero_iff.1 z.2), (hpF z).symm⟩
  · rintro ⟨z, hz, hy⟩
    by_cases hzi : z.im = 0
    · have hf : fold z = z := Complex.ext rfl (by simp [fold, hzi])
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.1⟩,
        (existsUnique_of_mem h ((hB z hz).2 hzi)).unique (by rw [hpF, hf]) hy.symm⟩
    · have hp' : 0 < z.im := lt_of_le_of_ne hz.2 (Ne.symm hzi)
      obtain ⟨i, hi⟩ := hall y ⟨z, hz, hp'⟩ hy.symm
      have hf : fold z = z := Complex.ext rfl (abs_of_pos hp')
      fin_cases i
      · exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.1⟩, by simpa [F, hzi, hp', hf] using hi⟩
      · refine ⟨⟨(starRingEnd ℂ) z, mem_closedBall_zero_iff.2 (by simpa using hz.1)⟩, ?_⟩
        have hf' : fold ((starRingEnd ℂ) z) = z :=
          Complex.ext (by simp [fold]) (by simp [fold, abs_of_pos hp'])
        simpa [F, hzi, hp'.not_gt, hf'] using hi

/-- **The lifts of a disc.**  A disc off the branch set lifts to two disjoint discs. -/
theorem exists_discs_of_disc [T2Space M] (h : IsDoubleBranchedCover p B)
    {f : closedBall (0 : ℂ) 1 → X} (hf : Continuous f) (hinj : Function.Injective f)
    (hB : ∀ z, f z ∉ B) :
    ∃ F : Fin 2 → closedBall (0 : ℂ) 1 → M, (∀ i, IsEmbedding (F i)) ∧
      (∀ i z, p (F i z) = f z) ∧ (∀ z, F 0 z ≠ F 1 z) ∧
      ∀ y z, p y = f z → ∃ i, F i z = y := by
  have hc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := hc.contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    Convex.locallyPathConnectedSpace ℂ hc
  obtain ⟨s, hs, hne, hall⟩ := exists_sheets_of_map h ⟨f, hf⟩ hB
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact ⟨fun i => s i, fun i => ((s i).continuous.isClosedEmbedding fun z w e =>
    hinj ((hs i z).symm.trans ((congrArg p e).trans (hs i w)))).isEmbedding, hs, hne, hall⟩

/-- A disc passes to every embedded circle inside the image of its boundary, the same points
staying on the boundary. -/
theorem exists_disc_of_range_subset {F : closedBall (0 : ℂ) 1 → M} (hF : IsEmbedding F)
    {b : Circle → M} (hb : IsEmbedding b)
    (hsub : range b ⊆ F '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ F' : closedBall (0 : ℂ) 1 → M, IsEmbedding F' ∧ range F' = range F ∧
      F' '' {z | ‖(z : ℂ)‖ = 1} = F '' {z | ‖(z : ℂ)‖ = 1} ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F' z = b u := by
  choose q hq1 hq using fun u => hsub (mem_range_self u)
  let θ₀ : Circle → Circle := fun u => ⟨q u, mem_sphere_zero_iff_norm.2 (hq1 u)⟩
  have hqc : Continuous q := hF.continuous_iff.2 ((funext hq : F ∘ q = b).symm ▸ hb.continuous)
  have hθc : Continuous θ₀ := (continuous_subtype_val.comp hqc).subtype_mk _
  have hθi : Function.Injective θ₀ := fun u v e => hb.injective (by
    have : q u = q v := Subtype.ext (congrArg (fun c : Circle => (c : ℂ)) e)
    rw [← hq u, ← hq v, this])
  let θ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective θ₀ ⟨hθi, Circle.surjective_of_continuous_of_injective hθc hθi⟩) hθc
  let Ψ := Homeomorph.radialExtensionClosedBall θ
  have hn : ∀ z, ‖(Ψ z : ℂ)‖ = ‖(z : ℂ)‖ := fun z => Homeomorph.norm_radialExtension _ _
  refine ⟨F ∘ Ψ, hF.comp Ψ.isEmbedding, Ψ.surjective.range_comp F, ?_, fun z u hzu => ?_⟩
  · rw [image_comp]
    congr 1
    ext w
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ (hn z).trans hz, fun hw =>
      ⟨Ψ.symm w, (hn _).symm.trans (by rwa [Ψ.apply_symm_apply]), Ψ.apply_symm_apply w⟩⟩
  · rw [Function.comp_apply, ← hq u]
    congr 1
    refine Subtype.ext ?_
    show Homeomorph.radialExtension θ (z : ℂ) = (q u : ℂ)
    rw [hzu, show (u : ℂ) = ((⟨u, u.2⟩ : sphere (0 : ℂ) 1) : ℂ) from rfl,
      Homeomorph.radialExtension_of_mem_sphere]
    rfl

end BranchedCover
