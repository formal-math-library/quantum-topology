import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Good.CompactKernel
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Membership in the commutator subgroup of a kernel

For `S ⊆ Y` the commutator subgroup of the kernel of `π₁ S → π₁ Y` does not depend on the base
point, grows with `S`, and a membership in it holds already in every set which contains a certain
compact subset of `S`.  So such a membership survives a small change of what is missing from `S`.

## Main results

* `DiscEmbedding.IsInCommutatorKer.exists_isCompact`: the membership lives on a compact set.
* `DiscEmbedding.IsInCommutatorKer.of_homotopy`: it is carried along free homotopies.
-/

open Set unitInterval
open FundamentalGroup (fromPath RepresentsLoop fundamentalGroupMulEquivOfPath circleClass
  representsLoop_circleClass)
open scoped commutatorElement

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M]

/-- Moving the base point keeps the commutator subgroup of the kernel. -/
theorem map_mem_commutator_ker {S W : Set M} (h : S ⊆ W) {x y : S} (p : Path x y)
    {a : FundamentalGroup S x}
    (ha : a ∈ ⁅(inclusionHom h x).ker, (inclusionHom h x).ker⁆) :
    fundamentalGroupMulEquivOfPath p a ∈
      ⁅(inclusionHom h y).ker, (inclusionHom h y).ker⁆ := by
  have hle : (inclusionHom h x).ker.map (fundamentalGroupMulEquivOfPath p).toMonoidHom ≤
      (inclusionHom h y).ker := by
    rintro _ ⟨b, hb, rfl⟩
    exact (FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ p b).trans
      ((congrArg _ hb).trans (map_one _))
  refine Subgroup.commutator_mono hle hle ?_
  rw [← Subgroup.map_commutator]
  exact Subgroup.mem_map_of_mem (fundamentalGroupMulEquivOfPath p).toMonoidHom ha

/-- An inclusion carries the commutator subgroup of the kernel into that of the larger set. -/
theorem inclusionHom_mem_commutator_ker {S R Y : Set M} (h : S ⊆ R) (h' : R ⊆ Y) {y : S}
    {a : FundamentalGroup S y}
    (ha : a ∈ ⁅(inclusionHom (h.trans h') y).ker, (inclusionHom (h.trans h') y).ker⁆) :
    inclusionHom h y a ∈
      ⁅(inclusionHom h' (inclusion h y)).ker, (inclusionHom h' (inclusion h y)).ker⁆ := by
  have hle : (inclusionHom (h.trans h') y).ker.map (inclusionHom h y) ≤
      (inclusionHom h' (inclusion h y)).ker := by
    rintro _ ⟨b, hb, rfl⟩
    exact (inclusionHom_comp h h' y b).trans hb
  refine Subgroup.commutator_mono hle hle ?_
  rw [← Subgroup.map_commutator]
  exact Subgroup.mem_map_of_mem _ ha

/-- An element of the commutator subgroup of the kernel comes from one of `T` with a compact
subset of `S` added. -/
theorem exists_isCompact_lift_commutator_ker {T S Y : Set M} (h : T ⊆ S) (h' : S ⊆ Y) (y : T)
    {z : FundamentalGroup S (inclusion h y)}
    (hz : z ∈ ⁅(inclusionHom h' (inclusion h y)).ker, (inclusionHom h' (inclusion h y)).ker⁆) :
    ∃ C, IsCompact C ∧ C ⊆ S ∧ ∀ (R : Set M) (hR : T ⊆ R) (hRS : R ⊆ S), C ⊆ R →
      ∃ b ∈ ⁅(inclusionHom (hRS.trans h') (inclusion hR y)).ker,
          (inclusionHom (hRS.trans h') (inclusion hR y)).ker⁆,
        inclusionHom hRS (inclusion hR y) b = z := by
  rw [Subgroup.commutator_def] at hz
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨Ca, hCa, hCaS, hCaR⟩ := exists_isCompact_lift h y a
    obtain ⟨Cb, hCb, hCbS, hCbR⟩ := exists_isCompact_lift h y b
    refine ⟨Ca ∪ Cb, hCa.union hCb, union_subset hCaS hCbS, fun R hR hRS hC => ?_⟩
    obtain ⟨a', rfl⟩ := hCaR R hR hRS (subset_union_left.trans hC)
    obtain ⟨b', rfl⟩ := hCbR R hR hRS (subset_union_right.trans hC)
    refine ⟨⁅a', b'⁆, Subgroup.commutator_mem_commutator ?_ ?_, map_commutatorElement _ _ _⟩
    · exact (inclusionHom_comp hRS h' _ a').symm.trans ha
    · exact (inclusionHom_comp hRS h' _ b').symm.trans hb
  | one =>
    exact ⟨∅, isCompact_empty, empty_subset _, fun R hR hRS _ => ⟨1, one_mem _, map_one _⟩⟩
  | mul z z' _ _ ih ih' =>
    obtain ⟨C, hC, hCS, hCR⟩ := ih
    obtain ⟨C', hC', hCS', hCR'⟩ := ih'
    refine ⟨C ∪ C', hC.union hC', union_subset hCS hCS', fun R hR hRS hsub => ?_⟩
    obtain ⟨b, hb, rfl⟩ := hCR R hR hRS (subset_union_left.trans hsub)
    obtain ⟨b', hb', rfl⟩ := hCR' R hR hRS (subset_union_right.trans hsub)
    exact ⟨b * b', mul_mem hb hb', map_mul _ _ _⟩
  | inv z _ ih =>
    obtain ⟨C, hC, hCS, hCR⟩ := ih
    refine ⟨C, hC, hCS, fun R hR hRS hsub => ?_⟩
    obtain ⟨b, hb, rfl⟩ := hCR R hR hRS hsub
    exact ⟨b⁻¹, inv_mem hb, map_inv _ _⟩

/-- A loop whose class at its own base point is in the commutator subgroup of the kernel has all
its representatives there. -/
theorem representsLoop_mem_commutator_ker {S Y : Set M} (h : S ⊆ Y) {γ : C(Circle, S)}
    (hγ : circleClass γ ∈ ⁅(inclusionHom h (γ 1)).ker, (inclusionHom h (γ 1)).ker⁆) {y : S}
    {g : FundamentalGroup S y} (hg : RepresentsLoop g γ) :
    g ∈ ⁅(inclusionHom h y).ker, (inclusionHom h y).ker⁆ := by
  obtain ⟨q, hq⟩ := hg
  have h1 : fundamentalGroupMulEquivOfPath q g ∈
      ⁅(inclusionHom h (γ 1)).ker, (inclusionHom h (γ 1)).ker⁆ := hq ▸ hγ
  have h2 := map_mem_commutator_ker h q.symm h1
  rwa [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_congr
      (show (q.trans q.symm).Homotopic (Path.refl y) from
        ⟨(Path.Homotopy.reflTransSymm q).symm⟩),
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at h2

/-- **The membership lives on a compact set.** -/
theorem IsInCommutatorKer.exists_isCompact {S Y : Set M} {h : S ⊆ Y} {R : ℂ × ℂ → M}
    {c d w : ℂ} (hγ : IsInCommutatorKer h R c d w) :
    ∃ C, IsCompact C ∧ C ⊆ S ∧ ∀ (S' : Set M) (h' : S' ⊆ Y), C ⊆ S' →
      IsInCommutatorKer h' R c d w := by
  obtain ⟨γ, hγR, hall⟩ := hγ
  set T : Set M := range fun z => (γ z : M) with hT
  have hTS : T ⊆ S := range_subset_iff.2 fun z => (γ z).2
  let γT : C(Circle, T) := ⟨fun z => ⟨γ z, mem_range_self z⟩, by fun_prop⟩
  set y : T := γT 1
  have hz := hall _ (inclusionHom hTS y (circleClass γT))
    ((representsLoop_circleClass γT).map (ContinuousMap.inclusion hTS))
  obtain ⟨C₀, hC₀, hC₀S, hC₀R⟩ := exists_isCompact_lift_commutator_ker hTS h y hz
  obtain ⟨b, hb, hba⟩ :=
    hC₀R (T ∪ C₀) subset_union_left (union_subset hTS hC₀S) subset_union_right
  obtain ⟨C₁, hC₁, hC₁S, hC₁R⟩ := exists_isCompact_inclusionHom_eq (union_subset hTS hC₀S)
    (inclusion (subset_union_left : T ⊆ T ∪ C₀) y)
    (a := inclusionHom (subset_union_left : T ⊆ T ∪ C₀) y (circleClass γT)) (b := b)
    (by rw [inclusionHom_comp, hba])
  have hTc : IsCompact T := isCompact_range (by fun_prop)
  refine ⟨T ∪ (C₀ ∪ C₁), hTc.union (hC₀.union hC₁), union_subset hTS (union_subset hC₀S hC₁S),
    fun S' h' hsub => ?_⟩
  have hR₀ : T ∪ C₀ ⊆ S' :=
    union_subset (subset_union_left.trans hsub)
      (subset_union_left.trans (subset_union_right.trans hsub))
  let γ' : C(Circle, S') := ⟨fun z => ⟨γ z, hR₀ (Or.inl (mem_range_self z))⟩, by fun_prop⟩
  refine ⟨γ', hγR, fun y' g hg => representsLoop_mem_commutator_ker h' ?_ hg⟩
  have hT' : T ⊆ S' := subset_union_left.trans hR₀
  have he : inclusionHom hT' y (circleClass γT) =
      inclusionHom hR₀ (inclusion subset_union_left y) b := by
    rw [← hC₁R S' hR₀ (subset_union_right.trans (subset_union_right.trans hsub)),
      inclusionHom_comp]
  have hmem := inclusionHom_mem_commutator_ker hR₀ h' hb
  rw [← he] at hmem
  exact representsLoop_mem_commutator_ker h'
    (γ := (ContinuousMap.inclusion hT').comp γT) (by exact hmem)
    (representsLoop_circleClass γ')

/-- The membership is carried along free homotopies. -/
theorem IsInCommutatorKer.of_homotopy {S Y : Set M} {h : S ⊆ Y} {R R' : ℂ × ℂ → M}
    {c d w c' d' w' : ℂ} (hγ : IsInCommutatorKer h R c d w) (F : ℝ × ℝ → M)
    (hF : ContinuousOn F (Icc 0 1 ×ˢ univ)) (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F (t, s) ∈ S)
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F (t, s + 1) = F (t, s))
    (h0 : ∀ s : ℝ, F (0, s) = R (c + s * d, w)) (h1 : ∀ s : ℝ, F (1, s) = R' (c' + s * d', w')) :
    IsInCommutatorKer h R' c' d' w' := by
  obtain ⟨γ, hγR, hall⟩ := hγ
  obtain ⟨γ', hγ', hhom⟩ := exists_loop_of_homotopy hγR F hF hS hper h0 h1
  exact ⟨γ', hγ', fun y g hg => hall y g (hg.of_homotopic hhom.symm)⟩

end DiscEmbedding
