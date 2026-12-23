/-
The surfaces surgered along the systems of a pair.
-/
import Canon.Bridge.Proofs.Waldhausen.CollarInjects
import Canon.Bridge.Proofs.Waldhausen.SystemPair

/-!
# Cutting both sides along a pair of systems

A pair with disjoint slabs gives functions cutting one side, the other side and both; each system
becomes a system of the surface surgered along the other.  An essential rim of the second system
that is null in the surface surgered along the first reduces the layer.

## Main definitions

* `WaldhausenSphere.ReducesIn f₀ h`: an essential band null in the lower part and below.
* `WaldhausenSphere.PairCut P`: the cutting functions and the transferred systems.

## Main results

* `WaldhausenSphere.SystemPair.exists_pairCut`
* `WaldhausenSphere.PairCut.reducesIn_or_essential`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h f₀ : N → ℝ}

/-- An essential band of the surface is null in the lower part and in the side below. -/
def ReducesIn (f₀ h : N → ℝ) : Prop :=
  ∃ a : Band h, a.IsEssential ∧ a.IsNullIn (lower f₀ h) ∧ a.IsNullIn {x | h x ≤ 0}

/-- Functions cutting along the first, the second and both systems of a pair with disjoint slabs,
with each system carried to the surface surgered along the other. -/
structure PairCut (P : SystemPair f₀ h) where
  /-- The first side cut. -/
  g₁ : N → ℝ
  /-- The second side cut. -/
  g₂ : N → ℝ
  /-- Both sides cut. -/
  g : N → ℝ
  disjoint_slabs : Disjoint P.left.slabs P.right.slabs
  isCut_left : P.left.IsCut g₁
  isCut_right : P.right.IsCut g₂
  /-- The first system on the surface surgered along the second. -/
  left' : DiscSystem fun x => -g₂ x
  left'_slabs : left'.slabs = P.left.slabs
  left'_discs : left'.discs = P.left.discs
  isCut_left' : left'.IsCut g
  /-- The second system on the surface surgered along the first. -/
  right' : DiscSystem fun x => -g₁ x
  right'_discs : right'.discs = P.right.discs
  isCut_right' : right'.IsCut fun x => -g x
  eq_zero_iff : ∀ x ∉ P.right.slabs, g x = 0 ↔ g₁ x = 0

/-- Two numbers of equal sign have opposites of equal sign. -/
private theorem signs_neg {u v : ℝ} (h1 : 0 < u ↔ 0 < v) (h2 : u = 0 ↔ v = 0) :
    (0 < -u ↔ 0 < -v) ∧ (-u = 0 ↔ -v = 0) := by
  have key : ∀ w : ℝ, w < 0 ↔ ¬ (0 < w ∨ w = 0) := fun w => by
    rw [← not_le, le_iff_lt_or_eq, eq_comm]
  rw [neg_pos, neg_pos, neg_eq_zero, neg_eq_zero, key u, key v, h1, h2]
  exact ⟨Iff.rfl, Iff.rfl⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- A pair with disjoint slabs has cutting functions extending any given cut of the first. -/
theorem SystemPair.exists_pairCut (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (P : SystemPair f₀ h)
    (hd : Disjoint P.left.slabs P.right.slabs) {g₁ : N → ℝ} (hg₁ : P.left.IsCut g₁) :
    ∃ C : PairCut P, C.g₁ = g₁ := by
  obtain ⟨g₂, hg₂⟩ := P.right.exists_isCut hh.neg (regular_neg hreg)
  have hs := signsAgree_of_isCut (h := h) (k := fun x => -g₂ x) (fun _ => rfl) hg₂ fun _ => rfl
  have hs' := signsAgree_of_isCut (h := fun x => -h x) (k := fun x => -g₁ x)
    (fun x => (neg_neg (h x)).symm) hg₁ fun _ => rfl
  have hL : IsClosed P.left.slabs := isClosed_iUnion_of_finite P.left.isClosed_slab
  have hR : IsClosed P.right.slabs := isClosed_iUnion_of_finite P.right.isClosed_slab
  let D₁ := P.left.transfer (k := fun x => -g₂ x) hR.isOpen_compl hd.subset_compl_right
    fun x hx => ⟨hs.pos_iff x hx, hs.eq_zero_iff x hx⟩
  let D₂ := P.right.transfer (k := fun x => -g₁ x) hL.isOpen_compl
    hd.symm.subset_compl_right fun x hx => ⟨hs'.pos_iff x hx, hs'.eq_zero_iff x hx⟩
  obtain ⟨g, hg⟩ := D₁.exists_isCut hg₂.contMDiff.neg (regular_neg hg₂.regular)
  suffices hD₂ : D₂.IsCut (fun x => -g x) ∧ ∀ x ∉ P.right.slabs, g x = 0 ↔ g₁ x = 0 from
    ⟨⟨g₁, g₂, g, hd, hg₁, hg₂, D₁, rfl, rfl, hg, D₂, rfl, hD₂.1, hD₂.2⟩, rfl⟩
  -- on the second slabs the cut of both has the signs of `-g₂`, elsewhere those of `g₁`
  have hon : ∀ i, ∀ p ∈ slab (P.right.height i), (0 < -g (P.right.chart i p) ↔
      0 < handleModel (P.right.height i) p) ∧
      (-g (P.right.chart i p) = 0 ↔ handleModel (P.right.height i) p = 0) := fun i p hp => by
    have hn : P.right.chart i p ∉ D₁.slabs := disjoint_right.1 hd (P.right.mem_slabs hp)
    obtain ⟨a1, a2⟩ := signs_neg (hg.pos_iff _ hn) (hg.eq_zero_iff _ hn)
    rw [a1, a2, neg_neg]
    exact ⟨hg₂.pos_iff_chart i p hp, hg₂.eq_zero_iff_chart i p hp⟩
  have hoff : ∀ x, x ∉ P.right.slabs → (0 < g x ↔ 0 < g₁ x) ∧ (g x = 0 ↔ g₁ x = 0) :=
    fun x hx => by
    rcases P.left.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
    · exact ⟨(hg.pos_iff x hn).trans ((hs.pos_iff x hx).trans (hg₁.pos_iff x hn).symm),
        (hg.eq_zero_iff x hn).trans ((hs.eq_zero_iff x hx).trans (hg₁.eq_zero_iff x hn).symm)⟩
    · exact ⟨(hg.pos_iff_chart i p hp).trans (hg₁.pos_iff_chart i p hp).symm,
        (hg.eq_zero_iff_chart i p hp).trans (hg₁.eq_zero_iff_chart i p hp).symm⟩
  exact ⟨⟨hg.contMDiff.neg, regular_neg hg.regular, fun i p hp => (hon i p hp).1,
    fun i p hp => (hon i p hp).2, fun x hx => (signs_neg (hoff x hx).1 (hoff x hx).2).1,
    fun x hx => (signs_neg (hoff x hx).1 (hoff x hx).2).2⟩, fun x hx => (hoff x hx).2⟩

namespace PairCut

variable {P : SystemPair f₀ h} (C : PairCut P)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Above the layer the first cut and both cuts are positive. -/
theorem pos_of_nonneg (hl : IsLayer f₀ h fun _ => 1) {x : N} (hx : 0 ≤ f₀ x) :
    0 < C.g₁ x ∧ 0 < C.g x := by
  have hL : x ∉ P.left.slabs := fun hs => (P.left_subset hs : f₀ x < 0).not_ge hx
  have hp := hl.pos_of_nonneg₀ x hx
  refine ⟨(C.isCut_left.pos_iff x hL).2 hp, (C.isCut_left'.pos_iff x (C.left'_slabs ▸ hL)).2 ?_⟩
  exact (signsAgree_of_isCut (h := h) (k := fun x => -C.g₂ x) (fun _ => rfl) C.isCut_right
    fun _ => rfl).pos_of_pos x hp

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The second discs lie below the surface and below both cuts. -/
theorem _root_.WaldhausenSphere.SystemPair.right_discs_subset :
    P.right.discs ⊆ {x | h x ≤ 0} := fun x hx => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact neg_nonneg.1 (show 0 ≤ -h x from P.right.disc_subset_nonneg i hi)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The zeros of both cuts are the surface surgered along both systems. -/
theorem zeros_eq : {x | C.g x = 0} = ({x | h x = 0} \ (P.left.slabs ∪ P.right.slabs)) ∪
    (P.left.zeros ∩ P.left.slabs) ∪ (P.right.zeros ∩ P.right.slabs) := by
  ext x
  simp only [mem_union, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_or]
  by_cases hR : x ∈ P.right.slabs
  · have hL : x ∉ P.left.slabs := disjoint_right.1 C.disjoint_slabs hR
    rw [C.isCut_left'.eq_zero_iff x (C.left'_slabs ▸ hL), neg_eq_zero,
      show C.g₂ x = 0 ↔ x ∈ P.right.zeros by rw [← C.isCut_right.zeros_eq]; rfl]
    simp [hR, hL]
  · rw [C.eq_zero_iff x hR]
    by_cases hL : x ∈ P.left.slabs
    · rw [show C.g₁ x = 0 ↔ x ∈ P.left.zeros by rw [← C.isCut_left.zeros_eq]; rfl]
      simp [hR, hL]
    · rw [C.isCut_left.eq_zero_iff x hL]
      simp [hR, hL]

omit [IsManifold (𝓡 3) ∞ N] in
/-- An essential band on the second rims, null in their discs, either reduces the layer or is an
essential band of the surface surgered along the first system. -/
theorem reducesIn_or_essential (hl : IsLayer f₀ h fun _ => 1) (e : Band h) (he : e.IsEssential)
    (hn : e.IsNullIn P.right.discs) (hcore : e.core ⊆ P.right.rims) :
    ReducesIn f₀ h ∨ ∃ e₁ : Band C.g₁, e₁.IsEssential ∧ e₁.IsNullIn P.right.discs ∧
      e₁.core = e.core := by
  have hd : Disjoint e.core P.left.slabs :=
    (C.disjoint_slabs.mono_right (hcore.trans P.right.rims_subset_slabs)).symm
  obtain ⟨e₁, he₁⟩ := exists_band_off (isClosed_iUnion_of_finite P.left.isClosed_slab)
    (fun x hx => (C.isCut_left.eq_zero_iff x hx).2) e hd
  by_cases h₁ : e₁.IsEssential
  · exact Or.inr ⟨e₁, h₁, SpansIn.congr hn he₁.symm, he₁.image_eq⟩
  refine Or.inl ⟨e, he, ?_, hn.mono P.right_discs_subset⟩
  rw [Band.isEssential_iff, not_not, C.isCut_left.zeros_eq] at h₁
  obtain ⟨κ, hκ, hκm, hκid⟩ := P.left.exists_collapseCaps hl.contMDiff.continuous
  refine (h₁.of_map (b := e) hκ hκm fun z hz => ?_).mono ?_
  · have hmem : e₁.toFun z ∈ P.left.zeros \ P.left.slabs := by
      refine ⟨?_, he₁ hz ▸ disjoint_left.1 hd (mem_image_of_mem _ hz)⟩
      rw [← C.isCut_left.zeros_eq]
      exact e₁.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
    exact (hκid hmem).trans (he₁ hz)
  · rintro x (hx | hx)
    · exact ⟨le_of_not_gt fun hlt => (hl.pos_of_nonneg₀ x hlt.le).ne' hx, le_of_eq hx.symm⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨(P.left_subset (P.left.discs_subset_slabs hx) : f₀ x < 0).le,
        P.left.disc_subset_nonneg i hi⟩

end PairCut

end WaldhausenSphere
