/-
Rays from the origin of a normed space.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Rays

## Main definition

* `CutOpen.rays P`: the union of the rays from the origin through the unit vectors in `P`.

## Main result

* `CutOpen.isLocalHomeomorph_norm`: off the origin the norm is a local homeomorphism on finitely
  many rays.
-/

open Set Filter Topology

noncomputable section

namespace CutOpen

/-- Maps of discrete spaces are local homeomorphisms. -/
theorem isLocalHomeomorph_of_discreteTopology {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology X] [DiscreteTopology Y] (f : X → Y) :
    IsLocalHomeomorph f :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ⟨{x}, mem_nhds_discrete.2 rfl,
    .of_continuous_injective_isOpenMap continuous_of_discreteTopology
      (Function.injective_of_subsingleton _) fun _ _ => isOpen_discrete _⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}

/-- The union of the rays from the origin through the unit vectors in `P`. -/
def rays (P : Set V) : Set V := {y | ∃ p ∈ P, y = ‖y‖ • p}

theorem zero_mem_rays (hne : P.Nonempty) : (0 : V) ∈ rays P :=
  let ⟨p, hp⟩ := hne
  ⟨p, hp, by simp⟩

theorem smul_mem_rays {p : V} (h1 : ‖p‖ = 1) {t : ℝ} (ht : 0 < t) : t • p ∈ rays P ↔ p ∈ P := by
  have hn : ‖t • p‖ = t := by rw [norm_smul, h1, mul_one, Real.norm_of_nonneg ht.le]
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun hp => ⟨p, hp, by rw [hn]⟩⟩
  rw [hn] at h
  rwa [smul_right_injective V ht.ne' h]

theorem smul_mem_rays_of_mem {y : V} (hy : y ∈ rays P) {t : ℝ} (ht : 0 < t) : t • y ∈ rays P := by
  obtain ⟨p, hp, h⟩ := hy
  refine ⟨p, hp, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_smul, ← h]

/-- On finitely many rays without the origin the norm is a local homeomorphism. -/
theorem isLocalHomeomorph_norm (hP : P.Finite) (h1 : ∀ p ∈ P, ‖p‖ = 1) {R : Type*}
    [TopologicalSpace R] {ι : R → V} (hι : IsEmbedding ι) (h0 : ∀ y, ι y ≠ 0)
    (hr : ∀ y, ι y ∈ rays P) (hc : ∀ y, ∀ t : ℝ, 0 < t → t • ι y ∈ range ι) :
    IsLocalHomeomorph fun y => ‖ι y‖ := by
  have hn (y : R) : 0 < ‖ι y‖ := norm_pos_iff.2 (h0 y)
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  intro y _
  obtain ⟨p, hp, hyp⟩ := hr y
  choose j hj using fun t : Ioi (0 : ℝ) => hc y (t * ‖ι y‖⁻¹) (mul_pos t.2 (inv_pos.2 (hn y)))
  replace hj (t : Ioi (0 : ℝ)) : ι (j t) = t.1 • p := by
    rw [hj, mul_smul, hyp, norm_smul, h1 p hp, mul_one, norm_norm, smul_smul _ _ p,
      inv_mul_cancel₀ (hn y).ne', one_smul]
  have hjn (t : Ioi (0 : ℝ)) : ‖ι (j t)‖ = t := by
    rw [hj, norm_smul, h1 p hp, mul_one, Real.norm_of_nonneg (le_of_lt t.2)]
  have hmem (z : R) (hz : ι z = ‖ι z‖ • p) : j ⟨‖ι z‖, hn z⟩ = z :=
    hι.injective ((hj _).trans hz.symm)
  have hrange : range j = (fun z => ‖ι z‖⁻¹ • ι z) ⁻¹' (P \ {p})ᶜ := by
    ext z
    obtain ⟨q, hq, hz⟩ := hr z
    have hzq : ‖ι z‖⁻¹ • ι z = q := by
      rw [hz, norm_smul, norm_norm, h1 q hq, mul_one, inv_smul_smul₀ (hn z).ne']
    rw [mem_preimage, hzq]
    constructor
    · rintro ⟨t, rfl⟩ h
      rw [hjn, hj, inv_smul_smul₀ (ne_of_gt t.2)] at hzq
      exact h.2 hzq.symm
    · intro h
      have : q = p := by_contra fun hqp => h ⟨hq, hqp⟩
      exact ⟨_, hmem z (this ▸ hz)⟩
  have hopen : IsOpen (range j) := hrange ▸ (hP.subset sdiff_subset).isClosed.isOpen_compl.preimage
    ((hι.continuous.norm.inv₀ fun z => (hn z).ne').smul hι.continuous)
  have hjc : Continuous j := hι.continuous_iff.2 ((continuous_subtype_val.smul
    continuous_const).congr fun t => (hj t).symm)
  have hval : (fun y => ‖ι y‖) ∘ j = Subtype.val := funext hjn
  have hje : IsOpenEmbedding j := ⟨.of_comp hjc hι.continuous.norm (hval ▸ .subtypeVal), hopen⟩
  have h := IsLocalHomeomorphOn.of_comp_right (g := fun y => ‖ι y‖)
    (hval ▸ isOpen_Ioi.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn (s := univ))
    hje.isLocalHomeomorph.isLocalHomeomorphOn
  exact h y ⟨_, trivial, hmem y hyp⟩

end CutOpen
