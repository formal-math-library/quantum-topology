import Canon.Lemmas.Disproofs.FactorizationHomology.GermUnion
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Spaces with cylindrical ends are contractible at infinity

A space whose ends are punctured balls, with the puncture at infinity, is contractible at
infinity: contract the balls to their centres.  Examples are the Euclidean spaces.  Finite
disjoint unions of spaces that are contractible at infinity have this property too.

## Main results

* `Disproofs.contractibleAtInfinity_of_ends`: spaces whose ends are punctured balls.
* `Disproofs.contractibleAtInfinity_of_innerProductSpace`: Euclidean spaces.
* `Disproofs.ContractibleAtInfinity.sigma`: finite disjoint unions.
* `Disproofs.ContractibleAtInfinity.subsingleton_germClass`: then all germs at infinity are
  homotopic.
-/

open Set Metric Topology OnePoint unitInterval

namespace Disproofs

section Ends

variable {E : Type*} [NormedAddCommGroup E] {M : Type*} [TopologicalSpace M] {ι : Type*}
  {e : ι → OpenPartialHomeomorph E M}

open scoped Classical in
/-- The chart of an end, with infinity in place of the puncture. -/
noncomputable def endMap (e : OpenPartialHomeomorph E M) (z : E) : OnePoint M :=
  if z = 0 then ∞ else (e z : OnePoint M)

/-- A neighbourhood of infinity contains the punctured balls of some radius. -/
theorem exists_forall_endMap_mem [T2Space M]
    (hK : ∀ K : Set M, IsCompact K → ∃ r > 0, ∀ j, Disjoint K (e j '' (ball 0 r \ {0})))
    {W : Set (OnePoint M)} (hW : W ∈ 𝓝 ∞) :
    ∃ r > 0, ∀ j, ∀ z ∈ ball (0 : E) r, endMap (e j) z ∈ W := by
  obtain ⟨K, ⟨-, hKc⟩, hKW⟩ := hasBasis_nhds_infty.mem_iff.1 hW
  obtain ⟨r, hr, hd⟩ := hK K hKc
  refine ⟨r, hr, fun j z hz => hKW ?_⟩
  by_cases h : z = 0
  · exact Or.inr (if_pos h)
  · exact Or.inl ⟨e j z, fun hzK => (hd j).le_bot ⟨hzK, z, ⟨hz, h⟩, rfl⟩, (if_neg h).symm⟩

/-- The chart of an end, with infinity in place of the puncture, is continuous. -/
theorem continuous_endMap [T2Space M] (hs : ∀ j, (e j).source = {0}ᶜ)
    (hK : ∀ K : Set M, IsCompact K → ∃ r > 0, ∀ j, Disjoint K (e j '' (ball 0 r \ {0}))) (j : ι) :
    Continuous (endMap (e j)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases h : z = 0
  · subst h
    intro W hW
    rw [endMap, if_pos rfl] at hW
    obtain ⟨r, hr, h⟩ := exists_forall_endMap_mem hK hW
    exact Filter.mem_map.2 (Filter.mem_of_superset (ball_mem_nhds _ hr) (h j))
  · have h1 : ContinuousAt (fun z => (e j z : OnePoint M)) z :=
      continuous_coe.continuousAt.comp ((e j).continuousAt (hs j ▸ h))
    exact h1.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds h) fun y hy => (if_neg hy).symm)

/-- **Spaces with cylindrical ends.**  Suppose that the space `M` has disjoint open subsets that are
punctured normed spaces, such that every compact set misses the punctured balls of some radius
and that off the punctured balls of any radius `M` is compact.  Then `M` is contractible at
infinity. -/
theorem contractibleAtInfinity_of_ends [NormedSpace ℝ E] [T2Space M]
    (hs : ∀ j, (e j).source = {0}ᶜ) (hd : Pairwise fun i j => Disjoint (e i).target (e j).target)
    (hc : ∀ r > 0, IsCompact (⋃ j, e j '' (ball 0 r \ {0}))ᶜ)
    (hK : ∀ K : Set M, IsCompact K → ∃ r > 0, ∀ j, Disjoint K (e j '' (ball 0 r \ {0}))) :
    ContractibleAtInfinity M := by
  classical
  let U : ℝ → Set (OnePoint M) := fun r => (↑) '' (⋃ j, e j '' (ball 0 r \ {0})) ∪ {∞}
  have hU : ∀ r > 0, U r ∈ 𝓝 ∞ := fun r hr => by
    have := hasBasis_nhds_infty.mem_of_mem (i := (⋃ j, e j '' (ball 0 r \ {0}))ᶜ)
      ⟨(hc r hr).isClosed, hc r hr⟩
    rwa [compl_compl] at this
  have hmem : ∀ {r : ℝ} {x : M}, (x : OnePoint M) ∈ U r →
      ∃ j, ∃ z ∈ ball (0 : E) r, z ≠ 0 ∧ x ∈ (e j).target ∧ (e j).symm x = z ∧ e j z = x := by
    rintro r x (⟨y, hy, hyx⟩ | hx)
    · obtain rfl := coe_injective hyx
      obtain ⟨j, z, ⟨hz, hz0⟩, rfl⟩ := mem_iUnion.1 hy
      have hz' : z ∈ (e j).source := hs j ▸ hz0
      exact ⟨j, z, hz, hz0, (e j).map_source hz', (e j).left_inv hz', rfl⟩
    · exact absurd hx (coe_ne_infty x)
  -- contract each punctured ball to its centre
  let G : M → I → OnePoint M := fun x t => if h : ∃ j, x ∈ (e j).target then
    endMap (e h.choose) ((1 - (t : ℝ)) • (e h.choose).symm x) else x
  have hG : ∀ j, ∀ x ∈ (e j).target, ∀ t : I,
      G x t = endMap (e j) ((1 - (t : ℝ)) • (e j).symm x) := fun j x hx t => by
    have h : ∃ j, x ∈ (e j).target := ⟨j, hx⟩
    have hj : h.choose = j := by
      by_contra hne
      exact (hd hne).le_bot ⟨h.choose_spec, hx⟩
    simp only [G, dif_pos h, hj]
  let H : OnePoint M × I → OnePoint M := fun y => y.1.elim ∞ fun x => G x y.2
  refine ⟨U 1, hU 1 one_pos, H, continuousOn_of_infty (fun _ => rfl) (fun W hW => ?_)
    (fun x hx t => ?_), fun x hx => ?_, fun x hx => ?_, fun _ => rfl⟩
  · obtain ⟨r, hr, hrW⟩ := exists_forall_endMap_mem hK hW
    refine ⟨U r, hU r hr, fun x hx t => ?_⟩
    induction x using OnePoint.rec with
    | infty => exact mem_of_mem_nhds hW
    | coe x =>
      obtain ⟨j, z, hz, -, hx', hxz, -⟩ := hmem hx
      have hval : H (x, t) = endMap (e j) ((1 - (t : ℝ)) • z) := (hG j x hx' t).trans (by rw [hxz])
      rw [hval]
      refine hrW j _ ?_
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg z) (sub_le_self _ t.2.1)).trans_lt hz
  · obtain ⟨j, -, -, -, hx', -⟩ := hmem hx
    have h1 : ContinuousAt
        (fun y : M × I => endMap (e j) ((1 - (y.2 : ℝ)) • (e j).symm y.1)) (x, t) := by
      refine (continuous_endMap hs hK j).continuousAt.comp (ContinuousAt.smul (by fun_prop) ?_)
      exact ((e j).continuousAt_symm hx').comp (x := (x, t)) continuousAt_fst
    refine h1.congr (Filter.eventually_of_mem
      (prod_mem_nhds ((e j).open_target.mem_nhds hx') Filter.univ_mem) fun y hy => ?_)
    exact (hG j y.1 hy.1 y.2).symm
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      obtain ⟨j, z, -, hz0, hx', hxz, hzx⟩ := hmem hx
      refine (hG j x hx' 0).trans ?_
      rw [hxz, Icc.coe_zero, sub_zero, one_smul, endMap, if_neg hz0, hzx]
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      obtain ⟨j, z, -, hz0, hx', hxz, hzx⟩ := hmem hx
      refine (hG j x hx' 1).trans ?_
      rw [Icc.coe_one, sub_self, zero_smul, endMap, if_pos rfl]

end Ends

/-- Euclidean spaces are contractible at infinity. -/
theorem contractibleAtInfinity_of_innerProductSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] : ContractibleAtInfinity E := by
  -- the only end is the punctured space itself, turned inside out
  let c : OpenPartialHomeomorph E E :=
    { toFun := EuclideanGeometry.inversion 0 1
      invFun := EuclideanGeometry.inversion 0 1
      source := {0}ᶜ
      target := {0}ᶜ
      map_source' := fun x hx => by simpa using hx
      map_target' := fun x hx => by simpa using hx
      left_inv' := fun x _ => EuclideanGeometry.inversion_inversion _ one_ne_zero x
      right_inv' := fun x _ => EuclideanGeometry.inversion_inversion _ one_ne_zero x
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      continuousOn_toFun := continuousOn_const.inversion continuousOn_const continuousOn_id
        fun x hx => hx
      continuousOn_invFun := continuousOn_const.inversion continuousOn_const continuousOn_id
        fun x hx => hx }
  have hnorm : ∀ x : E, ‖c x‖ = 1 / ‖x‖ := fun x => by
    have := EuclideanGeometry.dist_inversion_center (0 : E) x 1
    rwa [dist_zero_right, dist_zero_right, one_pow] at this
  have himage : ∀ r > 0, c '' (ball 0 r \ {0}) = (closedBall 0 (1 / r))ᶜ := fun r hr => by
    ext y
    simp only [mem_image, mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, mem_compl_iff,
      mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      rw [hnorm]
      exact one_div_lt_one_div_of_lt (norm_pos_iff.2 hx0) hx
    · intro hy
      have hy0 : 0 < ‖y‖ := (by positivity : 0 < 1 / r).trans hy
      refine ⟨c y, ⟨?_, ?_⟩, EuclideanGeometry.inversion_inversion _ one_ne_zero y⟩
      · rw [hnorm, div_lt_comm₀ hy0 hr]
        exact hy
      · refine norm_pos_iff.1 ?_
        rw [hnorm]
        positivity
  refine contractibleAtInfinity_of_ends (ι := Unit) (e := fun _ => c) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun r hr => ?_) fun K hK => ?_
  · rw [iUnion_const, himage r hr, compl_compl]
    exact isCompact_closedBall _ _
  · obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
    refine ⟨1 / R, by positivity, fun _ => ?_⟩
    rw [himage _ (by positivity), one_div_one_div]
    exact disjoint_compl_right.mono_left hKR

namespace ContractibleAtInfinity

/-- At infinity of a space that is contractible there, all pointed germs to a given pointed space
are homotopic. -/
theorem subsingleton_germClass {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] {q : Y}
    (h : ContractibleAtInfinity M) : Subsingleton (GermClass (∞ : OnePoint M) q) := by
  have key : ∀ x : GermClass (∞ : OnePoint M) q, x = GermClass.mk (PointedGerm.const ∞ q) := by
    intro x
    obtain ⟨f, rfl⟩ := x.exists_mk
    exact GermClass.mk_eq_mk.2 ((PointedGerm.Homotopic.comp_left f
      (contractibleAtInfinity_iff.1 h)).trans (.of_eqOn Filter.univ_mem fun _ _ => f.map_base))
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- Being contractible at infinity is invariant under homeomorphisms. -/
theorem congr {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (h : ContractibleAtInfinity M)
    (φ : M ≃ₜ N) : ContractibleAtInfinity N := by
  let f : PointedGerm (∞ : OnePoint M) (∞ : OnePoint N) :=
    .ofContinuousMap ⟨φ.onePointCongr, φ.onePointCongr.continuous⟩ rfl
  let g : PointedGerm (∞ : OnePoint N) (∞ : OnePoint M) :=
    .ofContinuousMap ⟨φ.symm.onePointCongr, φ.symm.onePointCongr.continuous⟩ rfl
  have h1 := PointedGerm.Homotopic.comp_left f
    (PointedGerm.Homotopic.comp_right (contractibleAtInfinity_iff.1 h) g)
  refine contractibleAtInfinity_iff.2 ((PointedGerm.Homotopic.of_eqOn Filter.univ_mem
    fun x _ => ?_).trans (h1.trans (.of_eqOn Filter.univ_mem fun x _ => rfl)))
  exact (φ.onePointCongr.apply_symm_apply x).symm

/-- A finite disjoint union of spaces that are contractible at infinity is contractible at
infinity. -/
theorem sigma {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    (h : ∀ i, ContractibleAtInfinity (M i)) : ContractibleAtInfinity (Σ i, M i) := by
  have hc : ∀ i, Continuous (OnePoint.map (Sigma.mk i : M i → Σ i, M i)) := fun i => by
    refine continuous_map continuous_sigmaMk ?_
    rw [Filter.hasBasis_coclosedCompact.tendsto_iff Filter.hasBasis_coclosedCompact]
    exact fun K hK => ⟨_, ⟨hK.1.preimage continuous_sigmaMk,
      IsClosedEmbedding.sigmaMk.isCompact_preimage hK.2⟩, fun x hx => hx⟩
  have hinj := (bijective_pull_union (q := (∞ : OnePoint (Σ i, M i))) (fun i => ⟨_, hc i⟩)
    (fun _ => rfl) fun _ _ => rfl).injective
  refine contractibleAtInfinity_iff.2 (GermClass.mk_eq_mk.1 (hinj (funext fun i => ?_)))
  have := (h i).subsingleton_germClass (q := (∞ : OnePoint (Σ i, M i)))
  exact Subsingleton.elim _ _

end ContractibleAtInfinity

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
