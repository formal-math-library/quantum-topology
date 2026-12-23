import Canon.Lemmas.ConfigurationSpace.Manifold.Bundle

/-!
# Configurations on a punctured manifold

A connected Hausdorff space that is locally homeomorphic to open subsets of a normed space of
dimension at least two stays a connected manifold when finitely many points `q i` are removed, so
forgetting points is a fibre bundle there; if some point is removed, remembering one point has a
section, the other points being placed on a segment near the puncture, nearer to it than the
remembered one (Fadell–Neuwirth).

## Main results

* `ConfigurationSpace.exists_chartedSpace_of_local_homeomorph`: the atlas.
* `ConfigurationSpace.isFiberBundle_forget_compl`,
  `ConfigurationSpace.isFiberBundle_point_compl`: the bundles.
* `ConfigurationSpace.exists_section`: the section.
-/

open Set Function Metric Topology
open scoped Manifold

noncomputable section

namespace ConfigurationSpace

open Bundle UnorderedConfigurationSpace

/-- Neighbourhoods homeomorphic to open sets of a model make an atlas. -/
theorem exists_chartedSpace_of_local_homeomorph {E M : Type*} [TopologicalSpace E]
    [TopologicalSpace M]
    (h : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Set E, IsOpen V ∧ Nonempty (U ≃ₜ V)) :
    Nonempty (ChartedSpace E M) := by
  choose U hU hxU V hV e using h
  let c : M → OpenPartialHomeomorph M E := fun x =>
    let u : TopologicalSpace.Opens M := ⟨U x, hU x⟩
    let v : TopologicalSpace.Opens E := ⟨V x, hV x⟩
    have hu : Nonempty u := ⟨⟨x, hxU x⟩⟩
    have hv : Nonempty v := ⟨(e x).some ⟨x, hxU x⟩⟩
    ((u.openPartialHomeomorphSubtypeCoe hu).symm.trans (e x).some.toOpenPartialHomeomorph).trans
      (v.openPartialHomeomorphSubtypeCoe hv)
  have hc : ∀ x, x ∈ (c x).source := fun x => by simp [c, hxU x]
  exact ⟨{ atlas := range c, chartAt := c, mem_chart_source := hc
           chart_mem_atlas := mem_range_self }⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [PreconnectedSpace M]
  {ι κ μ : Type*} {Q : Set M}

include E in
/-- A connected manifold of dimension at least two stays connected without finitely many
points. -/
theorem isPreconnected_compl_of_finite (hE : 1 < Module.finrank ℝ E) (hQ : Q.Finite) :
    IsPreconnected Qᶜ := by
  rw [compl_eq_univ_sdiff]
  exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, E))
    (by rw [← Module.finrank_eq_rank]; exact_mod_cast hE) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) hQ

/-- The atlas of an open subset. -/
@[reducible] def complChartedSpace (hQ : Q.Finite) : ChartedSpace E ↥Qᶜ :=
  inferInstanceAs (ChartedSpace E (⟨Qᶜ, hQ.isClosed.isOpen_compl⟩ : TopologicalSpace.Opens M))

omit [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M] in
include E in
/-- A finite set does not exhaust a nonempty manifold of positive dimension. -/
theorem nonempty_compl_of_finite [Nonempty M] (hE : 1 < Module.finrank ℝ E) (hQ : Q.Finite) :
    Nonempty ↥Qᶜ :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (zero_lt_one.trans hE)
  have := infinite_of_chartedSpace (E := E) (Y := M)
  hQ.infinite_compl.nonempty.to_subtype

include E in
/-- **Fadell–Neuwirth.** Forgetting some of the points of configurations off a finite set is a
fibre bundle, with fibre at any tuple `a₀` the configurations off that set and off `a₀`. -/
theorem isFiberBundle_forget_compl [Nonempty M] (hE : 1 < Module.finrank ℝ E) (hQ : Q.Finite)
    [Finite κ] [Finite μ] (e : κ ⊕ μ ≃ ι)
    {p : TopCat.configurationSpace ι ↥Qᶜ → TopCat.configurationSpace κ ↥Qᶜ}
    (hp : ∀ w i, (p w).1 i = w.1 (e (Sum.inl i))) (a₀ : TopCat.configurationSpace κ ↥Qᶜ) :
    IsFiberBundle
      (TopCat.configurationSpace μ ↥(Q ∪ range fun i => (a₀.1 i : M))ᶜ) p := by
  let := complChartedSpace (E := E) hQ
  have : PreconnectedSpace ↥Qᶜ :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_compl_of_finite (E := E) hE hQ)
  have := nonempty_compl_of_finite (E := E) hE hQ
  refine (isFiberBundle_forget (E := E) hE e hp a₀).congr_fiber (tupleHomeomorph {
    toFun := fun y => ⟨y.1.1, fun hy => hy.elim y.1.2 fun ⟨i, hi⟩ => y.2 ⟨i, Subtype.ext hi⟩⟩
    invFun := fun y => ⟨⟨y.1, fun hy => y.2 (.inl hy)⟩,
      fun ⟨i, hi⟩ => y.2 (.inr ⟨i, congrArg Subtype.val hi⟩)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop })

include E in
/-- Remembering one point of configurations off a finite set is a fibre bundle. -/
theorem isFiberBundle_point_compl [Nonempty M] (hE : 1 < Module.finrank ℝ E) (hQ : Q.Finite)
    [Finite μ] (e : PUnit.{1} ⊕ μ ≃ ι) (a : ↥Qᶜ) :
    IsFiberBundle (TopCat.configurationSpace μ ↥(Q ∪ {a.1})ᶜ)
      (fun w : TopCat.configurationSpace ι ↥Qᶜ => w.1 (e (Sum.inl PUnit.unit))) := by
  let := complChartedSpace (E := E) hQ
  have : PreconnectedSpace ↥Qᶜ :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_compl_of_finite (E := E) hE hQ)
  have := nonempty_compl_of_finite (E := E) hE hQ
  refine (isFiberBundle_point (E := E) hE e a).congr_fiber (tupleHomeomorph {
    toFun := fun y => ⟨y.1.1, fun hy => hy.elim y.1.2 fun hy => y.2 (Subtype.ext hy)⟩
    invFun := fun y => ⟨⟨y.1, fun hy => y.2 (.inl hy)⟩,
      fun hy => y.2 (.inr (congrArg Subtype.val hy))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop })

omit [PreconnectedSpace M] in
include E in
/-- **The section.** If a point is removed from a manifold of positive dimension, remembering one
point of the configurations has a section. -/
theorem exists_section [Nontrivial E] (hQ : Q.Finite) {q : M} (hq : q ∈ Q) [Finite ι] (i₀ : ι) :
    ∃ s : ↥Qᶜ → TopCat.configurationSpace ι ↥Qᶜ, Continuous s ∧ ∀ x, (s x).1 i₀ = x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set ψ := chartAt E q
  have hqs : q ∈ ψ.source := mem_chart_source E q
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (ψ.open_target.mem_nhds (ψ.map_source hqs))
    ((ψ.continuousAt_symm (ψ.map_source hqs)).preimage_mem_nhds
      (by rw [ψ.left_inv hqs]
          exact (hQ.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds (by simp))))
  obtain ⟨v, hv⟩ : ∃ v : E, ‖v‖ = 1 := exists_norm_eq E zero_le_one
  let ρ : M → ℝ := fun x => if x ∈ ψ.source then min ‖ψ x - ψ q‖ R else R
  have hρle : ∀ x, ρ x ≤ R := fun x => by
    simp only [ρ]; split_ifs
    exacts [min_le_right _ _, le_rfl]
  have hρpos : ∀ x : ↥Qᶜ, 0 < ρ x.1 := fun x => by
    simp only [ρ]; split_ifs with h
    · exact lt_min (norm_pos_iff.2 (sub_ne_zero.2 fun e => x.2 (ψ.injOn h hqs e ▸ hq))) hR
    · exact hR
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ ψ.source
    · refine ContinuousAt.congr (f := fun x => min ‖ψ x - ψ q‖ R)
        ((((ψ.continuousAt hx).sub continuousAt_const).norm).min continuousAt_const)
        ((ψ.open_source.eventually_mem hx).mono fun y hy => by simp [ρ, hy])
    · have hK : IsClosed (ψ.symm '' closedBall (ψ q) R) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (ψ.continuousOn_symm.mono fun z hz => (hball hz).1)).isClosed
      refine ContinuousAt.congr (f := fun _ => R) continuousAt_const
        ((hK.isOpen_compl.eventually_mem fun ⟨z, hz, e⟩ => hx (e ▸ ψ.map_target (hball hz).1)).mono
          fun y hy => ?_)
      simp only [ρ]; split_ifs with h
      · refine (min_eq_right (le_of_not_gt fun h' => hy ?_)).symm
        exact ⟨ψ y, mem_closedBall_iff_norm.2 h'.le, ψ.left_inv h⟩
      · rfl
  let c : ι → ℝ := fun i => (((Fintype.equivFin ι i : ℕ) : ℝ) + 1) / (Fintype.card ι + 1)
  have hc0 : ∀ i, 0 < c i := fun i => by positivity
  have hc1 : ∀ i, c i < 1 := fun i => by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.succ_lt_succ (Fintype.equivFin ι i).isLt
  let z : ι → ↥Qᶜ → E := fun i x => ψ q + (ρ x.1 * c i) • v
  have hzn : ∀ i x, ‖z i x - ψ q‖ = ρ x.1 * c i := fun i x => by
    rw [add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (mul_pos (hρpos x) (hc0 i)).le]
  have hzR : ∀ i x, z i x ∈ closedBall (ψ q) R := fun i x => by
    rw [mem_closedBall_iff_norm, hzn]
    exact (mul_le_of_le_one_right (hρpos x).le (hc1 i).le).trans (hρle _)
  have hpQ : ∀ i x, ψ.symm (z i x) ∈ Qᶜ := fun i x hm => by
    obtain ⟨ht, hd⟩ := hball (hzR i x)
    have : ψ.symm (z i x) = q := by_contra fun hne => hd ⟨hm, hne⟩
    have h0 : z i x = ψ q := by rw [← this, ψ.right_inv ht]
    have := hzn i x
    rw [h0, sub_self, norm_zero] at this
    exact (mul_pos (hρpos x) (hc0 i)).ne this
  let s : ↥Qᶜ → ι → ↥Qᶜ := fun x i => if i = i₀ then x else ⟨_, hpQ i x⟩
  have hxne : ∀ x i, x.1 ≠ ψ.symm (z i x) := fun x i h => by
    have ht := (hball (hzR i x)).1
    have h1 : x.1 ∈ ψ.source := h ▸ ψ.map_target ht
    have h2 : ψ x.1 = z i x := by rw [h, ψ.right_inv ht]
    have h3 := hzn i x
    rw [← h2] at h3
    have h4 : ρ x.1 ≤ ‖ψ x.1 - ψ q‖ := by simp [ρ, h1]
    nlinarith [hc1 i, hρpos x, mul_lt_of_lt_one_right (hρpos x) (hc1 i)]
  have hs : ∀ x, Injective (s x) := fun x i j h => by
    simp only [s] at h
    split_ifs at h with hi hj hj
    · exact hi.trans hj.symm
    · exact absurd (congrArg Subtype.val h) (hxne x j)
    · exact absurd (congrArg Subtype.val h).symm (hxne x i)
    · have h2 := congrArg (fun y => ‖ψ y - ψ q‖) (congrArg Subtype.val h)
      simp only [ψ.right_inv (hball (hzR _ x)).1, hzn] at h2
      have h3 := mul_left_cancel₀ (hρpos x).ne' h2
      simp only [c, div_left_inj' (show ((Fintype.card ι : ℝ) + 1) ≠ 0 by positivity),
        add_left_inj, Nat.cast_inj] at h3
      exact (Fintype.equivFin ι).injective (Fin.ext h3)
  refine ⟨fun x => ⟨s x, hs x⟩, continuous_tuple fun i => ?_, fun x => if_pos rfl⟩
  show Continuous fun x => s x i
  simp only [s]
  split_ifs
  · exact continuous_id
  · refine Continuous.subtype_mk (ψ.continuousOn_symm.comp_continuous ?_ fun x =>
      (hball (hzR i x)).1) _
    exact continuous_const.add
      (((hρc.comp continuous_subtype_val).mul continuous_const).smul continuous_const)

end ConfigurationSpace
