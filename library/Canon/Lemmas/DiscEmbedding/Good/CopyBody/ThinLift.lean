/-
The lifted input of a capped body is thin.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.RimLines
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Thin
import Canon.Lemmas.DiscEmbedding.Good.CopySmooth

/-!
# The lifted input of a capped body is thin

Downstairs the graphs of routes in the children go with squares to surfaces, like the other pieces
of the copies.  So routes on a lift of the input of a capped body which lie in the caps on segments
and in the children on such graphs are thin under the covering map.

## Main results

* `DiscEmbedding.CappedBody.Radii.isSurfaceCovered_childMap_routeTo`: a route times a square.
* `DiscEmbedding.CappedBody.Radii.isThin_of_isLift`: the lifted input is thin.
-/

open Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] {κ : Type} {B : CappedBody J M κ}

namespace CappedBody.Radii

variable {R : B.Radii} {δ : ℝ}

/-- **A route in a child times a square is covered.** -/
theorem isSurfaceCovered_childMap_routeTo (hs : R.IsSmall δ) {c : B.Pair × Bool}
    (j : B.ChildPair c) {Rad : ℝ} (hR1 : Rad ≤ 1)
    (hin : ∀ pq ∈ (R.childDiscs c.2).pairs, pq.1.1 = c.1 →
      ‖pq.1.2‖ + (R.childDiscs c.2).tubeRadius < Rad)
    {q : ℂ} (hq : (R.childDiscs c.2).tubeRadius ≤ ‖q‖) (hq' : ‖q‖ ≤ 3 / 4)
    (hq'' : squareNorm q ≤ 1 / 2) {S : Set (ℂ × ℂ)} (hfin : S.Finite)
    (hS : ∀ p ∈ S, ∀ x ∈ segment ℝ p.1 p.2, x ∈ (R.childDiscs c.2).kept c.1 ∧ ‖x‖ ≤ Rad)
    {r : ℝ} (hr : r < δ) : IsSurfaceCovered J (R.childMap c ''
      ((R.childDiscs c.2).routeTo c.1 Rad j.1 q S ×ˢ {w | squareNorm w = r})) := by
  set T := R.childDiscs c.2
  have := hfin.to_subtype
  choose γ hγ hsub using fun p : S => exists_contDiff_segment p.1.1 p.1.2
  have hcirc : ContDiff ℝ ∞ fun θ : ℝ => (Rad : ℂ) * exp ((θ : ℂ) * I) :=
    contDiff_const.mul (Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const))
  have hline : ContDiff ℝ ∞ fun t : ℝ => ((T.tubeRadius / ‖q‖) • q, t) :=
    contDiff_const.prodMk contDiff_id
  have hrad : ContDiff ℝ ∞ fun t : ℝ => t • q := contDiff_id.smul contDiff_const
  refine (((isSurfaceCovered_childMap_keptCurve hs c hcirc hr).union
    (.iUnion fun p : S => isSurfaceCovered_childMap_keptCurve hs c (hγ p) hr)).union
      ((isSurfaceCovered_childMap_tubeCurve (R := R) j hline r).union
        (isSurfaceCovered_childMap_torusCurve (R := R) j hrad r))).mono ?_
  rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
  rcases hy with (⟨x, hx, he⟩ | ⟨t, ht, he⟩) | ⟨t, ht, he⟩
  · obtain ⟨hk, -⟩ := T.mem_kept_of_mem_graph hR1 hin hS hx
    rcases hx with hx | hx
    · refine Or.inl (Or.inl (mem_image_of_mem _ ⟨⟨arg x, ?_⟩, hw⟩))
      have hxe : (Rad : ℂ) * exp ((arg x : ℂ) * I) = x := by
        rw [← mem_sphere_zero_iff_norm.1 hx, norm_mul_exp_arg_mul_I]
      rw [hxe]
      exact ⟨hk, he⟩
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      obtain ⟨t, ht⟩ := hsub ⟨p, hp⟩ hxp
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨p, hp⟩, mem_image_of_mem _
        ⟨⟨t, ht.symm ▸ hk, ht.symm ▸ he⟩, hw⟩⟩))
  · exact Or.inr (Or.inl (mem_image_of_mem _
      ⟨⟨t, ⟨mem_sphere_zero_iff_norm.2 (T.norm_foot hq), ht⟩, he⟩, hw⟩))
  · refine Or.inr (Or.inr (mem_image_of_mem _ ⟨⟨t, ⟨T.smul_mem_puncturedPlane hq hq' ht, ?_⟩, he⟩,
      hw⟩))
    have h0 : 0 ≤ t := (div_nonneg T.tubeRadius_pos.1.le (norm_nonneg q)).trans ht.1
    have hn : squareNorm (t • q) ≤ 1 / 2 := by
      rw [squareNorm_smul h0]
      exact (mul_le_of_le_one_left (le_max_of_le_left (abs_nonneg _)) ht.2).trans hq''
    simpa [squareNorm] using hn

variable [T2Space M] [Finite κ] {hδ : R.IsFit δ} {G E : Type*} [Group G] [TopologicalSpace E]
  [MulAction G E] {p : E → M} {hp : IsQuotientCoveringMap p G}
  {Φ₀ : (R.input hδ).Ω₀ × ℂ → E} {Φ₁ : ∀ c, (R.input hδ).Ω₁ c × ℂ → E}
  {Φ₂ : (Σ c, (R.input hδ).J c × Bool) → ℂ × ℂ → E}
  {h : (R.input hδ).IsLift p Φ₀ Φ₁ Φ₂} {P : PlumbingList (h.input hp)}

/-- **The lifted input of a capped body is thin** under the covering map. -/
theorem isThin_of_isLift (R' : CopyRoutes P)
    (hcap : ∀ e, ∃ T : Set (ℂ × ℂ), T.Countable ∧ R'.capRoute e ⊆ ⋃ q ∈ T, segment ℝ q.1 q.2)
    (hchild : ∀ c j, ∀ r ∈ Ioo 0 δ, IsSurfaceCovered J
      (R.childMap c '' (R'.childRoute c j ×ˢ {w | squareNorm w = r}))) :
    R'.IsThin J p := by
  have hs := hδ.small
  have hroot : ∀ {S : Set ((R.input hδ).Ω₀ × ℂ)}, (∀ u ∈ S, squareNorm u.2 < δ) →
      IsSurfaceCovered J (R.rootMap '' S) → IsSurfaceCovered J ((p ∘ Φ₀) '' S) :=
    fun hS hc => hc.mono (image_congr fun u hu => h.map_root u (hS u hu)).subset
  have hchildMap : ∀ c {S : Set ((R.input hδ).Ω₁ c × ℂ)}, (∀ u ∈ S, squareNorm u.2 < δ) →
      IsSurfaceCovered J (R.childMap c '' S) → IsSurfaceCovered J ((p ∘ Φ₁ c) '' S) :=
    fun c _ hS hc => hc.mono (image_congr fun u hu => h.map_child c u (hS u hu)).subset
  have hcapMap : ∀ k {S : Set (ℂ × ℂ)}, (∀ u ∈ S, ‖u.1‖ ≤ 1 ∧ squareNorm u.2 < δ) →
      IsSurfaceCovered J (R.capMap k '' S) → IsSurfaceCovered J ((p ∘ Φ₂ k) '' S) :=
    fun k _ hS hc =>
      hc.mono (image_congr fun u hu => h.map_cap k u (hS u hu).1 (hS u hu).2).subset
  have hsq : ∀ {X : Type} {S : Set X} {r : ℝ}, r < δ →
      ∀ u ∈ S ×ˢ {w : ℂ | squareNorm w = r}, squareNorm u.2 < δ :=
    fun hr u hu => (Eq.le hu.2).trans_lt hr
  exact {
    slice_root := fun w hw => hroot (fun u hu => hu.2.symm ▸ hw) (isSurfaceCovered_rootMap_slice w)
    slice_child := fun c w hw => hchildMap c (fun u hu => hu.2.symm ▸ hw)
      (isSurfaceCovered_childMap_slice hs c hw)
    slice_cap := fun k w hw => hcapMap k
      (fun u hu => ⟨mem_closedBall_zero_iff.1 hu.1, hu.2.symm ▸ hw⟩)
      (isSurfaceCovered_capMap_slice hs k hw)
    curve_cap := fun k γ hγ r hr => hcapMap k
      (fun u hu => ⟨mem_closedBall_zero_iff.1 hu.1.2, hsq hr.2 u hu⟩)
      (isSurfaceCovered_capMap_curve hs k hγ hr.2)
    line_root := fun i hh a ha r hr =>
      hroot (hsq hr.2) (isSurfaceCovered_rootMap_line hs i hh ha hr.2)
    line_child := fun c j hh a ha r hr =>
      hchildMap c (hsq hr.2) (isSurfaceCovered_childMap_line hs j hh ha hr.2)
    line_quarter := fun c j hh r hr =>
      hchildMap c (hsq hr.2) (isSurfaceCovered_childMap_quarter hs j hh hr.2)
    ray_child := fun c s _ r hr =>
      hchildMap c (hsq hr.2) (isSurfaceCovered_childMap_ray hs c s hr.2)
    route_child := fun c j r hr => hchildMap c (hsq hr.2) (hchild c j r hr)
    route_cap := hcap }

end CappedBody.Radii

end DiscEmbedding

end
