/-
The boundary of a manifold cut along a surface and its annuli over boundary tori.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.CutAlong
import Canon.Lemmas.TopManifold.Double
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ExtendFrom

/-!
# The boundary of a manifold cut along a surface

The boundary of a manifold cut along a surface lies over the surface and over the boundary of the
manifold. A boundary torus that meets the surface in the graph of `u` opens up into an annulus,
the closure of the part of the torus off the graph, whose two circles are the part over the graph.
For the exterior of a link cut along a spanning surface these are the annuli of the parabolic
locus.

## Main results

* `SkeinStructure.StateSurface.boundary_eq_of_isCutAlongSurface`
* `SkeinStructure.StateSurface.preimage_boundary_subset_closure`
* `SkeinStructure.StateSurface.exists_parabolicAnnulus`
-/

open Set Filter Topology Manifold3 Manifold3.SideSpace
open scoped unitInterval

noncomputable section

namespace SkeinStructure.StateSurface

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace X]
  {S : Set M} {π : X → M} (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
  (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (hπ : IsCutAlongSurface S π)

include hM hS hflat hπ

/-- The boundary of the cut-open manifold lies over the surface and over the boundary of the
manifold. -/
theorem boundary_eq_of_isCutAlongSurface :
    TopManifold.boundary 3 X = π ⁻¹' S ∪ π ⁻¹' TopManifold.boundary 3 M := by
  obtain ⟨h, hh⟩ := exists_homeomorph_sideSpace hM hS hflat hπ
  ext x
  rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding,
    mem_boundary_iff (exists_sideChart hM hS hflat), overSurface, overBoundary, mem_union,
    mem_preimage, mem_preimage, hh, mem_union, mem_preimage, mem_preimage]

/-- Over the boundary of the manifold the points off the surface are dense. -/
theorem preimage_boundary_subset_closure :
    π ⁻¹' TopManifold.boundary 3 M ⊆ closure (π ⁻¹' (TopManifold.boundary 3 M \ S)) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_sideSpace hM hS hflat hπ
  have hch := exists_sideChart hM hS hflat
  intro x hx
  refine mem_closure_iff.2 fun U hU hxU => ?_
  have hx' : h x ∈ overBoundary S := by rwa [overBoundary, mem_preimage, hh]
  obtain ⟨G, hGU, hG⟩ := (TopManifold.dense_compl_boundary_of_forall_exists_chart
      fun G => (exists_chart_overBoundary hch G).imp fun _ h => h.1).inter_open_nonempty
    ((fun G : overBoundary S => h.symm G.1) ⁻¹' U) (hU.preimage (by fun_prop))
    ⟨⟨h x, hx'⟩, by simpa using hxU⟩
  refine ⟨h.symm G.1, hGU, ?_⟩
  have hπG : π (h.symm G.1) = proj G.1 := by rw [← hh, Homeomorph.apply_symm_apply]
  rw [mem_compl_iff, mem_boundary_overBoundary_iff hch] at hG
  exact ⟨show π _ ∈ _ from hπG ▸ G.2, fun hS' => hG (show proj G.1 ∈ S from hπG ▸ hS')⟩

/-- **A boundary torus opens up into an annulus.** If the torus `T` is open in the boundary and
meets the surface in the graph of `u`, then an annulus of the cut-open manifold fills the part
over the torus, lying over the surface exactly in its two circles. -/
theorem exists_parabolicAnnulus {T : C(Circle × Circle, M)} (hT : Function.Injective T)
    {O : Set M} (hO : IsOpen O) (hOT : O ∩ TopManifold.boundary 3 M = range T)
    {u : C(Circle, Circle)} (hgraph : T ⁻¹' S = {p | p.2 = u p.1}) :
    ∃ A : Circle × I → X, IsEmbedding A ∧ range A = π ⁻¹' range T ∧
      (∀ p, π (A p) = T (p.1, u p.1 * Circle.exp (2 * Real.pi * p.2))) ∧
      ∀ p, A p ∈ π ⁻¹' S ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hclosure := preimage_boundary_subset_closure hM hS hflat hπ
  obtain ⟨hcpt, ⟨-, hT2, -⟩, hcont, hsurj, hinj, -, htwo, -⟩ := hπ
  let C : Circle × I → M := fun p => T (p.1, u p.1 * Circle.exp (2 * Real.pi * p.2))
  have hC : Continuous C := by fun_prop
  have hexp : ∀ s t : I, Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) →
      s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
    intro s t h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hst : (s : ℝ) = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)
    have h1 : (m : ℝ) ≤ 1 := by linarith [s.2.2, t.2.1]
    have h2 : -1 ≤ (m : ℝ) := by linarith [s.2.1, t.2.2]
    norm_cast at h1 h2
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at hst
      exact Or.inr ⟨Or.inl (Subtype.ext (le_antisymm (by simp; linarith [t.2.2]) s.2.1)),
        Or.inr (Subtype.ext (le_antisymm t.2.2 (by simp; linarith [s.2.1])))⟩
    · exact Or.inl (Subtype.ext (by simpa using hst))
    · push_cast at hst
      exact Or.inr ⟨Or.inr (Subtype.ext (le_antisymm s.2.2 (by simp; linarith [t.2.1]))),
        Or.inl (Subtype.ext (le_antisymm (by simp; linarith [s.2.2]) t.2.1))⟩
  set D : Set (Circle × I) := {p | p.2 ≠ 0 ∧ p.2 ≠ 1} with hD
  have hCS : ∀ p, C p ∈ S ↔ p ∉ D := fun p => by
    show (p.1, u p.1 * _) ∈ T ⁻¹' S ↔ _
    rw [hgraph, mem_ofPred_eq, mul_eq_left, hD, mem_ofPred_eq, not_and_or, not_not,
      not_not]
    constructor
    · intro h
      rcases hexp p.2 0 (by simpa using h) with h0 | ⟨h0, -⟩
      exacts [Or.inl h0, h0]
    · rintro (h | h) <;> simp [h]
  have hDense : Dense D := by
    rintro ⟨z, t⟩
    have h01 : Subtype.val '' {t : I | t ≠ 0 ∧ t ≠ 1} = Ioo (0 : ℝ) 1 := by
      ext r
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
        exact ⟨t.2.1.lt_of_ne fun h => h0 (Subtype.ext h.symm),
          t.2.2.lt_of_ne fun h => h1 (Subtype.ext h)⟩
      · exact fun hr => ⟨⟨r, hr.1.le, hr.2.le⟩, ⟨fun h => hr.1.ne' (congrArg Subtype.val h),
          fun h => hr.2.ne (congrArg Subtype.val h)⟩, rfl⟩
    have : D = univ ×ˢ {t : I | t ≠ 0 ∧ t ≠ 1} := by ext; simp [hD]
    rw [this, closure_prod_eq, closure_univ]
    refine ⟨mem_univ _, closure_subtype.2 ?_⟩
    rw [h01, closure_Ioo zero_ne_one]
    exact t.2
  -- a lift on the open annulus
  choose f hf using fun p => hsurj (C p)
  have hfib : ∀ p q, C p ∈ S ∨ π q ≠ C p ∨ q = f p := fun p q =>
    or_iff_not_imp_left.2 fun hp => or_iff_not_imp_left.2 fun hq => by
      rw [not_not] at hq
      exact hinj (fun h => hp (hq ▸ h)) (fun h => hp (hf p ▸ h)) (hq.trans (hf p).symm)
  have hev : ∀ p U, IsOpen U → π ⁻¹' {C p} ⊆ U → ∀ᶠ q in 𝓝 p, f q ∈ U := by
    intro p U hU hsub
    have hcl : IsClosed (π '' Uᶜ) := (hU.isClosed_compl.isCompact.image hcont).isClosed
    filter_upwards [hC.continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds
      fun ⟨x, hx, hxp⟩ => hx (hsub hxp))] with q hq
    by_contra hqU
    exact hq ⟨f q, hqU, hf q⟩
  have hfD : ContinuousOn f D := by
    intro p hp
    refine (tendsto_nhds.2 fun U hU hpU => hev p U hU fun x hx => ?_).mono_left nhdsWithin_le_nhds
    rcases hfib p x with h | h | h
    exacts [absurd h fun h => (hCS p).1 h hp, absurd hx h, h ▸ hpU]
  -- it extends to the two circles
  have hlim : ∀ p, ∃ x, Tendsto f (𝓝[D] p) (𝓝 x) := by
    intro p
    by_cases hp : p ∈ D
    · exact ⟨f p, hfD p hp⟩
    obtain ⟨a, b, hab, hpre⟩ := Set.ncard_eq_two.1 (htwo _ ((hCS p).2 hp))
    obtain ⟨Ua, Ub, hUa, hUb, haU, hbU, hd⟩ := t2_separation hab
    have hU : ∀ᶠ q in 𝓝 p, f q ∈ Ua ∪ Ub := hev p _ (hUa.union hUb) (by
      rw [hpre]; rintro _ (rfl | rfl); exacts [Or.inl haU, Or.inr hbU])
    obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = p.1 := ⟨_, Circle.exp_arg p.1⟩
    let g : ℝ × I → Circle × I := fun q => (Circle.exp q.1, q.2)
    obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1
      ((show Continuous g by fun_prop).continuousAt (x := (θ, p.2)) |>.eventually
        (show ∀ᶠ q in 𝓝 (g (θ, p.2)), f q ∈ Ua ∪ Ub by rwa [show g (θ, p.2) = p by simp [g, hθ]]))
    let J : Set I := {t | t ≠ 0 ∧ t ≠ 1 ∧ dist t p.2 < ε}
    have hJ : IsPreconnected J := by
      have : Subtype.val '' J = Ioo (0 : ℝ) 1 ∩ Metric.ball (p.2 : ℝ) ε := by
        ext r
        constructor
        · rintro ⟨t, ⟨h0, h1, h2⟩, rfl⟩
          exact ⟨⟨t.2.1.lt_of_ne fun h => h0 (Subtype.ext h.symm),
            t.2.2.lt_of_ne fun h => h1 (Subtype.ext h)⟩, h2⟩
        · exact fun hr => ⟨⟨r, hr.1.1.le, hr.1.2.le⟩, ⟨fun h => hr.1.1.ne' (congrArg Subtype.val h),
            fun h => hr.1.2.ne (congrArg Subtype.val h), hr.2⟩, rfl⟩
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [this]
      exact ((convex_Ioo 0 1).inter (convex_ball _ _)).isPreconnected
    let N := g '' (Metric.ball θ ε ×ˢ J)
    have hND : N ⊆ D := by rintro _ ⟨q, hq, rfl⟩; exact ⟨hq.2.1, hq.2.2.1⟩
    have hN : N ∈ 𝓝[D] p := by
      refine mem_nhdsWithin.2 ⟨(Circle.exp '' Metric.ball θ ε) ×ˢ Metric.ball p.2 ε, ?_, ?_, ?_⟩
      · exact (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ Metric.isOpen_ball).prod
          Metric.isOpen_ball
      · exact ⟨⟨θ, Metric.mem_ball_self hε, hθ⟩, Metric.mem_ball_self hε⟩
      · rintro ⟨z, t⟩ ⟨⟨⟨r, hr, rfl⟩, ht⟩, htD⟩
        exact ⟨(r, t), ⟨hr, htD.1, htD.2, ht⟩, rfl⟩
    have hNU : f '' N ⊆ Ua ∪ Ub := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact hεU (by rw [Prod.dist_eq]; exact max_lt hq.1 hq.2.2.2)
    have hone : ∀ {a b : X} {Ua Ub : Set X}, π ⁻¹' {C p} = {a, b} → IsOpen Ub → b ∈ Ub →
        Disjoint Ua Ub → f '' N ⊆ Ua → Tendsto f (𝓝[D] p) (𝓝 a) := by
      intro a b Ua Ub hpre hUb hbU hd hsub
      refine tendsto_nhds.2 fun U hU haU => ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hev p (U ∪ Ub) (hU.union hUb) (by
        rw [hpre]; rintro _ (rfl | rfl); exacts [Or.inl haU, Or.inr hbU])), hN] with q hq hqN
      exact hq.resolve_right fun h => disjoint_left.1 hd (hsub ⟨q, hqN, rfl⟩) h
    have hpreN : IsPreconnected (f '' N) :=
      ((Metric.isPreconnected_ball.prod hJ).image g (by fun_prop)).image f (hfD.mono hND)
    rcases hpreN.subset_or_subset hUa hUb hd hNU with h | h
    · exact ⟨a, hone hpre hUb hbU hd h⟩
    · exact ⟨b, hone (hpre.trans (pair_comm _ _)) hUa haU hd.symm h⟩
  let A := extendFrom D f
  have hA : Continuous A := continuous_extendFrom hDense hlim
  have hAf : ∀ p ∈ D, A p = f p := fun p hp => extendFrom_eq (hDense p) (hfD p hp)
  have hπA : ∀ p, π (A p) = C p := congrFun
    (Continuous.ext_on hDense (hcont.comp hA) hC fun p hp => by
      show π (A p) = C p
      rw [hAf p hp, hf p])
  have hrange : range A = π ⁻¹' range T := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun x hx => ?_
    · exact ⟨_, (hπA p).symm⟩
    have hsub : π ⁻¹' O ∩ π ⁻¹' (TopManifold.boundary 3 M \ S) ⊆ range A := by
      rintro y ⟨hyO, hy, hyS⟩
      obtain ⟨⟨z, w⟩, hzw⟩ := hOT.subset ⟨hyO, hy⟩
      obtain ⟨r, hr⟩ : ∃ r, Circle.exp r = (u z)⁻¹ * w := ⟨_, Circle.exp_arg _⟩
      let r' := toIcoMod Real.two_pi_pos 0 r
      have hr' : r' ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := toIcoMod_mem_Ico _ _ _
      have hexp' : Circle.exp r' = (u z)⁻¹ * w := by
        rw [← hr]; exact Circle.periodic_exp.sub_zsmul_eq _
      let t : I := ⟨r' / (2 * Real.pi), div_nonneg hr'.1 Real.two_pi_pos.le,
        (div_le_one Real.two_pi_pos).2 (by linarith [hr'.2])⟩
      have hp : C (z, t) = π y := by
        rw [← hzw]
        refine congrArg (fun v => T (z, v)) ?_
        show u z * Circle.exp (2 * Real.pi * (r' / (2 * Real.pi))) = w
        rw [mul_div_cancel₀ r' Real.two_pi_pos.ne', hexp', mul_inv_cancel_left]
      have hpD : (z, t) ∈ D := by
        by_contra h
        exact hyS (hp ▸ (hCS _).2 h)
      refine ⟨(z, t), ?_⟩
      rw [hAf _ hpD]
      exact hinj (fun h => hyS (by rwa [mem_preimage, hf, hp] at h)) hyS ((hf _).trans hp)
    obtain ⟨hxO, hxb⟩ := hOT.superset hx
    exact (closure_minimal hsub (isCompact_range hA).isClosed)
      ((hO.preimage hcont).inter_closure ⟨hxO, hclosure hxb⟩)
  have hAi : Function.Injective A := by
    intro p q h
    have hpq : C p = C q := by rw [← hπA, ← hπA, h]
    obtain ⟨hz, hw⟩ := Prod.ext_iff.1 (hT hpq)
    obtain ⟨z, s⟩ := p
    obtain ⟨z', t⟩ := q
    simp only at hz hw
    subst hz
    rcases hexp s t (mul_left_cancel hw) with rfl | ⟨hs, ht⟩
    · rfl
    by_contra hne
    have hst : s ≠ t := fun h => hne (h ▸ rfl)
    have hpS : C (z, s) ∈ S := (hCS _).2 fun hd => hs.elim hd.1 hd.2
    obtain ⟨a, b, hab, hpre⟩ := Set.ncard_eq_two.1 (htwo _ hpS)
    have hall : ∀ x, π x = C (z, s) → x = A (z, s) := by
      intro x hx
      obtain ⟨⟨z₁, t₁⟩, rfl⟩ := hrange.superset
        (show x ∈ π ⁻¹' range T from ⟨_, hx.symm⟩)
      rw [hπA] at hx
      obtain ⟨hz1, hw1⟩ := Prod.ext_iff.1 (hT hx)
      simp only at hz1 hw1
      subst hz1
      rcases hexp t₁ s (mul_left_cancel hw1) with rfl | ⟨h1, -⟩
      · rfl
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases h1 with rfl | rfl
      all_goals first | rfl | exact absurd rfl hst | exact h.symm
    exact hab ((hall a (hpre.superset (Or.inl rfl))).trans
      (hall b (hpre.superset (Or.inr rfl))).symm)
  have : CompactSpace (Circle × I) := inferInstance
  refine ⟨A, (hA.isClosedEmbedding hAi).isEmbedding, hrange, hπA, fun p => ?_⟩
  rw [mem_preimage, hπA, hCS, hD, mem_ofPred_eq, not_and_or, not_not, not_not]

end SkeinStructure.StateSurface

end
