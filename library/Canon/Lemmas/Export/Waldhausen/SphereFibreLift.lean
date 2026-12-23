/-
A circle map with a bounding sphere as fibre has a continuous angle.
-/
import Canon.Manifold3.Irreducible
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting

/-!
# Circle maps whose fibre is a sphere bounding a ball

Let a continuous map to the circle have as fibre over one a bicollared sphere that bounds a ball.
The map lifts over the ball, and outside the open ball the angle in `(0, 2π)` extends over the
sphere, since only one side of the collar is there.  The two angles are glued along the sphere.

## Main results

* `Export.exists_angle_of_boundsBall_fibre`
* `Export.exists_angle_of_isIrreducible`
-/

noncomputable section

open Set Metric Filter Topology Complex
open scoped Real

namespace Export

/-- The unit sphere of three-space is connected. -/
theorem isConnected_unitSphereThree :
    IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one

/-- The argument of the opposite number, moved by `π`, is an angle in turns from zero to `2π`. -/
theorem exp_arg_neg_add_pi (z : Circle) : Circle.exp (arg (-(z : ℂ)) + π) = z := by
  ext
  have h : ‖-(z : ℂ)‖ = 1 := by rw [norm_neg, Circle.norm_coe]
  have h2 : exp (arg (-(z : ℂ)) * I) = -(z : ℂ) := by
    simpa [h] using norm_mul_exp_arg_mul_I (-(z : ℂ))
  rw [Circle.coe_exp, ofReal_add, add_mul, Complex.exp_add, h2, exp_pi_mul_I]
  ring

variable {M : Type*} [TopologicalSpace M]

/-- A continuous map to the circle whose fibre over one is a bicollared sphere that bounds a ball
has a continuous angle. -/
theorem exists_angle_of_boundsBall_fibre [T2Space M] (f : C(M, Circle))
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (hF : {x | f x = 1} = range fun s => c (s, 0))
    (hb : Manifold3.BoundsBall (range fun s => c (s, 0))) :
    ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x := by
  classical
  obtain ⟨g, hg, hU, hS⟩ := hb
  rw [← hF] at hS
  set U := g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}
  set F := {x | f x = 1}
  have hBcl : IsClosed (range g) := (isCompact_range hg.continuous).isClosed
  have hBUF : range g = U ∪ F := by
    rw [← hS, ← image_union, ← image_univ]
    refine congrArg _ (Subset.antisymm (fun x _ => ?_) (subset_univ _))
    exact (mem_closedBall_zero_iff.1 x.2).lt_or_eq
  have hUF : Disjoint U F := by
    rw [← hS]
    exact (disjoint_image_iff hg.injective).2 (disjoint_left.2 fun x hx hx' => (ne_of_lt hx) hx')
  -- the angle over the ball
  obtain ⟨p₀, hp₀⟩ := isConnected_unitSphereThree.nonempty
  set b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := inclusion sphere_subset_closedBall
  have hgb : ∀ s, f (g (b s)) = 1 := fun s =>
    hS.subset (mem_image_of_mem g (show ‖(s : EuclideanSpace ℝ (Fin 3))‖ = 1 by simp))
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  obtain ⟨u, ⟨hu₀, hu⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨g, hg.continuous⟩) (b ⟨p₀, hp₀⟩) 0 (by simp [hgb])
  have hub : ∀ s, u (b s) = 0 := by
    have hconn : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.preconnectedSpace isConnected_unitSphereThree.isPreconnected
    intro s
    have h := Circle.isCoveringMap_exp.const_of_comp (u.continuous.comp (continuous_inclusion _))
      (fun a a' => (congrFun hu _).trans ((hgb a).trans (hgb a').symm) |>.trans
        (congrFun hu _).symm) s ⟨p₀, hp₀⟩
    exact h.trans hu₀
  -- the two sides of the collar
  set P := {x | 0 < (f x : ℂ).re ∧ 0 < (f x : ℂ).im}
  set Q := {x | 0 < (f x : ℂ).re ∧ (f x : ℂ).im < 0}
  have hfc : Continuous fun x => (f x : ℂ) := continuous_subtype_val.comp f.continuous
  have hP : IsOpen P := (isOpen_lt continuous_const (continuous_re.comp hfc)).inter
    (isOpen_lt continuous_const (continuous_im.comp hfc))
  have hQ : IsOpen Q := (isOpen_lt continuous_const (continuous_re.comp hfc)).inter
    (isOpen_lt (continuous_im.comp hfc) continuous_const)
  have hO : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ s ∈ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), 0 < (f (c (s, t)) : ℂ).re := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    refine ((isOpen_lt continuous_const (continuous_re.comp (hfc.comp
      (hc.continuous.comp continuous_swap)))).mem_nhds ?_)
    have : c (s, 0) ∈ F := hF.superset ⟨s, rfl⟩
    show 0 < (f (c (s, 0)) : ℂ).re
    simp [show f (c (s, 0)) = 1 from this]
  obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1 hO
  set half : Set ℝ → Set M := fun J => c '' (univ ×ˢ J)
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, t ≠ 0 ∧ |t| < ε) →
      IsPreconnected (half J) ∧ half J ⊆ Fᶜ ∧ (half J ⊆ P ∨ half J ⊆ Q) := by
    intro J hJ hJ0
    have hpre : IsPreconnected (half J) :=
      ((Subtype.preconnectedSpace isConnected_unitSphereThree.isPreconnected).isPreconnected_univ.prod
        hJ).image _ hc.continuous.continuousOn
    have hnF : half J ⊆ Fᶜ := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ hx
      obtain ⟨s', hs'⟩ := hF.subset hx
      exact (hJ0 t ht).1 (congrArg Prod.snd (hc.injective hs')).symm
    have hsub : half J ⊆ P ∪ Q := by
      intro x hx
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hx
      have hre := hεO (show dist t 0 < ε by simpa using (hJ0 t ht).2) s (mem_univ s)
      rcases lt_trichotomy 0 (f (c (s, t)) : ℂ).im with h | h | h
      · exact Or.inl ⟨hre, h⟩
      · refine absurd ?_ (hnF ⟨(s, t), ⟨mem_univ s, ht⟩, rfl⟩)
        show f (c (s, t)) = 1
        ext
        have hn := Circle.normSq_coe (f (c (s, t)))
        rw [Complex.normSq_apply, ← h] at hn
        exact Complex.ext (by simp only [Circle.coe_one, one_re]; nlinarith) (by simp [← h])
      · exact Or.inr ⟨hre, h⟩
    refine ⟨hpre, hnF, hpre.subset_or_subset hP hQ ?_ hsub⟩
    exact disjoint_left.2 fun x hx hx' => lt_asymm hx.2 hx'.2
  -- only one side is outside the ball
  obtain ⟨k, hk⟩ : ∃ k : ℝ, Circle.exp k = 1 ∧
      ∀ s t, |t| < ε → c (s, t) ∉ U → c (s, t) ∉ F →
        arg (-(f (c (s, t)) : ℂ)) + π - k = arg (f (c (s, t)) : ℂ) := by
    have hW : IsOpen (c '' (univ ×ˢ Ioo (-ε) ε)) :=
      hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    obtain ⟨y, hyU, hyW⟩ : ∃ y ∈ U, y ∈ c '' (univ ×ˢ Ioo (-ε) ε) := by
      have hp : g (b ⟨p₀, hp₀⟩) ∈ c '' (univ ×ˢ Ioo (-ε) ε) := by
        obtain ⟨s, hs⟩ := hF.subset (hgb ⟨p₀, hp₀⟩)
        exact ⟨(s, 0), ⟨mem_univ s, by simp [hε]⟩, hs⟩
      have hcl : b ⟨p₀, hp₀⟩ ∈ closure {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
        rw [closure_subtype]
        have hball : (Subtype.val '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) = ball 0 1 :=
          Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact mem_ball_zero_iff.2 hx)
            fun x hx => ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩
        rw [hball, closure_ball _ one_ne_zero]
        exact sphere_subset_closedBall hp₀
      obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hcl _ (hW.preimage hg.continuous) hp
      exact ⟨g x, ⟨x, hx', rfl⟩, hx⟩
    obtain ⟨⟨s₁, t₁⟩, ⟨-, ht₁⟩, rfl⟩ := hyW
    have ht₁0 : t₁ ≠ 0 := fun h => disjoint_left.1 hUF hyU (hF.superset ⟨s₁, by simp [h]⟩)
    -- a side that meets the open ball is in it
    have hin : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, t ≠ 0 ∧ |t| < ε) → t₁ ∈ J →
        half J ⊆ U := fun J hJ hJ0 hJt => by
      obtain ⟨hpre, hnF, -⟩ := hhalf J hJ hJ0
      refine hpre.subset_left_of_subset_union hU hBcl.isOpen_compl ?_ ?_
        ⟨_, ⟨(s₁, t₁), ⟨mem_univ _, hJt⟩, rfl⟩, hyU⟩
      · exact disjoint_left.2 fun x hx hx' => hx' (hBUF.superset (Or.inl hx))
      · intro x hx
        by_cases h : x ∈ range g
        · exact Or.inl ((hBUF.subset h).resolve_right (hnF hx))
        · exact Or.inr h
    have hpos : ∀ t ∈ Ioo 0 ε, t ≠ 0 ∧ |t| < ε := fun t ht =>
      ⟨ht.1.ne', by rw [abs_of_pos ht.1]; exact ht.2⟩
    have hneg : ∀ t ∈ Ioo (-ε) 0, t ≠ 0 ∧ |t| < ε := fun t ht =>
      ⟨ht.2.ne, by rw [abs_of_neg ht.2]; linarith [ht.1]⟩
    -- the side `J` that may be outside
    obtain ⟨J, hJ, hJ0, hout⟩ : ∃ J : Set ℝ, IsPreconnected J ∧ (∀ t ∈ J, t ≠ 0 ∧ |t| < ε) ∧
        ∀ s t, |t| < ε → c (s, t) ∉ U → c (s, t) ∉ F → t ∈ J := by
      have key : ∀ s t, c (s, t) ∉ F → t ≠ 0 := fun s t h ht => h (hF.superset ⟨s, by simp [ht]⟩)
      rcases lt_or_gt_of_ne ht₁0 with h | h
      · refine ⟨Ioo 0 ε, isPreconnected_Ioo, hpos, fun s t ht hU' hF' => ?_⟩
        rcases lt_or_gt_of_ne (key s t hF') with h' | h'
        · exact absurd (hin _ isPreconnected_Ioo hneg ⟨ht₁.1, h⟩
            ⟨(s, t), ⟨mem_univ _, (abs_lt.1 ht).1, h'⟩, rfl⟩) hU'
        · exact ⟨h', (abs_lt.1 ht).2⟩
      · refine ⟨Ioo (-ε) 0, isPreconnected_Ioo, hneg, fun s t ht hU' hF' => ?_⟩
        rcases lt_or_gt_of_ne (key s t hF') with h' | h'
        · exact ⟨(abs_lt.1 ht).1, h'⟩
        · exact absurd (hin _ isPreconnected_Ioo hpos ⟨h, ht₁.2⟩
            ⟨(s, t), ⟨mem_univ _, h', (abs_lt.1 ht).2⟩, rfl⟩) hU'
    rcases (hhalf J hJ hJ0).2.2 with h | h
    · refine ⟨0, Circle.exp_zero, fun s t ht hU' hF' => ?_⟩
      have hx := h ⟨(s, t), ⟨mem_univ _, hout s t ht hU' hF'⟩, rfl⟩
      rw [arg_neg_eq_arg_sub_pi_iff.2 (Or.inl hx.2)]
      ring
    · refine ⟨2 * π, Circle.exp_two_pi, fun s t ht hU' hF' => ?_⟩
      have hx := h ⟨(s, t), ⟨mem_univ _, hout s t ht hU' hF'⟩, rfl⟩
      rw [arg_neg_eq_arg_add_pi_iff.2 (Or.inl hx.2)]
      ring
  -- glue
  set G := hg.toHomeomorph
  set v : M → ℝ := fun x => if h : x ∈ range g then u (G.symm ⟨x, h⟩) else
    arg (-(f x : ℂ)) + π - k
  have hv1 : ContinuousOn v (range g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (u.continuous.comp G.symm.continuous).congr fun x => by
      simp only [Set.domRestrict_apply, v, dif_pos x.2, Function.comp_apply, Subtype.coe_eta]
  have hvF : ∀ x ∈ F, v x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hS.superset hx
    have he : G.symm ⟨g y, mem_range_self y⟩ = y := G.symm_apply_apply y
    simp only [v, dif_pos (mem_range_self y), he]
    exact hub ⟨y, mem_sphere_zero_iff_norm.2 hy⟩
  have hv2 : ContinuousOn v Uᶜ := by
    intro x hx
    by_cases hxF : x ∈ F
    · obtain ⟨s₀, rfl⟩ := hF.subset hxF
      have heq : v =ᶠ[𝓝[Uᶜ] (c (s₀, 0))] fun y => arg (f y : ℂ) := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds
            ⟨(s₀, 0), ⟨mem_univ _, show (0 : ℝ) ∈ Ioo (-ε) ε by simp [hε]⟩, rfl⟩)] with y hy hyW
        obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := hyW
        by_cases h : c (s, t) ∈ F
        · rw [hvF _ h, show f (c (s, t)) = 1 from h, Circle.coe_one, arg_one]
        · have hB : c (s, t) ∉ range g := fun hB => (hBUF.subset hB).elim hy h
          simp only [v, dif_neg hB]
          exact hk.2 s t (abs_lt.2 ht) hy h
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq (heq.eq_of_nhdsWithin hx)
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_arg (by simp [show f (c (s₀, 0)) = 1 from hxF])).comp
        (f := fun y => (f y : ℂ)) hfc.continuousAt
    · have hB : x ∉ range g := fun hB => (hBUF.subset hB).elim hx hxF
      have hslit : -(f x : ℂ) ∈ slitPlane := by
        rcases em (0 ≤ (f x : ℂ).re) with h | h
        · rw [mem_slitPlane_iff]
          refine Or.inr fun him => hxF ?_
          show f x = 1
          ext
          have hn := Circle.normSq_coe (f x)
          rw [neg_im, neg_eq_zero] at him
          rw [Complex.normSq_apply, him] at hn
          exact Complex.ext (by simp only [Circle.coe_one, one_re]; nlinarith) (by simp [him])
        · exact mem_slitPlane_iff.2 (Or.inl (by simp only [neg_re]; linarith))
      have hca : ContinuousAt (fun y => arg (-(f y : ℂ)) + π - k) x :=
        (((continuousAt_arg hslit).comp (f := fun y => -(f y : ℂ)) hfc.neg.continuousAt).add
          continuousAt_const).sub continuousAt_const
      refine (hca.congr ?_).continuousWithinAt
      filter_upwards [hBcl.isOpen_compl.mem_nhds hB] with y hy
      simp only [v, dif_neg hy]
  have hcov : range g ∪ Uᶜ = univ :=
    univ_subset_iff.1 fun x _ => (em (x ∈ U)).imp (fun h => hBUF.superset (Or.inl h)) id
  have hvc : Continuous v := by
    rw [← continuousOn_univ, ← hcov]
    exact hv1.union_of_isClosed hv2 hBcl hU.isClosed_compl
  refine ⟨⟨v, hvc⟩, fun x => ?_⟩
  show Circle.exp (v x) = f x
  by_cases h : x ∈ range g
  · obtain ⟨y, rfl⟩ := h
    have he : G.symm ⟨g y, mem_range_self y⟩ = y := G.symm_apply_apply y
    simp only [v, dif_pos (mem_range_self y), he]
    exact congrFun hu y
  · simp only [v, dif_neg h]
    rw [Circle.exp_sub, hk.1, div_one, exp_arg_neg_add_pi]

/-- In an irreducible space a map to the circle without continuous angle has no bicollared sphere
as its fibre over one. -/
theorem exists_angle_of_isIrreducible [T2Space M] (hM : Manifold3.IsIrreducible M)
    (f : C(M, Circle)) {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M}
    (hc : IsOpenEmbedding c) (hF : {x | f x = 1} = range fun s => c (s, 0)) :
    ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x :=
  exists_angle_of_boundsBall_fibre f hc hF (hM c hc)

end Export
