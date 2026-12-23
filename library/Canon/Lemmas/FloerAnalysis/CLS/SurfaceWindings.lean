/-
The windings of a function round its singular points on a closed surface sum to zero.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CompactSupport
import Canon.Lemmas.FloerAnalysis.CLS.PunctureTransfer
import Canon.Lemmas.FloerAnalysis.CLS.SmallCircle
import Canon.Lemmas.HeegaardFloer.Winding

/-!
# Windings round the punctures of a closed surface

A function on a closed surface without finitely many points that is continuous and has no zeros
turns round each of the points.  Along a path the turn of its argument is an additive invariant
of paths of the punctured surface, and the small circles round the points are the jumps of the
function that is one outside their discs, which has compact support there.  So the turns sum to
zero, and more generally, for a function with jumps along further curves, to the turns along
these, weighted by the jumps.

## Main definitions

* `FloerAnalysis.angleChange g γ`: the increase of a continuous angle of `g` along the path `γ`.

## Main results

* `FloerAnalysis.angleChange_eq`, `FloerAnalysis.isPathInvariant_angleChange`: its properties.
* `FloerAnalysis.sum_winding_mul_eq_sum_turn`: weighted windings are weighted turns along curves.
* `FloerAnalysis.sum_winding_eq_zero`: the windings sum to zero.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold Real unitInterval

section AngleChange

variable {X : Type*} [TopologicalSpace X] (g : C(X, Circle))

/-- The increase of a continuous angle of `g` along a path. -/
def angleChange ⦃x y : X⦄ (γ : Path x y) : ℝ :=
  Circle.isCoveringMap_exp.liftPath (g.comp γ) (Complex.arg (g x))
      ((congrArg g γ.source).trans (Circle.exp_arg (g x)).symm) 1 - Complex.arg (g x)

/-- The increase does not depend on the choice of the angle. -/
theorem angleChange_eq {x y : X} (γ : Path x y) {L : I → ℝ} (hL : Continuous L)
    (h : ∀ t, Circle.exp (L t) = g (γ t)) : angleChange g γ = L 1 - L 0 := by
  set a : ℝ := Complex.arg (g x : ℂ)
  have e : (fun t => L t + (a - L 0)) = ⇑(Circle.isCoveringMap_exp.liftPath (g.comp γ) a
      ((congrArg g γ.source).trans (Circle.exp_arg (g x)).symm)) := by
    refine (Circle.isCoveringMap_exp.eq_liftPath_iff _).2
      ⟨hL.add continuous_const, funext fun t => ?_, by ring⟩
    show Circle.exp (L t + (a - L 0)) = g (γ t)
    rw [Circle.exp_add, Circle.exp_sub, h, h, Circle.exp_arg, γ.source, div_self', mul_one]
  rw [angleChange, ← congrFun e 1]
  ring

/-- The increase is an additive invariant of paths. -/
theorem isPathInvariant_angleChange : IsPathInvariant (angleChange g) where
  trans {x y z} p q := by
    obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (g.comp p)
      (Complex.arg (g x)) ((congrArg g p.source).trans (Circle.exp_arg (g x)).symm)
    obtain ⟨M, hM, hM0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (g.comp q) (L 1)
      ((congrArg g (q.source.trans p.target.symm)).trans (congrFun hL 1).symm)
    set P : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
    set Q : Path (L 1) (M 1) := ⟨M, hM0, rfl⟩
    have h : ∀ t, Circle.exp ((P.trans Q) t) = g ((p.trans q) t) := fun t => by
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact congrFun hL _
      · exact congrFun hM _
    rw [angleChange_eq g _ (P.trans Q).continuous h,
      angleChange_eq g p L.continuous fun t => congrFun hL t,
      angleChange_eq g q M.continuous fun t => congrFun hM t, Path.target, Path.source, hM0]
    ring
  homotopic {x y p q} h := by
    rw [angleChange, angleChange, Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := g.comp p) (γ₁ := g.comp q) (ContinuousMap.HomotopicRel.comp_continuousMap h g) _
      ((congrArg g p.source).trans (Circle.exp_arg (g x)).symm)
      ((congrArg g q.source).trans (Circle.exp_arg (g x)).symm)]

variable {c : Circle → X} (hc : Continuous c)

/-- Along a piece of a closed curve the increase is that of any continuous angle. -/
theorem angleChange_curvePath {ϑ : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hϑ : ContinuousOn ϑ (Icc s t))
    (he : ∀ u ∈ Icc s t, Complex.exp (ϑ u * Complex.I) = g (c (Circle.exp u))) :
    angleChange g (curvePath c hc s t) = ϑ t - ϑ s := by
  have hm : ∀ u : I, (1 - (u : ℝ)) * s + u * t ∈ Icc s t := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  rw [angleChange_eq g _ (L := fun u : I => ϑ ((1 - (u : ℝ)) * s + u * t))
    (hϑ.comp_continuous (by fun_prop) hm) fun u => Subtype.ext ?_]
  · simp
  · rw [Circle.coe_exp, he _ (hm u)]
    rfl

omit g in
/-- An invariant takes on several turns of a closed curve the same multiple of its value on one. -/
theorem IsPathInvariant.curvePath_two_pi_mul {G : Type*} [AddCommGroup G]
    {Θ : ∀ ⦃x y : X⦄, Path x y → G} (hΘ : IsPathInvariant Θ) (n : ℤ) :
    Θ (curvePath c hc 0 (2 * π * n)) = n • Θ (curvePath c hc 0 (2 * π)) := by
  have h0 : primitive hc Θ 0 = 0 := by
    rw [primitive, curvePath_eq_primitive hc hΘ, sub_self]
  show primitive hc Θ (2 * π * n) = _
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [show 2 * π * ((n + 1 : ℤ) : ℝ) = 2 * π * ((n : ℤ) : ℝ) + 2 * π by push_cast; ring,
      primitive_add_two_pi hc hΘ, ih, add_zsmul, one_zsmul]
  | pred n ih =>
    have h := primitive_add_two_pi hc hΘ (2 * π * ((-n - 1 : ℤ) : ℝ))
    rw [show 2 * π * ((-n - 1 : ℤ) : ℝ) + 2 * π = 2 * π * ((-n : ℤ) : ℝ) by push_cast; ring,
      ih, ← sub_eq_iff_eq_add] at h
    rw [← h, sub_zsmul, one_zsmul, neg_zsmul, ← sub_eq_add_neg]

end AngleChange

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

open scoped Classical in
/-- **The windings and the turns along curves.**  Let a function on a closed surface be continuous
and without zeros off finitely many points, and let an integer function be locally constant off
closed curves in general position that miss coordinate discs round the points, and jump by `A i`
across the curve `i`.  Then the windings round the points, weighted by the integer function, sum
to the turns along the curves, weighted by the jumps. -/
theorem sum_winding_mul_eq_sum_turn [CompactSpace S] {ι : Type*} [Fintype ι]
    {c : ι → Circle → S} (hc : IsArrangement c) {g : S → ℤ}
    (hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, g z = g p) {A : ι → ℤ}
    (hA : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) → HasJump g (c i) θ (A i))
    {P : Finset S} {h : S → ℂ} (hh : ContinuousOn h (P : Set S)ᶜ) (h0 : ∀ p ∉ P, h p ≠ 0)
    {r : S → ℝ} {n : S → ℤ}
    (hr : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target)
    (hdisj : (P : Set S).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
    (hdc : ∀ q ∈ P, ∀ i,
      Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) (range (c i)))
    (hn : ∀ q ∈ P,
      HasWinding (fun z => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) (n q))
    {N : ι → ℤ} (hN : ∀ i, ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
      h (c i (Circle.exp θ)) / ‖h (c i (Circle.exp θ))‖) ∧ ϑ (2 * π) - ϑ 0 = 2 * π * N i) :
    ∑ q ∈ P, n q * g q = ∑ i, A i * N i := by
  set U : TopologicalSpace.Opens S := ⟨(P : Set S)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  set K : S → Set S := fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) with hK
  have hqK : ∀ q ∈ P, q ∈ K q := fun q hq => ⟨_, mem_closedBall_self (hr q hq).1.le,
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)⟩
  have hKc : ∀ q ∈ P, IsClosed (K q) := fun q hq =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ q).continuousOn_symm.mono (hr q hq).2)).isClosed
  have hB : ∀ q ∈ P, IsOpen ((chartAt ℂ q).symm '' ball (chartAt ℂ q q) (r q)) := fun q hq =>
    (chartAt ℂ q).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans (hr q hq).2)
  have hcU : ∀ i z, c i z ∈ U := fun i z (hz : c i z ∈ P) =>
    Set.disjoint_left.1 (hdc _ hz i) (hqK _ hz) (mem_range_self z)
  have hne : ∀ q ∈ P, ∀ z, coordCircle q (r q) z ∈ U := by
    intro q hq z (hz : coordCircle q (r q) z ∈ P)
    have hzK : coordCircle q (r q) z ∈ K q :=
      ⟨_, coordCircle_mem_closedBall q (hr q hq).1.le z, rfl⟩
    have he : coordCircle q (r q) z = q := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hz hq hne) (hqK _ hz) hzK
    have := ((mem_range_coordCircle_iff (hr q hq).1 (hr q hq).2).1 ⟨z, he⟩).2
    rw [sub_self, norm_zero] at this
    exact (hr q hq).1.ne this
  set e : ι ⊕ P → Circle → U := Sum.elim (fun i z => ⟨c i z, hcU i z⟩)
    (fun q z => ⟨coordCircle q (r q) z, hne q q.2 z⟩) with he
  have hcK : ∀ (q : P) z, (e (Sum.inr q) z : S) ∈ K q := fun q z =>
    ⟨_, coordCircle_mem_closedBall _ (hr q q.2).1.le z, rfl⟩
  have hlift : ∀ k : ι ⊕ P, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (e k (Circle.exp θ) : S) := by
    rintro (i | q)
    exacts [hc.contMDiff i, contMDiff_coordCircle (hr q q.2).1.le (hr q q.2).2]
  have harr : IsArrangement e := by
    refine ⟨?_, fun k x => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := U)
      (fun θ : ℝ => e k (Circle.exp θ)) univ x).1 (hlift k x), ?_, fun k k' hkk => ?_⟩
    · rintro (i | q) z z' e'
      exacts [hc.injective i (congrArg Subtype.val e'),
        injective_coordCircle (hr q q.2).1 (hr q q.2).2 (congrArg Subtype.val e')]
    · rintro (i | q) z
      exacts [hc.velocity_ne_zero i z, velocity_coordCircle_ne_zero (hr q q.2).1 (hr q q.2).2 z]
    · suffices ((fun z => (e k z : S)) '' univ ∩ (fun z => (e k' z : S)) '' univ).Finite by
        refine (this.preimage Subtype.val_injective.injOn).subset ?_
        rintro _ ⟨⟨z, rfl⟩, z', e'⟩
        exact ⟨⟨z, trivial, rfl⟩, z', trivial, congrArg Subtype.val e'⟩
      simp only [image_univ]
      rcases k with i | q <;> rcases k' with i' | q'
      · exact hc.finite_inter fun e' => hkk (congrArg Sum.inl e')
      · refine finite_empty.subset ?_
        rintro _ ⟨hi, ⟨z, rfl⟩⟩
        exact Set.disjoint_left.1 (hdc _ q'.2 i) (hcK q' z) hi
      · refine finite_empty.subset ?_
        rintro _ ⟨⟨z, rfl⟩, hi⟩
        exact Set.disjoint_left.1 (hdc _ q.2 i') (hcK q z) hi
      · refine finite_empty.subset ?_
        rintro _ ⟨⟨z, rfl⟩, z', e'⟩
        refine Set.disjoint_left.1 (hdisj q'.2 q.2 fun e'' => hkk ?_) (hcK q' z') 
          ((show (e (Sum.inr q') z' : S) = e (Sum.inr q) z from e') ▸ hcK q z)
        exact congrArg Sum.inr (Subtype.ext e''.symm)
  have hgK : ∀ q ∈ P, ∀ p ∈ K q, g p = g q := by
    refine fun q hq p hp => ((convex_closedBall _ (r q)).isPreconnected.image _
      ((chartAt ℂ q).continuousOn_symm.mono (hr q hq).2)).constant (fun z hz => ?_) hp (hqK q hq)
    refine (continuousAt_const.congr (f := fun _ => g z) ?_).continuousWithinAt
    refine (hg z fun hu => ?_).mono fun w hw => hw.symm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact Set.disjoint_left.1 (hdc q hq i) hz hi
  set f : U → ℤ := fun p => if ∃ q ∈ P, (p : S) ∈ K q then 0 else g p with hf
  have hloc : ∀ p : U, (p ∉ ⋃ k, range (e k)) → ∀ᶠ z in 𝓝 p, f z = f p := by
    intro p hp
    have hev : ∀ q ∈ P, ∀ᶠ z : U in 𝓝 p, ((z : S) ∈ K q ↔ (p : S) ∈ K q) := fun q hq => by
      refine continuous_subtype_val.continuousAt.eventually
        (eventually_mem_coordDisc (hr q hq).1 (hr q hq).2 fun h' => hp ?_)
      obtain ⟨z, hz⟩ := h'
      exact mem_iUnion.2 ⟨Sum.inr ⟨q, hq⟩, z, Subtype.ext hz⟩
    have hgp : ∀ᶠ z : U in 𝓝 p, g z = g p :=
      continuous_subtype_val.continuousAt.eventually (hg p fun h' => hp <| by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 h'
        exact mem_iUnion.2 ⟨Sum.inl i, z, Subtype.ext hz⟩)
    filter_upwards [P.eventually_all.2 hev, hgp] with z hz hz'
    simp only [hf]
    exact if_congr (exists_congr fun q => and_congr_right fun hq => hz q hq) rfl hz'
  have hsupp : IsCompact (closure {p : U | (p ∉ ⋃ k, range (e k)) ∧ f p ≠ 0}) := by
    set C : Set S := (⋃ q ∈ P, (chartAt ℂ q).symm '' ball (chartAt ℂ q q) (r q))ᶜ with hC
    have hCU : C ⊆ U := fun p hp (hpP : p ∈ P) => hp (mem_iUnion₂.2 ⟨p, hpP, _,
      mem_ball_self (hr p hpP).1, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩)
    have hCc : IsClosed C := (isOpen_biUnion fun q hq => hB q hq).isClosed_compl
    refine IsCompact.of_isClosed_subset (s := (Subtype.val : U → S) ⁻¹' C) ?_ isClosed_closure
      (closure_minimal (fun p hp hmem => hp.2 ?_) (hCc.preimage continuous_subtype_val))
    · refine Subtype.isCompact_iff.2 ?_
      rw [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hCU hz⟩, rfl⟩]
      exact hCc.isCompact
    · obtain ⟨q, hq, hqm⟩ := mem_iUnion₂.1 hmem
      exact if_pos ⟨q, hq, image_mono ball_subset_closedBall hqm⟩
  have hcount : ∀ (θ : ℝ) (m : ℤ), crossCount θ 0 (2 * π * m) = m := by
    intro θ m
    rw [crossCount, show (2 * π * m - θ) / (2 * π) = (0 - θ) / (2 * π) + m by
      field_simp; ring, Int.floor_add_intCast]
    ring
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  set m : ι ⊕ P → ℤ := Sum.elim A fun q => -g q with hm
  have hjump : ∀ k θ, (∀ k', k' ≠ k → e k (Circle.exp θ) ∉ range (e k')) →
      HasJump f (e k) θ (m k) := by
    intro k θ hoth
    have hco := eventually_coe_sidePoint U (e k) θ
    rcases k with i | q
    · have hout : ∀ᶠ z in 𝓝 (c i (Circle.exp θ)), ∀ q ∈ P, z ∉ K q :=
        P.eventually_all.2 fun q hq => (hKc q hq).isOpen_compl.eventually_mem
          fun hz => Set.disjoint_left.1 (hdc q hq i) hz (mem_range_self _)
      have hval : ∀ᶠ ε : ℝ in 𝓝 0,
          f (sidePoint (e (Sum.inl i)) θ ε) = g (sidePoint (c i) θ ε) := by
        filter_upwards [(tendsto_sidePoint (c i) θ).eventually hout, hco] with ε h1 h2
        simp only [hf, h2]
        exact if_neg fun ⟨q, hq, hz⟩ => h1 q hq hz
      filter_upwards [hA i θ fun j hj ⟨z, hz⟩ =>
          hoth (Sum.inl j) (fun e' => hj (Sum.inl.inj e')) ⟨z, Subtype.ext hz⟩,
        hval.filter_mono nhdsWithin_le_nhds, hneg.eventually hval] with ε e0 e1 e2
      rw [e1, e2]
      exact e0
    · have hmem : (e (Sum.inr q) (Circle.exp θ) : S) ∈ K q := hcK q _
      have hnc : (e (Sum.inr q) (Circle.exp θ) : S) ∉ ⋃ i, range (c i) := fun hu => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        exact Set.disjoint_left.1 (hdc _ q.2 i) hmem hi
      have hopen : (⋃ q' ∈ P.erase q, K q')ᶜ ∈ 𝓝 (e (Sum.inr q) (Circle.exp θ) : S) := by
        refine (isClosed_biUnion_finset fun q' hq' => hKc q'
          (Finset.mem_of_mem_erase hq')).isOpen_compl.mem_nhds fun hmem' => ?_
        obtain ⟨q', hq', hm'⟩ := mem_iUnion₂.1 hmem'
        exact Set.disjoint_left.1 (hdisj (Finset.mem_of_mem_erase hq') q.2
          (Finset.ne_of_mem_erase hq')) hm' hmem
      have hside := (tendsto_sidePoint (coordCircle (q : S) (r q)) θ).eventually hopen
      have hgs : ∀ᶠ ε : ℝ in 𝓝 0, g (sidePoint (coordCircle (q : S) (r q)) θ ε) = g q :=
        ((tendsto_sidePoint (coordCircle (q : S) (r q)) θ).eventually (hg _ hnc)).mono
          fun ε hε => hε.trans (hgK q q.2 _ hmem)
      have hval : ∀ᶠ ε : ℝ in 𝓝 0, f (sidePoint (e (Sum.inr q)) θ ε) =
          g q * outside (q : S) (r q) (sidePoint (coordCircle (q : S) (r q)) θ ε) := by
        filter_upwards [hside, hgs, hco] with ε h1 h2 h3
        simp only [hf, outside, h3, mul_ite, mul_zero, mul_one]
        refine if_congr ⟨fun ⟨q', hq', hm'⟩ => ?_, fun hm' => ⟨q, q.2, hm'⟩⟩ rfl h2
        by_cases e' : q' = q
        · rw [e'] at hm'
          exact hm'
        · exact absurd (mem_iUnion₂.2 ⟨q', Finset.mem_erase.2 ⟨e', hq'⟩, hm'⟩) h1
      filter_upwards [hasJump_outside (hr q q.2).1 (hr q q.2).2 θ,
        hval.filter_mono nhdsWithin_le_nhds, hneg.eventually hval] with ε e0 e1 e2
      rw [e1, e2, ← mul_sub, e0, hm, Sum.elim_inr, mul_neg_one]
  set G : C(U, Circle) :=
    ⟨fun p => ⟨h p / ‖h p‖, mem_sphere_zero_iff_norm.2 (by simp [h0 _ p.2])⟩,
      ((hh.comp_continuous continuous_subtype_val fun p => p.2).div
        (Complex.continuous_ofReal.comp
          (hh.comp_continuous continuous_subtype_val fun p => p.2).norm)
        fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 _ p.2))).subtype_mk _⟩ with hG
  have hΘ := isPathInvariant_angleChange G
  have hturn : ∀ k, angleChange G (curvePath (e k) (harr.continuous k) 0 (2 * π)) =
      2 * π * (Sum.elim N (fun q : P => n q) k : ℤ) := by
    rintro (i | q)
    · obtain ⟨ϑ, hϑ, hϑe, hϑn⟩ := hN i
      rw [angleChange_curvePath G _ Real.two_pi_pos.le hϑ.continuousOn fun u _ => hϑe u, hϑn]
      rfl
    · obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, hnq⟩ := hn q q.2
      have e1 := angleChange_curvePath G (harr.continuous (Sum.inr q))
        neg_pi_div_two_le_pi_div_two c₁
        fun u hu => (h₁ u hu).trans (by simp [hG, he, coordCircle, Circle.coe_exp]; rfl)
      have e2 := angleChange_curvePath G (harr.continuous (Sum.inr q))
        pi_div_two_le_three_pi_div_two c₂
        fun u hu => (h₂ u hu).trans (by simp [hG, he, coordCircle, Circle.coe_exp]; rfl)
      have hp := primitive_add_two_pi (harr.continuous (Sum.inr q)) hΘ (-(π / 2))
      rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at hp
      rw [curvePath_eq_primitive _ hΘ] at e1 e2
      rw [Sum.elim_inr]
      linarith
  have hzero := harr.sum_curvePath_eq_zero hΘ hloc hsupp (s := fun _ => 0)
    (t := fun k => 2 * π * m k) fun k θ hoth _ _ => by
      rw [hcount θ (m k)]
      exact hjump k θ hoth
  simp only [hΘ.curvePath_two_pi_mul, hturn, zsmul_eq_mul, Fintype.sum_sum_type, hm, Sum.elim_inl,
    Sum.elim_inr] at hzero
  rw [Finset.sum_coe_sort P fun q => ((-g q : ℤ) : ℝ) * (2 * π * (n q : ℤ))] at hzero
  have key : (2 * π) * (((∑ i, A i * N i : ℤ) : ℝ) - ((∑ q ∈ P, n q * g q : ℤ) : ℝ)) = 0 := by
    rw [← hzero]
    push_cast
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  exact_mod_cast ((sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left Real.two_pi_pos.ne'))).symm

open scoped Classical in
/-- **The windings sum to zero.**  A function on a closed surface that is continuous and without
zeros off finitely many points winds round these, in coordinate circles with disjoint discs,
numbers of times that sum to zero. -/
theorem sum_winding_eq_zero [CompactSpace S] {P : Finset S} {h : S → ℂ}
    (hh : ContinuousOn h (P : Set S)ᶜ) (h0 : ∀ p ∉ P, h p ≠ 0) {r : S → ℝ} {n : S → ℤ}
    (hr : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target)
    (hdisj : (P : Set S).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
    (hn : ∀ q ∈ P,
      HasWinding (fun z => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) (n q)) :
    ∑ q ∈ P, n q = 0 := by
  have hsum := sum_winding_mul_eq_sum_turn (c := fun k : Empty => k.elim)
    ⟨fun k => k.elim, fun k => k.elim, fun k => k.elim, fun k => k.elim⟩ (g := fun _ => 1)
    (fun _ _ => Eventually.of_forall fun _ => rfl) (A := fun k => k.elim) (fun k => k.elim) hh h0
    hr hdisj (fun _ _ k => k.elim) hn (N := fun k => k.elim) fun k => k.elim
  simpa using hsum

end FloerAnalysis
