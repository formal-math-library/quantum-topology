/-
Meridians of a double branched covering, and homomorphisms of its group to the group with two
elements.
-/
import Canon.Lemmas.BranchedCover.Unique
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.GroupTheory.IndexTwoHom
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Meridians of a double branched covering

Let `p : M → X` be a double covering branched along `B`.  A small circle around `B` in `X`, a
*meridian*, is covered twice by a circle around the preimage of `B` in `M`, and that circle
bounds a disc in `M`.  So the square of the meridian lifts to a loop of the complement of the
preimage of `B` that is null-homotopic in `M`, while the meridian itself does not lift to a
loop.

When the group of the complement of `B` has only one non-trivial homomorphism to the group with
two elements, as the group of a knot has, it follows that a homomorphism from the fundamental
group of `M` to the group with two elements is trivial on every loop that avoids the preimage of
`B`.

## Main results

* `BranchedCover.exists_meridian`: the meridian and the lift of its square.
* `BranchedCover.exists_forall_monoidHom_map_eq_one`: homomorphisms to the group with two
  elements are trivial on the loops off the preimage of the branch set.
-/

open Set Topology Manifold3 unitInterval

noncomputable section

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- **The meridian of a double branched covering.**  Off the preimage of the branch set there is
a point `a` of the covering space, a loop class `μ` of the complement of the branch set at the
image of `a`, and a loop class `m` of the complement of the preimage at `a`, such that the lift
of `μ` starting at `a` does not end at `a`, the image of `m` is `μ²`, and `m` is trivial in the
whole covering space. -/
theorem exists_meridian (h : IsDoubleBranchedCover p B) (hB : B.Nonempty) :
    ∃ (a : ↥(p ⁻¹' Bᶜ)) (μ : FundamentalGroup ↥Bᶜ (Bᶜ.restrictPreimage p a))
      (m : FundamentalGroup ↥(p ⁻¹' Bᶜ) a),
      (isCoveringMap_restrictPreimage h).monodromy μ ⟨a, rfl⟩ ≠ ⟨a, rfl⟩ ∧
        FundamentalGroup.map ⟨Bᶜ.restrictPreimage p,
          (isCoveringMap_restrictPreimage h).continuous⟩ a m = μ * μ ∧
        FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a m = 1 := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := exists_charts_sq h hb
  have hq := isCoveringMap_restrictPreimage h
  have h0 : (e' b).1 = 0 := (hB b hbs).1 hb
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (e'.open_target.mem_nhds (e'.map_source hbs))
  set w : ℝ := Real.sqrt (r / 2) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hw2 : w ^ 2 = r / 2 := Real.sq_sqrt (by positivity)
  -- the disc of radius `w` across the axis, at the height of `b`
  set d : ℂ → ℂ × ℝ := fun z => ((w : ℂ) * z, (e' b).2) with hd
  have hdc : Continuous d := by
    rw [hd]
    fun_prop
  have hdt : ∀ z : ℂ, ‖z‖ ≤ 1 → d z ∈ e.target := by
    intro z hz
    rw [ht, mem_preimage]
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [h0, dist_zero_right]
      show ‖((w : ℂ) * z) ^ 2‖ < r
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le, mul_pow, hw2]
      have : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith
    · show dist (e' b).2 (e' b).2 < r
      rw [dist_self]
      exact hr
  -- its boundary circle
  set c : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * Complex.I) with hc
  have hcc : Continuous c := by
    rw [hc]
    fun_prop
  have hcn : ∀ s, ‖c s‖ = 1 := fun s => Complex.norm_exp_ofReal_mul_I s
  have hcpi : ∀ s, c (s + Real.pi) = -c s := by
    intro s
    rw [hc]
    simp only
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hc2pi : ∀ s, c (s + 2 * Real.pi) = c s := by
    intro s
    have h1 : s + 2 * Real.pi = s + Real.pi + Real.pi := by ring
    rw [h1, hcpi, hcpi, neg_neg]
  have hcB : ∀ s, e.symm (d (c s)) ∈ p ⁻¹' Bᶜ := by
    intro s
    have h1 : e.symm (d (c s)) ∈ e.source := e.map_target (hdt _ (hcn s).le)
    have h2 : p (e.symm (d (c s))) ∈ e'.source := by
      rw [hs] at h1
      exact h1
    rw [mem_preimage, mem_compl_iff, hB _ h2, hcomm _ h1, e.right_inv (hdt _ (hcn s).le)]
    refine pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hw0.ne') ?_)
    exact norm_ne_zero_iff.1 (by rw [hcn]; exact one_ne_zero)
  -- the image of the point at angle `s` depends on `s` modulo `π` only
  have hppi : ∀ s, p (e.symm (d (c (s + Real.pi)))) = p (e.symm (d (c s))) := by
    intro s
    have h1 : e.symm (d (c s)) ∈ e.source := e.map_target (hdt _ (hcn s).le)
    have h1' : e.symm (d (c (s + Real.pi))) ∈ e.source := e.map_target (hdt _ (hcn _).le)
    have h2 : p (e.symm (d (c s))) ∈ e'.source := by
      rw [hs] at h1
      exact h1
    have h2' : p (e.symm (d (c (s + Real.pi)))) ∈ e'.source := by
      rw [hs] at h1'
      exact h1'
    apply e'.injOn h2' h2
    rw [hcomm _ h1', hcomm _ h1, e.right_inv (hdt _ (hcn _).le), e.right_inv (hdt _ (hcn s).le),
      hcpi]
    simp only [hd]
    congr 1
    ring
  let q : ↥(p ⁻¹' Bᶜ) → ↥Bᶜ := Bᶜ.restrictPreimage p
  let U : ℝ → ↥(p ⁻¹' Bᶜ) := fun s => ⟨e.symm (d (c s)), hcB s⟩
  have hUc : Continuous U :=
    Continuous.subtype_mk (e.continuousOn_symm.comp_continuous (hdc.comp hcc)
      fun s => hdt _ (hcn s).le) _
  have hU2pi : ∀ s, U (s + 2 * Real.pi) = U s := fun s =>
    Subtype.ext (congrArg (fun z => e.symm (d z)) (hc2pi s))
  have hqU : ∀ s, q (U (s + Real.pi)) = q (U s) := fun s => Subtype.ext (hppi s)
  -- the circle upstairs, run once, and the circle downstairs, run once
  let Γ : Path (U 0) (U 0) :=
    { toFun := fun t => U (2 * Real.pi * t)
      continuous_toFun := hUc.comp (by fun_prop)
      source' := by simp
      target' := by
        have := hU2pi 0
        simpa using this }
  let μ₀ : Path (q (U 0)) (q (U 0)) :=
    { toFun := fun t => q (U (Real.pi * t))
      continuous_toFun := hq.continuous.comp (hUc.comp (by fun_prop))
      source' := by simp
      target' := by
        have := hqU 0
        simpa using this }
  have hmono : (hq.monodromy (Path.Homotopic.Quotient.mk μ₀) ⟨U 0, rfl⟩ : ↥(p ⁻¹' Bᶜ)) =
      U Real.pi := by
    have := hq.monodromy_mk_eq_of_lift μ₀ ⟨U 0, rfl⟩ (Γ := fun t : I => U (Real.pi * t))
      (hUc.comp (by fun_prop)) (fun t => rfl) (by simp)
    simpa using this
  have hne : U Real.pi ≠ U 0 := by
    intro heq
    have h1 : e.symm (d (c Real.pi)) = e.symm (d (c 0)) := congrArg Subtype.val heq
    have h2 : d (c Real.pi) = d (c 0) :=
      e.symm.injOn (hdt _ (hcn _).le) (hdt _ (hcn _).le) h1
    have h3 : (w : ℂ) * c Real.pi = (w : ℂ) * c 0 := congrArg Prod.fst h2
    have h4 : c Real.pi = c 0 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hw0.ne') h3
    rw [hc] at h4
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h4
    rw [Complex.exp_pi_mul_I] at h4
    norm_num at h4
  refine ⟨U 0, Path.Homotopic.Quotient.mk μ₀, Path.Homotopic.Quotient.mk Γ, ?_, ?_, ?_⟩
  · intro heq
    apply hne
    rw [← hmono, heq]
  · rw [FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans, FundamentalGroup.map_apply]
    refine (Path.Homotopic.Quotient.mk_map Γ _).symm.trans (congrArg _ ?_)
    refine Path.ext (funext fun t => ?_)
    rw [Path.trans_apply]
    split_ifs with ht
    · show q (U (2 * Real.pi * t)) = q (U (Real.pi * (2 * t)))
      congr 2
      ring
    · show q (U (2 * Real.pi * t)) = q (U (Real.pi * (2 * t - 1)))
      rw [← hqU (Real.pi * (2 * t - 1))]
      congr 2
      ring
  · rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl, FundamentalGroup.map_apply]
    refine (Path.Homotopic.Quotient.mk_map Γ _).symm.trans (Path.Homotopic.Quotient.eq.2 ?_)
    -- the loop is the image of a loop of the disc, which is simply connected
    let D : C(Metric.closedBall (0 : ℂ) 1, M) :=
      ⟨fun z => e.symm (d z), e.continuousOn_symm.comp_continuous
        (hdc.comp continuous_subtype_val) fun z => hdt z (mem_closedBall_zero_iff.1 z.2)⟩
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have hmem : ∀ s, c s ∈ Metric.closedBall (0 : ℂ) 1 := fun s => by
      rw [mem_closedBall_zero_iff, hcn]
    let δ : Path (⟨c 0, hmem 0⟩ : Metric.closedBall (0 : ℂ) 1) ⟨c 0, hmem 0⟩ :=
      { toFun := fun t => ⟨c (2 * Real.pi * t), hmem _⟩
        continuous_toFun := Continuous.subtype_mk (hcc.comp (by fun_prop)) _
        source' := by simp
        target' := by
          have := hc2pi 0
          exact Subtype.ext (by simpa using this) }
    have hδ : δ.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
    exact hδ.map D

/-- **Homomorphisms to the group with two elements are trivial off the branch set.**  Let `p` be
a double covering branched along a non-empty set `B` whose complement is path-connected and has
a fundamental group with at most one non-trivial homomorphism to the group with two elements.
Then there is a point `a` of the covering space, off the preimage of `B`, such that every
homomorphism from the fundamental group of the covering space at `a` to the group with two
elements is trivial on the loops that avoid the preimage of `B`. -/
theorem exists_forall_monoidHom_map_eq_one (h : IsDoubleBranchedCover p B) (hB : B.Nonempty)
    [PathConnectedSpace ↥Bᶜ]
    (hH : ∀ (x : ↥Bᶜ) (χ χ' : FundamentalGroup ↥Bᶜ x →* Multiplicative (ZMod 2)),
      χ ≠ 1 → χ' ≠ 1 → χ = χ') :
    ∃ a : ↥(p ⁻¹' Bᶜ), ∀ (ψ : FundamentalGroup M (a : M) →* Multiplicative (ZMod 2))
      (γ : FundamentalGroup ↥(p ⁻¹' Bᶜ) a),
      ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a γ) = 1 := by
  obtain ⟨a, μ, m, hμ, hm, hnull⟩ := exists_meridian h hB
  have hq := isCoveringMap_restrictPreimage h
  have : PathConnectedSpace ↥(p ⁻¹' Bᶜ) := pathConnectedSpace_preimage_compl h hB
  obtain ⟨χ, hχ1, hχ⟩ :=
    hq.exists_monoidHom_zmod_two (natCard_fiber_restrictPreimage h _) ⟨a, rfl⟩
  refine ⟨a, fun ψ γ => ?_⟩
  have hφ : Function.Injective
      (FundamentalGroup.map ⟨Bᶜ.restrictPreimage p, hq.continuous⟩ a) :=
    hq.injective_path_homotopic_map a a
  have hker : χ.ker = (FundamentalGroup.map ⟨Bᶜ.restrictPreimage p, hq.continuous⟩ a).range := by
    have h1 : FundamentalGroup.mapOfEq ⟨Bᶜ.restrictPreimage p, hq.continuous⟩
        (rfl : Bᶜ.restrictPreimage p a = Bᶜ.restrictPreimage p a) =
        FundamentalGroup.map ⟨Bᶜ.restrictPreimage p, hq.continuous⟩ a := by
      ext g
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    ext g
    rw [MonoidHom.mem_ker, ← hχ, ← hq.mem_range_mapOfEq_iff ⟨a, rfl⟩, ← h1]
  have key := MonoidHom.eq_one_of_range_eq_ker _ hφ χ hker
    (fun χ' hχ' => hH _ χ' χ hχ' hχ1) (μ := μ) (fun h1 => hμ ((hχ μ).2 h1)) hm
    (ψ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a))
    (by rw [MonoidHom.comp_apply, hnull, map_one])
  exact congrArg (fun f : FundamentalGroup ↥(p ⁻¹' Bᶜ) a →* Multiplicative (ZMod 2) => f γ) key

/-! ### The preimage of the branch set does not disconnect a covering space -/

/-- A closed subset of a preconnected space does not disconnect it, if each of its points has
arbitrarily small open neighbourhoods whose parts outside the subset are preconnected and not
empty. -/
theorem _root_.isPreconnected_compl_of_forall_exists_isPreconnected_diff {S : Type*}
    [TopologicalSpace S] [PreconnectedSpace S] {C : Set S} (hC : IsClosed C)
    (hloc : ∀ c ∈ C, ∀ V ∈ 𝓝 c, ∃ U ⊆ V, IsOpen U ∧ c ∈ U ∧ (U \ C).Nonempty ∧
      IsPreconnected (U \ C)) : IsPreconnected Cᶜ := by
  intro A₀ A₀' hA₀ hA₀' hsub hnA hnA'
  by_contra hcon
  have hdisj₀ : Cᶜ ∩ (A₀ ∩ A₀') = ∅ := Set.not_nonempty_iff_eq_empty.1 hcon
  -- the two open sets, cut down to the complement
  set A := A₀ ∩ Cᶜ with hAdef
  set A' := A₀' ∩ Cᶜ with hA'def
  have hA : IsOpen A := hA₀.inter hC.isOpen_compl
  have hA' : IsOpen A' := hA₀'.inter hC.isOpen_compl
  have hdisj : Disjoint A A' := by
    rw [Set.disjoint_iff_inter_eq_empty, ← hdisj₀]
    ext x
    simp only [hAdef, hA'def, mem_inter_iff, mem_compl_iff]
    tauto
  have hcov : Cᶜ ⊆ A ∪ A' := by
    intro x hx
    rcases hsub hx with h1 | h1
    · exact Or.inl ⟨h1, hx⟩
    · exact Or.inr ⟨h1, hx⟩
  -- each is enlarged by the points of `C` near which the complement lies in it
  set Â := A ∪ {c | c ∈ C ∧ ∃ U, IsOpen U ∧ c ∈ U ∧ U \ C ⊆ A} with hÂdef
  set Â' := A' ∪ {c | c ∈ C ∧ ∃ U, IsOpen U ∧ c ∈ U ∧ U \ C ⊆ A'} with hÂ'def
  have hopen : ∀ A₁ : Set S, IsOpen A₁ → A₁ ⊆ Cᶜ →
      IsOpen (A₁ ∪ {c | c ∈ C ∧ ∃ U, IsOpen U ∧ c ∈ U ∧ U \ C ⊆ A₁}) := by
    intro A₁ hA₁ hA₁C
    rw [isOpen_iff_forall_mem_open]
    rintro x (hx | ⟨hxC, U, hU, hxU, hUA⟩)
    · exact ⟨A₁, subset_union_left, hA₁, hx⟩
    · refine ⟨U, fun y hy => ?_, hU, hxU⟩
      by_cases hyC : y ∈ C
      · exact Or.inr ⟨hyC, U, hU, hy, hUA⟩
      · exact Or.inl (hUA ⟨hy, hyC⟩)
  have hÂo : IsOpen Â := hopen A hA inter_subset_right
  have hÂ'o : IsOpen Â' := hopen A' hA' inter_subset_right
  have hcover : (univ : Set S) ⊆ Â ∪ Â' := by
    intro x _
    by_cases hxC : x ∈ C
    · obtain ⟨U, -, hU, hxU, -, hUpre⟩ := hloc x hxC univ Filter.univ_mem
      have hUsub : U \ C ⊆ A ∪ A' := fun y hy => hcov hy.2
      rcases hUpre.subset_or_subset hA hA' hdisj hUsub with h1 | h1
      · exact Or.inl (Or.inr ⟨hxC, U, hU, hxU, h1⟩)
      · exact Or.inr (Or.inr ⟨hxC, U, hU, hxU, h1⟩)
    · rcases hcov hxC with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h1)
  have hne : (univ ∩ Â).Nonempty := by
    obtain ⟨x, hxC, hxA⟩ := hnA
    exact ⟨x, mem_univ _, Or.inl ⟨hxA, hxC⟩⟩
  have hne' : (univ ∩ Â').Nonempty := by
    obtain ⟨x, hxC, hxA⟩ := hnA'
    exact ⟨x, mem_univ _, Or.inl ⟨hxA, hxC⟩⟩
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_univ Â Â' hÂo hÂ'o hcover hne hne'
  rcases hx with hx | ⟨hxC, U, hU, hxU, hUA⟩
  · rcases hx' with hx' | ⟨hxC, -⟩
    · exact Set.disjoint_left.1 hdisj hx hx'
    · exact hx.2 hxC
  · rcases hx' with hx' | ⟨-, U', hU', hxU', hUA'⟩
    · exact hx'.2 hxC
    · obtain ⟨W, hW, -, -, ⟨y, hyW, hyC⟩, -⟩ :=
        hloc x hxC (U ∩ U') ((hU.inter hU').mem_nhds ⟨hxU, hxU'⟩)
      exact Set.disjoint_left.1 hdisj (hUA ⟨(hW hyW).1, hyC⟩) (hUA' ⟨(hW hyW).2, hyC⟩)

/-- A ball of `ℂ × ℝ` centred on the axis `z = 0` stays preconnected when the axis is taken
out. -/
theorem isPreconnected_ball_diff_axis (s ε : ℝ) :
    IsPreconnected (Metric.ball ((0 : ℂ), s) ε \ {x : ℂ × ℝ | x.1 = 0}) := by
  have h1 : Metric.ball ((0 : ℂ), s) ε \ {x : ℂ × ℝ | x.1 = 0} =
      (Metric.ball (0 : ℂ) ε \ {0}) ×ˢ Metric.ball s ε := by
    rw [← ball_prod_same]
    ext ⟨z, t⟩
    simp only [mem_sdiff, mem_prod, mem_ofPred_eq, mem_singleton_iff]
    tauto
  have h2 : Metric.ball (0 : ℂ) ε \ {0} =
      (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)) '' (Ioo 0 ε ×ˢ univ) := by
    ext z
    simp only [mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff, mem_image,
      mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨‖z‖, Complex.arg z, ⟨norm_pos_iff.2 hz0, hz⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨ρ, θ, ⟨hρ, hρε⟩, rfl⟩
      have hn : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hρ.le]
      exact ⟨by rw [hn]; exact hρε, norm_ne_zero_iff.1 (by rw [hn]; exact hρ.ne')⟩
  rw [h1, h2]
  refine IsPreconnected.prod ?_ (convex_ball s ε).isPreconnected
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (by fun_prop : Continuous fun x : ℝ × ℝ =>
      (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)).continuousOn

/-- **The preimage of the branch set does not disconnect a covering space.**  Let `p : M → X` be
a double covering branched along `B` and `f : S → M` a local homeomorphism from a preconnected
space, for instance a covering map.  Then the part of `S` that lies over the complement of `B`
is preconnected. -/
theorem isPreconnected_preimage_preimage_compl (h : IsDoubleBranchedCover p B) {S : Type*}
    [TopologicalSpace S] [PreconnectedSpace S] {f : S → M} (hf : IsLocalHomeomorph f) :
    IsPreconnected (f ⁻¹' (p ⁻¹' Bᶜ)) := by
  have hopen : IsOpen (f ⁻¹' (p ⁻¹' Bᶜ)) := (isOpen_preimage_compl h).preimage hf.continuous
  have hcompl : f ⁻¹' (p ⁻¹' Bᶜ) = (f ⁻¹' (p ⁻¹' B))ᶜ := rfl
  rw [hcompl]
  refine isPreconnected_compl_of_forall_exists_isPreconnected_diff
    (isOpen_compl_iff.1 (hcompl ▸ hopen)) fun c hc V hV => ?_
  have hb : p (f c) ∈ B := hc
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := exists_charts_sq h hb
  obtain ⟨g, hcg, rfl⟩ := hf c
  have hce : g c ∈ e.source := by
    rw [hs]
    exact hbs
  -- a chart of `S` at `c` in which the preimage of `B` is the axis
  set φ : OpenPartialHomeomorph S (ℂ × ℝ) := g.trans e with hφ
  have hcφ : c ∈ φ.source := by
    rw [hφ, OpenPartialHomeomorph.trans_source]
    exact ⟨hcg, hce⟩
  have hφB : ∀ y ∈ φ.source, y ∈ g ⁻¹' (p ⁻¹' B) ↔ (φ y).1 = 0 := by
    intro y hy
    rw [hφ, OpenPartialHomeomorph.trans_source] at hy
    have hye : g y ∈ e.source := hy.2
    have hye' : p (g y) ∈ e'.source := by
      rw [hs] at hye
      exact hye
    rw [mem_preimage, mem_preimage, hB _ hye', hcomm _ hye]
    exact pow_eq_zero_iff two_ne_zero
  have hφc : (φ c).1 = 0 := (hφB c hcφ).1 hc
  have hV' : φ.symm ⁻¹' V ∩ φ.target ∈ 𝓝 (φ c) := by
    refine Filter.inter_mem ?_ (φ.open_target.mem_nhds (φ.map_source hcφ))
    refine (φ.continuousAt_symm (φ.map_source hcφ)).preimage_mem_nhds ?_
    rw [φ.left_inv hcφ]
    exact hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV'
  have hφc' : φ c = ((0 : ℂ), (φ c).2) := Prod.ext hφc rfl
  have himage : (φ.source ∩ φ ⁻¹' Metric.ball (φ c) ε) \ g ⁻¹' (p ⁻¹' B) =
      φ.symm '' (Metric.ball ((0 : ℂ), (φ c).2) ε \ {x : ℂ × ℝ | x.1 = 0}) := by
    rw [← hφc']
    ext y
    constructor
    · rintro ⟨⟨hys, hyb⟩, hyB⟩
      exact ⟨φ y, ⟨hyb, fun h0 => hyB ((hφB y hys).2 h0)⟩, φ.left_inv hys⟩
    · rintro ⟨x, ⟨hxb, hx0⟩, rfl⟩
      have hxt : x ∈ φ.target := (hball hxb).2
      refine ⟨⟨φ.map_target hxt, ?_⟩, fun hyB => hx0 ?_⟩
      · rw [mem_preimage, φ.right_inv hxt]
        exact hxb
      · have := (hφB _ (φ.map_target hxt)).1 hyB
        rwa [φ.right_inv hxt] at this
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ c) ε, ?_, φ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hcφ, Metric.mem_ball_self hε⟩, ?_, ?_⟩
  · rintro y ⟨hys, hyb⟩
    have := (hball hyb).1
    rwa [mem_preimage, φ.left_inv hys] at this
  · rw [himage]
    refine Set.Nonempty.image _ ⟨(((ε / 2 : ℝ) : ℂ), (φ c).2), ?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), max_lt_iff]
      exact ⟨by linarith, hε⟩
    · show ((ε / 2 : ℝ) : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.2 (by positivity)
  · rw [himage]
    refine (isPreconnected_ball_diff_axis _ _).image _ (φ.continuousOn_symm.mono ?_)
    rintro x ⟨hxb, -⟩
    rw [← hφc'] at hxb
    exact (hball hxb).2

/-! ### Quotients of a connected space by a group -/

/-- **A double branched covering of a knot is not the quotient of a connected space by a group
that maps onto the group with two elements.**  Let `p : M → X` be a double covering branched
along a non-empty set `B` whose complement is path-connected and has a fundamental group with at
most one non-trivial homomorphism to the group with two elements.  If `M` is the quotient of a
preconnected, locally path-connected space by an action of a group `G` for which the quotient
map is a covering, every homomorphism from `G` to the group with two elements is trivial. -/
theorem monoidHom_eq_one_of_isQuotientCoveringMap (h : IsDoubleBranchedCover p B)
    (hB : B.Nonempty) [PathConnectedSpace ↥Bᶜ]
    (hH : ∀ (x : ↥Bᶜ) (χ χ' : FundamentalGroup ↥Bᶜ x →* Multiplicative (ZMod 2)),
      χ ≠ 1 → χ' ≠ 1 → χ = χ')
    {S G : Type*} [TopologicalSpace S] [PreconnectedSpace S] [LocallyPathConnectedSpace S]
    [Group G] [MulAction G S] {f : S → M} (hf : IsQuotientCoveringMap f G)
    (η : G →* Multiplicative (ZMod 2)) : η = 1 := by
  obtain ⟨⟨a₁, ha₁⟩, ha⟩ := exists_forall_monoidHom_map_eq_one h hB hH
  obtain ⟨s, rfl⟩ := hf.surjective a₁
  have hcov := hf.isCoveringMap
  have hopen : IsOpen (f ⁻¹' (p ⁻¹' Bᶜ)) := (isOpen_preimage_compl h).preimage hcov.continuous
  have hpc : IsPathConnected (f ⁻¹' (p ⁻¹' Bᶜ)) :=
    (hopen.isConnected_iff_isPathConnected).1
      ⟨⟨s, ha₁⟩, isPreconnected_preimage_preimage_compl h hcov.isLocalHomeomorph⟩
  ext g
  -- a path from `s` to `g • s` off the preimage of the branch set, and its image
  have hgs : g • s ∈ f ⁻¹' (p ⁻¹' Bᶜ) := by
    rw [mem_preimage, hf.map_smul]
    exact ha₁
  have hj : JoinedIn (f ⁻¹' (p ⁻¹' Bᶜ)) s (g • s) := hpc.joinedIn s ha₁ (g • s) hgs
  let α : Path (⟨f s, ha₁⟩ : ↥(p ⁻¹' Bᶜ)) ⟨f s, ha₁⟩ :=
    { toFun := fun t => ⟨f (hj.somePath t), hj.somePath_mem t⟩
      continuous_toFun := Continuous.subtype_mk (hcov.continuous.comp hj.somePath.continuous) _
      source' := by simp
      target' := Subtype.ext (by simp [hf.map_smul]) }
  let ψ : FundamentalGroup M (f s) →* Multiplicative (ZMod 2) :=
    (MonoidHom.fromOpposite η fun _ _ => Commute.all _ _).comp
      (hf.fundamentalGroupToMulOpposite ⟨s, rfl⟩)
  have h1 := ha ψ (Path.Homotopic.Quotient.mk α)
  have h2 : hf.fundamentalGroupToMulOpposite ⟨s, rfl⟩
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _
        (Path.Homotopic.Quotient.mk α)) = MulOpposite.op g := by
    rw [hf.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op,
      FundamentalGroup.map_apply]
    have h3 := hcov.monodromy_mk_eq_of_lift (α.map continuous_subtype_val) ⟨s, rfl⟩
      (Γ := hj.somePath) hj.somePath.continuous (fun t => rfl) hj.somePath.source
    rw [hj.somePath.target] at h3
    rw [← h3]
    exact congrArg (fun γ => (hcov.monodromy γ ⟨s, rfl⟩ : S))
      (Path.Homotopic.Quotient.mk_map α ⟨Subtype.val, continuous_subtype_val⟩)
  have h4 : ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _
      (Path.Homotopic.Quotient.mk α)) = η g := by
    show MonoidHom.fromOpposite η (fun _ _ => Commute.all _ _)
      (hf.fundamentalGroupToMulOpposite ⟨s, rfl⟩ _) = η g
    rw [h2]
    rfl
  rw [← h4, h1]
  rfl

end BranchedCover
