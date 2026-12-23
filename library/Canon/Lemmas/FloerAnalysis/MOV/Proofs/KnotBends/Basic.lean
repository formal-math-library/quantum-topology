/-
Definitions and first lemmas: bends away from a knot.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence.Basic
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed

/-!
# Bends away from a knot: definitions and first lemmas

## Main definitions

* `FloerAnalysis.MOV.IsBendChart K U V ψ`: the chart of a bend off `K`;
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon Canon.BirthModel Bridge.Stable

variable {M : ClosedOrientedManifold 3} {K U V : Set M.carrier}
  {ψ : OpenPartialHomeomorph M.carrier Space}

/-! ### Moves keeping a set -/

/-- A set kept by flows is moved by them to itself alone. -/
theorem IsFlowMovableKeeping.eq_of_self {W : Set M.carrier} (h : IsFlowMovableKeeping K K W) :
    W = K := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨φ, Y, -, -, hK, rfl⟩ := hs
    rw [ih, hK]

/-! ### The frontier -/

/-- The frontier of a flat side stays connected without finitely many points, and none of its
points is isolated from the others. -/
theorem isPreconnected_frontier_sdiff (hU : IsFlatSide U) {P : Set M.carrier} (hP : P.Finite) :
    IsPreconnected (frontier U \ P) ∧ ∀ x ∈ frontier U, x ∈ closure (frontier U \ P) := by
  set S := frontier U
  -- about every point of the frontier the other points lie in one connected set
  have hloc : ∀ x ∈ S, ∃ W, IsOpen W ∧ x ∈ W ∧ x ∈ closure (S \ P) ∧
      ∀ a ∈ W ∩ (S \ P), ∀ b ∈ W ∩ (S \ P),
        ∃ t ⊆ S \ P, a ∈ t ∧ b ∈ t ∧ IsPreconnected t := by
    intro x hx
    obtain ⟨e, -, hxe, hex, hside⟩ := hU.2 x hx
    have hPx : (P \ {x})ᶜ ∈ 𝓝 x :=
      (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h0 : e.symm 0 = x := by rw [← hex, e.left_inv hxe]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (e.open_target.mem_nhds (hex ▸ e.map_source hxe))
      ((e.symm.continuousAt (hex ▸ e.map_source hxe)).preimage_mem_nhds
        (show (P \ {x})ᶜ ∈ 𝓝 (e.symm 0) from h0.symm ▸ hPx)))
    set polar : ℝ × ℝ → Space := fun q => !₂[0, q.1 * Real.cos q.2, q.1 * Real.sin q.2]
    have hnorm : ∀ q, ‖polar q‖ ^ 2 = q.1 ^ 2 := fun q => by
      simp [polar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      nlinarith [Real.sin_sq_add_cos_sq q.2]
    have hmem : ∀ q ∈ Ioo 0 r ×ˢ univ, polar q ∈ ball 0 r ∧ polar q ≠ 0 := fun q hq => by
      refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
      · nlinarith [hnorm q, norm_nonneg (polar q), hq.1.1, hq.1.2]
      · have := hnorm q
        rw [h, norm_zero] at this
        nlinarith [hq.1.1]
    set T := (fun q => e.symm (polar q)) '' (Ioo 0 r ×ˢ univ)
    have hTS : T ⊆ S \ P := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨hb, hne⟩ := hmem q hq
      obtain ⟨ht, hnP⟩ := hball hb
      refine ⟨mem_frontier_of_apply_eq_zero hside (e.map_target ht)
        (by rw [e.right_inv ht]; simp [polar]), fun hmP => hnP ⟨hmP, fun hxq => hne ?_⟩⟩
      rw [← e.right_inv ht, show e.symm (polar q) = x from hxq, hex]
    have hTc : IsPreconnected T :=
      (isPreconnected_Ioo.prod isPreconnected_univ).image _ (e.continuousOn_symm.comp
        ((show Continuous polar by fun_prop).continuousOn) fun q hq => (hball (hmem q hq).1).1)
    have hxT : x ∈ closure T := by
      refine mem_closure_of_tendsto (f := fun ρ => e.symm (polar (ρ, 0)))
        (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have : Tendsto (fun ρ : ℝ => polar (ρ, 0)) (𝓝 0) (𝓝 0) :=
          (show Continuous fun ρ : ℝ => polar (ρ, 0) by fun_prop).tendsto' 0 0
            (by ext l; fin_cases l <;> simp [polar])
        exact (h0 ▸ ((e.symm.continuousAt (hex ▸ e.map_source hxe)).tendsto.comp this)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)]
          with ρ h1 h2 using mem_image_of_mem _ ⟨⟨h1, h2⟩, mem_univ _⟩
    refine ⟨e.source ∩ e ⁻¹' ball 0 r, e.isOpen_inter_preimage isOpen_ball,
      ⟨hxe, by simpa [hex] using hr⟩, closure_mono hTS hxT, fun a ha b hb => ?_⟩
    have hcl : ∀ y ∈ (e.source ∩ e ⁻¹' ball 0 r) ∩ (S \ P), y ∈ closure T := by
      rintro y ⟨⟨hye, hyr⟩, hyS, -⟩
      by_cases hy0 : e y = 0
      · rwa [← e.left_inv hye, hy0, h0]
      refine subset_closure ⟨(‖e y‖, Complex.arg ⟨e y 1, e y 2⟩), ⟨⟨norm_pos_iff.2 hy0,
        mem_ball_zero_iff.1 hyr⟩, mem_univ _⟩, ?_⟩
      have h00 : e y 0 = 0 :=
        apply_eq_zero_of_mem_frontier (L := fun p : Space => p 0) (by fun_prop) hside hye hyS
      have hn : ‖(⟨e y 1, e y 2⟩ : ℂ)‖ = ‖e y‖ := by
        rw [Complex.norm_def, EuclideanSpace.norm_eq, Complex.normSq_mk]
        simp [Fin.sum_univ_three, h00, sq]
      show e.symm (polar _) = y
      conv_rhs => rw [← e.left_inv hye]
      refine congrArg e.symm ?_
      ext l
      fin_cases l
      · simp [polar, h00]
      · simpa [polar, hn] using Complex.norm_mul_cos_arg (⟨e y 1, e y 2⟩ : ℂ)
      · simpa [polar, hn] using Complex.norm_mul_sin_arg (⟨e y 1, e y 2⟩ : ℂ)
    refine ⟨T ∪ {a, b}, union_subset hTS (insert_subset ha.2 (singleton_subset_iff.2 hb.2)),
      .inr (mem_insert a _), .inr (mem_insert_of_mem a rfl), hTc.subset_closure
        subset_union_left (union_subset subset_closure
          (insert_subset (hcl a ha) (singleton_subset_iff.2 (hcl b hb))))⟩
  choose W hWo hxW hcl hW using hloc
  refine ⟨isPreconnected_of_forall_pair fun p hp q hq => ?_, hcl⟩
  have key := hU.1.induction₂ (fun x y => ∀ᶠ z in 𝓝[S \ P] x ×ˢ 𝓝[S \ P] y,
    ∃ t ⊆ S \ P, z.1 ∈ t ∧ z.2 ∈ t ∧ IsPreconnected t) ?_ ?_ ?_ hp.1 hq.1
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 key
    exact hAB (mk_mem_prod (mem_of_mem_nhdsWithin hp hA) (mem_of_mem_nhdsWithin hq hB))
  · intro x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hWo x hx).mem_nhds (hxW x hx))] with y hy
    have hn : ∀ z ∈ W x hx, W x hx ∩ (S \ P) ∈ 𝓝[S \ P] z := fun z hz =>
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds ((hWo x hx).mem_nhds hz)) self_mem_nhdsWithin
    filter_upwards [prod_mem_prod (hn x (hxW x hx)) (hn y hy)] with z hz
    exact hW x hx _ hz.1 _ hz.2
  · intro x y z hx hy hz hxy hyz
    have : (𝓝[S \ P] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl y hy)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hxy
    obtain ⟨B', hB', C, hC, hBC⟩ := mem_prod_iff.1 hyz
    obtain ⟨b, hb, hb'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hB hB')
    filter_upwards [prod_mem_prod hA hC] with c hc
    obtain ⟨t, ht, hat, hbt, htc⟩ := hAB (mk_mem_prod hc.1 hb)
    obtain ⟨t', ht', hbt', hct', htc'⟩ := hBC (mk_mem_prod hb' hc.2)
    exact ⟨t ∪ t', union_subset ht ht', .inl hat, .inr hct', htc.union b hbt hbt' htc'⟩
  · intro x y hx hy hxy
    exact (tendsto_snd.prodMk tendsto_fst).eventually hxy |>.mono
      fun c ⟨t, ht, h1, h2, h3⟩ => ⟨t, ht, h2, h1, h3⟩

/-! ### Bends -/

/-- The chart `ψ` misses `K` and bends `U` to `V`. -/
def IsBendChart (K U V : Set M.carrier) (ψ : OpenPartialHomeomorph M.carrier Space) : Prop :=
  ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier ∧ closedBall 0 128 ⊆ ψ.target ∧
    (∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)) ∧
    (∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)) ∧ Disjoint ψ.source K

end FloerAnalysis.MOV

end
