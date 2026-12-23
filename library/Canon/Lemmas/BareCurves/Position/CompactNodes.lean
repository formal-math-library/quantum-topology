/-
The nodes of the curves near a curve without defects are in a compact set of configurations.
-/
import Canon.Lemmas.BareCurves.Position.Near
import Canon.Lemmas.Manifold.BoundaryTangentFlow

/-!
# Nodes near a given curve

A curve `u` without defects has finitely many nodes.  Each curve near `u` has at most one node near
each of them, which is on the boundary if the node of `u` is, and no other nodes.

## Main results

* `BareCurves.exists_range_eq_nodes`: the nodes are near those of the given curve.
* `BareCurves.exists_isCompact_nodes`: the nodes are in a compact set of configurations.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open NearMaps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

variable {J₀ : EndoField E X} {u : S → X}
  (hu : IsMapFamily (fun _ : Fin 0 → ℝ => J₀) i univ fun _ => u)

include hu

/-- Near a double point on the boundary with two tangents, the curves near `u` have at most one. -/
private theorem eventually_eq_of_linearIndependent {p q : S} (hpq : u p = u q)
    (h : LinearIndependent ℝ ![edgeDeriv E u p, edgeDeriv E u q]) :
    ∀ᶠ r in nearMaps E i u ×ˢ (𝓝 (p, p) ×ˢ 𝓝 (q, q)), r.2.1.1 ∈ (𝓡∂ 2).boundary S →
      r.2.1.2 ∈ (𝓡∂ 2).boundary S → r.2.2.1 ∈ (𝓡∂ 2).boundary S →
        r.2.2.2 ∈ (𝓡∂ 2).boundary S → r.1.1 r.2.1.1 = r.1.1 r.2.2.1 →
          r.1.1 r.2.1.2 = r.1.1 r.2.2.2 → r.2.1.1 = r.2.1.2 := by
  obtain ⟨g, hg, hg'⟩ := exists_contMDiff_mfderiv_eq_id (E' := E) (u p)
  have hgd := hg.mdifferentiable (n := ∞) (by simp)
  have hud := (hu.contMDiff (mem_univ 0)).mdifferentiable (n := ∞) (by simp)
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (g ∘ u) p = mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p := by
    rw [mfderiv_comp p (hgd _) (hud p), hg']
    rfl
  have h2 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (g ∘ u) q = mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u q := by
    rw [mfderiv_comp q (hgd _) (hud q), ← hpq, hg']
    rfl
  let T : ℝ × ℝ →ₗ[ℝ] E := (LinearMap.fst ℝ ℝ ℝ).smulRight (edgeDeriv E u p) -
    (LinearMap.snd ℝ ℝ ℝ).smulRight (edgeDeriv E u q)
  have h3 : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => by
    replace hx : x.1 • edgeDeriv E u p - x.2 • edgeDeriv E u q = 0 := hx
    rw [sub_eq_add_neg, ← neg_smul] at hx
    obtain ⟨h4, h5⟩ := LinearIndependent.pair_iff.1 h _ _ hx
    exact Prod.ext h4 (neg_eq_zero.1 h5)
  obtain ⟨c, hc, hc'⟩ := LinearMap.exists_antilipschitzWith T h3
  have hc0 : (0 : ℝ) < c := hc
  have h4 := (tendsC1_nearMaps hu).comp (hg.of_le (by simp))
    (fun v => v.2.1.mdifferentiable (by simp)) hud
  have h5 (p : S) := h4.eventually_norm_sub_le (fun v => hgd.comp (v.2.1.mdifferentiable (by simp)))
    (mem_univ p) (ε := (4 * c : ℝ)⁻¹) (by positivity)
  have h6 (p : S) := (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p)
  have h7 {p x y : S} (hx : x ∈ (extChartAt (𝓡∂ 2) p).source)
      (hy : y ∈ (extChartAt (𝓡∂ 2) p).source) (hxS : x ∈ (𝓡∂ 2).boundary S)
      (hyS : y ∈ (𝓡∂ 2).boundary S) : ∃ s : ℝ, extChartAt (𝓡∂ 2) p x - extChartAt (𝓡∂ 2) p y =
        s • EuclideanSpace.single 1 (1 : ℝ) := by
    refine ⟨(extChartAt (𝓡∂ 2) p x - extChartAt (𝓡∂ 2) p y) 1, ?_⟩
    have h8 := (isBoundaryPoint_iff_extChartAt_apply_zero hx).1 hxS
    have h9 := (isBoundaryPoint_iff_extChartAt_apply_zero hy).1 hyS
    ext j
    fin_cases j
    · simpa using sub_eq_zero.2 (h8.trans h9.symm)
    · simp
  filter_upwards [(tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)).eventually (h5 p),
    (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)).eventually (h5 q),
    (tendsto_fst.comp tendsto_snd).eventually (prod_mem_nhds (h6 p) (h6 p)),
    (tendsto_snd.comp tendsto_snd).eventually (prod_mem_nhds (h6 q) (h6 q))] with
    ⟨v, ⟨x, x'⟩, y, y'⟩ h8 h9 ⟨hx, hx'⟩ ⟨hy, hy'⟩ hxS hxS' hyS hyS' hxy hxy'
  obtain ⟨s, hs⟩ := h7 hx hx' hxS hxS'
  obtain ⟨t, ht⟩ := h7 hy hy' hyS hyS'
  have h10 {z : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (h : z = s • EuclideanSpace.single 1 (1 : ℝ)) :
      ‖z‖ = |s| := by
    rw [h, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have h11 {p : S} {z : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
      (h : z = s • EuclideanSpace.single 1 (1 : ℝ)) :
      curveDeriv (E := E) u p z = s • edgeDeriv E u p :=
    (congrArg (curveDeriv u p) h).trans (map_smul _ _ _)
  replace h8 : ‖g (v.1 x) - g (v.1 x') - s • edgeDeriv E u p‖ ≤ (4 * c : ℝ)⁻¹ * |s| := by
    rw [← h10 hs, ← h11 hs, curveDeriv, ← h1]
    exact h8
  replace h9 : ‖g (v.1 y) - g (v.1 y') - t • edgeDeriv E u q‖ ≤ (4 * c : ℝ)⁻¹ * |t| := by
    rw [← h10 ht, ← h11 ht, curveDeriv, ← h2]
    exact h9
  have h12 : ‖T (s, t)‖ ≤ (4 * c : ℝ)⁻¹ * |t| + (4 * c : ℝ)⁻¹ * |s| := by
    refine (congrArg norm ?_).trans_le ((norm_sub_le _ _).trans (add_le_add h9 h8))
    rw [hxy, hxy']
    exact (sub_sub_sub_cancel_left _ _ _).symm
  have h13 := hc'.le_mul_dist (s, t) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h13
  replace h13 := h13.trans (mul_le_mul_of_nonneg_left h12 hc0.le)
  rw [← mul_add, mul_inv, ← mul_assoc, mul_left_comm, mul_inv_cancel₀ hc0.ne'] at h13
  have h14 := norm_fst_le (s, t)
  have h15 := norm_snd_le (s, t)
  rw [Real.norm_eq_abs] at h14 h15
  have h16 : s = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg t]) (abs_nonneg s))
  rw [h16, zero_smul, sub_eq_zero] at hs
  exact (extChartAt (𝓡∂ 2) p).injOn hx hx' hs

variable [CompactSpace S]

/-- Near each point the curves near `u` have at most one node, and only if `u` has a node there. -/
private theorem eventually_eq_of_mem_nodes (hk : ∀ k, defects (E := E) i u k = ∅) (p : S) :
    ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, p), r.2.1 ∈ nodes i r.1.1 → r.2.2 ∈ nodes i r.1.1 →
      r.2.1 = r.2.2 ∧ p ∈ nodes i u ∧ (r.2.1 ∈ (𝓡∂ 2).boundary S ↔ p ∈ (𝓡∂ 2).boundary S) := by
  have h0 (k Q) : Q ∉ defects (E := E) i u k := (hk k).symm ▸ notMem_empty Q
  have h1 (p) : curveDeriv (E := E) u p ≠ 0 := fun h => h0 1 {p} ⟨p, rfl, h⟩
  have hf : Tendsto (fun r : EdgedMaps E S i × S × S => (r.1, r.2.1)) (nearMaps E i u ×ˢ 𝓝 (p, p))
      (nearMaps E i u ×ˢ 𝓝 p) := tendsto_id.prodMap (continuous_fst.tendsto (p, p))
  have hs : Tendsto (fun r : EdgedMaps E S i × S × S => (r.1, r.2.2)) (nearMaps E i u ×ˢ 𝓝 (p, p))
      (nearMaps E i u ×ˢ 𝓝 p) := tendsto_id.prodMap (continuous_snd.tendsto (p, p))
  by_cases hp : p ∈ (𝓡∂ 2).boundary S
  · have h2 : ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, p), ∀ t : S × S, r.1.1 r.2.1 = r.1.1 t.1 →
        r.2.1 ≠ t.1 → r.1.1 r.2.2 = r.1.1 t.2 → r.2.2 ≠ t.2 → r.2.1 = r.2.2 ∧ p ∈ nodes i u ∧
          r.2.1 ∈ (𝓡∂ 2).boundary S := by
      refine eventually_forall_of_nhds fun t => tendsto_prodAssoc.eventually
        (p := fun r : EdgedMaps E S i × (S × S) × S × S =>
        r.1.1 r.2.1.1 = r.1.1 r.2.2.1 → r.2.1.1 ≠ r.2.2.1 → r.1.1 r.2.1.2 = r.1.1 r.2.2.2 →
          r.2.1.2 ≠ r.2.2.2 → r.2.1.1 = r.2.1.2 ∧ p ∈ nodes i u ∧ r.2.1.1 ∈ (𝓡∂ 2).boundary S) ?_
      obtain ⟨q, q'⟩ := t
      have h3 := (tendsto_id.prodMap ((continuous_fst.tendsto (p, p)).prodMap
        (continuous_fst.tendsto (q, q')))).eventually (by
          have := eventually_mem_boundary_of_ne hu (fun j _ => hk j) hp q
          rwa [nhds_prod_eq] at this)
      have h4 := (tendsto_id.prodMap ((continuous_snd.tendsto (p, p)).prodMap
        (continuous_snd.tendsto (q, q')))).eventually (by
          have := eventually_mem_boundary_of_ne hu (fun j _ => hk j) hp q'
          rwa [nhds_prod_eq] at this)
      by_cases h5 : q = q' ∧ q ∈ (𝓡∂ 2).boundary S ∧ p ≠ q ∧ u p = u q
      · obtain ⟨rfl, hq, hpq, h⟩ := h5
        filter_upwards [h3, h4, eventually_eq_of_linearIndependent hu h (by_contra fun hl =>
          h0 2 {p, q} ⟨p, hp, q, hq, rfl, hpq, h, hl⟩)] with r h3 h4 h5 h6 h7 h8 h9
        obtain ⟨⟨⟨h10, h11⟩, -⟩, ⟨h12, h13⟩, -⟩ := And.intro (h3 h6 h7) (h4 h8 h9)
        exact ⟨h5 h10 h12 h11 h13 h6 h8, .inl ⟨q, hpq.symm, h.symm⟩, h10⟩
      · filter_upwards [h3, h4] with r h3 h4 h6 h7 h8 h9
        obtain ⟨⟨-, hq, hpq, h⟩, -, hq', hpq', h'⟩ := And.intro (h3 h6 h7) (h4 h8 h9)
        have hqq : q ≠ q' := fun h => h5 ⟨h, hq, hpq, ‹_›⟩
        refine (h0 5 (range ![p, q, q']) ⟨![p, q, q'], ?_, ?_, rfl, ?_⟩).elim
        · intro i j h
          fin_cases i <;> fin_cases j <;> simp_all
        · rintro _ ⟨j, rfl⟩
          fin_cases j <;> assumption
        · intro j
          fin_cases j
          exacts [rfl, h.symm, h'.symm]
    have h3 := eventually_mem_boundary hu hp (h1 p)
    filter_upwards [h2, hf.eventually h3, hs.eventually h3] with r h2 h3 h4 h5 h6
    have h7 {x : S} (h : r.1.1 x ∈ range i → x ∈ (𝓡∂ 2).boundary S) (hx : x ∈ nodes i r.1.1) :
        ∃ y, r.1.1 x = r.1.1 y ∧ x ≠ y := by
      rcases hx with ⟨y, hy, hxy⟩ | ⟨hx, hxi⟩
      · exact ⟨y, hxy.symm, hy.symm⟩
      · exact (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (h hxi)).elim
    obtain ⟨y, hy, hy'⟩ := h7 h3 h5
    obtain ⟨z, hz, hz'⟩ := h7 h4 h6
    obtain ⟨h8, h9, h10⟩ := h2 (y, z) hy hy' hz hz'
    exact ⟨h8, h9, iff_of_true h10 hp⟩
  · have hpi : p ∈ (𝓡∂ 2).interior S := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 hp
    have h2 : ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 p, ∀ q, r.1.1 r.2 = r.1.1 q → r.2 = q := by
      refine eventually_forall_of_nhds fun q => ?_
      have h3 : Tendsto (fun t : (EdgedMaps E S i × S) × S => (t.1.1, t.1.2, t.2))
          ((nearMaps E i u ×ˢ 𝓝 p) ×ˢ 𝓝 q) (nearMaps E i u ×ˢ 𝓝 (p, q)) := by
        rw [nhds_prod_eq]
        exact tendsto_prodAssoc
      rcases eq_or_ne p q with rfl | hpq
      · exact h3.eventually (eventually_eq_of_eq hu (h1 p))
      · have h4 : u p ≠ u q := fun h => by
          by_cases hq : q ∈ (𝓡∂ 2).boundary S
          · exact h0 3 {p, q} ⟨p, hpi, q, hq, rfl, h⟩
          · exact h0 4 {p, q} ⟨p, hpi, q, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q).2 hq,
              rfl, h, fun h => (hpq h).elim⟩
        exact (h3.eventually (eventually_ne hu h4)).mono fun t h h' => (h h').elim
    filter_upwards [hf.eventually h2, hs.eventually h2, eventually_eq_of_mem_range hu (p := p)
      fun m hm b hb h => h0 4 {p} ⟨p, hpi, p, hpi, (pair_eq_singleton p).symm, rfl,
        fun _ => ⟨m, hm, b, hb, h⟩⟩, hf.eventually (tendsto_snd.eventually
          ((ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl.mem_nhds hp))] with
      r h3 h4 h5 h6 hx hy
    have h7 {x : S} (h : ∀ q, r.1.1 x = r.1.1 q → x = q) (hx : x ∈ nodes i r.1.1) :
        r.1.1 x ∈ range i := by
      rcases hx with ⟨y, hy, hxy⟩ | ⟨_, hx⟩
      · exact (hy (h y hxy.symm).symm).elim
      · exact hx
    obtain ⟨h8, h9⟩ := h5 (h7 h3 hx) (h7 h4 hy)
    exact ⟨h9, .inr ⟨hpi, h8⟩, iff_of_false h6 hp⟩

/-- **The nodes of the curves near `u`**, if `u` has no defects: each of them is near a node `e l`
of `u`, at most one near each, and it is on the boundary if `e l` is. -/
theorem exists_range_eq_nodes (hk : ∀ k, defects (E := E) i u k = ∅) :
    ∃ (m : ℕ) (e : Fin m → S), Injective e ∧ range e = nodes i u ∧ ∀ O ∈ 𝓝 e,
      ∀ᶠ v in nearMaps E i u, ∃ P ∈ O,
        (∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ e l ∈ (𝓡∂ 2).boundary S) ∧ nodes i v.1 ⊆ range P := by
  have h1 (p) := eventually_eq_of_mem_nodes hu hk p
  have h2 : (nodes i u).Finite := by
    by_contra h
    obtain ⟨p, -, hp⟩ := (show (nodes i u).Infinite from h).exists_accPt_of_subset_isCompact
      isCompact_univ (subset_univ _)
    have h3 : ∀ᶠ r in 𝓝 (p, p), r.1 ∈ nodes i u → r.2 ∈ nodes i u → r.1 = r.2 ∧ p ∈ nodes i u :=
      (hu.eventually_of_nearMaps (mem_univ 0) (P := fun v => ∀ᶠ r in 𝓝 (p, p), r.1 ∈ nodes i v →
        r.2 ∈ nodes i v → r.1 = r.2 ∧ p ∈ nodes i u) ((h1 p).curry.mono fun v hv => hv.mono
          fun r hr h h' => (hr h h').imp_right And.left)).self_of_nhds
    obtain ⟨y, ⟨hyp, hy⟩, h4, h5⟩ := ((accPt_iff_frequently.1 hp).and_eventually
      (((continuous_id.prodMk continuous_id).tendsto p |>.eventually h3).and
        ((continuous_id.prodMk continuous_const).tendsto p |>.eventually h3))).exists
    exact hyp (h5 hy (h4 hy hy).2).1
  have := h2.to_subtype
  let e := (Finite.equivFin (nodes i u)).symm
  refine ⟨_, fun l => e l, Subtype.val_injective.comp e.injective,
    (e.surjective.range_comp Subtype.val).trans Subtype.range_coe, fun O hO => ?_⟩
  rw [nhds_pi, mem_pi'] at hO
  obtain ⟨I, O', hO', hOO⟩ := hO
  have h3 (l) : ∃ N ∈ 𝓝 (e l : S), ∀ᶠ v in nearMaps E i u, ∀ a ∈ N, a ∈ nodes i v.1 → (a ∈ O' l ∧
      (a ∈ (𝓡∂ 2).boundary S ↔ (e l : S) ∈ (𝓡∂ 2).boundary S)) ∧
        ∀ b ∈ N, b ∈ nodes i v.1 → b = a := by
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_prod_iff.1 (h1 (e l))
    rw [nhds_prod_eq] at hW
    obtain ⟨N, hN, hNW⟩ := mem_prod_self_iff.1 hW
    refine ⟨O' l ∩ N, inter_mem (hO' l) hN, mem_of_superset hU fun v hv a ha han =>
      ⟨⟨ha.1, ?_⟩, fun b hb hbn => ?_⟩⟩
    · exact (hUW (mk_mem_prod hv (hNW (mk_mem_prod ha.2 ha.2))) han han).2.2
    · exact (hUW (mk_mem_prod hv (hNW (mk_mem_prod hb.2 ha.2))) hbn han).1
  choose N hN h3 using h3
  have h4 : ∀ᶠ v in nearMaps E i u, ∀ a, a ∈ nodes i v.1 → ∃ l, a ∈ N l := by
    refine eventually_forall_of_nhds fun p => ?_
    by_cases hp : p ∈ nodes i u
    · obtain ⟨l, hl⟩ := e.surjective ⟨p, hp⟩
      have h5 : N l ∈ 𝓝 p := (show (e l : S) = p from congrArg Subtype.val hl) ▸ hN l
      exact (tendsto_snd.eventually h5).mono fun q hq _ => ⟨l, hq⟩
    · exact ((tendsto_id.prodMap ((continuous_id.prodMk continuous_id).tendsto p)).eventually
        (h1 p)).mono fun q hq h => (hp (hq h h).2.1).elim
  filter_upwards [h4, eventually_all.2 h3] with v h4 h5
  have h6 (l) : ∃ a ∈ O' l, (a ∈ (𝓡∂ 2).boundary S ↔ (e l : S) ∈ (𝓡∂ 2).boundary S) ∧
      ∀ b ∈ N l, b ∈ nodes i v.1 → b = a := by
    by_cases h7 : ∃ b ∈ N l, b ∈ nodes i v.1
    · obtain ⟨b, hb, hbn⟩ := h7
      exact ⟨b, (h5 l b hb hbn).1.1, (h5 l b hb hbn).1.2, (h5 l b hb hbn).2⟩
    · exact ⟨e l, mem_of_mem_nhds (hO' l), Iff.rfl, fun b hb hbn => (h7 ⟨b, hb, hbn⟩).elim⟩
  choose P hP hPS hP' using h6
  refine ⟨P, hOO fun l _ => hP l, hPS, fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := h4 a ha
  exact ⟨l, (hP' l a hl ha).symm⟩

/-- **The nodes of the curves near `u`** are in a compact set of configurations, if `u` has no
defects.  `B` tells which points are on the boundary. -/
theorem exists_isCompact_nodes (hk : ∀ k, defects (E := E) i u k = ∅) :
    ∃ (m : ℕ) (B : Set (Fin m)) (T : Set (Fin m → S)), IsCompact T ∧
      (∀ P ∈ T, Injective P ∧ ∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ l ∈ B) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (J : V → EndoField E X) (U : Set V) (w : V → S → X), IsMapFamily J i U w →
        ∀ z₀ ∈ U, w z₀ = u → ∀ᶠ z in 𝓝 z₀, ∃ P ∈ T, nodes i (w z) ⊆ range P := by
  obtain ⟨m, e, he, -, h⟩ := exists_range_eq_nodes hu hk
  have hS : IsClosed ((𝓡∂ 2).boundary S) := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have h1 : ∀ᶠ P in 𝓝 e, Injective P ∧ ∀ l, P l ∈ (𝓡∂ 2).boundary S → e l ∈ (𝓡∂ 2).boundary S := by
    filter_upwards [eventually_all.2 fun l => eventually_all.2 fun l' =>
        eventually_imp_distrib_left.2 fun h : l ≠ l' =>
          (((continuous_apply l).prodMk (continuous_apply l')).tendsto e).eventually
            (isClosed_diagonal.isOpen_compl.mem_nhds (he.ne h)),
      eventually_all.2 fun l => eventually_imp_distrib_left.2 fun h : e l ∉ (𝓡∂ 2).boundary S =>
        ((continuous_apply l).tendsto e).eventually (hS.isOpen_compl.mem_nhds h)] with P h1 h2
    exact ⟨fun l l' h => by_contra fun hl => h1 l l' hl h, fun l hl => by_contra fun h => h2 l h hl⟩
  obtain ⟨K, hK, hK1, hKc⟩ := local_compact_nhds h1
  refine ⟨m, {l | e l ∈ (𝓡∂ 2).boundary S}, K ∩ {P | ∀ l, e l ∈ (𝓡∂ 2).boundary S →
    P l ∈ (𝓡∂ 2).boundary S}, hKc.inter_right ?_, fun P hP => ⟨(hK1 hP.1).1, fun l =>
      ⟨(hK1 hP.1).2 l, hP.2 l⟩⟩, fun V _ _ _ J U w hw z₀ hz hwz => ?_⟩
  · simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => hS.preimage (continuous_apply l)
  · subst hwz
    refine hw.eventually_of_nearMaps hz (P := fun v => ∃ P ∈ _, nodes i v ⊆ range P)
      ((h K hK).mono fun v ⟨P, hP, hPS, hv⟩ => ⟨P, ⟨hP, fun l => (hPS l).2⟩, hv⟩)

end BareCurves
