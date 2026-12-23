/-
The velocities with which curves branch off at a node.
-/
import Canon.Lemmas.BareCurves.CompactPrimitives
import Canon.Lemmas.BareCurves.Nodes

/-!
# Velocities at a node

The curves that branch off at a node begin to move by a field along the nodal curve, which is smooth
off the node and tangent to the threefold at the boundary.

## Main results

* `BareCurves.contMDiffAt_velocity_path`: the velocities of smooth families of moving points.
* `BareCurves.exists_threefoldDeriv_eq_velocity`: the velocities of points on the threefold.
* `BareCurves.Band.contMDiffAt_velocity`, `BareCurves.Band.exists_threefoldDeriv_eq_velocity`,
  `BareCurves.Hole.contMDiffAt_velocity`, `BareCurves.Hole.exists_threefoldDeriv_eq_velocity`: the
  velocities at the two nodes.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {G H N : Type} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold K ∞ N]

/-- The velocities of a smooth family of moving points are a smooth field. -/
theorem contMDiffAt_velocity_path {c : ℝ → N → X} {t : ℝ} {p : N}
    (hc : ContMDiffAt (𝓘(ℝ, ℝ).prod K) 𝓘(ℝ, E) ∞ (fun q : ℝ × N => c q.1 q.2) (t, p)) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q =>
      (⟨c t q, velocity E (fun s => c s q) t⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
  have h1 : ContMDiffAt K 𝓘(ℝ, E) ∞ (c t) p :=
    hc.comp p (contMDiffAt_const.prodMk contMDiffAt_id)
  have h2 : ContMDiffAt (K.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (Function.uncurry fun (q : N) (s : ℝ) => c s q)
      (p, t) := hc.comp (p, t) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have : IsManifold K 1 N := .of_le (n := ∞) (by simp)
  have h3 := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (J := K) (m := ∞) (n := ∞)
    (fun (q : N) (s : ℝ) => c s q) (fun _ => t) h2 contMDiffAt_const (by simp)
  refine Bundle.contMDiffAt_totalSpace.2 ⟨h1, ?_⟩
  have h4 := h3.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.preimage_mem_nhds (chart_source_mem_nhds E (c t p))] with q hq
  have h5 := inTangentCoordinates_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (fun _ : N => t)
    (fun q => c t q) (fun q => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => c s q) t) (x₀ := p) (x := q)
    (mem_chart_source _ _) hq
  have h6 := (tangentBundleCore 𝓘(ℝ, ℝ) ℝ).coordChange_self (achart ℝ t) t (mem_chart_source _ t)
    (1 : ℝ)
  exact (congrArg (fun v => (tangentBundleCore 𝓘(ℝ, E) X).coordChange (achart E (c t q))
    (achart E (c t p)) (c t q) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => c s q) t v)) h6.symm).trans
      (congrArg (fun L : ℝ →L[ℝ] E => L 1) h5).symm

/-- A point that moves on the threefold after the time `t` leaves in a direction tangent to it. -/
theorem exists_threefoldDeriv_eq_velocity {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {c : ℝ → X} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t) (h : ∀ᶠ s in 𝓝[>] t, c s ∈ range i) {m : M}
    (hm : i m = c t) : ∃ v, threefoldDeriv i m v = velocity E c t := by
  obtain ⟨U, p, N, hU, hN, hmN, hiN, hp, hpi⟩ :=
    exists_leftInverse_nhds (hi.isImmersion.isImmersionAt m)
  obtain ⟨V, hV, hVN⟩ : N ∈ comap i (𝓝 (i m)) :=
    hi.isEmbedding.isInducing.nhds_eq_comap m ▸ hN.mem_nhds hmN
  have h0 : i (p (c t)) = c t := by rw [← hm, hpi m hmN]
  have h1 : c =ᶠ[𝓝[≥] t] i ∘ p ∘ c := by
    rw [← Ioi_insert, nhdsWithin_insert]
    refine ⟨h0.symm, ?_⟩
    filter_upwards [h, nhdsWithin_le_nhds (hc.continuousAt (hm ▸ hV))] with s hs hsV
    obtain ⟨m', hm'⟩ := hs
    have h2 : m' ∈ N := hVN (show i m' ∈ V from hm' ▸ hsV)
    simp only [Function.comp_apply, ← hm', hpi m' h2]
  have h2 : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) p (c t) :=
    (hp.contMDiffAt (hU.mem_nhds (hm ▸ hiN hmN))).mdifferentiableAt (by simp)
  have h3 := ((hi.contMDiff.mdifferentiable (by simp) (p (c t))).hasMFDerivAt.comp t
    (h2.hasMFDerivAt.comp t hc.hasMFDerivAt)).hasMFDerivWithinAt (s := Ici t)
  obtain rfl : p (c t) = m := hi.isEmbedding.injective (h0.trans hm.symm)
  exact ⟨_, congrArg (fun L : ℝ →L[ℝ] E => L 1)
    ((uniqueDiffOn_Ici t t self_mem_Ici).uniqueMDiffWithinAt.eq
      (h3.congr_of_eventuallyEq h1 h0.symm) hc.hasMFDerivAt.hasMFDerivWithinAt)⟩

variable {M : Type} {i : M → X} {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}

/-- The curves with a band begin to move by a smooth field off the node. -/
theorem Band.contMDiffAt_velocity (B : Band J' i t₀ u) {p : u.carrier} (hp : p ≠ B.left 0)
    (hp' : p ≠ B.right 0) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ (fun q =>
      (⟨u.toFun q, velocity E (fun r => B.path r q) 0⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
  have h := BareCurves.contMDiffAt_velocity_path (B.contMDiffAt_path p hp hp')
  rw [B.path_zero] at h
  exact h

/-- The boundary of the curves with a band begins to move on the threefold. -/
theorem Band.exists_threefoldDeriv_eq_velocity [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (B : Band J' i t₀ u)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {p : u.carrier} (hp : p ≠ B.left 0)
    (hp' : p ≠ B.right 0) {m : M} (hm : i m = u.toFun p) (hpb : p ∈ (𝓡∂ 2).boundary u.carrier) :
    ∃ v, threefoldDeriv i m v = velocity E (fun r => B.path r p) 0 := by
  have h (α : ℂ → u.carrier) (hα : IsEdgeDisc B.radius α) (hp : p ≠ α 0) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ halfDisc B.radius, B.radius * ‖a‖ ≤ r → p ≠ α a := by
    by_cases h : ∃ a ∈ halfDisc B.radius, p = α a
    · obtain ⟨a, ha, rfl⟩ := h
      have h1 : 0 < B.radius * ‖a‖ := mul_pos B.radius_pos (norm_pos_iff.2 fun h => hp (h ▸ rfl))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h1)] with r hr b hb hbr hab
      have h2 := congrArg Subtype.val (hα.isOpenEmbedding.injective (a₁ := ⟨a, ha⟩)
        (a₂ := ⟨b, hb⟩) hab)
      obtain rfl : a = b := h2
      exact (hbr.trans_lt hr).false
    · exact .of_forall fun r a ha _ hpa => h ⟨a, ha, hpa⟩
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r => B.path r p) 0 :=
    (B.contMDiffAt_path p hp hp').comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
  refine BareCurves.exists_threefoldDeriv_eq_velocity hi (hc.mdifferentiableAt (by simp)) ?_
    (hm.trans (congrFun B.path_zero p).symm)
  filter_upwards [h _ B.isEdgeDisc_left hp, h _ B.isEdgeDisc_right hp',
    Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)] with r h1 h2 hr
  have h3 : p ∈ offDiscs B.radius r B.left B.right := fun a ha har => ⟨h1 a ha har, h2 a ha har⟩
  rw [← B.curve_map r hr p h3]
  exact (B.curve r).mapsTo_boundary ((B.map_mem_boundary_iff r hr p h3).2 hpb)

/-- The curves with a hole begin to move by a smooth field off the node. -/
theorem Hole.contMDiffAt_velocity (B : Hole J' i t₀ u) {p : u.carrier} (hp : p ≠ B.disc 0) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ (fun q =>
      (⟨u.toFun q, velocity E (fun r => B.path r q) 0⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
  have h := BareCurves.contMDiffAt_velocity_path (B.contMDiffAt_path p hp)
  rw [B.path_zero] at h
  exact h

/-- The boundary of the curves with a hole begins to move on the threefold. -/
theorem Hole.exists_threefoldDeriv_eq_velocity [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (B : Hole J' i t₀ u)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {p : u.carrier} {m : M} (hm : i m = u.toFun p)
    (hpb : p ∈ (𝓡∂ 2).boundary u.carrier) :
    ∃ v, threefoldDeriv i m v = velocity E (fun r => B.path r p) 0 := by
  have h {r : ℝ} (hr : r ∈ Ioo 0 (B.radius ^ 2)) : p ∉ B.disc '' {a | ‖a‖ ^ 2 < r} := by
    rintro ⟨a, ha, rfl⟩
    have h1 := B.disc_mem_interior a (mem_ball_zero_iff.2
      (lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (ha.trans hr.2)))
    exact (ModelWithCorners.disjoint_interior_boundary.ne_of_mem h1 hpb) rfl
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r => B.path r p) 0 :=
    (B.contMDiffAt_path p fun h0 => h (r := B.radius ^ 2 / 2) (by simp [B.radius_pos])
      ⟨0, by simp [B.radius_pos], h0.symm⟩).comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
  refine BareCurves.exists_threefoldDeriv_eq_velocity hi (hc.mdifferentiableAt (by simp)) ?_
    (hm.trans (congrFun B.path_zero p).symm)
  filter_upwards [Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)] with r hr
  rw [← B.curve_map r hr p (h hr)]
  exact (B.curve r).mapsTo_boundary ((B.map_mem_boundary_iff r hr p (h hr)).2 (.inl hpb))

end BareCurves
