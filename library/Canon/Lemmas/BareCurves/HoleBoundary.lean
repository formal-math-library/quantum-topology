/-
The boundary of the curves with a hole.
-/
import Canon.Lemmas.BareCurves.BoundaryFamilies
import Canon.Lemmas.BareCurves.HoleCircle
import Canon.Lemmas.BareCurves.NodeFamilies

/-!
# The boundary of a curve with a hole

The boundary of a curve with a hole is made of the old boundary, which moves a little, and of a
small circle.

## Main results

* `BareCurves.linearIndependent_nodeCircle`, `BareCurves.image_nodeCircle`: the framed points of a
  circle, in other coordinates.
* `BareCurves.Hole.isLinkFamily`: the old boundary is a family of closed curves.
* `BareCurves.Hole.boundaryPoints_curve`: the framed points of the boundary.
-/

open Filter Homfly Manifold Metric Set SkeinCount Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Circle

/-- The velocity of the circle at a node. -/
private theorem hasDerivAt_circle (e : ℤˣ) (ρ t : ℝ) :
    HasDerivAt (fun t => (!₂[ρ * Real.cos t, ρ * Real.sin (e * t), 0] : R3))
      !₂[ρ * -Real.sin t, ρ * (e * Real.cos t), 0] t := by
  refine Knot.hasDerivAt_euclidean_iff.2 fun k => ?_
  fin_cases k
  · exact (Real.hasDerivAt_cos t).const_mul ρ
  · refine (((Real.hasDerivAt_sin (e * t)).comp t ((hasDerivAt_id t).const_mul _)).const_mul
      ρ).congr_deriv ?_
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  · exact hasDerivAt_const t 0

/-- The circle at a node is framed. -/
theorem linearIndependent_nodeCircle {e : ℤˣ} {ρ : ℝ} (hρ : ρ ∈ Ioo 0 8) {q : R3 × R3 × R3}
    (hq : q ∈ nodeCircle e ρ) : q.1 ∈ nodeCube ∧ LinearIndependent ℝ ![q.2.1, q.2.2] := by
  constructor
  · obtain ⟨t, -, -, -, -, -, -, rfl⟩ := hq
    have h (x : ℝ) (hx : |x| ≤ 1) : |ρ * x| < 8 := by
      rw [abs_mul, abs_of_pos hρ.1]
      nlinarith [hρ.1, hρ.2, abs_nonneg x]
    intro k
    fin_cases k
    exacts [h _ (Real.abs_cos_le_one _), h _ (Real.abs_sin_le_one _), by simp]
  · refine linearIndependent_of_mem_framedPointsOn (fun t _ => ?_) hq
    rw [(hasDerivAt_circle e ρ t).deriv, LinearIndependent.pair_iff]
    intro x y hxy
    have h0 := congrArg (fun p : R3 => p 0) hxy
    have h1 := congrArg (fun p : R3 => p 1) hxy
    have h2 := congrArg (fun p : R3 => p 2) hxy
    simp [vertical, hρ.1.ne'] at h0 h1 h2
    refine ⟨?_, h2⟩
    rcases h0 with h0 | h0
    · exact h0
    · refine h1.resolve_right fun h1 => ?_
      simpa [h0, h1] using Real.sin_sq_add_cos_sq t

/-- The circle at a node in other coordinates. -/
theorem image_nodeCircle {Θ V : ℝ × R3 → R3} {r δ : ℝ} (hδ : 0 < δ)
    (hΘV : ∀ r p, Θ (r, p) = Θ (r, !₂[p 0, p 1, 0]) + p 2 • V (r, Θ (r, !₂[p 0, p 1, 0])))
    (hΘ : ∀ p ∈ nodeCube, DifferentiableAt ℝ (fun p => Θ (r, δ • p)) p) {e : ℤˣ} {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 8) {c : ℝ → R3}
    (hc : ∀ t, c t = Θ (r, δ • !₂[ρ * Real.cos t, ρ * Real.sin (e * t), 0])) :
    Differentiable ℝ c ∧ pushPoints (fun p => Θ (r, δ • p)) '' nodeCircle e ρ =
      framedPointsOn c (fun t => V (r, c t)) univ := by
  have h0 (t : ℝ) : (!₂[ρ * Real.cos t, ρ * Real.sin (e * t), 0] : R3) ∈ nodeCube :=
    (linearIndependent_nodeCircle hρ ⟨t, mem_univ t, 1, 1, 0, one_pos, one_pos, rfl⟩).1
  have hd (t : ℝ) : DifferentiableAt ℝ c t := by
    rw [show c = _ from funext hc]
    exact DifferentiableAt.comp (g := fun p => Θ (r, δ • p)) t (hΘ _ (h0 t))
      (hasDerivAt_circle e ρ t).differentiableAt
  refine ⟨hd, ?_⟩
  have key (t : ℝ) : pushPoints (fun p => Θ (r, δ • p)) '' framedPointsOn
      (fun t => !₂[ρ * Real.cos t, ρ * Real.sin (e * t), 0]) (fun _ => vertical) {t} =
        framedPointsOn c (fun t => V (r, c t)) {t} := by
    rw [image_framedPointsOn_singleton (hasDerivAt_circle e ρ t).differentiableAt (hΘ _ (h0 t))]
    refine framedPointsOn_singleton_eq (g := id) (c := δ) (.of_forall fun t => (hc t).symm) (hd t)
      differentiableAt_id (by simp) hδ ?_
    rw [fderiv_vertical_of_eq hΘV (hΘ _ (h0 t)), id, hc]
    refine congrArg (fun p => δ • V (r, Θ (r, p))) ?_
    ext k
    fin_cases k <;> simp
  ext q
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, -, hq⟩ := mem_framedPointsOn_iff.1 hq
    exact mem_framedPointsOn_iff.2 ⟨t, mem_univ t, key t ▸ ⟨q, hq, rfl⟩⟩
  · intro hq
    obtain ⟨t, -, h1⟩ := mem_framedPointsOn_iff.1 hq
    obtain ⟨q', h2, h3⟩ := (key t).symm ▸ h1
    exact ⟨q', mem_framedPointsOn_iff.2 ⟨t, mem_univ t, h2⟩, h3⟩

end Circle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {t₀ r : ℝ}

section Path

variable {J₀ : ℝ → EndoField E X} {M : Type} {i : M → X} {u : BareMap (range i)}
  (B : Hole J₀ i t₀ u)

/-- The disc of a hole does not meet the boundary. -/
theorem Hole.disc_notMem_boundary {a : ℂ} (ha : a ∈ ball 0 B.radius) :
    B.disc a ∉ (𝓡∂ 2).boundary u.carrier :=
  ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left (B.disc_mem_interior a ha)

/-- The surface without a closed disc is an open neighbourhood of its boundary. -/
theorem Hole.isOpen_compl_disc (hr : r < B.radius ^ 2) : IsOpen (B.disc '' {a | ‖a‖ ^ 2 ≤ r})ᶜ ∧
    (𝓡∂ 2).boundary u.carrier ⊆ (B.disc '' {a | ‖a‖ ^ 2 ≤ r})ᶜ ∧
      (B.disc '' {a | ‖a‖ ^ 2 ≤ r})ᶜ ⊆ (B.disc '' {a | ‖a‖ ^ 2 < r})ᶜ := by
  have h1 {a : ℂ} (ha : ‖a‖ ^ 2 ≤ r) : a ∈ ball 0 B.radius :=
    mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (ha.trans_lt hr))
  have h2 : IsCompact {a : ℂ | ‖a‖ ^ 2 ≤ r} := (isCompact_closedBall 0 B.radius).of_isClosed_subset
    (isClosed_le (continuous_norm.pow 2) continuous_const)
    fun a ha => ball_subset_closedBall (h1 ha)
  refine ⟨(h2.image_of_continuousOn (B.contMDiffOn_disc.continuousOn.mono fun a ha =>
    h1 ha)).isClosed.isOpen_compl, ?_, compl_subset_compl.2 (image_mono
      fun a (ha : ‖a‖ ^ 2 < r) => ha.le)⟩
  rintro _ hx ⟨a, ha, rfl⟩
  exact B.disc_notMem_boundary (h1 ha) hx

/-- At the old boundary the curves with a hole are smooth maps of the old surface. -/
theorem Hole.contMDiffAt_path_boundary (hr : r ∈ Ioo 0 (B.radius ^ 2)) {x : u.carrier}
    (hx : x ∈ (𝓡∂ 2).boundary u.carrier) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (B.path r) x ∧ B.path r x ∈ range i := by
  obtain ⟨h1, h2, h3⟩ := B.isOpen_compl_disc hr.2
  have h4 := h1.mem_nhds (h2 hx)
  refine ⟨((B.isClean r hr).1.contMDiffAt.comp x ((B.contMDiffOn_map r hr).contMDiffAt
    (mem_of_superset h4 h3))).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [h4] with y hy using (B.curve_map r hr y (h3 hy)).symm
  · rw [← B.curve_map r hr x (h3 (h2 hx))]
    exact (B.curve r).mapsTo_boundary ((B.map_mem_boundary_iff r hr x (h3 (h2 hx))).2 (.inl hx))

end Path

variable {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : SkeinCount.thickening F → X} {u : BareMap (range i)} (B : Hole J i t₀ u) {n : ℕ}
  {γ : Fin n → ℝ → u.carrier} (hγ : IsBoundaryLoops γ) {U : Set X} {κ : X → R3} (hU : IsOpen U)
  (hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, R3) ∞ κ U) (hκi : ∀ m, i m ∈ U → κ (i m) = m)

include hγ hU hκ hκi in
/-- The old boundary of the curves with a hole is a family of closed curves. -/
theorem Hole.isLinkFamily (C : ChainSystem part J i) (hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (huU : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ U) (η : R3) :
    IsLinkFamily (Ici 0) (fun r j s => κ (B.path r (γ j s)))
      fun r j s => C.direction (B.time r, η) (κ (B.path r (γ j s))) := by
  have hρ := pow_pos B.radius_pos 2
  refine C.isLinkFamily η hγ hU hκ hκi ?_ (fun x hx => ?_) (fun x hx => ?_) ?_
  · filter_upwards [ball_mem_nhds (0 : ℝ) hρ] with r hr using
      (B.contDiffOn_time.contDiffAt (isOpen_ball.mem_nhds hr)).continuousAt
  · exact B.contMDiffAt_path x fun h =>
      B.disc_notMem_boundary (mem_ball_self B.radius_pos) (h ▸ hx)
  · rw [B.path_zero]
    exact ⟨huU x hx, u.mapsTo_boundary hx⟩
  · filter_upwards [Iio_mem_nhds hρ] with r hr hr0 x hx
    rcases (mem_Ici.1 hr0).eq_or_lt with rfl | hr0
    · rw [B.path_zero]
      exact ⟨hus x, u.mapsTo_boundary hx⟩
    · exact B.contMDiffAt_path_boundary ⟨hr0, hr⟩ hx

variable [IsManifold 𝓘(ℝ, E) ∞ X] (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
  (hr : r ∈ Ioo 0 (B.radius ^ 2)) {c : ℝ → R3} (hc' : ∀ t, ∃ h, i ⟨c t, h⟩ =
    B.path r (B.disc ⟨√r * Real.cos t, √r * Real.sin (-t)⟩)) (V : R3 → R3)

include hi hr hc'

/-- The framed points of the new boundary of a curve with a hole. -/
theorem Hole.edgePoints_eq {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    edgePoints (E := E) i V (B.curve r).toFun
        (B.map r (B.disc ⟨√r * Real.cos t, √r * Real.sin (-t)⟩)) =
      framedPointsOn c (fun t => V (c t)) {t} := by
  obtain ⟨s, hs, h1⟩ := B.exists_mfderiv_circle hr (norm_sq_circle hr.1.le t)
  have h2 (t : ℝ) := B.chart_circle hr (norm_sq_circle hr.1.le t)
  obtain ⟨h0, him⟩ := hc' t
  rw [(h2 t).2.1] at him
  have hU := (h2 t).2.2.1
  generalize B.map r (B.disc ⟨√r * Real.cos t, √r * Real.sin (-t)⟩) = p at him hU h1 ⊢
  rw [← him] at hU h1
  have hD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart r) (i ⟨c t, h0⟩) :=
    B.isFlatChart.mdifferentiableAt hU
  have hI := hi.contMDiff.mdifferentiable (by simp) ⟨c t, h0⟩
  obtain ⟨m, hm, -, h3⟩ := exists_mfderiv_eq_velocity_of_eq (E := Fin 3 → ℂ)
    (i := fun m => B.chart r (i m)) (g := fun t => ![((2 * (√r * Real.cos t) : ℝ) : ℂ),
      ((2 * (√r * Real.sin (-t)) : ℝ) : ℂ), 0]) hc (fun m hm => by
        obtain rfl : m = ⟨c t, h0⟩ := Subtype.ext hm
        exact hD.comp _ hI) (.of_forall fun t => by
    obtain ⟨h, h3⟩ := hc' t
    exact ⟨h, by rw [h3, (h2 t).2.1, (h2 t).2.2.2]⟩)
  obtain rfl : m = ⟨c t, h0⟩ := Subtype.ext hm
  let D : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart r) (i ⟨c t, h0⟩)
  let T : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨c t, h0⟩
  let x : E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (B.curve r).toFun p (EuclideanSpace.single 1 (1 : ℝ))
  refine edgePoints_eq_of_mfderiv hi him rfl (div_pos two_pos hs)
    (B.isFlatChart.injective_mfderiv _ hU ?_) V
  have h4 : D (T (deriv c t)) = velocity (Fin 3 → ℂ) (fun t => ![((2 * (√r * Real.cos t) : ℝ) : ℂ),
      ((2 * (√r * Real.sin (-t)) : ℝ) : ℂ), 0]) t :=
    (DFunLike.congr_fun (mfderiv_comp _ hD hI) (deriv c t)).symm.trans h3
  have h5 : HasDerivAt (fun t => ![((2 * (√r * Real.cos t) : ℝ) : ℂ),
      ((2 * (√r * Real.sin (-t)) : ℝ) : ℂ), 0])
      ((2 : ℝ) • ![((√r * Real.sin (-t) : ℝ) : ℂ), -((√r * Real.cos t : ℝ) : ℂ), 0]) t := by
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · refine (((Real.hasDerivAt_cos t).const_mul √r).const_mul 2).ofReal_comp.congr_deriv ?_
      simp
    · refine ((((Real.hasDerivAt_sin (-t)).comp t (hasDerivAt_neg t)).const_mul √r).const_mul
        2).ofReal_comp.congr_deriv ?_
      simp
    · refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_
      simp
  show D (T (deriv c t)) = D ((2 / s) • x)
  rw [h4, map_smul, show D x = _ from h1, smul_smul, div_mul_cancel₀ _ hs.ne']
  exact (DFunLike.congr_fun (mfderiv_eq_fderiv.trans h5.hasFDerivAt.fderiv) (1 : ℝ)).trans
    (one_smul ℝ _)

include hγ hU hκ hκi in
/-- **The framed points of the boundary** of a curve with a hole. -/
theorem Hole.boundaryPoints_curve (hrU : ∀ j s, B.path r (γ j s) ∈ U) (hc : Differentiable ℝ c) :
    boundaryPoints (E := E) i (fun m => V m) (B.curve r).toFun =
      (⋃ j, framedPointsOn (fun s => κ (B.path r (γ j s)))
        (fun s => V (κ (B.path r (γ j s)))) univ) ∪ framedPointsOn c (fun t => V (c t)) univ := by
  obtain ⟨hK, hbK, hsub⟩ := B.isOpen_compl_disc hr.2
  have hγb (j : Fin n) (s : ℝ) : γ j s ∈ (𝓡∂ 2).boundary u.carrier := ((hγ.1 j).2 s).2.1
  have hbd (j : Fin n) (s : ℝ) : B.map r (γ j s) ∈ (𝓡∂ 2).boundary (B.curve r).carrier :=
    (B.map_mem_boundary_iff r hr _ (hsub (hbK (hγb j s)))).2 (.inl (hγb j s))
  have key (j : Fin n) (s : ℝ) : edgePoints (E := E) i V (B.curve r).toFun (B.map r (γ j s)) =
      framedPointsOn (fun s => κ (B.path r (γ j s))) (fun s => V (κ (B.path r (γ j s)))) {s} := by
    refine BareCurves.edgePoints_eq hi hγ hK (hbK (hγb j s)) ((B.contMDiffOn_map r hr).mono hsub)
      (B.preservesAt_map r hr)
      (fun p hp hpb => (B.map_mem_boundary_iff r hr p (hsub hp)).2 (.inl hpb)) (B.isClean r hr).1 V
      ((contMDiffAt_iff_contDiffAt.1 ((hκ.contMDiffAt (hU.mem_nhds (hrU j s))).comp s
        ((B.contMDiffAt_path_boundary hr (hγb j s)).1.comp s ((hγ.1 j).1 s)))).differentiableAt
          (by simp)) (.of_forall fun s' => ?_)
    obtain ⟨m, hm⟩ := (B.contMDiffAt_path_boundary hr (hγb j s')).2
    have h1 : κ (B.path r (γ j s')) = m := hm ▸ hκi m (hm ▸ hrU j s')
    exact ⟨h1 ▸ m.2, by
      simpa only [h1] using hm.trans (B.curve_map r hr _ (hsub (hbK (hγb j s')))).symm⟩
  ext q
  constructor
  · rintro ⟨p, hp, hq⟩
    replace hq : q ∈ edgePoints (E := E) i V (B.curve r).toFun p := hq
    obtain ⟨x, hx, rfl⟩ := (B.bijOn_map r hr).surjOn (mem_univ p)
    rcases (B.map_mem_boundary_iff r hr x hx).1 hp with hx' | ⟨a, ha, rfl⟩
    · obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ.2 x hx'
      exact .inl (mem_iUnion.2 ⟨j, mem_framedPointsOn_iff.2 ⟨s, mem_univ s, key j s ▸ hq⟩⟩)
    · obtain ⟨t, ht⟩ : ∃ t, (⟨√r * Real.cos t, √r * Real.sin (-t)⟩ : ℂ) = a := by
        refine ⟨-a.arg, ?_⟩
        rw [← show ‖a‖ ^ 2 = r from ha, Real.sqrt_sq (norm_nonneg a), Real.cos_neg, neg_neg,
          Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      rw [← ht, B.edgePoints_eq hi hr hc' V (hc t)] at hq
      exact .inr (mem_framedPointsOn_iff.2 ⟨t, mem_univ t, hq⟩)
  · rintro (hq | hq)
    · obtain ⟨j, s, -, hq⟩ := (mem_iUnion.1 hq).imp fun j => mem_framedPointsOn_iff.1
      rw [← key j s] at hq
      exact ⟨_, hbd j s, hq⟩
    · obtain ⟨t, -, hq⟩ := mem_framedPointsOn_iff.1 hq
      rw [← B.edgePoints_eq hi hr hc' V (hc t)] at hq
      have h1 := norm_sq_circle hr.1.le t
      exact ⟨_, (B.map_mem_boundary_iff r hr _ (B.disc_notMem hr (B.chart_circle hr h1).1
        h1.ge)).2 (.inr ⟨_, h1, rfl⟩), hq⟩

end BareCurves
