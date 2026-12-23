/-
The boundaries of the curves near an elliptic node.
-/
import Canon.Lemmas.BareCurves.BoundaryMotions
import Canon.Lemmas.BareCurves.HoleBoundary
import Canon.Lemmas.BareCurves.NearClean
import Canon.Lemmas.BareCurves.NodeCircle
import Canon.Lemmas.BareCurves.NodeCoordinates
import Canon.Lemmas.BareCurves.NodeRelation

/-!
# The boundaries of the curves near an elliptic node

While an interior point of a curve passes the threefold, the boundary of the curve moves only a
little, and the boundary of the curve with a hole is this boundary and a small circle.

## Main results

* `BareCurves.ChainSystem.exists_boundaryClass_hole`: the value of the boundary with the circle.
-/

open Filter Homfly Manifold Metric Set SkeinCount SkeinStructure.BandBridge Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ}
  {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X} {i : SkeinCount.thickening F → X}
  (C : ChainSystem part J i) (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {u : BareMap (range i)}
  {t₀ : ℝ} {w : ℝ → u.carrier → X}
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] {a : ι → Rˣ} {z : Rˣ}
  {Φ : ClosedLink F → V}

include hi

/-- **The boundaries of the curves near an elliptic node** satisfy the skein relation. -/
theorem ChainSystem.exists_boundaryClass_hole
    (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hΦ : IsSkeinValue part a (z : R) Φ) (B : Hole J i t₀ u) (hw : IsEdgeMotion J t₀ u w)
    (h : IsElliptic E t₀ u w) {η : R3} (hη' : C.IsSkew (t₀, η) u)
    {m : SkeinCount.thickening F} (hm : i m = u.toFun (B.disc 0)) {α β : R3}
    (hαβ : (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0)
        (EuclideanSpace.single 1 (1 : ℝ))) = (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m α) +
      (show E from J t₀ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m β)))
    (hm' : LinearIndependent ℝ ![α, β, C.direction (t₀, η) m]) :
    ∃ x y, (z : R) • x = ((a (part m) : R) - ((a (part m))⁻¹ : Rˣ)) • y ∧
      (∀ᶠ r in 𝓝[>] 0, C.IsSkew (B.time r, η) (B.curve r) ∧
        C.boundaryClass Φ (B.time r, η) (B.curve r) = x) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
        IsOrientedDiffeo e → v.toFun ∘ e = w t → IsClean E v ∧ C.IsSkew (t, η) v ∧
          C.boundaryClass Φ (t, η) v = y := by
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun :=
    hw.2.1 ▸ hw.1.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨n, γ, U, κ, hγ, hU, hκ, hκi, hmU, huU⟩ := exists_boundary_inverse hi hus m
  have hid := hi.contMDiff.mdifferentiable (by simp) m
  obtain ⟨h1, h2, h3⟩ := B.mfderiv_two_ne_zero hus hid
    (hi.isImmersion.injective_mfderiv (by simp) m) hm hαβ hm'
  have hE := C.finrank_eq hi B.isFlatChart h1
  -- the coordinates
  obtain ⟨Θ, hΘ0, hΘ, hΘκ, hΘU, hΘV⟩ := B.isFlatChart.exists_coordinates hE h1 h2 hU hκ hκi hmU
    (C.eventually_contDiffAt_direction η (pow_pos B.radius_pos 2) B.contDiffOn_time m.2)
  have hdet := B.isFlatChart.det_ne_zero (V := fun q => C.direction (B.time q.1, η) q.2) h1 hid hΘ0
    hΘ.self_of_nhds (hΘU.mono fun q ⟨h4, _, h5⟩ => ⟨h4, ((h5 _).2 rfl).2⟩) hΘV (by
      simp only [B.time_zero]
      exact h3)
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, 0 < (e : ℝ) * (fderiv ℝ (fun p => Θ (0, p)) 0).det := by
    rcases hdet.lt_or_gt with h1 | h1
    · exact ⟨-1, by simpa using h1⟩
    · exact ⟨1, by simpa using h1⟩
  obtain ⟨δ₀, hδ₀, hbox⟩ := exists_isNodeBox hΘ he
    ((SkeinCount.thickening F).isOpen.mem_nhds (hΘ0 ▸ m.2))
  -- the classes
  have hY := B.isLinkFamily hγ hU hκ hκi C hus huU η
  have hG (σ : ℤˣ) := hw.isLinkFamily C hγ hU hκ hκi huU η ((σ : ℤ) : ℝ)
  have hu := C.linearIndependent_boundary hi hus hγ hU hκ hκi huU (h := hη')
  have hclass (σ : ℤˣ) := exists_curveClass_eq_of_sameSide (F := F) hY (hG σ) (by
    simp only [mul_zero, add_zero, hw.2.1, B.path_zero]) (by
    simp only [mul_zero, add_zero, hw.2.1, B.path_zero, B.time_zero]) (fun j s => by
      rw [B.path_zero]
      exact (hu j s).1) (fun j s => by
      simp only [B.path_zero, B.time_zero]
      exact (hu j s).2) fun j j' s s' hss => by
        obtain ⟨m₁, hm₁, h4, -⟩ := exists_mfderiv_boundary_eq_smul hi hus hγ hU hκ hκi huU j s
        obtain ⟨m₂, hm₂, h5, -⟩ := exists_mfderiv_boundary_eq_smul hi hus hγ hU hκ hκi huU j' s'
        rw [B.path_zero, h4, h5] at hss
        obtain rfl := Subtype.ext hss
        obtain ⟨h6, k, h7⟩ := hγ.eq_iff (h.1 (hm₁.symm.trans hm₂))
        exact .inl ⟨h6, k, by rw [h7]; ring⟩
  choose κ₀ hκ₀ hκG using hclass
  have hκ1 : κ₀ = fun _ => κ₀ 1 := by
    obtain ⟨r, h4⟩ := (eventually_all.2 hκ₀).exists
    funext σ
    obtain ⟨h5, h6⟩ := h4 σ
    obtain ⟨h7, h8⟩ := h4 1
    exact h6.symm.trans h8
  have hmotion := hw.eventually_boundaryClass_eq C hi hΦ hγ hU hκi huU hκG
  let y : V := Quot.lift Φ hΦ.isotopic (κ₀ 1)
  have hne {x : u.carrier} (hx : x ∈ (𝓡∂ 2).boundary u.carrier) : x ≠ B.disc 0 := fun h4 =>
    B.disc_notMem_boundary (mem_ball_self B.radius_pos) (h4 ▸ hx)
  -- the old boundary misses the node
  have hfar : ∀ᶠ q in 𝓝 (0 : ℝ × R3), ∀ x ∈ (𝓡∂ 2).boundary u.carrier,
      (κ (B.path q.1 x), Θ q) ∈ (diagonal R3)ᶜ := by
    refine eventually_forall_boundary_mem (p := fun (q : ℝ × R3) x => (κ (B.path q.1 x), Θ q)) hγ
      isClosed_diagonal.isOpen_compl (fun x hx => ?_) fun x hx h4 => ?_
    · have h4 : ContinuousAt (fun q : (ℝ × R3) × u.carrier => B.path q.1.1 q.2) (0, x) :=
        ContinuousAt.comp (g := fun q : ℝ × u.carrier => B.path q.1 q.2)
          (f := fun q : (ℝ × R3) × u.carrier => (q.1.1, q.2))
          (B.contMDiffAt_path x (hne hx)).continuousAt (by fun_prop)
      have h5 : ContinuousAt κ (B.path 0 x) := by
        rw [B.path_zero]
        exact (hκ.contMDiffAt (hU.mem_nhds (huU x hx))).continuousAt
      exact (ContinuousAt.comp (g := κ) (f := fun q : (ℝ × R3) × u.carrier => B.path q.1.1 q.2)
        h5 h4).prodMk (ContinuousAt.comp (g := Θ) hΘ.self_of_nhds.continuousAt continuousAt_fst)
    · obtain ⟨m', hm''⟩ := u.mapsTo_boundary hx
      have h5 : κ (B.path 0 x) = Θ 0 := h4
      rw [B.path_zero, ← hm'', hκi m' (hm'' ▸ huU x hx), hΘ0] at h5
      exact hne hx (h.1 (hm''.symm.trans (Subtype.ext h5 ▸ hm)))
  have h0 : 0 < min δ₀ B.radius := lt_min hδ₀ B.radius_pos
  obtain ⟨δ, hδfar, hδU, hδΘ, hδ⟩ := ((eventually_forall_nodeCube hfar).and
    ((eventually_forall_nodeCube hΘU).and ((eventually_forall_nodeCube hΘ).and
      (Ioo_mem_nhdsGT h0)))).exists
  refine ⟨((z⁻¹ : Rˣ) : R) • ((a (part m) : R) - ((a (part m))⁻¹ : Rˣ)) • y, y,
    by rw [smul_smul, Units.mul_inv, one_smul], ?_, ?_⟩
  · have hpath : ∀ᶠ r in 𝓝 0, ∀ x ∈ (𝓡∂ 2).boundary u.carrier, B.path r x ∈ U :=
      eventually_forall_boundary_mem hγ hU
        (fun x hx => (B.contMDiffAt_path x (hne hx)).continuousAt) fun x hx => by
          rw [B.path_zero]
          exact huU x hx
    have hpart' : ∀ᶠ r in 𝓝 (0 : ℝ), part (Θ (r, 0)) = part m := by
      have h4 : Tendsto (fun r : ℝ => Θ (r, 0)) (𝓝 0) (𝓝 m) := by
        have h5 : ContinuousAt (fun r : ℝ => Θ (r, 0)) 0 :=
          ContinuousAt.comp (g := Θ) (f := fun r : ℝ => (r, (0 : R3)))
            hΘ.self_of_nhds.continuousAt (by fun_prop)
        exact hΘ0 ▸ h5.tendsto
      exact h4.eventually (hpart m m.2)
    have h1 : 0 < min (δ ^ 2) δ₀ := lt_min (pow_pos hδ.1 2) hδ₀
    filter_upwards [hκ₀ 1, hpath.filter_mono nhdsWithin_le_nhds,
      hpart'.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT h1] with r ⟨hcurve, hκr⟩ hrU hrpart hr0
    have hδ0 := hδ.1
    have hrδ : r < δ ^ 2 := hr0.2.trans_le (min_le_left _ _)
    have hrabs : |r| = r := abs_of_pos hr0.1
    have hrB : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hr0.1, hrδ.trans_le
      (pow_le_pow_left₀ hδ0.le (hδ.2.le.trans (min_le_right _ _)) 2)⟩
    have hψ := hbox δ hδ0 (hδ.2.le.trans (min_le_left _ _)) r
      (hrabs.trans_le (hr0.2.le.trans (min_le_right _ _)))
    -- the small circle
    let ρ := 2 * √r / δ
    have hδρ : δ * ρ = 2 * √r := mul_div_cancel₀ _ hδ0.ne'
    have hρ : ρ ∈ Ioc 0 2 := by
      have h4 := (Real.sqrt_lt' hδ0).2 hrδ
      have h5 := Real.sqrt_pos.2 hr0.1
      exact ⟨by positivity, by rw [div_le_iff₀ hδ0]; linarith⟩
    have hρ8 : ρ ∈ Ioo 0 8 := ⟨hρ.1, hρ.2.trans_lt (by norm_num)⟩
    let c (t : ℝ) : R3 := Θ (r, δ • !₂[ρ * Real.cos t, ρ * Real.sin (((-1 : ℤˣ) : ℝ) * t), 0])
    obtain ⟨hc, hcN⟩ := image_nodeCircle (V := fun q => C.direction (B.time q.1, η) q.2) hδ0 hΘV
      (fun p hp => (ContDiffAt.comp p (hδΘ r (hrabs.trans_le hrδ.le) p hp) (contDiffAt_const.prodMk
        (contDiffAt_id.const_smul δ))).differentiableAt (by simp)) hρ8 (c := c) fun t => rfl
    have hc' (t : ℝ) : ∃ h, i ⟨c t, h⟩ =
        B.path r (B.disc ⟨√r * Real.cos t, √r * Real.sin (-t)⟩) := by
      obtain ⟨h4, -, h5⟩ := hδU r (hrabs.trans_le hrδ.le) _ (linearIndependent_nodeCircle
        (e := -1) hρ8 ⟨t, mem_univ t, 1, 1, 0, one_pos, one_pos, rfl⟩).1
      obtain ⟨h6, h7⟩ := B.path_circle hrB t
      have h8 (x : ℝ) : δ * (ρ * x) = 2 * (√r * x) := by rw [← mul_assoc, hδρ, mul_assoc]
      have h9 := (h5 _).1 ⟨h6, h7.trans (by simp [h8])⟩
      have h10 (x y : ℝ) : (!₂[(δ • (!₂[x, y, 0] : R3)) 0, (δ • (!₂[x, y, 0] : R3)) 1, 0] : R3) =
          δ • !₂[x, y, 0] := by
        ext k
        fin_cases k <;> simp
      simp only [h10] at h9
      exact ⟨_, h9.symm⟩
    have hpts := B.boundaryPoints_curve hγ hU hκ hκi hi hrB hc' (C.direction (B.time r, η))
      (fun j s => hrU _ ((hγ.1 j).2 s).2.1) hc
    rw [← hcN] at hpts
    let T : ClosedLink F := ⟨closedCurves _ _, hcurve.isSurfaceTangle⟩
    have hT : T.1.points = ⋃ j, framedPointsOn (fun s => κ (B.path r (γ j s)))
        (fun s => C.direction (B.time r, η) (κ (B.path r (γ j s)))) univ := points_closedCurves _ _
    rw [← hT] at hpts
    have hframed : ∀ q ∈ boundaryPoints (E := E) i (fun m => C.direction (B.time r, η) m)
        (B.curve r).toFun, LinearIndependent ℝ ![q.2.1, q.2.2] := by
      rw [hpts, hT]
      rintro q (hq | hq)
      · obtain ⟨j, hq⟩ := mem_iUnion.1 hq
        exact linearIndependent_of_mem_framedPointsOn (fun s _ => hcurve.1.indep j s) hq
      · exact hψ.linearIndependent (fun q => linearIndependent_nodeCircle hρ8) hq
    have hskew : C.IsSkew (B.time r, η) (B.curve r) := fun p hp =>
      exists_linearIndependent_of_edgePoints hi (edgePoints_nonempty hi (B.isClean r hrB).1 hp _)
        fun q hq => hframed q ⟨p, hp, hq⟩
    obtain ⟨D, hDp, hDc⟩ := C.exists_boundaryClass_eq hi hΦ (B.isClean r hrB) hskew
    refine ⟨hskew, hDc.trans ?_⟩
    have key := hΦ.smul_eq_of_isNodeBox hψ hρ (e' := -1) (T := T) (T' := D) (by
      rw [hT]
      rintro q hq ⟨p, hp, hpq⟩
      obtain ⟨j, s, _, _, _, _, _, _, rfl⟩ := mem_iUnion.1 hq
      exact hδfar r (hrabs.trans_le hrδ.le) p hp _ ((hγ.1 j).2 s).2.1 hpq.symm) (hDp.trans hpts)
    have hy : y = Φ T := (congrArg (Quot.lift Φ hΦ.isotopic) hκr).symm
    rw [smul_zero, hrpart, ← hy] at key
    rw [← key, smul_smul, Units.inv_mul, one_smul]
  · filter_upwards [hmotion, C.eventually_isClean_of_isElliptic hi hw h] with t h4 h5 v e he hve
    obtain ⟨h6, h7⟩ := h4 v e he hve
    refine ⟨h5 v e he hve, h6, h7.trans ?_⟩
    rw [hκ1]

end BareCurves
