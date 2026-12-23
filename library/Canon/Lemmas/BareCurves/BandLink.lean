/-
The boundaries of the curves near a hyperbolic node.
-/
import Canon.Lemmas.BareCurves.BandBoundary
import Canon.Lemmas.BareCurves.BoundaryMotions
import Canon.Lemmas.BareCurves.NearClean
import Canon.Lemmas.BareCurves.NodeCoordinates
import Canon.Lemmas.BareCurves.NodeRelation

/-!
# The boundaries of the curves near a hyperbolic node

While a curve moves through a hyperbolic node, two strands of its boundary pass each other, and the
boundary of the curve with a band is their smoothing.

## Main results

* `BareCurves.ChainSystem.exists_boundaryClass_band`: the skein relation.
-/

open Filter Function Homfly Manifold Metric Set SkeinCount Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ}
  {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X} {i : SkeinCount.thickening F → X}
  (C : ChainSystem part J i) (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {u : BareMap (range i)}
  {t₀ : ℝ} {w : ℝ → u.carrier → X} {c : ℤˣ}
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] {a : ι → Rˣ} {z : Rˣ}
  {Φ : ClosedLink F → V}

include hi

/-- **The boundaries of the curves near a hyperbolic node** satisfy the skein relation. -/
theorem ChainSystem.exists_boundaryClass_band
    (hΦ : IsSkeinValue part a (z : R) Φ) (B : Band J i t₀ u) (hw : IsEdgeMotion J t₀ u w)
    (h : IsHyperbolic E t₀ u w) (hc : HasBandSign E i (thickeningOrientation F) t₀ u w c) {η : R3}
    (hη' : C.IsSkew (t₀, η) u)
    (hm : ∀ m : SkeinCount.thickening F, i m = u.toFun (B.left 0) → LinearIndependent ℝ ![
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.left 0) (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.right 0) (EuclideanSpace.single 1 (1 : ℝ))),
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (C.direction (t₀, η) m))]) :
    ∃ x y, (∀ᶠ r in 𝓝[>] 0, C.IsSkew (B.time r, η) (B.curve r) ∧
        C.boundaryClass Φ (B.time r, η) (B.curve r) = x) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
        IsOrientedDiffeo e → v.toFun ∘ e = w t → IsClean E v ∧ C.IsSkew (t, η) v ∧
          C.boundaryClass Φ (t, η) v = if t < t₀ then y else y + c • (z : R) • x := by
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun :=
    hw.2.1 ▸ hw.1.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  have hL := (B.isEdgeDisc_left.mem_boundary_iff 0 h0).2 rfl
  have hR := (B.isEdgeDisc_right.mem_boundary_iff 0 h0).2 rfl
  -- the node
  obtain ⟨m, hmu⟩ := u.mapsTo_boundary hL
  obtain ⟨n, γ, U, κ, hγ, hU, hκ, hκi, hmU, huU⟩ := exists_boundary_inverse hi hus m
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := B.chart_left_right h0
  rw [zero_smul] at h2 h4
  have huLR : u.toFun (B.left 0) = u.toFun (B.right 0) :=
    B.isFlatChart.injOn 0 h1 h3 (h2.trans h4.symm)
  rw [← hmu] at h1 h2
  have hE := C.finrank_eq hi B.isFlatChart h1
  -- the coordinates
  have hV {p : R3} (hp : p ∈ SkeinCount.thickening F) := C.eventually_contDiffAt_direction η
    (pow_pos B.radius_pos 2) B.contDiffOn_time hp
  obtain ⟨Θ, hΘ0, hΘ, hΘκ, hΘU, hΘV⟩ := B.isFlatChart.exists_coordinates hE h1 h2 hU hκ hκi hmU
    (hV m.2)
  have hκu := exists_mfderiv_boundary_eq_smul hi hus hγ hU hκ hκi huU
  have hind := C.linearIndependent_boundary hi hus hγ hU hκ hκi huU (h := hη')
  have hY := B.isNodeFamily hw hγ hU hκ huU hΘ hΘκ hΘV fun j s => hV (hind j s).1
  set Y : ℝ → Fin n → ℝ → R3 := fun r j s => κ (B.path r (γ j s)) with hYdef
  have hY0 (j : Fin n) : Y 0 j = fun s => κ (u.toFun (γ j s)) := funext fun s => by
    simp only [hYdef, B.path_zero]
  have hspeed (j : Fin n) (s : ℝ) (m₁ : SkeinCount.thickening F) (hm₁ : i m₁ = u.toFun (γ j s)) :
      ∃ b > (0 : ℝ), (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m₁ (deriv (Y 0 j) s)) =
        b • (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (γ j s)
          (EuclideanSpace.single 1 (1 : ℝ))) := by
    obtain ⟨m₂, hm₂, -, h5⟩ := hκu j s
    obtain rfl : m₂ = m₁ := hi.isEmbedding.injective (hm₂.trans hm₁.symm)
    rwa [hY0]
  -- the double point
  have hne : B.left 0 ≠ B.right 0 := fun h5 =>
    disjoint_left.1 B.disjoint ⟨0, h0, rfl⟩ ⟨0, h0, h5.symm⟩
  have hleft {j : Fin n} {s : ℝ} :
      γ j s = B.left 0 ↔ s ∈ B.leftWindow γ j ∧ B.leftCoord γ j s = 0 := by
    refine ⟨fun h5 => ⟨⟨0, h0, h5.symm⟩, ?_⟩, fun ⟨h5, h6⟩ => ?_⟩
    · rw [Band.leftCoord, h5, ← hmu, h2]
      rfl
    · rw [← (B.eq_left hγ h5).2, h6, Complex.ofReal_zero]
  have hright {j : Fin n} {s : ℝ} :
      γ j s = B.right 0 ↔ s ∈ B.rightWindow γ j ∧ B.rightCoord γ j s = 0 := by
    refine ⟨fun h5 => ⟨⟨0, h0, h5.symm⟩, ?_⟩, fun ⟨h5, h6⟩ => ?_⟩
    · rw [Band.rightCoord, h5, h4]
      rfl
    · rw [← (B.eq_right hγ h5).2, h6, Complex.ofReal_zero]
  have hclean := C.eventually_isClean_of_isHyperbolic hi hw h
  obtain ⟨-, p, hp, q, hq, hpq, hdouble, -⟩ := h
  have hLR := ((hdouble _ _).1 huLR).resolve_left hne
  have hd (j j' : Fin n) (s s' : ℝ) (hss : Y 0 j s = Y 0 j' s') : (j = j' ∧ ∃ m : ℤ, s - s' = m) ∨
      (s ∈ B.leftWindow γ j ∧ B.leftCoord γ j s = 0 ∧ s' ∈ B.rightWindow γ j' ∧
        B.rightCoord γ j' s' = 0) ∨ (s ∈ B.rightWindow γ j ∧ B.rightCoord γ j s = 0 ∧
          s' ∈ B.leftWindow γ j' ∧ B.leftCoord γ j' s' = 0) := by
    have h5 : u.toFun (γ j s) = u.toFun (γ j' s') := by
      obtain ⟨m₁, hm₁, h5, -⟩ := hκu j s
      obtain ⟨m₂, hm₂, h6, -⟩ := hκu j' s'
      simp only [hY0, h5, h6] at hss
      rw [← hm₁, ← hm₂, Subtype.ext hss]
    rcases (hdouble _ _).1 h5 with h6 | h6
    · obtain ⟨h7, k, h8⟩ := hγ.eq_iff h6
      exact .inl ⟨h7, k, by rw [h8]; ring⟩
    · rcases Sym2.eq_iff.1 (h6.trans hLR.symm) with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · exact .inr (.inl ⟨(hleft.1 h7).1, (hleft.1 h7).2, (hright.1 h8).1, (hright.1 h8).2⟩)
      · exact .inr (.inr ⟨(hright.1 h7).1, (hright.1 h7).2, (hleft.1 h8).1, (hleft.1 h8).2⟩)
  -- the velocities
  have hvel {p : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (m₁ : SkeinCount.thickening F)
      (hm₁ : i m₁ = u.toFun p) : DifferentiableAt ℝ (fun t => κ (w t p)) t₀ ∧
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m₁ (deriv (fun t => κ (w t p)) t₀)) =
          velocity E (fun t => w t p) t₀ := by
    have h5 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => w t p) t₀ :=
      (hw.1.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt
    have h6 : w t₀ p ∈ U := by
      rw [hw.2.1]
      exact huU p hp
    have h7 : DifferentiableAt ℝ (fun t => κ (w t p)) t₀ := (contMDiffAt_iff_contDiffAt.1
      ((hκ.contMDiffAt (hU.mem_nhds h6)).comp t₀ h5)).differentiableAt (by simp)
    obtain ⟨m₂, -, h8, h9⟩ := exists_mfderiv_eq_velocity_of_eq (g := fun t => w t p) h7
      (fun m _ => hi.contMDiff.mdifferentiable (by simp) m) (by
      filter_upwards [h5.continuousAt.eventually_mem (hU.mem_nhds h6), hw.2.2.2] with t ht
        ⟨v, e, _, he, hve⟩
      obtain ⟨m₃, hm₃⟩ := v.mapsTo_boundary (he.mem_boundary_iff.2 hp)
      have h10 : i m₃ = w t p := hm₃.trans (congrFun hve p)
      have h11 : κ (w t p) = m₃ := h10 ▸ hκi m₃ (h10 ▸ ht)
      exact ⟨h11 ▸ m₃.2, by simpa only [h11] using h10⟩)
    obtain rfl : m₂ = m₁ := hi.isEmbedding.injective (h8.trans ((congrFun hw.2.1 p).trans hm₁.symm))
    exact ⟨h7, h9⟩
  let v : R3 := deriv (fun t => κ (w t (B.left 0))) t₀ - deriv (fun t => κ (w t (B.right 0))) t₀
  have hG (σ : ℤˣ) := hw.isLinkFamily C hγ hU hκ hκi huU η ((σ : ℤ) : ℝ)
  have hv (σ : ℤˣ) (j j' : Fin n) (s : ℝ) (hs : s ∈ B.leftWindow γ j) (s' : ℝ)
      (hs' : s' ∈ B.rightWindow γ j') (hx : B.leftCoord γ j s = 0) (hy : B.rightCoord γ j' s' = 0) :
      deriv (fun r => κ (w (t₀ + ((σ : ℤ) : ℝ) * r) (γ j s))) 0 -
        deriv (fun r => κ (w (t₀ + ((σ : ℤ) : ℝ) * r) (γ j' s'))) 0 = ((σ : ℤ) : ℝ) • v := by
    have h5 {p : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) :
        deriv (fun r => κ (w (t₀ + ((σ : ℤ) : ℝ) * r) p)) 0 =
          ((σ : ℤ) : ℝ) • deriv (fun t => κ (w t p)) t₀ := by
      obtain ⟨m₁, hm₁⟩ := u.mapsTo_boundary hp
      have h6 : HasDerivAt (fun r : ℝ => t₀ + ((σ : ℤ) : ℝ) * r) ((σ : ℤ) : ℝ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((σ : ℤ) : ℝ)).const_add t₀
      have h7 : HasDerivAt (fun t => κ (w t p)) (deriv (fun t => κ (w t p)) t₀)
          (t₀ + ((σ : ℤ) : ℝ) * 0) := by
        rw [mul_zero, add_zero]
        exact (hvel hp m₁ hm₁).1.hasDerivAt
      exact (h7.scomp (0 : ℝ) h6).deriv
    rw [hleft.2 ⟨hs, hx⟩, hright.2 ⟨hs', hy⟩, h5 hL, h5 hR, ← smul_sub]
  have hc' (j j' : Fin n) (s : ℝ) (hs : s ∈ B.leftWindow γ j) (s' : ℝ)
      (hs' : s' ∈ B.rightWindow γ j') (hx : B.leftCoord γ j s = 0) (hy : B.rightCoord γ j' s' = 0) :
      LinearIndependent ℝ ![deriv (Y 0 j) s, deriv (Y 0 j') s', C.direction (B.time 0, η) (Θ 0)] ∧
        0 < ((c : ℤ) : ℝ) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![deriv (Y 0 j) s, deriv (Y 0 j') s', v] := by
    have h5 := hleft.2 ⟨hs, hx⟩
    have h6 := hright.2 ⟨hs', hy⟩
    obtain ⟨b, hb, h7⟩ := hspeed j s m (by rw [hmu, h5])
    obtain ⟨b', hb', h8⟩ := hspeed j' s' m (by rw [hmu, huLR, h6])
    rw [h5] at h7
    rw [h6] at h8
    let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
    have hD : Injective D := hi.isImmersion.injective_mfderiv (by simp) m
    refine ⟨?_, ?_⟩
    · rw [B.time_zero, hΘ0]
      exact linearIndependent_of_apply D hb.ne' hb'.ne' h7 h8 (hm m hmu)
    · have h9 : D v = velocity E (fun t => w t (B.left 0)) t₀ -
          velocity E (fun t => w t (B.right 0)) t₀ := by
        rw [← (hvel hL m hmu).2, ← (hvel hR m (hmu.trans huLR)).2]
        exact map_sub D _ _
      obtain ⟨p, -, q, -, hpq, m₁, x, y, z, hm₁, hm₁', hx, hy, hz, hsign⟩ := hc
      have h10 := hLR.trans (((hdouble _ _).1 (hm₁.symm.trans hm₁')).resolve_left hpq).symm
      have h11 := mul_pos (mul_pos hb hb') hsign.det_pos
      rcases Sym2.eq_iff.1 h10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : m₁ = m := hi.isEmbedding.injective (hm₁.trans hmu.symm)
        have h12 : deriv (Y 0 j) s = b • x := hD ((h7.trans (congrArg (b • ·) hx.symm)).trans
          (map_smul D b x).symm)
        have h13 : deriv (Y 0 j') s' = b' • y := hD ((h8.trans (congrArg (b' • ·) hy.symm)).trans
          (map_smul D b' y).symm)
        rw [h12, h13, show v = z from hD (h9.trans hz.symm), (det_smul_smul x y z b b').1]
        linarith
      · obtain rfl : m₁ = m := hi.isEmbedding.injective (hm₁'.trans hmu.symm)
        have h12 : deriv (Y 0 j) s = b • y := hD ((h7.trans (congrArg (b • ·) hy.symm)).trans
          (map_smul D b y).symm)
        have h13 : deriv (Y 0 j') s' = b' • x := hD ((h8.trans (congrArg (b' • ·) hx.symm)).trans
          (map_smul D b' x).symm)
        have h14 : v = -z := hD (by
          rw [h9, map_neg, ← neg_sub]
          exact congrArg Neg.neg hz.symm)
        rw [h12, h13, h14, (det_smul_smul x y z b b').2]
        linarith
  have key := hY.eventually_sub_eq B.radius_pos hΦ (fun j s => by
    rw [hY0]
    exact (hind j s).1) (fun j s => by
    rw [hY0, B.time_zero]
    exact (hind j s).2) hd hG (fun σ => by
      simp only [mul_zero, add_zero, hw.2.1, hYdef, B.path_zero]) (fun σ j s => by
      simp only [mul_zero, add_zero, hw.2.1, hYdef, B.path_zero, B.time_zero]) hv hc'
  have h5 : 0 < B.radius / 8 := div_pos B.radius_pos (by norm_num)
  obtain ⟨δ, ⟨κ₀, hκ₀, hrel⟩, hδU, hδ, hδρ⟩ :=
    (key.and ((eventually_forall_nodeCube hΘU).and (Ioo_mem_nhdsGT h5))).exists
  have hδρ : 8 * δ ≤ B.radius := by linarith
  have hmotion := hw.eventually_boundaryClass_eq C hi hΦ hγ hU hκi huU hκ₀
  let f (σ : ℤˣ) : V := Quot.lift Φ hΦ.isotopic (κ₀ σ)
  refine ⟨((z⁻¹ : Rˣ) : R) • c • (f 1 - f (-1)), f (-1), ?_, ?_⟩
  · -- the curves with a band
    filter_upwards [hrel, (B.eventually_path_mem hw hγ hU huU (ε := 8 * δ)
      (by positivity)).filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT (pow_pos hδ 2)]
      with r hr hpath hrδ
    have hrρ : r ∈ Ioo 0 (B.radius ^ 2) := ⟨hrδ.1, by nlinarith [hrδ.2]⟩
    have hrU (j : Fin n) (s : ℝ)
        (hx : s ∈ B.leftWindow γ j → r < 8 * δ * |B.leftCoord γ j s|)
        (hy : s ∈ B.rightWindow γ j → r < 8 * δ * |B.rightCoord γ j s|) :
        B.path r (γ j s) ∈ U := by
      have hr0 := hrδ.1
      have hrabs : |r| ≤ δ ^ 2 := by rw [abs_of_pos hr0]; exact hrδ.2
      have h6 {a : ℝ} (ha : |a| < 8 * δ) (ha' : r < 8 * δ * |a|) :
          |a / δ| < 8 ∧ |-r / a / δ| < 8 ∧ |r| ≤ B.radius * ‖(a : ℂ)‖ := by
        have h7 : 0 < |a| := pos_of_mul_pos_right (hr0.trans ha') (by positivity)
        rw [abs_div, abs_div, abs_div, abs_neg, abs_of_pos hδ, abs_of_pos hr0, div_lt_iff₀ hδ,
          div_lt_iff₀ hδ, div_lt_iff₀ h7, Complex.norm_real, Real.norm_eq_abs]
        exact ⟨ha, ha', ha'.le.trans (mul_le_mul_of_nonneg_right hδρ h7.le)⟩
      by_cases h7 : s ∈ B.leftWindow γ j ∧ |B.leftCoord γ j s| < 8 * δ
      · obtain ⟨h8, h9, h10⟩ := h6 h7.2 (hx h7.1)
        obtain ⟨ha, ha'⟩ := B.eq_left hγ h7.1
        obtain ⟨h11, h12⟩ := B.path_left r (mem_ball_zero_iff.2 (by
          rw [Real.norm_of_nonneg hr0.le]
          exact hrρ.2)) _ ha h10
        rw [ha'] at h11 h12
        obtain ⟨m', hm', h14⟩ := hδU r hrabs
          !₂[B.leftCoord γ j s / δ, -r / B.leftCoord γ j s / δ, 0] fun k => by
            fin_cases k
            exacts [h8, h9, by simp]
        rw [(h14 (B.path r (γ j s))).1 ⟨h11, h12.trans ?_⟩]
        · exact hm'
        · have h13 (b : ℝ) : δ * (b / δ) = b := mul_div_cancel₀ b hδ.ne'
          ext k
          fin_cases k <;> simp [h13]
      by_cases h7' : s ∈ B.rightWindow γ j ∧ |B.rightCoord γ j s| < 8 * δ
      · obtain ⟨h8, h9, h10⟩ := h6 h7'.2 (hy h7'.1)
        obtain ⟨ha, ha'⟩ := B.eq_right hγ h7'.1
        obtain ⟨h11, h12⟩ := B.path_right r (mem_ball_zero_iff.2 (by
          rw [Real.norm_of_nonneg hr0.le]
          exact hrρ.2)) _ ha h10
        rw [ha'] at h11 h12
        obtain ⟨m', hm', h14⟩ := hδU r hrabs
          !₂[-r / B.rightCoord γ j s / δ, B.rightCoord γ j s / δ, 0] fun k => by
            fin_cases k
            exacts [h9, h8, by simp]
        rw [(h14 (B.path r (γ j s))).1 ⟨h11, h12.trans ?_⟩]
        · exact hm'
        · have h13 (b : ℝ) : δ * (b / δ) = b := mul_div_cancel₀ b hδ.ne'
          ext k
          fin_cases k <;> simp [h13]
      · exact hpath j s (fun h8 => not_lt.1 fun h9 => h7 ⟨h8, h9⟩)
          fun h8 => not_lt.1 fun h9 => h7' ⟨h8, h9⟩
    obtain ⟨hframed, hD⟩ := hr _ (B.boundaryPoints_curve hi hγ hU hκ hκi hδ hδρ hrδ hrU
      (C.direction (B.time r, η)))
    have hskew : C.IsSkew (B.time r, η) (B.curve r) := fun p hp =>
      exists_linearIndependent_of_edgePoints hi (edgePoints_nonempty hi (B.isClean r hrρ).1 hp _)
        fun q hq => hframed q ⟨p, hp, hq⟩
    obtain ⟨D, hDp, hDc⟩ := C.exists_boundaryClass_eq hi hΦ (B.isClean r hrρ) hskew
    refine ⟨hskew, ?_⟩
    rw [hDc, show f 1 - f (-1) = _ from hD D hDp, smul_smul c c, Int.units_mul_self, one_smul,
      smul_smul, Units.inv_mul, one_smul]
  · filter_upwards [hmotion, hclean] with t h6 h7 v e he hve
    obtain ⟨h8, h9⟩ := h6 v e he hve
    refine ⟨h7 v e he hve, h8, h9.trans ?_⟩
    split_ifs
    · rfl
    · rw [smul_smul (z : R), Units.mul_inv, one_smul, smul_smul, Int.units_mul_self, one_smul,
        add_sub_cancel]

end BareCurves
