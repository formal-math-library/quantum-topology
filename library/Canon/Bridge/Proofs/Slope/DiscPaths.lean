/-
Surfaces with a boundary slope and without boundary compressing discs: all paths with fixed ends.
-/
import Canon.Bridge.Proofs.Manifold3.BoundaryCompressingDisc
import Canon.Bridge.Proofs.Manifold3.LineCrossings
import Canon.Bridge.Proofs.Slope.OrientableSlope
import Canon.Bridge.Proofs.Slope.RuledTorus

/-!
# Boundary compressing discs and paths

A two-sided surface in an oriented 3-manifold bounded by a torus is injective on fundamental groups
and has a boundary slope.  If it has no boundary compressing disc, then it is
boundary-incompressible for all paths with fixed ends: a path of the surface that is homotopic in
the manifold to a path of the torus is homotopic in the surface to a path of its boundary.

The torus is ruled by the boundary circles, and the path of the torus goes from one line of the
ruling to another.  If these are the same, it is homotopic to a path of that line.  Otherwise some
segment between two successive lines, which leaves and meets the surface on the same side, is
homotopic to a path of the surface, hence to an arc that joins two boundary circles.  By Dehn's
lemma the arc and the segment bound a disc, so that the arc cuts off a disc from the surface, which
an arc between two circles does not.

## Main results

* `Manifold3.IsDiscBoundaryIncompressible.rel_of_isRepresentedBy`
-/

open Set Metric Function Topology
open scoped unitInterval Manifold

noncomputable section

namespace Manifold3

/-- A path of the lower half of the unit circle between its ends. -/
private theorem exists_path_lowerArc :
    ∃ P : C(I, closedBall (0 : ℂ) 1), (∀ t, P t ∈ lowerArc) ∧ P 0 ∈ upperArc ∧ P 1 ∈ upperArc ∧
      P 0 ≠ P 1 := by
  have him : ∀ t : I, (Circle.exp (-(Real.pi * t)) : ℂ).im = -Real.sin (Real.pi * t) := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  refine ⟨⟨fun t => ⟨Circle.exp (-(Real.pi * t)), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
    by fun_prop⟩, fun t => ⟨Circle.norm_coe _, (him t).trans_le (neg_nonpos.2 ?_)⟩,
    ⟨Circle.norm_coe _, ((him 0).trans (by simp)).ge⟩,
    ⟨Circle.norm_coe _, ((him 1).trans (by simp)).ge⟩, fun h => ?_⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
  · have h1 : Circle.exp (-(Real.pi * (0 : I))) = Circle.exp (-(Real.pi * (1 : I))) :=
      Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)
    exact Circle.exp_pi_ne_one (by simpa [Circle.exp_neg, eq_comm] using h1)

private theorem continuous_div_add_abs : Continuous fun t : ℝ => t / (4 + |t|) :=
  continuous_id.div (by fun_prop) fun t => by positivity

section Ruled

open Canon.TwoSidedCut (stretch)

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {D : Set M} {T : Canon.Torus → M}
  (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M)
  (hD : TopManifold.IsProperSubmanifold 3 2 D) (hinj : Canon.IsPi1Injective D)
  (hT : IsEmbedding T) (hTr : range T = TopManifold.boundary 3 M)
  {μ : C(Circle, Canon.Torus)}
  (hμ : ∀ a ∈ T ⁻¹' D, ∃ c : C(Circle, Canon.Torus), Injective c ∧
    range c = connectedComponentIn (T ⁻¹' D) a ∧ c.Homotopic μ)
  {c : D × ℝ → M} (hc : IsOpenEmbedding c) (hc0 : ∀ x, c (x, 0) = x)
  {G : C(ℝ × ℝ, Canon.Torus)} {s : Canon.Torus → ℝ}
  (hG : ∀ p, T (G p) ∈ D ↔ ∃ k : ℤ, p.2 = k)
  (hGi : ∀ p q, G p = G q → ∃ m : ℤ, q.2 = p.2 + m) (hGs : Surjective G)
  (hs : ContinuousOn s (T ⁻¹' D)) (hs1 : ∀ y ∈ T ⁻¹' D, s y = 1 ∨ s y = -1)
  (hcol : ∀ p (hp : T (G p) ∈ D) (t : ℝ), |t| ≤ 1 →
    c (⟨T (G p), hp⟩, t) = T (G (p.1, p.2 + s (G p) * (t / (4 + |t|)))))
  (hb : IsDiscBoundaryIncompressible D)

omit [CompactSpace M] in
include hT hTr hc hc0 hG hGi hGs hs1 hcol in
/-- The band of the collar lies over strips along the horizontal lines at the integers. -/
private theorem exists_abs_sub_le {u v : ℝ} (h : T (G (u, v)) ∈ c '' (univ ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ m : ℤ, |v - m| ≤ 1 / 5 := by
  obtain ⟨⟨⟨x, hxD⟩, t⟩, ⟨-, ht⟩, hxt⟩ := h
  obtain ⟨y, rfl⟩ : x ∈ range T := by
    rw [hTr, ← collar_mem_boundary_iff hc hc0 ⟨x, hxD⟩ t, hxt, ← hTr]
    exact mem_range_self _
  obtain ⟨p, rfl⟩ := hGs y
  have ht' : |t| ≤ 1 := abs_le.2 ht
  obtain ⟨m, hm⟩ := hGi _ _ (hT.injective ((hcol p hxD t ht').symm.trans hxt))
  obtain ⟨k, hk⟩ := (hG p).1 hxD
  have h1 : v - (k + m : ℤ) = s (G p) * (t / (4 + |t|)) := by
    replace hm : v = p.2 + s (G p) * (t / (4 + |t|)) + m := hm
    push_cast
    linarith
  have h2 : |s (G p)| = 1 := by rcases hs1 _ hxD with e | e <;> simp [e]
  refine ⟨k + m, ?_⟩
  rw [h1, abs_mul, h2, one_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 + |t|),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- A vertical line of the ruling. -/
private abbrev vline (hT : Continuous T) (G : C(ℝ × ℝ, Canon.Torus)) (u : ℝ) : C(ℝ, M) :=
  ⟨fun v => T (G (u, v)), by fun_prop⟩

include hM o hD hinj hTr hμ hc hc0 hG hGi hGs hs hs1 hcol hb in
/-- A path of the surface between two boundary circles is not homotopic to a vertical segment that
leaves and meets the surface on the same side. -/
private theorem false_of_crossing {u : ℝ} {k : ℤ} {h0 : vline hT.continuous G u k ∈ D}
    {h1 : vline hT.continuous G u (k + 1 : ℤ) ∈ D}
    (hk : s (G (u, k)) = -s (G (u, (k + 1 : ℤ)))) (η : Path (⟨_, h0⟩ : D) ⟨_, h1⟩)
    (h : Path.Homotopic.Quotient.mk (η.map continuous_subtype_val) =
      stretch (vline hT.continuous G u) k (k + 1 : ℤ)) : False := by
  have hε := hs1 _ h0
  set ε := s (G (u, k)) with hεd
  have hε' : |ε| = 1 := by rcases hε with e | e <;> simp [e]
  have hSc := hD.2.1.isCompact
  set ℓ := vline hT.continuous G u with hℓ
  -- the ends are on two circles
  have hnot : G (u, (k + 1 : ℤ)) ∉ connectedComponentIn (T ⁻¹' D) (G (u, k)) := fun h => by
    have h2 : s (G (u, k)) = s (G (u, (k + 1 : ℤ))) :=
      isPreconnected_connectedComponentIn.constant_of_mapsTo (toFinite {1, -1}).isDiscrete
        (hs.mono (connectedComponentIn_subset _ _))
        (fun y hy => hs1 y (connectedComponentIn_subset _ _ hy)) (mem_connectedComponentIn h0) h
    rcases hε with e | e <;> linarith
  obtain ⟨α, hα, hαb, hηα⟩ := exists_homotopic_arc_of_boundary hM o hSc hD hc.continuous
    hc.injective hinj hT hTr hμ hnot η (β := (Path.segment (k : ℝ) (k + 1 : ℤ)).map
      (f := fun v => G (u, v)) (by fun_prop)) (Path.Homotopic.Quotient.eq.1 h)
  -- the arc is pushed to the side of the segment
  let C : Canon.TwoSidedCut M :=
    { surface := D, collar := c, isCompact := hSc, isOpenEmbedding := hc, collar_zero := hc0 }
  have hr : ∀ t : ℝ, |t| = 1 → t / (4 + |t|) = t / 5 := fun t ht => by rw [ht]; norm_num
  have hcol' : ∀ (m : ℤ) (hm : ℓ m ∈ D) (t : ℝ), |t| ≤ 1 →
      c (⟨ℓ m, hm⟩, t) = ℓ (m + s (G (u, m)) * (t / (4 + |t|))) := fun m hm t ht =>
    hcol (u, m) hm t ht
  have hout : ∀ (m : ℤ) (hm : ℓ m ∈ D), (C.out ⟨ℓ m, hm⟩ ε).cast rfl (hcol' m hm ε hε'.le).symm =
      stretch ℓ m (m + s (G (u, m)) * (ε / (4 + |ε|))) := fun m hm =>
    C.out_cast_eq_stretch hm (g := fun t => m + s (G (u, m)) * (t / (4 + |t|)))
      (continuous_const.add (continuous_const.mul continuous_div_add_abs))
      (by simp) (fun t => hcol' m hm _ (by
        rw [abs_mul, abs_of_nonneg t.2.1]
        exact mul_le_one₀ t.2.2 (abs_nonneg _) hε'.le)) _
  have hpush := C.mk_push_eq_stretch α
    ((Path.Homotopic.Quotient.eq.2 (hηα.map ⟨Subtype.val, continuous_subtype_val⟩)).symm.trans h)
    (hout k h0) (hout (k + 1) h1)
  set x := (k : ℝ) + s (G (u, k)) * (ε / (4 + |ε|)) with hx
  set y := ((k + 1 : ℤ) : ℝ) + s (G (u, (k + 1 : ℤ))) * (ε / (4 + |ε|)) with hy
  have hseg : ∀ t : I, Path.segment x y t = k + 1 / 5 + 3 / 5 * t := fun t => by
    have h2 : ε * ε = 1 := by rcases hε with e | e <;> simp [e]
    have hx1 : x = k + 1 / 5 := by
      rw [hx, hr ε hε', ← hεd]
      linarith
    have hy1 : y = k + 4 / 5 := by
      rw [hy, hr ε hε', ← neg_eq_iff_eq_neg.2 hk]
      push_cast
      linarith
    rw [Path.segment_apply, AffineMap.lineMap_apply_ring', hx1, hy1]
    ring
  have hbi : Injective fun t => ℓ (Path.segment x y t) := fun t t' htt => by
    obtain ⟨m, hm⟩ := hGi _ _ (hT.injective htt)
    replace hm : Path.segment x y t' = Path.segment x y t + m := hm
    rw [hseg, hseg] at hm
    obtain rfl : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [t.2.1, t'.2.2]
      have h4 : (-1 : ℝ) < m := by linarith [t.2.2, t'.2.1]
      have : m < 1 := by exact_mod_cast h3
      have : -1 < m := by exact_mod_cast h4
      omega
    exact Subtype.ext (by push_cast at hm; linarith)
  have hbc : ∀ t, ℓ (Path.segment x y t) ∈ c '' (univ ×ˢ Icc (-1 : ℝ) 1) → t = 0 ∨ t = 1 :=
    fun t ht => by
      obtain ⟨m, hm⟩ := exists_abs_sub_le hT hTr hc hc0 hG hGi hGs hs1 hcol ht
      rw [hseg, abs_le] at hm
      rcases le_or_gt m k with h3 | h3
      · have h4 : (m : ℝ) ≤ k := by exact_mod_cast h3
        exact Or.inl (Subtype.ext (show (t : ℝ) = 0 by linarith [hm.2, t.2.1]))
      · have h4 : (k : ℝ) + 1 ≤ m := by exact_mod_cast h3
        exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith [hm.1, t.2.2]))
  obtain ⟨e, he, heu, hel, her⟩ := exists_disc_of_homotopic_side hM (hD.isTopologicalManifold hM)
    hSc hc hc0 hinj hε' (a := α.toContinuousMap) hα hαb
    (A := (((α.prod (Path.refl ε)).map hc.continuous).cast (hcol' k h0 ε hε'.le).symm
      (hcol' (k + 1) h1 ε hε'.le).symm).toContinuousMap)
    (b := ((Path.segment x y).map ℓ.continuous).toContinuousMap) (fun t => rfl) hbi
    (fun t => hTr ▸ mem_range_self _) hbc (Path.Homotopic.Quotient.eq.1 hpush)
  -- the disc cuts off a disc from the surface, so the ends are on one circle
  obtain ⟨d, hd, hdD, hdu, hdl⟩ := hb e he heu hel
  obtain ⟨P, hP, hP0, hP1, hne⟩ := exists_path_lowerArc
  have hend : ∀ t, P t ∈ upperArc → (α 0 : M) = d (P t) ∨ (α 1 : M) = d (P t) := fun t ht => by
    obtain ⟨t', ht'⟩ := her.subset (hdu.subset (mem_image_of_mem d ht))
    have h3 : (α t' : M) = d (P t) := ht'
    rcases hαb t' (h3 ▸ hdl (mem_image_of_mem d (hP t))) with rfl | rfl
    exacts [Or.inl h3, Or.inr h3]
  have hdP : ∀ t, d (P t) ∈ range T := fun t => hTr ▸ hdl (mem_image_of_mem d (hP t))
  have hne' : d (P 0) ≠ d (P 1) := fun h => hne (hd.injective h)
  have hmem := fun {s t} => mem_component_of_curve hT (S := D) (f := fun t => d (P t))
    (hd.continuous.comp P.continuous) (fun t => hdD (mem_range_self _)) hdP
    (a := G (u, k)) (b := G (u, (k + 1 : ℤ))) (s := s) (t := t)
  rw [α.source, α.target] at hend
  rcases hend 0 hP0 with e0 | e0 <;> rcases hend 1 hP1 with e1 | e1
  · exact hne' (e0.symm.trans e1)
  · exact hnot (hmem e0.symm e1.symm)
  · exact hnot (hmem e1.symm e0.symm)
  · exact hne' (e0.symm.trans e1)

include hM o hD hinj hTr hμ hc hc0 hG hGi hGs hs hs1 hcol hb in
/-- A path of the surface is not homotopic to a path of the torus that goes from one horizontal line
to a higher one. -/
private theorem false_of_lt [ConnectedSpace M] {p q : ℝ × ℝ} {i j : ℤ} (hp : p.2 = i)
    (hq : q.2 = j) (hij : i < j) {hpD : T (G p) ∈ D} {hqD : T (G q) ∈ D}
    (α : Path (⟨_, hpD⟩ : D) ⟨_, hqD⟩) (Γ : Path p q) (h : (α.map continuous_subtype_val).Homotopic
      (Γ.map (f := fun x => T (G x)) (hT.continuous.comp G.continuous))) : False := by
  obtain ⟨u, v⟩ := p
  obtain ⟨u', v'⟩ := q
  obtain rfl : v = i := hp
  obtain rfl : v' = j := hq
  set ℓ := vline hT.continuous G u with hℓ
  have := hM.t2Space
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨-, -, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hM
  let C : Canon.TwoSidedCut M :=
    { surface := D, collar := c, isCompact := hD.2.1.isCompact, isOpenEmbedding := hc,
      collar_zero := hc0 }
  let κ : Path (u', (j : ℝ)) (u, (j : ℝ)) := (Path.segment u' u).prod (Path.refl (j : ℝ))
  let κD : Path (⟨T (G (u', j)), hqD⟩ : D) ⟨ℓ j, (hG _).2 ⟨j, rfl⟩⟩ :=
    ⟨⟨fun t => ⟨T (G (κ t)), (hG _).2 ⟨j, rfl⟩⟩, by fun_prop⟩, by simp, by simp [hℓ]⟩
  have h1 : Path.Homotopic.Quotient.mk ((α.trans κD).map continuous_subtype_val) =
      stretch ℓ i j := by
    let f : C(ℝ × ℝ, M) := ⟨fun x => T (G x), hT.continuous.comp G.continuous⟩
    have h2 : (Γ.trans κ).Homotopic ((Path.segment (i : ℝ) j).map (f := fun v => (u, v))
      (by fun_prop)) := SimplyConnectedSpace.paths_homotopic _ _
    refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans ?_ (h2.map f))
    rw [Path.map_trans, Path.map_trans]
    exact h.hcomp (Path.Homotopic.refl _)
  obtain ⟨k, η, hη, h2, hk⟩ := C.exists_homotopic_stretch (ℓ := ℓ)
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)) (fun v => hG (u, v))
    (ε := fun k => s (G (u, k))) (fun k => hs1 _ ((hG _).2 ⟨k, rfl⟩))
    continuous_div_add_abs (by simp) (by norm_num) (by norm_num)
    (fun k hk t ht => hcol (u, k) hk t ht) hij (fun t => Subtype.prop _) h1
  exact false_of_crossing hM o hD hinj hT hTr hμ hc hc0 hG hGi hGs hs hs1 hcol hb (u := u) (k := k)
    (h0 := (hG _).2 ⟨k, rfl⟩) (h1 := (hG _).2 ⟨k + 1, rfl⟩) hk
    ⟨⟨fun t => ⟨η t, hη t⟩, by fun_prop⟩, Subtype.ext η.source, Subtype.ext η.target⟩ h2

end Ruled

/-- The statement for a slope that is not that of the meridian. -/
private theorem IsDiscBoundaryIncompressible.rel_of_rat {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (o : TopManifold.Orientation 3 M) {D : Set M} (hb : IsDiscBoundaryIncompressible D)
    (hD : TopManifold.IsProperSubmanifold 3 2 D) (h2 : Canon.IsTwoSided D)
    (hinj : Canon.IsPi1Injective D) {T : Canon.Torus → M} (hT : IsEmbedding T)
    (hTr : range T = TopManifold.boundary 3 M) {r : ℚ} (hrep : ∀ a ∈ T ⁻¹' D,
      (Canon.Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy (connectedComponentIn (T ⁻¹' D) a)) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) D := by
  rintro ⟨x, hxD⟩ ⟨y, hyD⟩ α hx hy ⟨β, hβ, hαβ⟩
  obtain ⟨a, rfl⟩ : x ∈ range T := hTr ▸ hx
  obtain ⟨b, rfl⟩ : y ∈ range T := hTr ▸ hy
  obtain ⟨β', rfl⟩ := exists_path_map_eq hT (hβ.trans hTr.ge)
  obtain ⟨μ, hμ⟩ := exists_circles_of_isRepresentedBy hrep
  obtain ⟨c, G, s, hc, hc0, hG, hGi, hlift, hs, hs1, hcol⟩ := Canon.exists_ruling hT
    (hM.boundary_eq_other.symm.trans hTr.symm) hD.2.1 (hD.isTopologicalManifold hM).toOther
    ⟨a, hxD⟩ hrep h2
  have hGs : Surjective G := fun y => by
    obtain ⟨ω, hω⟩ := hlift (.const I y)
    exact ⟨ω 0, hω 0⟩
  obtain ⟨ω, hω⟩ := hlift β'
  obtain rfl : G (ω 0) = a := (hω 0).trans β'.source
  obtain rfl : G (ω 1) = b := (hω 1).trans β'.target
  have key := @false_of_lt M _ _ D T hM o hD hinj hT hTr μ hμ c hc hc0 G s hG hGi hGs hs hs1 hcol
    hb _
  obtain ⟨i, hi⟩ := (hG (ω 0)).1 hxD
  obtain ⟨j, hj⟩ := (hG (ω 1)).1 hyD
  let f : C(ℝ × ℝ, M) := ⟨fun x => T (G x), hT.continuous.comp G.continuous⟩
  let Γ : Path (ω 0) (ω 1) := ⟨ω, rfl, rfl⟩
  have hΓ : (α.map continuous_subtype_val).Homotopic (Γ.map f.continuous) := by
    rwa [show Γ.map f.continuous = β'.map hT.continuous from
      Path.ext (funext fun t => congrArg T (hω t))]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (key hi hj hij α Γ hΓ).elim
  · -- the path stays on one horizontal line
    have hΛ : ∀ t, T (G (Path.segment (ω 0) (ω 1) t)) ∈ D := fun t => (hG _).2 ⟨i, by
      simp [AffineMap.lineMap_apply, hi, hj]⟩
    refine ⟨⟨⟨fun t => ⟨_, hΛ t⟩, by fun_prop⟩, by simp, by simp⟩,
      fun t => hTr ▸ mem_range_self _, IsPi1Injective.homotopic_of_map_homotopic hinj ?_⟩
    exact hΓ.trans ((SimplyConnectedSpace.paths_homotopic Γ (Path.segment _ _)).map f)
  · exact (key hj hi hij α.symm Γ.symm hΓ.symm₂).elim

/-- A two-sided surface without boundary compressing discs, injective on fundamental groups and with
a boundary slope in an oriented 3-manifold bounded by a torus, is boundary-incompressible for all
paths with fixed ends. -/
theorem IsDiscBoundaryIncompressible.rel_of_isRepresentedBy {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (o : TopManifold.Orientation 3 M) {D : Set M} (hb : IsDiscBoundaryIncompressible D)
    (hD : TopManifold.IsProperSubmanifold 3 2 D) (h2 : Canon.IsTwoSided D)
    (hinj : Canon.IsPi1Injective D) {T : Canon.Torus → M} (hT : IsEmbedding T)
    (hTr : range T = TopManifold.boundary 3 M) {r : OnePoint ℚ} (hrep : ∀ a ∈ T ⁻¹' D,
      (Canon.Slope.ofRat r).IsRepresentedBy (connectedComponentIn (T ⁻¹' D) a)) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) D := by
  induction r using OnePoint.rec with
  | coe r => exact hb.rel_of_rat hM o hD h2 hinj hT hTr hrep
  | infty =>
    -- the factors of the torus are exchanged
    let e : Canon.Torus ≃ₜ Canon.Torus := Homeomorph.prodComm Circle Circle
    refine hb.rel_of_rat hM o hD h2 hinj (hT.comp e.isEmbedding)
      ((e.surjective.range_comp T).trans hTr) (r := 0) fun a ha => ?_
    obtain ⟨c, hc, hcr, h1, h2⟩ :=
      Knot.exists_parametrisation_of_isRepresentedBy (h := isCoprime_one_left) (hrep (e a) ha)
    have hr : range (e ∘ c) = connectedComponentIn ((T ∘ e) ⁻¹' D) a := by
      rw [range_comp, hcr, e.image_connectedComponentIn (s := T ⁻¹' D) ha, e.image_eq_preimage_symm]
      rfl
    rw [← hr]
    exact Canon.isRepresentedBy_range_of_degree (p := 0) (q := 1) isCoprime_one_right
      ((e : C(Canon.Torus, Canon.Torus)).comp c) (e.injective.comp hc)
      ((Circle.degree_eq_of_homotopic h2.symm).trans (Circle.degree_zpow 1))
      ((Circle.degree_eq_of_homotopic h1.symm).trans (Circle.degree_zpow 0))

end Manifold3
