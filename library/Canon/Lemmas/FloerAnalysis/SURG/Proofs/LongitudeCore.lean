/-
The knot of a frame of the surgery triangle is the core dual to its third family.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.DualCore
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleDiagrams
import Canon.Lemmas.Manifold3.SurfaceIsotopyExtension
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.MeridianCore
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.GraphPush

/-!
# The dual core of the third family

The upper circles that fill the tube of a knot by itself are, up to a small isotopy of the surface,
the cores of the tunnels and a meridian of the tube.  The isotopy extends to the manifold and keeps
the knot, so the knot is the core dual to one of these circles.

## Main results

* `FloerAnalysis.Surgery.SurfaceCollar.exists_homeomorph_of_family`: the extension.
* `FloerAnalysis.Surgery.IsTriangleCoordinates.exists_isDualCore`: the dual core.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBandFamily)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

/-- **Isotopies of the surface extend** to the manifold: the end of one is a homeomorphism that
keeps the tube with tunnels and the knot. -/
theorem SurfaceCollar.exists_homeomorph_of_family (h : SurfaceCollar oY T φ oX C)
    {G : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hG : Continuous fun p : ℝ × S => G p.1 p.2)
    (h0 : ∀ x, G 0 x = x) :
    ∃ e : Y ≃ₜ Y, e '' tunnelBody T φ = tunnelBody T φ ∧ e '' range (K 0) = range (K 0) ∧
      ∀ x, e ((level C ∘ Φ) x) = (level C ∘ Φ) (G 1 x) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  set u : S × ℝ → Y := fun p => C (Φ p.1, p.2) with hu
  have hopen : Topology.IsOpenEmbedding u :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      h.isLocalDiffeomorph.contMDiff.continuous h.injective h.isLocalDiffeomorph.isOpenMap).comp
      (Φ.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  obtain ⟨e, heu, he0, hid⟩ := exists_homeomorph_of_collar hopen
    (Ψ := fun p => G (1 - (p.1 : ℝ)) p.2)
    (hG.comp (by fun_prop : Continuous fun p : unitInterval × S => (1 - (p.1 : ℝ), p.2)))
    (fun t => (G (1 - (t : ℝ))).bijective) (fun y => by simp [h0]) one_pos
  have hmem : ∀ x, e x ∈ tunnelBody T φ ↔ x ∈ tunnelBody T φ := fun x => by
    by_cases hx : ∃ p, u p = x
    · obtain ⟨⟨y, r⟩, rfl⟩ := hx
      obtain ⟨y', hy'⟩ := heu y r
      rw [hy']
      exact (h.mem_body_iff _ _).trans (h.mem_body_iff _ _).symm
    · rw [hid x fun y r _ e' => hx ⟨(y, r), e'⟩]
  refine ⟨e, ?_, (image_congr ?_).trans (image_id' _), fun x => ?_⟩
  · ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ (hmem y).2 hy,
      fun hx => ⟨e.symm x, (hmem _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply x⟩⟩
  · rintro _ ⟨b, rfl⟩
    exact hid _ fun y r _ e' => (K.mem_complement _).1 (h.mem_complement _) 0 b e'.symm
  · have := he0 x
    simpa [hu] using this

variable [RiemannSurface S] {a₀ θ₀ R : ℝ}

/-- The two axes of the torus of a frame have a crossing chart where they meet. -/
theorem TriangleFrame.exists_isCrossingChart (F : TriangleFrame S t) :
    ∃ c, IsCrossingChart univ (range (graphCircle F.longitudeChart 0))
      (range (graphCircle F.meridianChart 0)) (F.torus (0, 0)) c := by
  have hX := (F.crosses_upper F.radius_pos F.radius_lt le_rfl).2.1 (Fin.last t) (Fin.last t)
  simp only [TriangleFrame.meridianSystem, TriangleFrame.longitudeSystem, Fin.snoc_last] at hX
  have hm := F.isSmoothEmbedding_meridianSystem (Fin.last t)
  simp only [TriangleFrame.meridianSystem, Fin.snoc_last] at hm
  have h := MOV.exists_isCrossingChart_of_crosses
    (TorusChart.isCurveFamily (c := fun _ : Fin 1 => graphCircle F.longitudeChart 0)
      (fun _ => F.isSmoothEmbedding_longitude) fun i j hij => absurd (Subsingleton.elim i j) hij)
    (TorusChart.isCurveFamily (c := fun _ : Fin 1 => graphCircle F.meridianChart 0)
      (fun _ => hm) fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ u v e h => hX v u e.symm (by
      rw [← neg_eq_zero, ← h]
      simp [Complex.mul_im]
      ring)) (p := F.torus (0, 0))
  simp only [circleSet, iUnion_const] at h
  refine h ⟨?_, ?_⟩
  · rw [F.range_longitude]
    exact ⟨0, rfl⟩
  · rw [F.range_meridian]
    exact ⟨0, rfl⟩

/-- **The knot is the core dual to the third family** of a frame in coordinates, for small
widths. -/
theorem IsTriangleCoordinates.exists_isDualCore {F : TriangleFrame S t}
    (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ) :
    ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → TurnedTwoHandleTriple.IsDualCore (tunnelBody T φ)
      (fun k => (level C ∘ Φ) ∘ F.longitudeSystem ε k) (range (K 0)) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hι : Topology.IsEmbedding (level C ∘ Φ) :=
    (((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding
      fun x y e => Φ.injective (congrArg Prod.fst (h.injective e))).isEmbedding
  -- the cores and the longitude
  have hcore : TurnedTwoHandleTriple.IsDualCore (tunnelBody T φ)
      (fun k => (level C ∘ Φ) ∘ F.coreLongitude k) (range (K 0)) := by
    have hfr : range (level C ∘ Φ) = frontier (tunnelBody T φ) :=
      (Φ.surjective.range_comp _).trans h.range_level
    have htorus (v : ℝ) : (level C ∘ Φ) (F.torus (0, v)) =
        tubeAnnulus T θ₀ (1, Circle.exp (a₀ - 2 * π * v)) := by
      rw [H.level_torus _ (mem_cross.2 (Or.inl ⟨0, by simpa using H.pos⟩)), torusPlane, torusCoord,
        tubeAnnulus_exp]
      simp
    have hpar : (range fun u => tubeAnnulus T θ₀ (1, u)) =
        (level C ∘ Φ) '' range (graphCircle F.meridianChart 0) := by
      rw [F.range_meridian, ← range_comp]
      refine subset_antisymm (range_subset_iff.2 fun u => ?_)
        (range_subset_iff.2 fun v => ⟨_, (htorus v).symm⟩)
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨(a₀ - s) / (2 * π), (htorus _).trans (by
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', sub_sub_cancel])⟩
    obtain ⟨c, hc⟩ := F.exists_isCrossingChart
    have hcross := hc.exists_image hι
    rw [htorus, image_univ, hfr, ← hpar, ← range_comp, mul_zero, sub_zero] at hcross
    first
      | have key := @isDualCore_of_range_eq
      | run_tac
          -- temporary diagnostic: report the available lemmas on dual cores, and fail
          let env ← Lean.getEnv
          let mut names : Lean.MessageData := m!"Lemmas on dual cores:\n"
          let mut types : Lean.MessageData := m!"Statements:\n"
          for (n, c) in env.constants.map₁.toList do
            if let Lean.Name.str _ s := n then
              if (s.splitOn "DualCore").length > 1 then
                names := names ++ m!"{n}\n"
                types := types ++ m!"{n} : {c.type}\n"
          throwError (names ++ types)
    refine key (a₀ := a₀) hφ (fun k => hι.comp ?_) (fun k => ?_)
      (hpar.trans_subset ((image_subset_range _ _).trans_eq hfr))
      (by simpa only [TriangleFrame.coreLongitude, Fin.snoc_last] using hcross)
    · induction k using Fin.lastCases with
      | last => simpa [TriangleFrame.coreLongitude] using F.isSmoothEmbedding_longitude.isEmbedding
      | cast i =>
        simpa [TriangleFrame.coreLongitude] using ((F.isBand i).isSmoothEmbedding_graph
          (h := 0) contDiff_const (fun _ => rfl) fun _ => by simp).isEmbedding
    · rw [range_comp]
      induction k using Fin.lastCases with
      | last =>
        simp only [TriangleFrame.coreLongitude, upperCircle, Fin.snoc_last, F.range_longitude]
        rw [← range_comp, show slopeLoop T 1 0 0 1 (fun _ => a₀) = fun u : Circle =>
          T 0 (a₀, (u : ℂ)) from funext fun u => by simp [slopeLoop]]
        have hlon (v : ℝ) : (level C ∘ Φ) (F.torus (v, 0)) =
            T 0 (a₀, (Circle.exp (θ₀ + 2 * π * v) : ℂ)) := by
          rw [H.level_torus _ (mem_cross.2 (Or.inr ⟨0, by simpa using H.pos⟩)), torusPlane,
            torusCoord, mul_zero, sub_zero]
        refine subset_antisymm (range_subset_iff.2 fun v => ⟨_, (hlon v).symm⟩)
          (range_subset_iff.2 fun u => ?_)
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        exact ⟨(s - θ₀) / (2 * π), (hlon _).trans (by
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', add_sub_cancel])⟩
      | cast i =>
        simp only [TriangleFrame.coreLongitude, upperCircle, Fin.snoc_castSucc]
        rw [F.range_band_graph i (h := 0) fun _ => rfl]
        exact H.range_core i
  obtain ⟨δ, hδ, hpush⟩ := FurtherProofs.KuperbergFramed.exists_graphPush (K := ∅)
    (⟨F.isBand, F.band_disjoint, fun _ _ _ => notMem_empty _⟩ : IsBandFamily ∅ F.band)
  refine ⟨δ / 2, half_pos hδ, fun ε hε hεδ => ?_⟩
  obtain ⟨G, hG, -, h0, h1, O, -, hO, hmid, -⟩ := hpush 0
    (fun s => 2 * ε * Real.sin (s - π / 3)) (by simp) (by fun_prop)
    (fun s => by
      simp only [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi])
    fun s => by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
      nlinarith [Real.abs_sin_le_one (s - π / 3), abs_nonneg (Real.sin (s - π / 3))]
  obtain ⟨e, heB, heK, he⟩ := h.exists_homeomorph_of_family (Φ := Φ) hG.continuous h0
  have key := hcore.image e
  rw [heB, heK] at key
  refine (congrArg (fun c => TurnedTwoHandleTriple.IsDualCore (tunnelBody T φ) c (range (K 0)))
    (funext fun k => funext fun u => ?_)).mp key
  rw [comp_apply, comp_apply, he]
  refine congrArg (level C ∘ Φ) ?_
  induction k using Fin.lastCases with
  | last =>
    simp only [TriangleFrame.coreLongitude, TriangleFrame.longitudeSystem, Fin.snoc_last]
    refine hO 1 _ (hmid fun hm => ?_)
    obtain ⟨i, p, ⟨-, hp⟩, hpu⟩ := mem_iUnion.1 hm
    exact F.band_ne_torus i p ((abs_le.2 hp).trans_lt (by norm_num)) _ (F.longitude_mem_cross _) hpu
  | cast i =>
    simp only [TriangleFrame.coreLongitude, TriangleFrame.longitudeSystem, Fin.snoc_castSucc]
    refine (h1 i _).trans (congrArg (F.band i) (Prod.ext rfl ?_))
    simp

end FloerAnalysis.Surgery

end
