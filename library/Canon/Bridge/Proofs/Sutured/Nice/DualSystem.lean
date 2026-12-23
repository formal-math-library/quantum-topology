/-
A curve system read with the two families exchanged and the surface turned over.
-/
import Canon.Bridge.Proofs.Sutured.Nice.LineIso
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DartTransfer
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Kuperberg.Swap

/-!
# The exchanged system

With alpha and beta exchanged and the opposite orientation, a transverse system has the bands of
the old one with the two sides exchanged, and its map is the old map with the two kinds of edges
exchanged, the parities being kept.

## Main definitions and results

* `Sutured.Nice.dualFrame`: the frame of the exchanged system.
* `Sutured.Nice.dualDart`: the dart in the place of a dart.
* `Sutured.Nice.dualIso`: the isomorphism with the exchanged map.
-/

noncomputable section

open Set Filter Topology Function Canon.Floer.Heegaard
open scoped Manifold ContDiff

namespace Sutured.Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The circles of the exchanged system. -/
theorem circle_swap (a : Bool) (i : Fin m) : H.swap.circle a i = H.circle (!a) i := by
  cases a <;> rfl

/-- Turning the strip over. -/
def reflectStrip : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ)

/-- Turning the strip over reverses its orientation. -/
theorem preservesOrientation_reflectStrip :
    Canon.PreservesOrientation reflectStrip.toLinearMap Nice.pairOrientation
      (-Nice.pairOrientation) := by
  refine (Canon.preservesOrientation_or_neg ?_ _ _).resolve_left fun h => ?_
  · exact Function.Involutive.bijective fun q => by simp [reflectStrip]
  · rw [Canon.preservesOrientation_self_iff_det_pos,
      show reflectStrip.toLinearMap =
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) from rfl,
      LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      ← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul] at h
    norm_num at h

/-- A band with the sides exchanged is oriented for the opposite orientation. -/
theorem isOrientedBand_reflectStrip {e : ℝ × ℝ → S} (he : Nice.IsOrientedBand o e) :
    Nice.IsOrientedBand (-o) (e ∘ reflectStrip) := by
  have hr : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) reflectStrip q := fun q =>
    reflectStrip.differentiableAt.mdifferentiableAt
  have hd : ∀ q, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ reflectStrip) q =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (reflectStrip q)).comp reflectStrip := fun q => by
    rw [mfderiv_comp q (he.1.contMDiff.mdifferentiableAt (by simp)) (hr q), mfderiv_eq_fderiv,
      reflectStrip.fderiv]
    rfl
  have hinv : Involutive reflectStrip := fun q => by ext <;> simp [reflectStrip]
  refine ⟨⟨he.1.contMDiff.comp reflectStrip.contDiff.contMDiff, fun x s => ?_, fun p q h => ?_,
    fun q => ?_⟩, fun q => ?_⟩
  · exact he.1.periodic x (-s)
  · obtain ⟨h1, n, hn⟩ := he.1.injective_mod _ _ h
    exact ⟨by simpa [reflectStrip] using h1, n, by simpa [reflectStrip] using hn⟩
  · rw [hd]
    exact (he.1.bijective_mfderiv _).comp hinv.bijective
  · rw [Canon.differential, hd]
    exact preservesOrientation_reflectStrip.comp
      (Canon.preservesOrientation_neg_iff.2 (he.2 (reflectStrip q)))

variable (G : H.CurveFrame o)

/-- The frame of the exchanged system: the same bands with the sides exchanged. -/
def dualFrame : H.swap.CurveFrame (-o) where
  isTransverse p hp := (G.isTransverse p (H.crossings_swap ▸ hp)).map
    CurveSystem.CrossingChart.flip
  band a i := G.band (!a) i ∘ reflectStrip
  isOrientedBand a i := isOrientedBand_reflectStrip (G.isOrientedBand _ i)
  range_core a i := by
    rw [circle_swap, ← G.range_core]
    simp [reflectStrip]
  disjoint a i j hij := by
    simp only [Function.onFun, circle_swap]
    exact G.disjoint _ hij

/-- The cores are the same. -/
theorem core_dualFrame (a : Bool) (i : Fin m) (t : ℝ) :
    (dualFrame G).core a i t = G.core (!a) i t := by
  simp [dualFrame, CurveSystem.CurveFrame.core, reflectStrip]

/-- The times of crossings are the same. -/
theorem times_dualFrame (a : Bool) (i : Fin m) : (dualFrame G).times a i = G.times (!a) i := by
  simp only [CurveSystem.CurveFrame.times, core_dualFrame, H.crossings_swap]

/-- A quadrant of the old chart lies in one of the new chart. -/
theorem exists_dualQuadrant (d : H.Dart) :
    ∃ r, ∀ᶠ z in 𝓝 (d.1 : S),
      (CurveSystem.dartChart G.isTransverse d.1).chart z ∈ CurveSystem.openQuadrant d.2 →
        z ∈ (CurveSystem.dartChart (dualFrame G).isTransverse
            ⟨d.1, H.crossings_swap.symm ▸ d.1.2⟩).chart.source ∧
          (CurveSystem.dartChart (dualFrame G).isTransverse
            ⟨d.1, H.crossings_swap.symm ▸ d.1.2⟩).chart z ∈ CurveSystem.openQuadrant r := by
  set c := CurveSystem.dartChart G.isTransverse d.1
  set c' := CurveSystem.dartChart (dualFrame G).isTransverse
    (⟨d.1, H.crossings_swap.symm ▸ d.1.2⟩ : H.swap.crossings)
  set f := c'.chart.transHomeomorph diagonalFlip.toHomeomorph
  have hfl : ∀ z l, f z l = c'.chart z (Equiv.swap 0 1 l) := fun z l => by
    simp [f, diagonalFlip_apply]
  have hs : (d.1 : S) ∈ f.source := by simpa [f] using c'.mem_source
  have hev : ∀ᶠ z in 𝓝 (d.1 : S),
      (f z 0 = 0 → c.chart z 0 = 0) ∧ (f z 1 = 0 → c.chart z 1 = 0) := by
    filter_upwards [c.chart.open_source.mem_nhds c.mem_source,
      c'.chart.open_source.mem_nhds c'.mem_source] with z hz hz'
    refine ⟨fun h => (c.beta_iff z hz).1 ?_, fun h => (c.alpha_iff z hz).1 ?_⟩
    · rw [hfl, Equiv.swap_apply_left] at h
      exact (c'.alpha_iff z hz').2 h
    · rw [hfl, Equiv.swap_apply_right] at h
      exact (c'.beta_iff z hz').2 h
  obtain ⟨q, hq⟩ := exists_openQuadrant_eventually c.mem_source hs c.apply_eq_zero hev d.2
  refine ⟨![0, 3, 2, 1] q, ?_⟩
  filter_upwards [hq, c'.chart.open_source.mem_nhds c'.mem_source] with z h hz hd
  obtain ⟨h0, h1⟩ := h hd
  rw [hfl, Equiv.swap_apply_left] at h0
  rw [hfl, Equiv.swap_apply_right] at h1
  refine ⟨hz, ?_⟩
  fin_cases q <;>
    simp [CurveSystem.openQuadrant, CurveSystem.quadrant] at h0 h1 ⊢ <;> constructor <;> linarith

/-- The dart in the place of a dart. -/
def dualDart (d : H.Dart) : H.swap.Dart :=
  (⟨d.1, H.crossings_swap.symm ▸ d.1.2⟩, (exists_dualQuadrant G d).choose)

variable {G}

/-- Where the new dart is. -/
theorem dartAt_dualDart {b : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (hd : G.DartAt b i t σ v d) :
    (dualFrame G).DartAt (!b) i t σ (!v) (dualDart G d) := by
  refine ⟨?_, ?_⟩
  · rw [core_dualFrame, Bool.not_not]
    exact hd.1
  have hband : ∀ u w, (dualFrame G).band (!b) i (t + u, w) = G.band b i (t + u, -w) := fun u w => by
    simp [dualFrame, reflectStrip]
  have hn : ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᶠ w in 𝓝[≠] (0 : ℝ),
      (CurveSystem.dartChart G.isTransverse d.1).chart (G.band b i (t + u, w)) ∈
        CurveSystem.openQuadrant d.2 →
      G.band b i (t + u, w) ∈ (CurveSystem.dartChart (dualFrame G).isTransverse
          (dualDart G d).1).chart.source ∧
        (CurveSystem.dartChart (dualFrame G).isTransverse (dualDart G d).1).chart
          (G.band b i (t + u, w)) ∈ CurveSystem.openQuadrant (dualDart G d).2 :=
    CurveSystem.CurveFrame.tendsto_band (by
      rw [show G.core b i t = (d.1 : S) from hd.1.symm]
      exact (exists_dualQuadrant G d).choose_spec)
  have hneg : Tendsto (fun w : ℝ => -w) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_neg.tendsto' 0 0 neg_zero),
      eventually_nhdsWithin_of_forall fun w hw => neg_ne_zero.2 hw⟩
  filter_upwards [hd.2, hn] with u h1 h2
  filter_upwards [hneg.eventually (h1.and h2)] with w hw hu hv
  rw [hband]
  exact hw.2 (hw.1 hu (by rw [CurveSystem.CurveFrame.sgn_not] at hv; linarith)).2

variable (G)

/-- Different darts go to different ones. -/
theorem dualDart_injective : Injective (dualDart G) := fun d d' h => by
  obtain ⟨i, t, σ, v, hd⟩ := G.exists_dartAt true d
  obtain ⟨i', t', σ', v', hd'⟩ := G.exists_dartAt true d'
  obtain ⟨rfl, rfl, hv, n, rfl⟩ := (dartAt_dualDart hd).rep_eq (h.symm ▸ dartAt_dualDart hd')
  obtain rfl : v' = v := Bool.not_inj hv
  exact (hd.add_int n).eq hd'

/-- An axis of the old system is the other axis of the new one. -/
theorem dualDart_flipDart (b : Bool) (d : H.Dart) :
    dualDart G (H.flipDart b d) = H.swap.flipDart (!b) (dualDart G d) := by
  obtain ⟨i, t, σ, v, hd⟩ := G.exists_dartAt b d
  exact (dartAt_dualDart hd.flip_side).eq (dartAt_dualDart hd).flip_side

variable [T2Space S]

/-- The darts of the system and of the exchanged one. -/
def dualEquiv : H.Dart ≃ H.swap.Dart :=
  Equiv.ofBijective (dualDart G) <| by
    have := (dualFrame G).finite_crossings.to_subtype
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨dualDart_injective G, ?_⟩
    simp [Nat.card_prod, H.crossings_swap]

/-- An edge of the old system is an edge of the new one. -/
theorem edgeStep_dualDart (b : Bool) (d : H.Dart) :
    (dualFrame G).edgeStep (!b) (dualDart G d) = dualDart G (G.edgeStep b d) := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd'⟩ :=
    CurveSystem.CurveFrame.joined_edgeStep (F := G) b d
  refine CurveSystem.CurveFrame.edgeStep_eq
    ⟨i, t, t', σ, !v, hlt, fun x h1 h2 => ?_, dartAt_dualDart hd, dartAt_dualDart hd'⟩
  rw [times_dualFrame, Bool.not_not]
  exact hfree x h1 h2

omit [T2Space S] in
/-- The parity of a dart is kept. -/
theorem parity_dualDart (d : H.Dart) :
    decide ((dualDart G d).2.val % 2 = 1) = decide (d.2.val % 2 = 1) := by
  obtain ⟨i, t, σ, v, hd⟩ := G.exists_dartAt true d
  rw [(dartAt_dualDart hd).parity, hd.parity]
  cases σ <;> cases v <;> rfl

omit [T2Space S] in
/-- The region of a dart is kept. -/
theorem regionSet_dualDart (d : H.Dart) :
    H.swap.regionSet (CurveSystem.dartRegion (dualFrame G).isTransverse (dualDart G d)) =
      H.regionSet (CurveSystem.dartRegion G.isTransverse d) := by
  obtain ⟨i, t, σ, v, hd⟩ := G.exists_dartAt true d
  obtain ⟨u, ⟨hu1, hu2⟩, hup⟩ := (((CurveSystem.CurveFrame.tendsto_sgn_mul σ).eventually
    (hd.2.and ((dartAt_dualDart hd).2))).and
      (CurveSystem.CurveFrame.eventually_sgn_mul_pos σ)).exists
  have hneg : Tendsto (fun w : ℝ => -w) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_neg.tendsto' 0 0 neg_zero),
      eventually_nhdsWithin_of_forall fun w hw => neg_ne_zero.2 hw⟩
  obtain ⟨w, ⟨h1, h2⟩, hwp⟩ := (((CurveSystem.CurveFrame.tendsto_sgn_mul v).eventually
    (hu1.and (hneg.eventually hu2))).and
      (CurveSystem.CurveFrame.eventually_sgn_mul_pos v)).exists
  have h2' := h2 hup (by rw [CurveSystem.CurveFrame.sgn_not]; linarith)
  rw [show (dualFrame G).band (!true) i (t + Nice.sgn σ * u, -(Nice.sgn v * w)) =
    G.band true i (t + Nice.sgn σ * u, Nice.sgn v * w) by simp [dualFrame, reflectStrip]] at h2'
  rw [CurveSystem.regionSet_eq_connectedComponentIn
      (CurveSystem.mem_regionSet_dartRegion _ _ h2'.1 h2'.2),
    CurveSystem.regionSet_eq_connectedComponentIn
      (CurveSystem.mem_regionSet_dartRegion _ _ (h1 hup hwp).1 (h1 hup hwp).2), H.complement_swap]

/-- The exchanged map is the map of the exchanged system. -/
def dualIso (A B : S → Prop) :
    LineMap.Iso (LineMap.swap ⟨G.toSquareMap, fun d => A d.1, fun d => B d.1⟩)
      ⟨(dualFrame G).toSquareMap, fun d => B d.1, fun d => A d.1⟩ where
  toEquiv := dualEquiv G
  sA d := edgeStep_dualDart G false d
  sB d := edgeStep_dualDart G true d
  fA d := (dualDart_flipDart G false d).symm
  fB d := (dualDart_flipDart G true d).symm
  parity d := parity_dualDart G d
  marked := fun (d : H.Dart) => by
    show (∃ l, H.base l ∈ H.swap.regionSet
        (CurveSystem.dartRegion (dualFrame G).isTransverse (dualDart G d))) ↔
      ∃ l, H.base l ∈ H.regionSet (CurveSystem.dartRegion G.isTransverse d)
    rw [regionSet_dualDart]
  fixedA _ := Iff.rfl
  fixedB _ := Iff.rfl

end Sutured.Nice
