/-
The winding family and the cores: a nice diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.ISO.LensFamily
import Canon.Lemmas.FloerAnalysis.ISO.LensTable
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FloerAnalysis.SURG.WindingComplement
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts

/-!
# The distinguished point of the winding family and the cores

Each translate meets its core twice, so the two bound two lenses in its band, and the wound
longitude meets the meridian once.  Every other region holds the basepoint, as the surface is
connected off the bands, the wound longitude and the meridian.  So the diagram of the winding
family and the cores is nice.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.thetaDiagram`: the pair of the winding family and the cores.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_lensTable`: the table of the regions.
* `FloerAnalysis.Surgery.WindingFrame.isNiceDiagram_winding_core`: niceness.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ) {t : ℝ}

omit [RiemannSurface S] [Nonempty S] in
/-- The bands of a frame are positive at angle zero. -/
theorem isPositiveAt_band (j : Fin d) : IsPositiveAt (F.band j) 0 := by
  have h := F.band_pos j (0, 0) (by simp)
  have hd := (((F.isBand j).contMDiff (0, 0)).mdifferentiableAt (by simp)).mfderiv
  simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, chartAt_self_eq, mfld_simps] at hd
  rw [hd] at h
  exact h

omit [Nonempty S] in
/-- Bands in which the translates are the cores and the cores the graphs, off the strip of the
meridian and the longitude, with the distinguished point at angle zero. -/
theorem exists_lensBands : ∃ (n : ℕ) (em : Fin n → Fin d) (G : Fin n → ℝ × ℝ → S),
    Injective em ∧ range em = {F.μ}ᶜ ∧
      IsBandFamily (F.band F.μ '' {p | |p.2| < 1} ∪ range F.long) G ∧
      (∀ i, IsPositiveAt (G i) 0) ∧
      (∀ i, range (F.winding a b (em i)) = range fun u => G i (u, 0)) ∧
      (∀ i, range (F.core (em i)) = range fun u => G i (u, lensHeight u)) ∧
      ∀ i, F.winding a b (em i) (Circle.exp (F.thetaAngle (em i))) = G i (0, 0) := by
  classical
  set e := Fintype.equivFin {j : Fin d // j ≠ F.μ}
  set em : Fin (Fintype.card {j : Fin d // j ≠ F.μ}) → Fin d := fun i => (e.symm i).1
  have hemr : range em = {F.μ}ᶜ := by
    rw [show em = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp]
    exact Subtype.range_coe
  have hem : Injective em := Subtype.val_injective.comp e.symm.injective
  have hne : ∀ i, em i ≠ F.μ := fun i => (e.symm i).2
  have hfam : IsBandFamily (F.band F.μ '' {p | |p.2| < 1} ∪ range F.long)
      fun i => F.band (em i) := by
    refine ⟨fun i => F.isBand _, fun i j p q hp hq h => hem (F.band_disjoint _ _ p q hp hq h),
      fun i p hp => ?_⟩
    rintro (⟨q, hq, he⟩ | ⟨u, hu⟩)
    · exact hne i (F.band_disjoint _ _ q p hq hp he).symm
    · exact F.long_notMem_band _ p u (hne i) hp hu
  have hw : ∀ s, wave ((1 / 4 : ℝ), (0 : ℝ)) s = translateHeight s := fun s => by
    simp [wave, translateHeight]
    ring
  obtain ⟨G, hG, hpos, h0, h1, htop, -⟩ :=
    hfam.exists_waveBands (v := ((1 / 4 : ℝ), (0 : ℝ))) (v' := 0) (by norm_num) (by simp) (by simp)
  refine ⟨_, em, G, hem, hemr, hG, hpos, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [h0, hfam.range_bandCurve, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun s => (F.winding_exp a b (hne i) s).trans (by rw [hw]))
  · rw [h1, hfam.range_bandCurve, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun s => (F.core_exp (em i) s).trans (by simp [wave]))
  · have hp : IsPositiveAt (F.band (em i)) 0 := F.isPositiveAt_band _
    have harg : waveArg ((1 / 4 : ℝ), (0 : ℝ)) 0 = π := by
      rw [waveArg, Complex.arg_eq_pi_iff]
      norm_num
    rw [htop, topPoint, topAngle, if_pos hp, add_zero, harg, thetaAngle, if_neg (hne i),
      F.winding_exp a b (hne i), hw]

variable (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0)

/-- The diagram of the winding family and the cores with a basepoint on the middle radius. -/
abbrev thetaDiagram : PointedDiagram :=
  (F.tripleAt a b ht h0).pair 1 2 (by decide)

/-- **The table of the winding family and the cores.**  The lenses of the translates and their
cores are the regions without the basepoint, the two of a band with their corners on one translate and the first at the distinguished point;
the crossing of the wound longitude with the meridian has no quarter in one of them. -/
theorem exists_lensTable : ∃ (n : ℕ)
    (T : RegionTable (range ∘ (F.thetaDiagram a b ht h0).lower)
      (range ∘ (F.thetaDiagram a b ht h0).upper)
      (range (F.thetaDiagram a b ht h0).w) (Fin n × Bool)
      ((Fin n × Bool) ⊕ Unit)),
    (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      (∀ j, T.quarter (.inr ()) j = none) ∧ (0 < n → 2 ≤ d) ∧
      ∃ em : Fin n → Fin d, Injective em ∧ range em = {F.μ}ᶜ ∧
        (∀ c, ∃ u, F.winding a b (em c.1) u = (T.crossing (.inl c)).1) ∧
        ∀ i, F.winding a b (em i) (Circle.exp (F.thetaAngle (em i))) =
          (T.crossing (.inl (i, true))).1 := by
  classical
  obtain ⟨n, em, G, hem, hemr, hG, hpos, hlow, hup, htheta⟩ := F.exists_lensBands a b
  have : CompactSpace S := F.isOfType.compactSpace
  have hne : ∀ i, em i ≠ F.μ := fun i =>
    (show em i ∈ ({F.μ}ᶜ : Set (Fin d)) from hemr ▸ mem_range_self i)
  have hex : ∀ j, j ≠ F.μ → ∃ i, em i = j := fun j hj =>
    show j ∈ range em from hemr.symm ▸ hj
  set A : Set S := curveUnion (range ∘ F.winding a b)
  set B : Set S := curveUnion (range ∘ F.core)
  -- the points off the bands
  have hcoreμ : ∀ u, F.core F.μ u ∈ F.band F.μ '' {p | |p.2| < 1} := fun u => by
    obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
    exact ⟨(s, 0), by simp, hs.symm⟩
  have hwound : ∀ u, F.winding a b F.μ u ∈ F.band F.μ '' {p | |p.2| < 1} ∪ range F.long :=
    fun u => by
    rcases F.winding_cases a b F.μ u with ⟨h, -⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, -, hs⟩
    · exact absurd rfl h
    · exact Or.inl ⟨(_, θ), hθ.trans (by norm_num), hs.symm⟩
    · exact Or.inr ⟨u, hs.symm⟩
  have hlens : IsLensFamily A B G := by
    refine ⟨hG.isBand, hG.eq_of_apply_eq, hpos, fun i p hp => ?_, fun i p hp => ?_⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      constructor
      · intro h
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
        rcases eq_or_ne j F.μ with rfl | hj
        · exact absurd (hu ▸ hwound u) (hG.notMem i p hp1)
        · obtain ⟨k, rfl⟩ := hex j hj
          obtain ⟨v, hv⟩ : G i p ∈ range fun v => G k (v, 0) := hlow k ▸ ⟨u, hu⟩
          obtain rfl := hG.eq_of_apply_eq k i (v, 0) p (by simp) hp1 hv
          exact ((hG.isBand k).injective (v, 0) p (by simp) hp1 hv).1.symm
      · intro h
        refine mem_iUnion.2 ⟨em i, ?_⟩
        rw [comp_apply, hlow i]
        exact ⟨p.1, by rw [← h]⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      constructor
      · intro h
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
        rcases eq_or_ne j F.μ with rfl | hj
        · exact absurd (Or.inl (hu ▸ hcoreμ u)) (hG.notMem i p hp1)
        · obtain ⟨k, rfl⟩ := hex j hj
          obtain ⟨v, hv⟩ : G i p ∈ range fun v => G k (v, lensHeight v) := hup k ▸ ⟨u, hu⟩
          have hl : |lensHeight v| < 1 := (abs_lensHeight_lt v).trans (by norm_num)
          obtain rfl := hG.eq_of_apply_eq k i (v, lensHeight v) p hl hp1 hv
          obtain ⟨h2, m, hm⟩ := (hG.isBand k).injective (v, lensHeight v) p hl hp1 hv
          rw [← h2, show v = p.1 + m * (2 * π) by simp only at hm; linarith, lensHeight, lensHeight,
            Real.sin_add_int_mul_two_pi]
      · intro h
        refine mem_iUnion.2 ⟨em i, ?_⟩
        rw [comp_apply, hup i]
        exact ⟨p.1, congrArg (G i) (Prod.ext rfl h.symm)⟩
  -- the connected complement
  set X : Set S := ((⋃ i, G i '' {p | |p.2| < 1 / 2}) ∪
    (range (F.winding a b F.μ) ∪ range (F.core F.μ)))ᶜ
  have hX : IsPreconnected X := F.isPreconnected_winding_core a b hG.isBand hG.eq_of_apply_eq
    (fun i p q hp hq h => hG.notMem i p hp (Or.inl ⟨q, hq, h.symm⟩))
    (fun i p u hp h => hG.notMem i p hp (Or.inr ⟨u, h.symm⟩)) (by
      rw [← hemr, biUnion_range]
      exact iUnion_congr fun i => (hlow i).symm)
  have hcurves : ∀ z ∈ A ∪ B, (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ z) →
      (z ∈ A → z ∈ range (F.winding a b F.μ)) ∧ (z ∈ B → z ∈ range (F.core F.μ)) := by
    refine fun z _ hb => ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h <;>
      rcases eq_or_ne j F.μ with rfl | hjμ
    · exact hj
    · obtain ⟨k, rfl⟩ := hex j hjμ
      rw [comp_apply, hlow k] at hj
      obtain ⟨v, hv⟩ := hj
      exact absurd hv (hb k (v, 0) (by norm_num))
    · exact hj
    · obtain ⟨k, rfl⟩ := hex j hjμ
      rw [comp_apply, hup k] at hj
      obtain ⟨v, hv⟩ := hj
      exact absurd hv (hb k (v, lensHeight v) (abs_lensHeight_lt v))
  have hXoff : X ⊆ offCurves (range ∘ F.winding a b) (range ∘ F.core) := by
    intro z hz hzc
    have hb : ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ z := fun i p hp h =>
      hz (Or.inl (mem_iUnion.2 ⟨i, p, hp, h⟩))
    obtain ⟨h1, h2⟩ := hcurves z hzc hb
    exact hz (Or.inr (hzc.imp h1 h2))
  set w : S := F.band F.μ (F.s₀, t)
  have ht1 : |t| < 1 := ht.trans_lt (by norm_num)
  have hwX : w ∈ X := by
    rintro (h | h | h)
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      exact hG.notMem i p (lt_trans hp (by norm_num)) (Or.inl ⟨(F.s₀, t), ht1, he.symm⟩)
    · exact F.notMem_winding a b ht (mem_iUnion.2 ⟨F.μ, h⟩)
    · exact F.notMem_core ht1 h0 (mem_iUnion.2 ⟨F.μ, h⟩)
  have hout : ∀ x ∈ offCurves (range ∘ F.winding a b) (range ∘ F.core),
      (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x) →
      ∃ v ∈ range fun _ : Fin 1 => w,
        v ∈ connectedComponentIn (offCurves (range ∘ F.winding a b) (range ∘ F.core)) x := by
    refine fun x hx hb => ⟨w, ⟨0, rfl⟩, hX.subset_connectedComponentIn ?_ hXoff hwX⟩
    rintro (h | h | h)
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      exact hb i p hp he
    · exact hx (Or.inl (mem_iUnion.2 ⟨F.μ, h⟩))
    · exact hx (Or.inr (mem_iUnion.2 ⟨F.μ, h⟩))
  -- the crossing with the meridian
  set q : S := F.winding a b F.μ (Circle.exp 0) with hq
  have hqcore : q = F.core F.μ (Circle.exp (F.s₀ + windingShift (1 / 2) (1 / 4) a b 0)) := by
    rw [hq, F.core_exp, winding_self,
      F.isRadius.windingCurve_exp (F.isBand _) a b (θ := 0) (by norm_num)]
  have hqband : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → G i p ≠ q := fun i p hp h =>
    hG.notMem i p (hp.trans_lt (by norm_num)) (h ▸ Or.inl (hqcore ▸ hcoreμ _))
  have hqA : q ∈ A := mem_iUnion.2 ⟨F.μ, _, rfl⟩
  have hqB : q ∈ B := mem_iUnion.2 ⟨F.μ, _, hqcore.symm⟩
  have hqmem : ∀ x, (∃ _ : Unit, q = x) ↔ x ∈ A ∩ B ∧
      ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x := by
    refine fun x => ⟨?_, fun ⟨hx, hb⟩ => ⟨(), ?_⟩⟩
    · rintro ⟨-, rfl⟩
      exact ⟨⟨hqA, hqB⟩, fun i p hp => hqband i p hp.le⟩
    · obtain ⟨h1, h2⟩ := hcurves x (Or.inl hx.1) hb
      obtain ⟨u, hu⟩ := h1 hx.1
      obtain ⟨v, hv⟩ := h2 hx.2
      obtain ⟨-, s, r, rfl, -, ⟨h, -⟩ | ⟨-, rfl, -⟩⟩ := F.winding_core_cases a b (hu.trans hv.symm)
      exacts [absurd rfl h, hu]
  have hU : (⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ ∈ 𝓝 q := by
    refine (isClosed_iUnion_of_finite fun i =>
      (hG.isBand i).isClosed_image_middle).isOpen_compl.mem_nhds ?_
    rintro h
    obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 h
    exact hqband i p (abs_le.2 hp) he
  have hsm : ∀ (c : Circle → S), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) := fun c hc =>
    (hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  obtain ⟨_, _, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero (F.isCurveFamily_winding a b) F.isCurveFamily_core
    (F.crosses_winding_core a b) (fun k => hsm _ (F.isSmoothEmbedding_winding a b k))
    (fun k => hsm _ (F.isSmoothEmbedding_core k)) (hq.symm.trans hqcore) hU
  have hchart : ∀ _ : Unit, ∃ Φ : OpenPartialHomeomorph S ℂ, IsStraightening 1 q Φ ∧
      (∀ z ∈ Φ.source, (z ∈ A ↔ (Φ z).im = 0) ∧ (z ∈ B ↔ (Φ z).re = 0)) ∧
      ∀ j, ∃ v ∈ range fun _ : Fin 1 => w,
        v ∈ connectedComponentIn (offCurves (range ∘ F.winding a b) (range ∘ F.core))
          (quadrantPoint (CornerChart.onUniv Φ) j) := by
    refine fun _ => ⟨Ψ, hΨ, hax, fun j => hout _ (quadrantPoint_mem_offCurves
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) j)
      fun i p hp he => ?_⟩
    have hsrc : quadrantPoint (CornerChart.onUniv Ψ) j ∈ Ψ.source := Ψ.map_target (by
      rw [hΨ.target_eq, Metric.mem_ball, dist_zero_right]
      exact (CornerChart.middle_mem_sector j).1)
    exact hΨU hsrc (mem_iUnion.2 ⟨i, p, ⟨trivial, abs_le.1 hp.le⟩, he⟩)
  obtain ⟨T, -, hT0, -, hT1, hT2⟩ := hlens.exists_table (W := range fun _ : Fin 1 => w)
    (fun i p hp => by
      rintro ⟨k, hk⟩
      exact hG.notMem i p hp (Or.inl ⟨(F.s₀, t), ht1, hk⟩))
    hout (fun _ : Unit => q) (fun _ _ _ => rfl) hqmem hchart
  refine ⟨n, T, hT1, hT2 (), fun hn => ?_, em, hem, hemr, fun c => ?_,
    fun i => (htheta i).trans (hT0 (i, true)).symm⟩
  swap
  · show (T.crossing (.inl c) : S) ∈ range (F.winding a b (em c.1))
    rw [hT0, hlow c.1]
    exact mem_range_self _
  by_contra hd
  exact hne ⟨0, hn⟩ (Fin.ext (by omega))

/-- **The winding family and the cores form a nice diagram.** -/
theorem isNiceDiagram_winding_core :
    IsNiceDiagram (univ : Set (F.thetaDiagram a b ht h0).Surface)
      (F.thetaDiagram a b ht h0).lower
      (F.thetaDiagram a b ht h0).upper
      (range (F.thetaDiagram a b ht h0).w) := by
  obtain ⟨n, T, hq, hq', -⟩ := F.exists_lensTable a b ht h0
  refine LensTable.isNiceDiagram Sum.inl_injective hq fun c hc j => ?_
  rcases c with c | ⟨⟩
  exacts [absurd ⟨c, rfl⟩ hc, hq' j]

end WindingFrame

end FloerAnalysis.Surgery
