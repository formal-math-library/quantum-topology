/-
The small triangles at the tops of the auxiliary family, the meridian and the longitude.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangle
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxTops
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleEdgeRegions
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopTorus

/-!
# The triangles at the tops without the middle family

In every band the auxiliary wave, the core and the third graph bound a small triangle at the
three tops, and on the torus the three lines bound two, next to the origin on opposite sides.
With either of these the regions of the bands give a class of index zero at the tops.  Its domain
is zero off the regions, so the first label is zero, and the second is one for the corner that
holds a point of the labels and zero for the other.

## Main definitions

* `FloerAnalysis.Surgery.IsAuxCorner`: the two corners of the torus.
* `FloerAnalysis.Surgery.TriangleFrame.AuxTopRegions`: the regions.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.nonempty_auxTopRegions`: they exist.
* `FloerAnalysis.Surgery.TriangleFrame.AuxTopRegions.exists_free_fibres`: the free fibres.
* `FloerAnalysis.Surgery.TriangleFrame.AuxTopRegions.label_eq`: the label of their domains.
* `FloerAnalysis.Surgery.TriangleFrame.AuxTopRegions.exists_class`: the class and its label.
-/

open Set Metric Function HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open Manifold Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (wave waveArg waveTriangle lensHeight)

/-- The coordinates with the meridian as axis, the longitude as diagonal and the auxiliary line
upright, on either side of the origin. -/
def auxCornerCoord (σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (σ * p.2, σ * (p.2 - p.1))

/-- The two corners: the one below the longitude and the larger one above it. -/
def IsAuxCorner (σ c : ℝ) : Prop :=
  σ = 1 ∧ c = 7 / 20 ∨ σ = -1 ∧ c = 13 / 20

theorem IsAuxCorner.facts {σ c : ℝ} (h : IsAuxCorner σ c) :
    σ * σ = 1 ∧ (∃ k : ℤ, σ * c = 7 / 20 + k) ∧ 7 / 20 ≤ c ∧ c ≤ 13 / 20 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, ⟨-1, by norm_num⟩, by norm_num, by norm_num⟩

/-- The wave of the third graph over the auxiliary one, in the sheared band of the core. -/
def auxTopWave : ℝ × ℝ :=
  ((1 - √3) / 4, -(1 / 4))

/-- Where two waves agree on the first half turn is their phase. -/
theorem eq_waveArg_of_eq {v v' : ℝ × ℝ} (h : (v' - v).2 < 0) {s : ℝ} (hs : s ∈ Icc 0 π)
    (he : wave v' s = wave v s) : waveArg v v' = s := by
  obtain ⟨h1, h2⟩ := Isotopy.wave_lt_iff h hs
  exact le_antisymm (le_of_not_gt fun hlt => ((h1.2 hlt).ne he))
    (le_of_not_gt fun hlt => ((h2.2 hlt).ne' he))

/-- The phases of the triangle in the band. -/
theorem waveArg_auxTopWave :
    waveArg 0 auxTopWave = π / 2 + Real.arctan (√3 - 1) ∧
      waveArg (1 / 4, 0) auxTopWave = 5 * π / 6 ∧ wave (1 / 4, 0) (5 * π / 6) = 1 / 8 := by
  have h0 := Real.arctan_mem_Ioo (√3 - 1)
  have hpi := Real.pi_pos
  have hcos : Real.cos (5 * π / 6) = -(√3 / 2) := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsin : Real.sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  refine ⟨eq_waveArg_of_eq (by simp [auxTopWave]) ⟨by linarith [h0.1], by linarith [h0.2]⟩ ?_,
    eq_waveArg_of_eq (by simp [auxTopWave]) ⟨by linarith, by linarith⟩ ?_, ?_⟩
  · simp only [wave, auxTopWave, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    rw [add_comm (π / 2), Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.cos_arctan,
      Real.sin_arctan]
    field_simp
    ring
  · simp only [wave, auxTopWave, hsin, hcos]
    ring
  · simp only [wave, hsin]
    norm_num

/-- The phases and the height of the waves of the meridian and the longitude over the auxiliary
one. -/
theorem auxWave_values (ε : ℝ) :
    auxWaveShift 0 1 = -(π / 2) ∧ auxWaveHeight ε 0 1 = ε ∧
      auxWaveShift 0 3 = Real.arctan (√3 - 1) := by
  have e₁ : auxPhasor 1 - auxPhasor 0 = -Complex.I := by
    apply Complex.ext <;> simp [auxPhasor]
  refine ⟨by rw [auxWaveShift, e₁, Complex.arg_neg_I], by
    rw [auxWaveHeight, e₁, norm_neg, Complex.norm_I, mul_one], ?_⟩
  have hre : (auxPhasor 3 - auxPhasor 0).re = 1 := by simp [auxPhasor]
  have him : (auxPhasor 3 - auxPhasor 0).im = √3 - 1 := by simp [auxPhasor]
  have ht := Complex.tan_arg (auxPhasor 3 - auxPhasor 0)
  rw [hre, him, div_one] at ht
  have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
    (Or.inl (hre.symm ▸ one_pos : 0 < (auxPhasor 3 - auxPhasor 0).re)))
  rw [auxWaveShift, ← ht, Real.arctan_tan harg.1 harg.2]

/-- On the fibres just before half way up the four graphs are apart. -/
theorem auxGraphs_injective_of_mem {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ioo (π / 3) (π / 2)) :
    Injective fun a => auxGraphs ε a θ := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hd : 0 < Real.sin (θ - π / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have he : 2 * Real.sin (θ - π / 3) < Real.sin θ := by
    rw [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  have h1 := mul_pos hε hc
  have h2 := mul_pos hε hd
  have h3 := mul_lt_mul_of_pos_left he hε
  intro a a' e
  fin_cases a <;> fin_cases a' <;> first
    | rfl
    | (exfalso
       simp only [auxGraphs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val] at e
       nlinarith)

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- The regions at the tops of the auxiliary family, the meridian and the longitude with the
triangle of a corner on the torus. -/
structure AuxTopRegions (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (σ c : ℝ)
    extends EdgeRegions (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 3) where
  /-- In a band the region lies in the triangle of the waves. -/
  subset_band : ∀ i : Fin t, K i.castSucc ⊆ F.auxBand ε 0 1 i '' waveTriangle (1 / 4) auxTopWave
  /-- On the torus it lies in the triangle of the corner. -/
  subset_torus : K (Fin.last t) ⊆ F.squeezedTorus ε '' (auxCornerCoord σ '' cornerWedge c)
  /-- The vertex of the auxiliary family and the meridian. -/
  top₁ : F.auxTopFirst ε = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I)
  /-- The vertex of the meridian and the longitude. -/
  top₂ : F.topThird = SymmetricProductSpace.mk fun k => Ψ k (-1)
  /-- The vertex of the auxiliary family and the longitude. -/
  top₃ : F.auxTopThird ε = SymmetricProductSpace.mk fun k => Ψ k Complex.I

/-- The triangles of the corners lie in the bands about the axes. -/
theorem mem_bands_of_auxCorner {σ c : ℝ} (h : IsAuxCorner σ c) {p : ℝ × ℝ}
    (h1 : -(1 / 20) < p.2) (h2 : p.1 < c + 1 / 20) (h3 : p.2 < p.1 + 1 / 20) :
    auxCornerCoord σ p ∈ TorusModel.bands (1 / 8) := by
  obtain ⟨hσ2, -, -, hc1⟩ := h.facts
  have habsσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by
    rcases mul_self_eq_one_iff.1 hσ2 with e | e <;> simp [e]
  by_cases hh : p.2 < 3 / 8
  · refine Or.inl ⟨0, ?_⟩
    rw [show (auxCornerCoord σ p).1 - ((0 : ℤ) : ℝ) = σ * p.2 by simp [auxCornerCoord], habsσ,
      abs_lt]
    constructor <;> linarith
  · refine Or.inr ⟨0, ?_⟩
    rw [show (auxCornerCoord σ p).2 - ((0 : ℤ) : ℝ) = σ * (p.2 - p.1) by simp [auxCornerCoord],
      habsσ, abs_lt]
    constructor <;> linarith

variable (F : TriangleFrame S t) {ε : ℝ}

/-- The circles of the four families in the bands by the angle. -/
theorem auxFamilies_castSucc_exp (hε : 0 < ε) (hε' : ε ≤ 1) (a : Fin 4) (i : Fin t) (θ : ℝ) :
    F.auxFamilies hε hε' a i.castSucc (Circle.exp θ) = F.band i (θ, auxGraphs ε a θ) := by
  have h : F.auxFamilies hε hε' a i.castSucc = graphCircle (F.band i) (auxGraphs ε a) := by
    fin_cases a <;> simp [auxFamilies, auxGraphs, auxSystem, meridianSystem, middleSystem,
      longitudeSystem, Pi.zero_def]
  rw [h, graphCircle]
  exact circleDescent_exp ((F.isBand i).periodic_graph (periodic_auxGraphs ε a)) θ

/-- The sheared band of the core in the coordinates of the band. -/
theorem auxBand_one_apply (ε : ℝ) (i : Fin t) (p : ℝ × ℝ) :
    F.auxBand ε 0 1 i p = F.band i (p.1 - π / 2, auxGraphs ε 0 (p.1 - π / 2) + 4 * ε * p.2) := by
  rw [auxBand, (auxWave_values ε).1, (auxWave_values ε).2.1, ← sub_eq_add_neg]

/-- The core and the third graph in the sheared band. -/
theorem auxGraphs_over_aux (ε s : ℝ) :
    auxGraphs ε 0 (s - π / 2) + 4 * ε * wave (1 / 4, 0) s = auxGraphs ε 1 (s - π / 2) ∧
      auxGraphs ε 0 (s - π / 2) + 4 * ε * wave auxTopWave s = auxGraphs ε 3 (s - π / 2) := by
  constructor <;>
    simp only [auxGraphs, auxTopWave, wave, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi_div_three, Real.cos_pi_div_three] <;>
    ring

variable [RiemannSurface S] [PreconnectedSpace S]

/-- **The triangles on the torus.** -/
theorem exists_auxCornerTriangle (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) {σ c : ℝ} (hσc : IsAuxCorner σ c) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ) (K : Set S)
      (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
      IsTriangleRegion K (circleSet (F.auxFamilies hε hε' 0))
        (circleSet (F.auxFamilies hε hε' 1) ∪ circleSet (F.auxFamilies hε hε' 3)) Φ Ψ ∧
      K ⊆ F.squeezedTorus ε '' (auxCornerCoord σ '' cornerWedge c) ∧
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ K ⊆ φ.source ∧
      Ψ (-Complex.I) = F.squeezedTorus ε (auxMeetCoord 0 1) ∧ Ψ (-1) = F.torus (0, 0) ∧
      Ψ Complex.I = F.squeezedTorus ε (auxMeetCoord 0 3) ∧
      Isotopy.IsEdgeTurns φ Ψ (F.auxFamilies hε hε' 0 (Fin.last t))
        (F.auxFamilies hε hε' 1 (Fin.last t)) (F.auxFamilies hε hε' 3 (Fin.last t))
        σa σb σc La Lb Lc := by
  obtain ⟨hσ2, ⟨k, hk⟩, hc0, hc1⟩ := hσc.facts
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ2
  have habsσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by
    rcases mul_self_eq_one_iff.1 hσ2 with e | e <;> simp [e]
  have hback : ∀ x : ℝ, σ * (σ * x) = x := fun x => by rw [← mul_assoc, hσ2, one_mul]
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (σ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (σ • ContinuousLinearMap.snd ℝ ℝ ℝ - σ • ContinuousLinearMap.fst ℝ ℝ ℝ) with hL
  have hcross : ∀ p ∈ cornerWedge c, squeezePair ε (auxCornerCoord σ p) ∈ cross F.radius :=
    fun p ⟨h1, h2, h3⟩ => squeezePair_mem_cross hε (by linarith)
      (mem_bands_of_auxCorner hσc (by linarith) (by linarith) (by linarith))
  have hd : ∀ r : ℝ, HasDerivAt (fun r => σ * r) σ r := fun r => by
    simpa using (hasDerivAt_id r).const_mul σ
  have hline := fun r : ℝ => F.line_exp hε hε' r 0
  obtain ⟨Φ, Ψ, φ, K, σa, σb, σc', La, Lb, Lc, hreg, hK, hφ, hsrc, hx, hy, hv, hedge⟩ :=
    F.exists_straightTriangle hε hε' (by linarith) (T := auxCornerCoord σ) (L := L)
      (fun p => by simp [auxCornerCoord, hL, mul_sub])
      (by simp [hL, hσ2]) (by linarith) (by linarith : c ≤ 7 / 10)
      (fun p => mem_bands_of_auxCorner hσc)
      (fun p q h1 h2 ⟨a, ha⟩ ⟨b, hb⟩ => by
        simp only [auxCornerCoord] at ha hb
        have e2 : σ * (p.2 - q.2) = 0 :=
          eq_zero_of_intCast (k := a) (by rwa [habsσ]) (by rw [← ha]; ring)
        have e1 : σ * (q.1 - p.1) = 0 :=
          eq_zero_of_intCast (k := b) (by rwa [habsσ, abs_sub_comm]) (by rw [← hb]; linarith)
        exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hσ0)).symm
          (sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hσ0)))
      (A := circleSet (F.auxFamilies hε hε' 0))
      (B := circleSet (F.auxFamilies hε hε' 1) ∪ circleSet (F.auxFamilies hε hε' 3))
      (fun p hp hpA => by
        obtain ⟨m, hm⟩ :=
          (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr (hcross p hp) 0).1 hpA
        obtain ⟨h1, h2, h3⟩ := hp
        simp [auxAlong, auxAcross, auxOffset, auxCornerCoord] at hm
        have h0 : σ * (p.1 - c) = 0 := eq_zero_of_intCast (k := m - k)
          (by rw [habsσ, abs_lt]; constructor <;> linarith) (by push_cast; linarith)
        exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ0))
      (fun p hp hpB => by
        obtain ⟨h1, h2, h3⟩ := id hp
        rcases hpB with hpB | hpB
        · obtain ⟨m, hm⟩ :=
            (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr (hcross p hp) 1).1 hpB
          simp [auxAlong, auxAcross, auxOffset, auxCornerCoord] at hm
          have h0 : σ * p.2 = 0 := eq_zero_of_intCast (k := m)
            (by rw [habsσ, abs_lt]; constructor <;> linarith) hm
          exact Or.inl ((mul_eq_zero.1 h0).resolve_left hσ0)
        · obtain ⟨m, hm⟩ :=
            (F.squeezedTorus_mem_auxFamilies_iff hε hε' hε2 hr (hcross p hp) 3).1 hpB
          simp [auxAlong, auxAcross, auxOffset, auxCornerCoord] at hm
          have h0 : σ * (p.2 - p.1) = 0 := eq_zero_of_intCast (k := m)
            (by rw [habsσ, abs_lt]; constructor <;> linarith) hm
          exact Or.inr (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hσ0)))
      (α := F.auxFamilies hε hε' 0 (Fin.last t)) (β := F.auxFamilies hε hε' 1 (Fin.last t))
      (γ := F.auxFamilies hε hε' 3 (Fin.last t))
      (fun s => by
        have h := runsAlong_line hε hε' hσ0 (G := F.squeezedTorus ε ∘ auxCornerCoord σ)
          (c := F.auxFamilies hε hε' 0 (Fin.last t)) (ℓ := fun r => (c, σ * r)) (v := (0, 1))
          (fun r => by simpa using (hasDerivAt_const r c).prodMk (hd r))
          (fun r => by
            have h' := F.auxSystem_last_auxAngle hε hε' r
            rw [auxAngle, mul_comm (2 * π)] at h'
            refine h'.trans ?_
            rw [comp_apply, ← F.squeezedTorus_periodic (ε := ε) (auxCornerCoord σ (c, σ * r)) 0 k]
            simp only [auxCornerCoord, mul_sub, hback, hk, Int.cast_zero, add_zero]
            ring_nf)
          (σ * s)
        simpa only [hback] using h)
      (fun s => by
        have h := runsAlong_line hε hε' (neg_ne_zero.2 hσ0)
          (G := F.squeezedTorus ε ∘ auxCornerCoord σ)
          (c := F.auxFamilies hε hε' 1 (Fin.last t)) (ℓ := fun r => (-(σ * r), 0)) (v := (1, 0))
          (fun r => by simpa using (hd r).neg.prodMk (hasDerivAt_const r (0 : ℝ)))
          (fun r => by
            refine (hline r).1.trans ?_
            simp [auxCornerCoord, hback])
          (-(σ * s))
        simpa only [mul_neg, hback, neg_neg] using h)
      (fun s => by
        have h := runsAlong_line hε hε' hσ0 (G := F.squeezedTorus ε ∘ auxCornerCoord σ)
          (c := F.auxFamilies hε hε' 3 (Fin.last t)) (ℓ := fun r => (σ * r, σ * r)) (v := (1, 1))
          (fun r => by simpa using (hd r).prodMk (hd r))
          (fun r => by
            refine (hline r).2.2.trans ?_
            simp [auxCornerCoord, hback])
          (σ * s)
        simpa only [hback] using h)
  have hmeet : auxMeetCoord 0 1 = ((0 : ℝ), -(7 / 20 : ℝ)) ∧
      auxMeetCoord 0 3 = ((7 / 20 : ℝ), (0 : ℝ)) := ⟨rfl, rfl⟩
  refine ⟨Φ, Ψ, φ, K, σa, σb, σc', La, Lb, Lc, hreg, hK, hφ, hsrc, ?_, ?_, ?_, hedge⟩
  · rw [hx, hmeet.1, ← F.squeezedTorus_periodic (ε := ε) (auxCornerCoord σ (c, 0)) 0 k]
    simp only [auxCornerCoord, mul_sub, hk, mul_zero, Int.cast_zero, add_zero]
    ring_nf
  · rw [hy, ← F.squeezedTorus_zero_zero (ε := ε)]
    simp [auxCornerCoord]
  · rw [hv, hmeet.2, ← F.squeezedTorus_periodic (ε := ε) ((7 / 20 : ℝ), (0 : ℝ)) k 0]
    simp [auxCornerCoord, hk]

/-- **The regions exist.** -/
theorem nonempty_auxTopRegions (hε : 0 < ε) (hε' : ε ≤ 1) (hε20 : ε < 1 / 20)
    (hr : ε ≤ F.radius) {σ c : ℝ} (hσc : IsAuxCorner σ c) :
    Nonempty (F.AuxTopRegions hε hε' σ c) := by
  obtain ⟨Φ₀, Ψ₀, φ₀, K₀, σa₀, σb₀, σc₀, La₀, Lb₀, Lc₀, hreg₀, hsub₀, hφ₀, hsrc₀, hx₀, hy₀, hv₀,
    hedge₀⟩ := F.exists_auxCornerTriangle hε hε' (by linarith) hr hσc
  have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h2 : √3 ≤ (2 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hu1 : |auxTopWave.1| + |auxTopWave.2| < 1 := by
    simp only [auxTopWave, abs_neg]
    rw [abs_of_nonpos (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  have hheight : ∀ {a : Fin 4} (i : Fin t) {p : ℝ × ℝ}, |p.2| < 1 →
      F.auxBand ε 0 1 i p ∈ circleSet (F.auxFamilies hε hε' a) →
      auxGraphs ε 0 (p.1 - π / 2) + 4 * ε * p.2 = auxGraphs ε a (p.1 - π / 2) :=
    fun {a} i {p} hp h => by
      have hy := abs_auxBand_lt (a := 0) (b := 1) hε hε20 (by decide) (u := p.1 - π / 2) hp
      rw [(auxWave_values ε).2.1] at hy
      rw [auxBand_one_apply] at h
      exact (F.band_mem_auxFamilies_iff hε hε' (by linarith) hr i (by linarith) a).1 h
  choose Φ Ψ φ σa σb σc' La Lb Lc hreg hφ hsrc hx hv hy hedge using fun i =>
    ((F.isBandFamily_auxBand hε hε20 (a := 0) (b := 1) (by decide)).isBand i).exists_waveTriangle
      (F.isPositiveAt_auxBand hε hε20 (a := 0) (b := 1) (by decide) i) (r := 1 / 4)
      (u := auxTopWave)
      (by norm_num) (by norm_num) (by simp [auxTopWave]) hu1
      (A := circleSet (F.auxFamilies hε hε' 0))
      (B := circleSet (F.auxFamilies hε hε' 1) ∪ circleSet (F.auxFamilies hε hε' 3))
      (fun p hp hA => by simpa [hε.ne'] using hheight i hp hA)
      (fun p hp hB => hB.imp
        (fun hB => mul_left_cancel₀ (mul_ne_zero (by norm_num) hε.ne')
          (add_left_cancel ((hheight i hp hB).trans (auxGraphs_over_aux ε p.1).1.symm)))
        fun hB => mul_left_cancel₀ (mul_ne_zero (by norm_num) hε.ne')
          (add_left_cancel ((hheight i hp hB).trans (auxGraphs_over_aux ε p.1).2.symm)))
      (ca := F.auxFamilies hε hε' 0 i.castSucc) (cb := F.auxFamilies hε hε' 1 i.castSucc)
      (cc := F.auxFamilies hε hε' 3 i.castSucc) (σ := 1) (b := -(π / 2)) (one_mul 1)
      (fun s => by
        rw [one_mul, ← sub_eq_add_neg, F.auxFamilies_castSucc_exp hε hε', auxBand_one_apply]
        simp)
      (fun s => by
        rw [one_mul, ← sub_eq_add_neg, F.auxFamilies_castSucc_exp hε hε', auxBand_one_apply,
          (auxGraphs_over_aux ε s).1])
      (fun s => by
        rw [one_mul, ← sub_eq_add_neg, F.auxFamilies_castSucc_exp hε hε', auxBand_one_apply,
          (auxGraphs_over_aux ε s).2])
  obtain ⟨harg₀, harg₁, hw₁⟩ := waveArg_auxTopWave
  refine ⟨{
    K := Fin.snoc (α := fun _ => Set S)
      (fun i => F.auxBand ε 0 1 i '' waveTriangle (1 / 4) auxTopWave) K₀
    Φ := Fin.snoc (α := fun _ => S → ℂ) Φ Φ₀
    Ψ := Fin.snoc (α := fun _ => ℂ → S) Ψ Ψ₀
    φ := Fin.snoc (α := fun _ => OpenPartialHomeomorph S ℂ) φ φ₀
    σa := fun s => Fin.snoc (α := fun _ => Circle) (fun i => σa i s) (σa₀ s)
    σb := fun s => Fin.snoc (α := fun _ => Circle) (fun i => σb i s) (σb₀ s)
    σc := fun s => Fin.snoc (α := fun _ => Circle) (fun i => σc' i s) (σc₀ s)
    La := fun s => Fin.snoc (α := fun _ => ℝ) (fun i => La i s) (La₀ s)
    Lb := fun s => Fin.snoc (α := fun _ => ℝ) (fun i => Lb i s) (Lb₀ s)
    Lc := fun s => Fin.snoc (α := fun _ => ℝ) (fun i => Lc i s) (Lc₀ s)
    region := Fin.lastCases ?_ fun i => ?_
    subset_band := fun i => by simp only [Fin.snoc_castSucc]; exact subset_rfl
    subset_torus := by simpa only [Fin.snoc_last] using hsub₀
    chart_mem := Fin.lastCases ?_ fun i => ?_
    subset_source := Fin.lastCases ?_ fun i => ?_
    edges := Fin.lastCases ?_ fun i => ?_
    top₁ := congrArg SymmetricProductSpace.mk (funext (Fin.lastCases ?_ fun i => ?_))
    top₂ := congrArg SymmetricProductSpace.mk (funext (Fin.lastCases ?_ fun i => ?_))
    top₃ := congrArg SymmetricProductSpace.mk (funext (Fin.lastCases ?_ fun i => ?_)) }⟩ <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
  exacts [hreg₀, hreg i, hφ₀, hφ i, hsrc₀, hsrc i, hedge₀, hedge i, hx₀.symm,
    by simp [hx i, Isotopy.cornerAngle], hy₀.symm,
    by
      rw [hy i, harg₁, hw₁, auxBand_one_apply]
      simp only
      rw [show 5 * π / 6 - π / 2 = π / 3 by ring]
      simp [auxGraphs, Real.cos_pi_div_three]
      ring_nf,
    hv₀.symm,
    by
      rw [hv i, harg₀, auxBand_one_apply]
      simp [auxBand, (auxWave_values ε).2.2, Isotopy.cornerAngle]]

namespace AuxTopRegions

variable {F} {hε : 0 < ε} {hε' : ε ≤ 1} {σ c : ℝ} (T : F.AuxTopRegions hε hε' σ c)

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- A point of a band in a region lies over the interval of the triangle. -/
theorem band_mem_spec (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c) {i : Fin t}
    {u y : ℝ} (hy : |y| < 1) {k : Fin (t + 1)} (h : F.band i (u, y) ∈ T.K k) :
    ∃ m : ℤ, u - m * (2 * π) ∈ Icc (-(π / 2)) (π / 3) := by
  induction k using Fin.lastCases with
  | last =>
    obtain ⟨_, ⟨p, ⟨h1, h2, h3⟩, rfl⟩, he⟩ := T.subset_torus h
    exact absurd he.symm (F.band_ne_squeezedTorus i (x := (u, y)) hy
      (squeezePair_mem_cross hε (by linarith)
        (mem_bands_of_auxCorner hσc (by linarith) (by linarith) (by linarith))))
  | cast j =>
    obtain ⟨p, hp, he⟩ := T.subset_band j h
    obtain ⟨-, -, hp1, -⟩ :=
      Isotopy.mem_waveTriangle_spec (by norm_num) (by norm_num) (by simp [auxTopWave]) hp
    have hb := abs_auxBand_lt (a := 0) (b := 1) hε hε20 (by decide) (u := p.1 - π / 2) hp1
    rw [(auxWave_values ε).2.1] at hb
    rw [auxBand_one_apply] at he
    obtain rfl := F.band_disjoint j i (_, _) (u, y) (by linarith) hy he
    obtain ⟨-, l, hl⟩ := (F.isBand j).injective (_, _) (u, y) (by linarith) hy he
    obtain ⟨hp0, hp2⟩ := hp.1
    rw [waveArg_auxTopWave.2.1] at hp2
    refine ⟨-l, ?_, ?_⟩ <;> push_cast <;> simp only at hl <;> linarith

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- **Two opposite fibres of every band are free** of the regions, with the graphs apart. -/
theorem exists_free_fibres (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c)
    (i : Fin t) : ∃ θ, Injective (fun a => auxGraphs ε a θ) ∧ ∀ y, |y| < 1 →
      F.band i (θ, y) ∉ ⋃ k, T.K k ∧ F.band i (θ + π, y) ∉ ⋃ k, T.K k := by
  have hpi := Real.pi_pos
  refine ⟨5 * π / 12, auxGraphs_injective_of_mem hε ⟨by linarith, by linarith⟩,
    fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨m, h1, h2⟩ := T.band_mem_spec hε20 hr hσc hy hk
    rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- A point of a region is inner. -/
theorem mem_inner (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c)
    {k : Fin (t + 1)} {x : S} (hx : x ∈ T.K k) : x ∈ F.inner := by
  induction k using Fin.lastCases with
  | cast i =>
    obtain ⟨p, hp, rfl⟩ := T.subset_band i hx
    obtain ⟨-, -, hp1, -⟩ :=
      Isotopy.mem_waveTriangle_spec (by norm_num) (by norm_num) (by simp [auxTopWave]) hp
    refine Or.inl (mem_iUnion.2 ⟨i, _, ?_, rfl⟩)
    exact abs_auxBand_lt hε hε20 (by decide) hp1
  | last =>
    obtain ⟨_, ⟨p, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩ := T.subset_torus hx
    exact Or.inr ⟨_, squeezePair_mem_cross hε (by linarith)
      (mem_bands_of_auxCorner hσc (by linarith) (by linarith) (by linarith)), rfl⟩

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- The basepoint is off the regions. -/
theorem base_notMem (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c) :
    F.base ∉ ⋃ k, T.K k := fun h =>
  let ⟨_, hk⟩ := mem_iUnion.1 h
  F.base_outside (T.mem_inner hε20 hr hσc hk)

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- The regions are pairwise disjoint. -/
theorem disjoint (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c) :
    Pairwise (Function.onFun Disjoint T.K) := by
  have hband : ∀ {i : Fin t} {x : S}, x ∈ T.K i.castSucc →
      ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.band i p = x := fun {i x} hx => by
    obtain ⟨p, hp, rfl⟩ := T.subset_band i hx
    obtain ⟨-, -, hp1, -⟩ :=
      Isotopy.mem_waveTriangle_spec (by norm_num) (by norm_num) (by simp [auxTopWave]) hp
    exact ⟨_, (abs_auxBand_lt hε hε20 (by decide) hp1).trans (by norm_num), rfl⟩
  have htorus : ∀ {i : Fin t} {x : S}, x ∈ T.K i.castSucc → x ∉ T.K (Fin.last t) := by
    intro i x hx hx'
    obtain ⟨p, hp, rfl⟩ := hband hx
    obtain ⟨_, ⟨q, ⟨h1, h2, h3⟩, rfl⟩, e⟩ := T.subset_torus hx'
    exact F.band_ne_squeezedTorus i hp (squeezePair_mem_cross hε (by linarith)
      (mem_bands_of_auxCorner hσc (by linarith) (by linarith) (by linarith))) e.symm
  intro k l hkl
  refine disjoint_left.2 fun x hx hx' => ?_
  induction k using Fin.lastCases with
  | last =>
    induction l using Fin.lastCases with
    | last => exact hkl rfl
    | cast j => exact htorus hx' hx
  | cast i =>
    induction l using Fin.lastCases with
    | last => exact htorus hx hx'
    | cast j =>
      obtain ⟨p, hp, rfl⟩ := hband hx
      obtain ⟨q, hq, e⟩ := hband hx'
      exact hkl (congrArg _ (F.band_disjoint i j p q hp hq e.symm))

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- A point of the torus in a region has coordinates in the triangle of the corner. -/
theorem squeezedTorus_mem_spec (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c)
    {q : ℝ × ℝ} (hq : q ∈ TorusModel.bands (1 / 8)) {k : Fin (t + 1)}
    (h : F.squeezedTorus ε q ∈ T.K k) :
    ∃ p ∈ cornerWedge c, (∃ a : ℤ, (auxCornerCoord σ p).1 - q.1 = a) ∧
      ∃ b : ℤ, (auxCornerCoord σ p).2 - q.2 = b := by
  induction k using Fin.lastCases with
  | cast j =>
    obtain ⟨p, hp, he⟩ := T.subset_band j h
    obtain ⟨-, -, hp1, -⟩ :=
      Isotopy.mem_waveTriangle_spec (by norm_num) (by norm_num) (by simp [auxTopWave]) hp
    exact absurd he (F.band_ne_squeezedTorus j
      ((abs_auxBand_lt hε hε20 (by decide) hp1).trans (by norm_num))
      (squeezePair_mem_cross hε (by linarith) hq))
  | last =>
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := T.subset_torus h
    obtain ⟨h1, h2, h3⟩ := id hp
    exact ⟨p, hp, F.squeezedTorus_injective hε hε' (squeezePair_mem_cross hε (by linarith)
      (mem_bands_of_auxCorner hσc (by linarith) (by linarith) (by linarith)))
      (squeezePair_mem_cross hε (by linarith) hq) he⟩

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- Of the points of the labels only the last may be in a region, at the corner below. -/
theorem eq_of_labelPoint_mem (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c)
    {j : Fin 4} {k : Fin (t + 1)} (h : F.labelPoint ε j ∈ T.K k) : j = 3 ∧ σ = 1 := by
  obtain ⟨p, ⟨h1, h2, h3⟩, ⟨a, ha⟩, b, hb⟩ := T.squeezedTorus_mem_spec hε20 hr hσc
    (mem_bands_of_coord (Or.inl (by fin_cases j <;> rfl))) h
  have hint : ∀ {n : ℤ}, (-1 : ℝ) < n → (n : ℝ) < 1 → (n : ℝ) = 0 := fun {n} l₁ l₂ => by
    have l₁' : -1 < n := by exact_mod_cast l₁
    have l₂' : n < 1 := by exact_mod_cast l₂
    rw [show n = 0 by omega, Int.cast_zero]
  simp only [auxCornerCoord] at ha hb
  rcases hσc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨v₀, v₁, v₂, v₃⟩ := labelCoord_values
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v₀, v₁, v₂, v₃] at ha hb
    any_goals exact ⟨rfl, rfl⟩
    all_goals
      have ea : (a : ℝ) = 0 := hint (by linarith) (by linarith)
      have eb : (b : ℝ) = 0 := hint (by linarith) (by linarith)
      exfalso
      linarith
  · have ha' : -p.2 - 3 / 20 = a := by
      rw [← ha, show (labelCoord j).1 = 3 / 20 by fin_cases j <;> rfl]
      ring
    have ea : (a : ℝ) = 0 ∨ (a : ℝ) < -1 + 1 / 10 := by
      rcases le_or_gt 0 a with h0 | h0
      · have : (0 : ℝ) ≤ a := by exact_mod_cast h0
        left
        linarith
      · have : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
        right
        linarith
    rcases ea with e | e <;> linarith

omit [PreconnectedSpace S] in
/-- **The label of a domain at the tops that is zero off the regions** is zero but for a second
entry one at the corner below. -/
theorem label_eq (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c) {f : S → ℤ}
    (hf : HS.IsTriangleDomain (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 3) (F.auxTopFirst ε) F.topThird (F.auxTopThird ε) f)
    (hp : ∀ p, p ∉ circleSet (F.auxFamilies hε hε' 0) → p ∉ circleSet (F.auxFamilies hε hε' 1) →
      p ∉ circleSet (F.auxFamilies hε hε' 3) → (∀ k, p ∉ T.K k) → f p = 0) :
    F.label ε f = if σ = 1 then ((0 : ℤ), (1 : ℤ)) else (0, 0) := by
  classical
  have hε2 : ε < 1 / 2 := by linarith
  have hfam := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hlab : ∀ j a, F.labelPoint ε j ∉ circleSet (F.auxFamilies hε hε' a) := fun j a hm =>
    F.labelPoint_notMem hε hε' hε2 hr j (mem_iUnion.2 ⟨a, hm⟩)
  have hoff : ∀ j, (j = 3 → σ ≠ 1) → f (F.labelPoint ε j) = 0 := fun j hj =>
    hp _ (hlab j 0) (hlab j 1) (hlab j 3) fun k hk =>
      let ⟨h3, h1⟩ := T.eq_of_labelPoint_mem hε20 hr hσc hk
      hj h3 h1
  have hfst := F.label_of_triangle_middle hε hε' hε2 hr hf
  have hsnd := (F.label_fst_snd (ε := ε) f).2
  rw [hoff 2 fun h => absurd h (by decide), sub_zero] at hsnd
  rcases eq_or_ne σ 1 with rfl | hσ
  swap
  · rw [if_neg hσ]
    exact Prod.ext hfst (hsnd.trans (hoff 3 fun _ => hσ))
  rw [if_pos rfl]
  refine Prod.ext hfst ?_
  -- the jumps along the auxiliary circle inside and outside the corner
  obtain ⟨s, r, hs, hr', hjump⟩ := hf.lower
  obtain ⟨_, sx, -, hsx, -⟩ := hf.upper
  obtain ⟨rv, _, hrv, -⟩ := hf.third
  have hw₀ := (F.auxWindow_corner hε hε' (by linarith) hr hs hsx).1 rfl
  have hw₁ := (F.auxWindow_corner hε hε' (by linarith) hr hr' hrv).2.1 rfl
  have hclosed : ∀ a, IsClosed (circleSet (F.auxFamilies hε hε' a)) := fun a =>
    isClosed_iUnion_of_finite fun k => (isCompact_range ((hfam a).continuous k)).isClosed
  have hC := F.union_subset_biUnion hε hε' (a := 0) (b := 1) (c := 3) (A := {2}ᶜ)
    (by simp) (by simp) (by simp)
  have hband : ∀ {u : ℝ}, u = 3 / 20 ∨ u = 1 / 2 →
      ((u, u - 7 / 20) : ℝ × ℝ) ∈ TorusModel.bands (1 / 8) := by
    rintro u (rfl | rfl)
    · exact mem_bands_of_coord (Or.inl rfl)
    · exact mem_bands_of_coord (Or.inr (by norm_num))
  have hJ : ∀ {u : ℝ}, u = 3 / 20 ∨ u = 1 / 2 → HasJump f (F.auxSystem hε hε' (Fin.last t))
      (auxAngle ε u) (crossCount (auxAngle ε u) (s (Fin.last t)) (r (Fin.last t))) := by
    intro u hu
    refine hjump (Fin.last t) (auxAngle ε u) fun hm => ?_
    change F.auxSystem hε hε' (Fin.last t) (Circle.exp (auxAngle ε u)) ∈
      circleSet (F.auxFamilies hε hε' 1) ∪ circleSet (F.auxFamilies hε hε' 3) at hm
    rw [F.auxSystem_last_auxAngle hε hε' u] at hm
    refine F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := {1, 3}) (hband hu) ?_ ?_
    · obtain ⟨e₁, e₂, e₃⟩ : auxAlong 3 = 0 ∧ auxAcross 3 = 1 ∧ auxOffset 3 = 0 := ⟨rfl, rfl, rfl⟩
      intro a ha m
      rcases ha with rfl | rfl <;> rcases hu with rfl | rfl
      · exact ne_add_intCast_of_mem_Ioo 0 ⟨by norm_num [auxAlong, auxAcross, auxOffset],
          by norm_num [auxAlong, auxAcross, auxOffset]⟩ m
      · exact ne_add_intCast_of_mem_Ioo 0 ⟨by norm_num [auxAlong, auxAcross, auxOffset],
          by norm_num [auxAlong, auxAcross, auxOffset]⟩ m
      · exact ne_add_intCast_of_mem_Ioo (-1) ⟨by norm_num [e₁, e₂, e₃],
          by norm_num [e₁, e₂, e₃]⟩ m
      · exact ne_add_intCast_of_mem_Ioo 0 ⟨by norm_num [e₁, e₂, e₃],
          by norm_num [e₁, e₂, e₃]⟩ m
    · simpa using hm
  have hc := Plus.constant_of_isTriangleDomain hf
  have h15 := F.sub_eq_of_hasJump_aux hc hε hε' hε2 hr
    (((hclosed 0).union (hclosed 1)).union (hclosed 3)) hC (hJ (Or.inl rfl))
    (e := (0, 1)) (by norm_num) (τ := 1 / 100) (by norm_num) (by norm_num)
    (fun v _ => mem_bands_of_coord (Or.inl (by simp))) (by
      intro v hv a ha ha0
      obtain ⟨hv0, hv1⟩ := hv
      fin_cases a
      · exact absurd rfl ha0
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset]
      · exact absurd rfl ha
      · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith)
  have h50 := F.sub_eq_of_hasJump_aux hc hε hε' hε2 hr
    (((hclosed 0).union (hclosed 1)).union (hclosed 3)) hC (hJ (Or.inr rfl))
    (e := (-1, 0)) (by norm_num) (τ := 1 / 100) (by norm_num) (by norm_num)
    (fun v _ => mem_bands_of_coord (Or.inr (by norm_num))) (by
      intro v hv a ha ha0
      obtain ⟨hv0, hv1⟩ := hv
      fin_cases a
      · exact absurd rfl ha0
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · exact absurd rfl ha
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ <;>
          norm_num [auxAlong, auxAcross, auxOffset])
  -- outside the corner there is no jump
  have hout : ∀ u : ℝ, u ∈ ({49 / 100, 51 / 100} : Set ℝ) →
      f (F.squeezedTorus ε (u, 3 / 20)) = 0 := fun u hu => by
    have hq : ((u, 3 / 20) : ℝ × ℝ) ∈ TorusModel.bands (1 / 8) := mem_bands_of_coord (Or.inr rfl)
    have hu' : 49 / 100 ≤ u ∧ u ≤ 51 / 100 ∧ u ≠ 1 / 2 := by
      rcases hu with rfl | rfl <;> norm_num
    have hn := F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := {2}ᶜ) hq (fun a ha m => by
      fin_cases a
      · rcases hu'.2.2.lt_or_gt with h | h
        · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ m <;>
            norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
        · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ m <;>
            norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ m <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · exact absurd rfl ha
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ m <;>
          norm_num [auxAlong, auxAcross, auxOffset])
    refine hp _ (fun e => hn (mem_iUnion₂.2 ⟨0, by simp, e⟩))
      (fun e => hn (mem_iUnion₂.2 ⟨1, by simp, e⟩))
      (fun e => hn (mem_iUnion₂.2 ⟨3, by simp, e⟩)) fun k hk => ?_
    obtain ⟨p, ⟨h1, h2, h3⟩, ⟨a, ha⟩, -⟩ := T.squeezedTorus_mem_spec hε20 hr hσc hq hk
    have hc' : c = 7 / 20 := by
      rcases hσc with ⟨-, rfl⟩ | ⟨h, -⟩
      · rfl
      · norm_num at h
    simp only [auxCornerCoord, one_mul] at ha
    have l₁ : (-1 : ℝ) < a := by linarith
    have l₂ : (a : ℝ) < 0 := by linarith
    have l₁' : -1 < a := by exact_mod_cast l₁
    have l₂' : a < 0 := by exact_mod_cast l₂
    omega
  have hwin := HS.crossCount_sub_crossCount (auxAngle ε (1 / 2)) (auxAngle ε (3 / 20))
    (s (Fin.last t)) (r (Fin.last t))
  have hP : f (F.labelPoint ε 2) = 0 := hoff 2 fun h => absurd h (by decide)
  norm_num [labelPoint, labelCoord_values] at h15 h50 hP hsnd ⊢
  rw [hout _ (by norm_num), hout _ (by norm_num)] at h50
  rw [hP] at h15
  simp only [auxWindow, HS.windowCount] at hwin hw₀ hw₁
  omega

variable [Nonempty S]

omit [PreconnectedSpace S] in
/-- **The class at the tops.**  It has index zero, avoids the basepoint, is zero off the regions,
and its label is zero but for a second entry one at the corner below. -/
theorem exists_class (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hσc : IsAuxCorner σ c) :
    ∃ (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 0))
        (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 1))
        (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' 3))
        (F.auxTopFirst ε) F.topThird (F.auxTopThird ε)) (f : S → ℤ),
      IsTriangleIndex (range ∘ F.auxFamilies hε hε' 0) (range ∘ F.auxFamilies hε hε' 1)
        (range ∘ F.auxFamilies hε hε' 3) ψ 0 ∧
      IsTriangleMultiplicity F.base ψ 0 ∧
      (∀ p ∉ ⋃ k, T.K k, IsTriangleMultiplicity p ψ 0) ∧
      (∀ j, IsTriangleMultiplicity (F.labelPoint ε j) ψ (f (F.labelPoint ε j))) ∧
      F.label ε f = if σ = 1 then ((0 : ℤ), (1 : ℤ)) else (0, 0) := by
  classical
  have hε2 : ε < 1 / 2 := by linarith
  have hfam := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  obtain ⟨ψ, f, hμ, hzero, hf, hp⟩ := T.toEdgeRegions.exists_class (hfam 0) (hfam 1) (hfam 3)
    (T.disjoint hε20 hr hσc) T.top₁ T.top₂ T.top₃
  have hlab : ∀ j a, F.labelPoint ε j ∉ circleSet (F.auxFamilies hε hε' a) := fun j a hm =>
    F.labelPoint_notMem hε hε' hε2 hr j (mem_iUnion.2 ⟨a, hm⟩)
  refine ⟨ψ, f, hμ, hzero _ fun k hk => T.base_notMem hε20 hr hσc (mem_iUnion.2 ⟨k, hk⟩),
    fun p hp' => hzero p fun k hk => hp' (mem_iUnion.2 ⟨k, hk⟩),
    fun j => ((hp _ (hlab j 0) (hlab j 1) (hlab j 3)).2.2 _).2 rfl,
    T.label_eq hε20 hr hσc hf fun p h₀ h₁ h₃ => (hp p h₀ h₁ h₃).2.1⟩

end AuxTopRegions

end TriangleFrame

end FloerAnalysis.Surgery

end
