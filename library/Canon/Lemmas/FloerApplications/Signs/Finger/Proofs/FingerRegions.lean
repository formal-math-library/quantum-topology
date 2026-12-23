/-
Lemmas only: short shifts of a small finger carry the regions of small triangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Crossings
import Canon.Lemmas.FloerApplications.Signs.Finger.Slices
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.WaveRegion

/-!
# The small triangles along a short shift

For a small finger of two opposite waves the crossings of the curves with the first are near those
with the cores, the tangency aside.  A shift along the bands shorter than the gaps between these
takes each to the crossing with the second wave near the same point of the core, and each pair
bounds with the waves the triangular region at their top, in either order of the waves.

## Main definitions

* `FarFloer.Signs.HasWaveRegion`: the region of a pair of points.

## Main results

* `FarFloer.Signs.IsTangencyAt.exists_fingerRegions`: the regions.
-/

open Set Filter Topology Function Complex HeegaardFloer Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The points `x` and `y` of the strand `a k` and of the waves `v` and `v'` in the band `i` are
the first two vertices of a triangular region at the top of the waves, which keeps the margin `ε`
from the angle opposite to the top. -/
def HasWaveRegion (G : Fin d → ℝ × ℝ → S) (a : Fin d → Circle → S) (ε : ℝ) (v v' : ℝ × ℝ)
    (k i : Fin d) (x y : S) : Prop :=
  ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
    IsTranslateRegion (circleSet a) (a k) (bandCurve G v i) (bandCurve G v' i) K E Φ Ψ φ ∧
    K ⊆ G i '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - topAngle G v v' i)} ∧
    Ψ (-I) = x ∧ Ψ I = y ∧ Ψ (-1) = topPoint G v v' i

variable [RiemannSurface S] [PreconnectedSpace S]

/-- **The regions along short shifts of a small finger.** -/
theorem IsTangencyAt.exists_fingerRegions {K : Set S} {G : Fin d → ℝ × ℝ → S}
    {a : Fin d → Circle → S} {A : ℝ} {i₀ : Fin d} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    (W : IsTangencyAt G (fun _ u => A * Real.sin u) (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (ha : CurveFamily.IsCurveFamily a)
    (hα : IsCircleSystem (∅ : Set S) fun j => a j ∘ Circle.exp) :
    ∃ δ > 0, ∃ ε > 0, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ {X Y : Fin d → Circle → S} {T : S → S},
      X = bandCurve G (-(c * A), 0) → Y = bandCurve G (c * A, 0) → IsBandShift G δ a X Y T →
      ∀ k i, ∀ p ∈ range (a k) ∩ range (X i), T p ∈ range (a k) ∩ range (Y i) ∧
        HasWaveRegion G a ε (-(c * A), 0) (c * A, 0) k i p (T p) ∧
        HasWaveRegion G a ε (c * A, 0) (-(c * A), 0) k i (T p) p := by
  classical
  have hA : A ≠ 0 := fun h => by simpa [h] using W.birth
  have hfin := (W.exists_crossings hG hα (U := fun _ => univ) fun _ => univ_mem).1
  set p₀ : S := G i₀ (u₀, 0) with hp₀
  set P := ((⋃ j, range (a j ∘ Circle.exp)) ∩ ⋃ i, range fun v => G i (v, 0)) \ {p₀} with hP
  have hPfin : P.Finite := hfin.subset sdiff_subset
  obtain ⟨M, hM, hMd⟩ := (hPfin.insert p₀).t2_separation
  -- the data of each crossing
  have hdata : ∀ p ∈ insert p₀ P, ∃ (i : Fin d) (s r : ℝ) (N : Set S), 0 < r ∧ G i (s, 0) = p ∧
      N ∈ 𝓝 p ∧ (∀ w : ℝ × ℝ, |w.1 - s| ≤ r → |w.2| ≤ r → G i w ∈ M p) ∧
      (p ∈ P → ∃ k, p ∈ range (a k) ∧ ∃ ε > 0, ∀ᶠ b in 𝓝[≠] (0 : ℝ), ∀ β γ : Circle → S,
        (∀ t : ℝ, β (Circle.exp t) = G i (t, -b * Real.sin t)) →
        (∀ t : ℝ, γ (Circle.exp t) = G i (t, b * Real.sin t)) →
        ∀ x ∈ range (a k) ∩ range β, x ∈ N → ∀ v ∈ range (a k) ∩ range γ, v ∈ N →
        ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
          IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
          K ⊆ G i '' {q | |q.2| < 1 ∧
            ε - 1 < Real.cos (q.1 - topAngle G (-b, 0) (b, 0) i)} ∧
          Ψ (-I) = x ∧ Ψ I = v ∧ Ψ (-1) = topPoint G (-b, 0) (b, 0) i) := by
    have hbox : ∀ i s, G i (s, 0) ∈ insert p₀ P → ∃ r > 0, ∀ w : ℝ × ℝ, |w.1 - s| ≤ r →
        |w.2| ≤ r → G i w ∈ M (G i (s, 0)) := fun i s _ => by
      obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1
        (((hG.isBand i).contMDiff.continuous.continuousAt (x := (s, 0))).eventually_mem
          ((hM (G i (s, 0))).2.mem_nhds (hM _).1))
      refine ⟨r / 2, half_pos hr, fun w h1 h2 => hsub ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      exact ⟨by linarith, by linarith⟩
    intro p hp
    rcases mem_insert_iff.1 hp with rfl | hpP
    · obtain ⟨r, hr, hsub⟩ := hbox i₀ u₀ hp
      exact ⟨i₀, u₀, r, univ, hr, rfl, univ_mem, hsub,
        fun h => absurd rfl (show G i₀ (u₀, 0) ≠ p₀ from h.2)⟩
    obtain ⟨⟨hpa, hpc⟩, hne⟩ := hpP
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hpc
    obtain ⟨k, σ, hσ⟩ := mem_iUnion.1 hpa
    obtain ⟨r, hr, hsub⟩ := hbox i s hp
    have hsin : Real.sin s ≠ 0 := fun h => W.ne_of_eq_zero i k σ s (by simp [h]) hσ
    obtain ⟨N, hN, ε, hε, hev⟩ := exists_waveRegion i (hG.isBand i) ha k hσ
      (W.transverse i k σ s hσ hne) hsin
    exact ⟨i, s, r, N, hr, rfl, hN, hsub, fun _ => ⟨k, ⟨_, hσ⟩, ε, hε, hev⟩⟩
  have : Nonempty (Fin d) := ⟨i₀⟩
  choose! I s r N hr hGs hN hbox hreg using hdata
  choose! kp hkp ε hε hev using fun p (hp : p ∈ P) => hreg p (mem_insert_of_mem _ hp) hp
  have hmin : ∀ {Z : Set S} {f : S → ℝ}, Z.Finite → (∀ p ∈ Z, 0 < f p) →
      ∃ e > 0, ∀ p ∈ Z, e ≤ f p := fun {Z f} hZ hf =>
    (((hZ.eventually_all.2 fun p hp => eventually_le_nhds (hf p hp)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists.imp fun e he =>
        ⟨he.2, he.1⟩
  obtain ⟨δ, hδ, hδr⟩ := hmin (hPfin.insert p₀) fun p hp => half_pos (hr p hp)
  obtain ⟨ε₀, hε₀, hεle⟩ := hmin hPfin hε
  -- the neighbourhoods of the crossings
  set U : S → Set S := fun p => if p ∈ insert p₀ P then
    N p ∩ G (I p) '' (Ioo (s p - r p / 2) (s p + r p / 2) ×ˢ
      Ioo (-min (r p / 2) (1 / 2)) (min (r p / 2) (1 / 2))) else univ with hU
  have hUn : ∀ p, U p ∈ 𝓝 p := fun p => by
    by_cases hp : p ∈ insert p₀ P
    swap
    · simp only [hU, if_neg hp, univ_mem]
    simp only [hU, if_pos hp]
    have h2 := half_pos (hr p hp)
    have h0 : 0 < min (r p / 2) (1 / 2) := lt_min h2 one_half_pos
    refine inter_mem (hN p hp) ((hG.isBandSystem.isOpen_image (I p) _
      (isOpen_Ioo.prod isOpen_Ioo) fun w hw => ⟨mem_univ _, ?_, ?_⟩).mem_nhds
        ⟨(s p, 0), ⟨⟨by linarith, by linarith⟩, by linarith, h0⟩, hGs p hp⟩)
    · linarith [hw.2.1, min_le_right (r p / 2) (1 / 2)]
    · linarith [hw.2.2, min_le_right (r p / 2) (1 / 2)]
  have hUbox : ∀ p ∈ insert p₀ P, ∀ x ∈ U p, x ∈ N p ∧ ∃ w : ℝ × ℝ, |w.2| < 1 ∧
      |w.1 - s p| < r p / 2 ∧ |w.2| < r p / 2 ∧ G (I p) w = x := fun p hp x hx => by
    simp only [hU, if_pos hp] at hx
    obtain ⟨hxN, w, ⟨hw1, hw2⟩, hwx⟩ := hx
    have h := abs_lt.2 hw2
    exact ⟨hxN, w, (h.trans_le (min_le_right _ _)).trans (by norm_num),
      abs_lt.2 ⟨by linarith [hw1.1], by linarith [hw1.2]⟩, h.trans_le (min_le_left _ _), hwx⟩
  obtain ⟨-, hcr⟩ := W.exists_crossings hG hα hUn
  have hneg : Tendsto (fun c : ℝ => -c) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  have hca : Tendsto (fun c : ℝ => |c * A|) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.mul continuous_const).abs.tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have htend : ∀ σ : ℝ, σ ≠ 0 → Tendsto (fun c : ℝ => σ * (c * A)) (𝓝[>] 0) (𝓝[≠] 0) :=
    fun σ hσ => tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul
      (continuous_id.mul continuous_const)).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun c hc => mul_ne_zero hσ (mul_ne_zero (ne_of_gt hc) hA)⟩
  refine ⟨δ, hδ, ε₀, hε₀, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hcr, nhdsWithin_le_nhds (hneg.eventually hcr),
    hca.eventually_lt_const one_pos,
    (hPfin.insert p₀).eventually_all.2 fun p hp => hca.eventually_lt_const (hr p hp),
    hPfin.eventually_all.2 fun p hp => (htend 1 one_ne_zero).eventually (hev p hp),
    hPfin.eventually_all.2 fun p hp => (htend (-1) (by norm_num)).eventually (hev p hp),
    self_mem_nhdsWithin]
    with c hcp hcm hca1 hcar hevp hevm (hc0 : 0 < c) X Y T hX hY hT k i p hp
  have hrange : ∀ (κ : ℝ) i, range (bandCurve G (κ * A, 0) i) =
      range (bandGraph G (fun _ u => A * Real.sin u) κ i) := fun κ i => by
    rw [hG.range_bandCurve]
    exact congrArg range (funext fun u => by simp [bandGraph, wave, mul_assoc])
  have hcirc : (⋃ j, range (a j ∘ Circle.exp)) = circleSet a :=
    iUnion_congr fun j => Circle.exp_surjective.range_comp (a j)
  obtain ⟨-, -, Tm, -, hTm, hm, -⟩ := hcm (neg_ne_zero.2 hc0.ne')
  obtain ⟨-, -, Tp, -, hTp, -, hp'⟩ := hcp hc0.ne'
  obtain ⟨uL, -, uR, -, -, -, -, -, hpset, -, hborn⟩ := hp' hc0
  -- a point of both families lies near one crossing
  have hXrange : ∀ i, range (X i) = range (bandGraph G (fun _ u => A * Real.sin u) (-c) i) :=
    fun i => by rw [hX, ← hrange (-c) i, neg_mul]
  obtain ⟨p', hp'P, hpT⟩ : p ∈ Tm '' P := by
    rw [← hm (neg_lt_zero.2 hc0), hcirc]
    exact ⟨mem_iUnion.2 ⟨k, hp.1⟩, mem_iUnion.2 ⟨i, hXrange i ▸ hp.2⟩⟩
  obtain ⟨⟨hTpa, hTpY⟩, i', z, z', hz, hz', hzz, hzp, hzT⟩ :=
    hT p ⟨mem_iUnion.2 ⟨k, hp.1⟩, mem_iUnion.2 ⟨i, hp.2⟩⟩
  have hp'' : p' ∈ insert p₀ P := mem_insert_of_mem _ hp'P
  have hpU : p ∈ U p' := hpT ▸ (hTm p' hp'P).1
  obtain ⟨hpN, w, hw, hw1, -, hwp⟩ := hUbox p' hp'' p hpU
  obtain rfl : I p' = i' := hG.eq_of_apply_eq _ _ w z hw hz (hwp.trans hzp.symm)
  obtain ⟨-, m, hm'⟩ := (hG.isBand (I p')).injective w z hw hz (hwp.trans hzp.symm)
  -- its image is near the same crossing
  have hTM : T p ∈ M p' := by
    have hsmall : |z'.2| ≤ r p' := by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hTpY
      rw [hY, hG.range_bandCurve] at hj
      obtain ⟨t, ht⟩ := hj
      have hwave : |wave (c * A, 0) t| ≤ |c * A| := by
        simpa using abs_wave_le (c * A, (0 : ℝ)) t
      obtain rfl := hG.eq_of_apply_eq j (I p') (t, wave (c * A, 0) t) z' (hwave.trans_lt hca1) hz'
        (ht.trans hzT.symm)
      rw [← ((hG.isBand (I p')).injective (t, wave (c * A, 0) t) z' (hwave.trans_lt hca1) hz'
        (ht.trans hzT.symm)).1]
      exact hwave.trans (hcar p' hp'').le
    have e : G (I p') (z'.1 + m * (2 * π), z'.2) = T p := by
      rw [(hG.isBand (I p')).periodic_int, ← hzT]
    rw [← e]
    refine hbox p' hp'' _ ?_ hsmall
    have h1 := hδr p' hp''
    rw [abs_le]
    obtain ⟨c₁, c₂⟩ := abs_lt.1 hzz
    obtain ⟨c₃, c₄⟩ := abs_lt.1 hw1
    constructor <;> linarith
  have hUM : ∀ x ∈ insert p₀ P, ∀ y ∈ U x, y ∈ M x := fun x hx y hy => by
    obtain ⟨-, w, -, h1, h2, rfl⟩ := hUbox x hx y hy
    exact hbox x hx w (by linarith [half_pos (hr x hx)]) (by linarith [half_pos (hr x hx)])
  obtain ⟨hTeq, hTU⟩ : T p = Tp p' ∧ T p ∈ U p' := by
    have hmem : T p ∈ Tp '' P ∪ {G i₀ (uL, q uL), G i₀ (uR, q uR)} := by
      rw [← hpset, hcirc]
      refine ⟨hTpa, ?_⟩
      rw [hY] at hTpY
      simpa only [circleSet, ← hrange] using hTpY
    have hsame : ∀ x ∈ insert p₀ P, T p ∈ U x → x = p' := fun x hx hxU =>
      hMd.elim_set hx hp'' _ (hUM x hx _ hxU) hTM
    rcases hmem with ⟨x, hx, hxT⟩ | hx
    · have hxU : T p ∈ U x := hxT ▸ (hTp x hx).1
      obtain rfl := hsame x (mem_insert_of_mem _ hx) hxU
      exact ⟨hxT.symm, hxU⟩
    · exact absurd (hsame p₀ (mem_insert _ _) (hborn _ hx).1).symm hp'P.2
  -- the circles and bands of the crossing
  have hkeq : kp p' = k := by
    by_contra hne
    refine disjoint_left.1 (ha.disjoint hne) ?_ hp.1
    rw [comp_apply, ← Circle.exp_surjective.range_comp (a (kp p')), ← hpT]
    refine (hTm p' hp'P).2.1 _ ?_
    rw [Circle.exp_surjective.range_comp]
    exact hkp p' hp'P
  have hcore : p' ∈ range fun v => G (I p') (v, 0) := ⟨s p', hGs p' hp''⟩
  have hieq : I p' = i := by
    obtain ⟨t, ht⟩ : p ∈ range (bandGraph G (fun _ u => A * Real.sin u) (-c) i) :=
      hXrange i ▸ hp.2
    have hwave : |(-c) * (A * Real.sin t)| ≤ |c * A| := by
      rw [show -c * (A * Real.sin t) = -(c * A * Real.sin t) by ring, abs_neg, abs_mul (c * A)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)
    exact (hG.eq_of_apply_eq i (I p') (t, -c * (A * Real.sin t)) z (hwave.trans_lt hca1) hz
      (ht.trans hzp.symm)).symm
  rw [hieq] at hcore
  have hTpk : T p ∈ range (a k) := by
    rw [hTeq, ← Circle.exp_surjective.range_comp (a k)]
    refine (hTp p' hp'P).2.1 k ?_
    rw [Circle.exp_surjective.range_comp, ← hkeq]
    exact hkp p' hp'P
  have hTpi : T p ∈ range (Y i) := by
    rw [hTeq, hY, hrange]
    exact (hTp p' hp'P).2.2 i hcore
  have hTN : T p ∈ N p' := (hUbox p' hp'' _ hTU).1
  have hcurve : ∀ κ t : ℝ,
      bandCurve G (κ, 0) i (Circle.exp t) = G i (t, κ * Real.sin t) := fun κ t => by
    have hper : Periodic (waveGraph G (κ, 0) i) (2 * π) := fun t => by
      simp only [waveGraph, periodic_wave _ t, (hG.isBand i).periodic]
    rw [bandCurve, Manifold.circleDescent_exp hper, waveGraph]
    simp [wave]
  refine ⟨⟨hTpk, hTpi⟩, ?_, ?_⟩
  · have h := hevp p' hp'P (bandCurve G (-(c * A), 0) i) (bandCurve G (c * A, 0) i)
      (fun t => by rw [hcurve, hieq, one_mul])
      (fun t => by rw [hcurve, hieq, one_mul])
      p ⟨hkeq ▸ hp.1, hX ▸ hp.2⟩ hpN (T p) ⟨hkeq ▸ hTpk, hY ▸ hTpi⟩ hTN
    simp only [one_mul, hkeq, hieq] at h
    obtain ⟨K', E, Φ, Ψ, φ, hR, hK, hx, hv, hy⟩ := h
    exact ⟨K', E, Φ, Ψ, φ, hR, hK.trans (image_mono fun z hz =>
      ⟨hz.1, by linarith [hz.2, hεle p' hp'P]⟩), hx, hv, hy⟩
  · have h := hevm p' hp'P (bandCurve G (c * A, 0) i) (bandCurve G (-(c * A), 0) i)
      (fun t => by rw [hcurve, hieq, neg_one_mul, neg_neg])
      (fun t => by rw [hcurve, hieq, neg_one_mul])
      (T p) ⟨hkeq ▸ hTpk, hY ▸ hTpi⟩ hTN p ⟨hkeq ▸ hp.1, hX ▸ hp.2⟩ hpN
    simp only [neg_one_mul, neg_neg, hkeq, hieq] at h
    obtain ⟨K', E, Φ, Ψ, φ, hR, hK, hx, hv, hy⟩ := h
    exact ⟨K', E, Φ, Ψ, φ, hR, hK.trans (image_mono fun z hz =>
      ⟨hz.1, by linarith [hz.2, hεle p' hp'P]⟩), hx, hv, hy⟩

end FarFloer.Signs

end
