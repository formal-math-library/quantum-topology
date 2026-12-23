/-
The domain of the model coordinates of nearby pairs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.ModelChart
import Canon.Lemmas.FieldTheoryResults.BV.CorneredDomain

/-!
# The domain of the model coordinates

The closed domain of the model coordinates `((b, κ), u)` over a convex set of base points is
cornered: near `κ = 0` it is a half space, and elsewhere it is linear in `b`, `(1 - κ) |u|` and
`κ u`.  It is the closure of its interior.

## Main results

* `FieldTheoryResults.BV.isCornered_modelSet`: the domain is cornered.
* `FieldTheoryResults.BV.mem_interior_modelSet_iff`: its interior.
* `FieldTheoryResults.BV.subset_closure_interior_modelSet`: it is in the closure of its interior.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ} {B : Set (Coord n)} {ε : ℝ}

/-- The coordinates `((b, (1 - κ) |u|), κ u)`, in which the walls are linear. -/
def rayCone (c : ModelPoint n) : ModelPoint n :=
  ((c.1.1, (1 - c.1.2) * ‖c.2‖), c.1.2 • c.2)

/-- The model coordinates with given coordinates `((b, (1 - κ) |u|), κ u)`. -/
def rayConeInv (d : ModelPoint n) : ModelPoint n :=
  ((d.1.1, ‖d.2‖ / (d.1.2 + ‖d.2‖)), (d.1.2 + ‖d.2‖) • NormedSpace.normalize d.2)

/-- The cone of the coordinates `((b, a), z)`. -/
def rayConeSet (B : Set (Coord n)) : Set (ModelPoint n) :=
  {d | d.1.1 ∈ B ∧ 0 ≤ d.1.2 ∧ 0 ≤ d.1.2 + d.2 0}

/-- The cone is convex. -/
theorem convex_rayConeSet (hB : Convex ℝ B) : Convex ℝ (rayConeSet B) := by
  rintro x ⟨hx, hxa, hxq⟩ y ⟨hy, hya, hyq⟩ a b ha hb hab
  refine ⟨hB hx hy ha hb hab, ?_, ?_⟩
  · show 0 ≤ a * x.1.2 + b * y.1.2
    positivity
  · show 0 ≤ a * x.1.2 + b * y.1.2 + (a * x.2 0 + b * y.2 0)
    rw [show a * x.1.2 + b * y.1.2 + (a * x.2 0 + b * y.2 0) =
      a * (x.1.2 + x.2 0) + b * (y.1.2 + y.2 0) by ring]
    positivity

/-- The cone has interior points. -/
theorem interior_rayConeSet_nonempty (hi : (interior B).Nonempty) :
    (interior (rayConeSet B)).Nonempty := by
  obtain ⟨b, hb⟩ := hi
  refine ⟨((b, 1), 0), interior_maximal (s := rayConeSet B)
    (t := {d | d.1.1 ∈ interior B ∧ 0 < d.1.2 ∧ 0 < d.1.2 + d.2 0})
    (fun d hd => ⟨interior_subset hd.1, hd.2.1.le, hd.2.2.le⟩) ?_ ⟨hb, one_pos, by simp⟩⟩
  exact (isOpen_interior.preimage continuous_fst.fst).inter
    ((isOpen_lt continuous_const continuous_fst.snd).inter
      (isOpen_lt continuous_const (continuous_fst.snd.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp continuous_snd))))

/-- The cone coordinates are inverse on the model coordinates off `κ = 0`. -/
theorem rayConeInv_rayCone {c : ModelPoint n} (hκ : 0 < c.1.2) (hu : c.2 ≠ 0) :
    rayConeInv (rayCone c) = c := by
  have hn : ‖(rayCone c).2‖ = c.1.2 * ‖c.2‖ := by
    rw [rayCone, norm_smul, Real.norm_of_nonneg hκ.le]
  have hs : (rayCone c).1.2 + ‖(rayCone c).2‖ = ‖c.2‖ := by
    rw [hn]
    show (1 - c.1.2) * ‖c.2‖ + c.1.2 * ‖c.2‖ = ‖c.2‖
    ring
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · show ‖(rayCone c).2‖ / ((rayCone c).1.2 + ‖(rayCone c).2‖) = c.1.2
    rw [hs, hn, mul_div_assoc, div_self (norm_ne_zero_iff.2 hu), mul_one]
  · show ((rayCone c).1.2 + ‖(rayCone c).2‖) • NormedSpace.normalize (rayCone c).2 = c.2
    rw [hs, rayCone, NormedSpace.normalize_smul_of_pos hκ, NormedSpace.norm_smul_normalize]

/-- The cone coordinates are smooth where the direction does not vanish. -/
theorem contDiffAt_rayCone {c : ModelPoint n} (hu : c.2 ≠ 0) :
    ContDiffAt ℝ ∞ (rayCone (n := n)) c :=
  (contDiff_fst.fst.contDiffAt.prodMk
    ((contDiffAt_const.sub contDiff_fst.snd.contDiffAt).mul
      (contDiffAt_snd.norm ℝ hu))).prodMk (contDiff_fst.snd.contDiffAt.smul contDiffAt_snd)

/-- The model coordinates are smooth in the cone coordinates off the axis. -/
theorem contDiffAt_rayConeInv {d : ModelPoint n} (hz : d.2 ≠ 0) (hden : d.1.2 + ‖d.2‖ ≠ 0) :
    ContDiffAt ℝ ∞ (rayConeInv (n := n)) d := by
  have hN : ContDiffAt ℝ ∞ (fun d : ModelPoint n => ‖d.2‖) d := contDiffAt_snd.norm ℝ hz
  have hs := contDiff_fst.snd.contDiffAt.add hN
  exact (contDiff_fst.fst.contDiffAt.prodMk (hN.div hs hden)).prodMk
    (hs.smul ((PuncturedSpaceForms.contDiffAt_normalize hz).comp d contDiffAt_snd))

/-- A point of the cone off the axis comes from the model domain. -/
theorem rayConeInv_mem {d : ModelPoint n} (hd : d ∈ rayConeSet B) (hz : d.2 ≠ 0)
    (hε : ‖d.2‖ / (d.1.2 + ‖d.2‖) < ε) : rayConeInv d ∈ modelSet B ε := by
  obtain ⟨hb, ha, hq⟩ := hd
  have hpos : 0 < ‖d.2‖ := norm_pos_iff.2 hz
  have hden : 0 < d.1.2 + ‖d.2‖ := by linarith
  refine ⟨hb, div_nonneg hpos.le hden.le, (div_le_one hden).2 (by linarith), hε,
    smul_ne_zero hden.ne' (by simpa using hz), ?_⟩
  simp only [rayConeInv]
  rw [norm_smul, NormedSpace.norm_normalize hz, mul_one, Real.norm_of_nonneg hden.le,
    show ((d.1.2 + ‖d.2‖) • NormedSpace.normalize d.2 : Coord n) 0 =
      (d.1.2 + ‖d.2‖) * (‖d.2‖⁻¹ * d.2 0) by simp [normalize_apply_zero],
    show (1 - ‖d.2‖ / (d.1.2 + ‖d.2‖)) * (d.1.2 + ‖d.2‖) +
        ‖d.2‖ / (d.1.2 + ‖d.2‖) * ((d.1.2 + ‖d.2‖) * (‖d.2‖⁻¹ * d.2 0)) =
      d.1.2 + d.2 0 by field_simp; ring]
  exact hq

/-- The cone coordinates of a point of the model domain lie in the cone. -/
theorem rayCone_mem {c : ModelPoint n} (hc : c ∈ modelSet B ε) : rayCone c ∈ rayConeSet B :=
  ⟨hc.1, mul_nonneg (sub_nonneg.2 hc.2.2.1) (norm_nonneg _), by
    simpa [rayCone] using hc.2.2.2.2.2⟩

/-- **The model domain over a convex set of base points is cornered.** -/
theorem isCornered_modelSet (hB : Convex ℝ B) (hi : (interior B).Nonempty) :
    IsCornered (modelSet B ε) := fun c hc => by
  obtain ⟨hb, hκ0, hκ1, hκε, hu, hq⟩ := id hc
  rcases eq_or_lt_of_le hκ0 with h0 | hpos
  · -- near `κ = 0` the domain is a half space
    have hO : IsOpen {d : ModelPoint n | d.1.2 < 1 ∧ d.1.2 < ε ∧ d.2 ≠ 0 ∧
        0 < (1 - d.1.2) * ‖d.2‖ + d.1.2 * d.2 0} :=
      (isOpen_lt continuous_fst.snd continuous_const).inter
        ((isOpen_lt continuous_fst.snd continuous_const).inter
          ((isOpen_ne_fun continuous_snd continuous_const).inter
            (isOpen_lt continuous_const (((continuous_const.sub continuous_fst.snd).mul
              continuous_snd.norm).add (continuous_fst.snd.mul
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
                  continuous_snd))))))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO c ⟨by linarith, hκε, hu, by
      rw [← h0]; simpa using hu⟩
    set H : Set (ModelPoint n) := (B ×ˢ Ici (0 : ℝ)) ×ˢ univ
    have hHc : Convex ℝ H := (hB.prod (convex_Ici 0)).prod convex_univ
    have hHi : (interior H).Nonempty := by
      obtain ⟨b, hb'⟩ := hi
      exact ⟨((b, 1), 0), by simp [H, interior_prod_eq, hb']⟩
    have hcH : c ∈ H := ⟨⟨hb, hκ0⟩, mem_univ _⟩
    have hsub : H ∩ ball c r ⊆ modelSet B ε := fun d hd =>
      ⟨hd.1.1.1, hd.1.1.2, (hball hd.2).1.le, (hball hd.2).2.1, (hball hd.2).2.2.1,
        (hball hd.2).2.2.2.le⟩
    refine ⟨H ∩ ball c r, H ∩ ball c r, id, id, hHc.inter (convex_ball c r), ?_, hsub,
      contDiffOn_id, ⟨hcH, mem_ball_self hr⟩, ?_, mapsTo_id _, contDiffOn_id, fun _ _ => rfl⟩
    · rw [interior_inter, isOpen_ball.interior_eq, inter_comm]
      have hcl : c ∈ closure (interior H) :=
        (hHc.closure_interior_eq_closure_of_nonempty_interior hHi).symm ▸ subset_closure hcH
      exact mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
    · refine mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr))) fun d hd => ?_
      exact ⟨⟨⟨hd.1.1, hd.1.2.1⟩, mem_univ _⟩, hd.2⟩
  · -- elsewhere it is linear in the cone coordinates
    set d₀ := rayCone c
    have hd₀ : d₀ ∈ rayConeSet B := rayCone_mem hc
    have hz₀ : d₀.2 ≠ 0 := smul_ne_zero hpos.ne' hu
    have hden₀ : 0 < d₀.1.2 + ‖d₀.2‖ := add_pos_of_nonneg_of_pos hd₀.2.1 (norm_pos_iff.2 hz₀)
    have hε₀ : ‖d₀.2‖ < ε * (d₀.1.2 + ‖d₀.2‖) := by
      have h := congrArg (fun x : ModelPoint n => x.1.2) (rayConeInv_rayCone hpos hu)
      simp only [rayConeInv] at h
      rw [← div_lt_iff₀ hden₀]
      exact h.trans_lt hκε
    have hO : IsOpen {d : ModelPoint n | d.2 ≠ 0 ∧ 0 < d.1.2 + ‖d.2‖ ∧
        ‖d.2‖ < ε * (d.1.2 + ‖d.2‖)} :=
      (isOpen_ne_fun continuous_snd continuous_const).inter
        ((isOpen_lt continuous_const (continuous_fst.snd.add continuous_snd.norm)).inter
          (isOpen_lt continuous_snd.norm
            (continuous_const.mul (continuous_fst.snd.add continuous_snd.norm))))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO d₀ ⟨hz₀, hden₀, hε₀⟩
    refine ⟨rayConeSet B ∩ ball d₀ r,
      modelSet B ε ∩ ({d | 0 < d.1.2} ∩ rayCone ⁻¹' ball d₀ r), rayConeInv, rayCone,
      (convex_rayConeSet hB).inter (convex_ball _ _), ?_, fun d hd => ?_, fun d hd => ?_,
      ⟨hc, hpos, mem_ball_self hr⟩, ?_, fun d hd => ⟨rayCone_mem hd.1, hd.2.2⟩,
      fun d hd => ((contDiffAt_rayCone hd.1.2.2.2.2.1).contDiffWithinAt),
      fun d hd => rayConeInv_rayCone hd.2.1 hd.1.2.2.2.2.1⟩
    · rw [interior_inter, isOpen_ball.interior_eq, inter_comm]
      have hcl : d₀ ∈ closure (interior (rayConeSet B)) :=
        ((convex_rayConeSet hB).closure_interior_eq_closure_of_nonempty_interior
          (interior_rayConeSet_nonempty hi)).symm ▸ subset_closure hd₀
      exact mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
    · exact rayConeInv_mem hd.1 (hball hd.2).1
        ((div_lt_iff₀ (hball hd.2).2.1).2 (hball hd.2).2.2)
    · exact (contDiffAt_rayConeInv (hball hd.2).1 (hball hd.2).2.1.ne').contDiffWithinAt
    · refine inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (inter_mem ?_ ?_))
      · exact (isOpen_lt continuous_const continuous_fst.snd).mem_nhds hpos
      · exact (contDiffAt_rayCone hu).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)

/-- **The interior of the model domain.** -/
theorem mem_interior_modelSet_iff (hB : B ⊆ range (𝓡∂ (n + 1))) {c : ModelPoint n} :
    c ∈ interior (modelSet B ε) ↔ c.1.1 ∈ interior B ∧ 0 < c.1.2 ∧ c.1.2 < 1 ∧ c.1.2 < ε ∧
      c.2 ≠ 0 ∧ 0 < (1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0 := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨-, hκ, hκ', hq⟩ := interior_modelSet hB hc
    obtain ⟨-, -, -, hε, hu, -⟩ := interior_subset hc
    refine ⟨interior_maximal (t := (fun d : ModelPoint n => d.1.1) '' interior (modelSet B ε)) ?_
      ((IsOpenMap.comp isOpenMap_fst isOpenMap_fst :
        IsOpenMap (Prod.fst ∘ Prod.fst : ModelPoint n → Coord n)) _ isOpen_interior)
      (mem_image_of_mem _ hc), hκ, hκ', hε, hu, hq⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (interior_subset hd : d ∈ modelSet B ε).1
  · refine interior_maximal (t := {d : ModelPoint n | d.1.1 ∈ interior B ∧ 0 < d.1.2 ∧
        d.1.2 < 1 ∧ d.1.2 < ε ∧ d.2 ≠ 0 ∧ 0 < (1 - d.1.2) * ‖d.2‖ + d.1.2 * d.2 0})
      (fun d hd => show d ∈ modelSet B ε from ⟨interior_subset hd.1, hd.2.1.le, hd.2.2.1.le,
        hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.le⟩) ?_ hc
    exact (isOpen_interior.preimage continuous_fst.fst).inter
      ((isOpen_lt continuous_const continuous_fst.snd).inter
        ((isOpen_lt continuous_fst.snd continuous_const).inter
          ((isOpen_lt continuous_fst.snd continuous_const).inter
            ((isOpen_ne_fun continuous_snd continuous_const).inter
              (isOpen_lt continuous_const (((continuous_const.sub continuous_fst.snd).mul
                continuous_snd.norm).add (continuous_fst.snd.mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp
                    continuous_snd))))))))

/-- The domain is in the closure of its interior. -/
theorem subset_closure_interior_modelSet (hB : Convex ℝ B) (hi : (interior B).Nonempty)
    (hBr : B ⊆ range (𝓡∂ (n + 1))) : modelSet B ε ⊆ closure (interior (modelSet B ε)) := by
  obtain ⟨b₀, hb₀⟩ := hi
  rintro c ⟨hb, hκ0, hκ1, hκε, hu, hq⟩
  have hε : 0 < ε := lt_of_le_of_lt hκ0 hκε
  set κ₁ := min (ε / 2) (1 / 4 : ℝ) with hκ₁
  have h1 : 0 < κ₁ := lt_min (half_pos hε) (by norm_num)
  have h2 : κ₁ ≤ 1 / 4 := min_le_right _ _
  have h3 : κ₁ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hq1 : 0 < (1 - κ₁) * ‖c.2‖ + κ₁ * c.2 0 := by
    have := norm_pos_iff.2 hu
    nlinarith [(abs_le.1 (by simpa using PiLp.norm_apply_le c.2 0 : |c.2 0| ≤ ‖c.2‖)).1]
  set γ : ℝ → ModelPoint n := fun s => ((c.1.1 + s • (b₀ - c.1.1), c.1.2 + s * (κ₁ - c.1.2)), c.2)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 c) := by
    have : Continuous γ := by fun_prop
    simpa [γ] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hγ ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  refine (mem_interior_modelSet_iff hBr).2
    ⟨hB.add_smul_sub_mem_interior hb hb₀ ⟨hs.1, hs.2.le⟩, ?_, ?_, ?_, hu, ?_⟩ <;>
  simp only [γ] <;> nlinarith [hs.1, hs.2]

end FieldTheoryResults.BV
