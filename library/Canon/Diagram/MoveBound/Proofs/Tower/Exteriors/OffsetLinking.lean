/-
Linking numbers of small offsets of a polygon with its roundings.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedNear
import Canon.Lemmas.Knot.CurveLoop
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linking of small offsets of a polygon

A closed curve off a polygon has, with all small roundings of the polygon, a linking number.
Curves beside the polygon at small offsets across its edges do not meet it, so this number does
not change while the offsets move.

## Main definitions

* `LowDimensionalTopology.Tower.LinksTimes`: a curve links all small roundings of a component so many times.
* `LowDimensionalTopology.Tower.offsetCurve`: the curve at given offsets.
* `LowDimensionalTopology.Tower.Tube.cornerLoop`: the line of the first corners of a tube.

## Main results

* `LowDimensionalTopology.Tower.LinksTimes.congr_of_homotopy`: homotopies off the component keep it.
* `LowDimensionalTopology.Tower.exists_pos_forall_offset_notMem`: small offsets across the edges miss.
-/

open Set Filter Reidemeister
open scoped Topology RealInnerProductSpace unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ} {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {i : Fin k}

/-- The line of the first corners of the sections of a tube, run through in `2π`. -/
def Tube.cornerLoop {n : ℕ} (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
    (o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : Fin k) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  polyCurve (fun x => v x + ε • o x 0) i (u * (n / (2 * Real.pi)))

/-- The closed curve `c` of period `2π` links every small rounding of the component `i` of the
polygons `v` exactly `n` times and does not meet it. -/
def LinksTimes (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k)
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℤ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (K : ℝ → EuclideanSpace ℝ (Fin 3)) (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)),
    (∀ u, K u = roundedCurve δ v i (u * (m / (2 * Real.pi)))) →
      ∀ ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)), (∀ t, ℓ (Circle.exp t) = c t) →
        ∃ h, Knot.linkingWith hK hp ℓ h = n

/-- A compact set off a component misses its small roundings. -/
theorem eventually_roundedCurve_notMem [NeZero m] {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (hd : Disjoint C (range (polyCurve v i))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, roundedCurve δ v i x ∉ C := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hP : IsCompact (range (polyCurve v i)) := by
    rw [← (periodic_polyCurve v i).image_Icc hm 0]
    exact isCompact_Icc.image (continuous_polyCurve v i)
  obtain ⟨η, hη, hdist⟩ := Metric.exists_pos_forall_lt_edist hC hP.isClosed hd
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_isNearPolygon_roundedCurve v (NNReal.coe_pos.2 hη)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ x hx
  have h := hdist _ hx _ (mem_range_self x)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg η.coe_nonneg, dist_eq_norm] at h
  exact absurd ((hnear δ hδ v fun a => by simpa using hδ₀).norm_sub_le i x) (not_le.2 h)

/-- **Homotopy invariance.**  Curves joined off a component link its roundings equally often. -/
theorem LinksTimes.congr_of_homotopy [NeZero m] {c c' : ℝ → EuclideanSpace ℝ (Fin 3)} {n : ℤ}
    (H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (hH : Continuous fun p : ℝ × ℝ => H p.1 p.2)
    (hper : ∀ u, Function.Periodic (H u) (2 * Real.pi))
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H u t ∉ range (polyCurve v i))
    (h0 : ∀ t, H 0 t = c t) (h1 : ∀ t, H 1 t = c' t) (h : LinksTimes v i c n) :
    LinksTimes v i c' n := by
  have hrange : ∀ (u t : ℝ), u ∈ Icc (0 : ℝ) 1 → H u t ∈
      (fun p : ℝ × ℝ => H p.1 p.2) '' (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) := fun u t hu => by
    obtain ⟨s, hs, he⟩ := (hper u).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(u, s), ⟨hu, hs.1, hs.2.le⟩, he.symm⟩
  filter_upwards [h, eventually_roundedCurve_notMem ((isCompact_Icc.prod isCompact_Icc).image hH)
    (Set.disjoint_left.2 (by rintro _ ⟨p, hp, rfl⟩; exact havoid p.1 hp.1 p.2))]
    with δ hn hmiss K hK hp hKe ℓ hℓ
  have hmiss' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H u t ∉ range K := fun u hu t ⟨s, hs⟩ => by
    rw [hKe] at hs
    exact hmiss _ (hs ▸ hrange u t hu)
  have hℓ' : ∀ z, ℓ z ∉ range K := fun z => by
    obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    rw [hℓ, ← h1]
    exact hmiss' 1 (right_mem_Icc.2 zero_le_one) t
  let γ : ℝ → C(ℝ, EuclideanSpace ℝ (Fin 3)) := fun t =>
    ⟨fun u => H u t, hH.comp (continuous_id.prodMk continuous_const)⟩
  have hγ : Continuous γ :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hH.comp continuous_swap)
  have hγp : Function.Periodic γ (2 * Real.pi) := fun t => ContinuousMap.ext fun u => hper u t
  let G : C(I × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => Knot.curveLoop γ hγ hγp p.2 (p.1 : ℝ), by fun_prop⟩
  have hG : ∀ (u : I) t, G (u, Circle.exp t) = H u t := fun u t => by
    simp [G, γ, Knot.curveLoop_exp]
  have hG' : ∀ p, G p ∉ range K := fun ⟨u, z⟩ => by
    obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
    rw [hG]
    exact hmiss' _ u.2 t
  let ℓ₀ : C(Circle, EuclideanSpace ℝ (Fin 3)) := G.comp ⟨fun z => ((0 : I), z), by fun_prop⟩
  obtain ⟨hℓ₀, e⟩ := hn K hK hp hKe ℓ₀ fun t => by simp [ℓ₀, hG, h0]
  refine ⟨hℓ', (Knot.linkingWith_eq_of_homotopy hK hp hℓ₀ hℓ' G hG' (fun z => rfl)
    fun z => ?_).symm.trans e⟩
  obtain ⟨t, rfl⟩ := Knot.exists_exp_eq z
  rw [hG, hℓ, ← h1]
  rfl

/-- The curve at small offsets from a component, run through in `2π`. -/
def offsetCurve (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) (ε : ℝ)
    (O : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polyCurve v i (t * (m / (2 * Real.pi))) + ε • O (t * (m / (2 * Real.pi)))

/-- The offsets are across the edges of the component at the parameter and are not zero. -/
def IsAcross (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) (x : ℝ)
    (o : EuclideanSpace ℝ (Fin 3)) : Prop :=
  o ≠ 0 ∧ ∀ j : ℤ, x ∈ Icc (j : ℝ) (j + 1) →
    ⟪edgeVec (cyclicNext (Fin k) m) v (i, (j : ZMod m)), o⟫ = 0

/-- Near a parameter the polygon stays in the plane across any offset there. -/
theorem eventually_inner_polyCurve_sub {x : ℝ} {o : EuclideanSpace ℝ (Fin 3)}
    (ho : IsAcross v i x o) : ∀ᶠ y in 𝓝 x, ⟪polyCurve v i y - polyCurve v i x, o⟫ = 0 := by
  filter_upwards [Iio_mem_nhds (Int.lt_floor_add_one x),
    Ioi_mem_nhds (show (⌈x⌉ : ℝ) - 1 < x by linarith [Int.ceil_lt_add_one x])] with y hy hy'
  have h1 : ⌊y⌋ ≤ ⌊x⌋ := by
    have : (⌊y⌋ : ℝ) < ((⌊x⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      exact (Int.floor_le y).trans_lt hy
    have : ⌊y⌋ < ⌊x⌋ + 1 := by exact_mod_cast this
    omega
  have h2 : ⌈x⌉ ≤ ⌊y⌋ + 1 := by
    have : ((⌈x⌉ - 1 : ℤ) : ℝ) < ((⌊y⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      exact (mem_Ioi.1 hy').trans (Int.lt_floor_add_one y)
    have : ⌈x⌉ - 1 < ⌊y⌋ + 1 := by exact_mod_cast this
    omega
  have hx : x ∈ Icc (⌊y⌋ : ℝ) (⌊y⌋ + 1) :=
    ⟨(Int.cast_le.2 h1).trans (Int.floor_le x),
      (Int.le_ceil x).trans (by exact_mod_cast h2)⟩
  have e : ∀ z ∈ Icc (⌊y⌋ : ℝ) (⌊y⌋ + 1), polyCurve v i z = v (i, (⌊y⌋ : ZMod m)) +
      (z - ⌊y⌋) • edgeVec (cyclicNext (Fin k) m) v (i, (⌊y⌋ : ZMod m)) := fun z hz => by
    conv_lhs => rw [← add_sub_cancel (⌊y⌋ : ℝ) z]
    rw [polyCurve_intCast_add v i _ ⟨by linarith [hz.1], by linarith [hz.2]⟩, edgePoint_eq_add]
    rfl
  rw [e x hx, e y ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩, add_sub_add_left_eq_sub,
    ← sub_smul, real_inner_smul_left, ho.2 _ hx, mul_zero]

/-- **Small offsets across the edges miss the polygon.** -/
theorem exists_pos_forall_offset_notMem [NeZero m] (he : IsEmbedded (cyclicNext (Fin k) m) v)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S)
    (hacross : ∀ p ∈ S, IsAcross v i p.1 p.2) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ p ∈ S,
      polyCurve v i p.1 + ε • p.2 ∉ range (polyCurve v i) := by
  have hP := periodic_polyCurve v i
  have hPc := continuous_polyCurve v i
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  suffices hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ S ×ˢ Icc (0 : ℝ) m, 0 < ε →
      polyCurve v i q.1.1 + ε • q.1.2 ≠ polyCurve v i q.2 by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨r / 2, half_pos hr, fun ε hε p hp ⟨y, hy⟩ => ?_⟩
    obtain ⟨z, hz, hyz⟩ := hP.exists_mem_Ico₀ hm y
    refine hb (y := ε) ?_ (p, z) ⟨hp, hz.1, hz.2.le⟩ hε.1 (hy.symm.trans hyz)
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
    linarith [hε.2]
  refine (hS.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
  rintro ⟨⟨x, o⟩, y⟩ ⟨hp, -⟩
  by_cases hxy : polyCurve v i x = polyCurve v i y
  · rw [polyCurve_eq_edgePoint, polyCurve_eq_edgePoint] at hxy
    obtain ⟨e₁, e₂⟩ := he _ _ _ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ _
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ hxy
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (Prod.mk.inj e₁).2
    have hy : y = x + z * m := by
      have hz' : (⌊y⌋ : ℝ) - ⌊x⌋ = m * z := by exact_mod_cast hz
      rw [← Int.floor_add_fract x, ← Int.floor_add_fract y, e₂]
      linarith
    have hacr := hacross _ hp
    have ev := eventually_inner_polyCurve_sub hacr
    have c1 : ContinuousAt (fun q : ℝ × ((ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) => q.2.1.1)
        (0, ((x, o), y)) := by fun_prop
    have c2 : ContinuousAt
        (fun q : ℝ × ((ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) => q.2.2 - z * m)
        (0, ((x, o), y)) := by fun_prop
    have c3 : ContinuousAt (fun q : ℝ × ((ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) => ⟪q.2.1.2, o⟫)
        (0, ((x, o), y)) := by fun_prop
    have hoo : 0 < ⟪o, o⟫ := real_inner_self_pos.2 hacr.1
    have e2 := c2.eventually (p := fun w => ⟪polyCurve v i w - polyCurve v i x, o⟫ = 0)
      (by simp only [hy, add_sub_cancel_right]; exact ev)
    filter_upwards [c1.eventually ev, e2, c3.eventually (Ioi_mem_nhds hoo)]
      with q h1 h2 h3 hε heq
    rw [(hP.sub_int_mul_eq (x := q.2.2) z).symm] at heq
    have h := congrArg (fun w => ⟪w - polyCurve v i x, o⟫) heq
    simp only [h2, add_sub_right_comm, inner_add_left, h1, zero_add, real_inner_smul_left] at h
    exact (mul_pos hε (mem_Ioi.1 h3)).ne' h
  · have hc : Continuous fun q : ℝ × ((ℝ × EuclideanSpace ℝ (Fin 3)) × ℝ) =>
        polyCurve v i q.2.1.1 + q.1 • q.2.1.2 - polyCurve v i q.2.2 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (show polyCurve v i x + (0 : ℝ) • o -
      polyCurve v i y ≠ 0 by simpa [sub_eq_zero] using hxy)] with q hq _
    exact sub_ne_zero.1 hq

/-- **Moving small offsets.**  Offsets moving across the edges do not change the linking. -/
theorem exists_pos_linksTimes_of_fields [NeZero m] (he : IsEmbedded (cyclicNext (Fin k) m) v)
    (O : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (hO : Continuous fun p : ℝ × ℝ => O p.1 p.2)
    (hper : ∀ u, Function.Periodic (O u) (m : ℝ))
    (hacross : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, IsAcross v i x (O u x)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ ε' ∈ Ioc (0 : ℝ) ε₀, ∀ n,
      LinksTimes v i (offsetCurve v i ε (O 0)) n → LinksTimes v i (offsetCurve v i ε' (O 1)) n := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  obtain ⟨ε₀, hε₀, hmiss⟩ := exists_pos_forall_offset_notMem he (i := i)
    (S := (fun p : ℝ × ℝ => (p.2, O p.1 p.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) m))
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_snd.prodMk hO))
    (by rintro _ ⟨p, hp, rfl⟩; exact hacross p.1 hp.1 p.2)
  refine ⟨ε₀, hε₀, fun ε hε ε' hε' n h => h.congr_of_homotopy
    (fun u t => offsetCurve v i ((1 - u) * ε + u * ε') (O u) t) ?_ (fun u t => ?_)
    (fun u hu t => ?_) (fun t => by simp) fun t => by simp⟩
  · have h1 : Continuous fun p : ℝ × ℝ => O p.1 (p.2 * (m / (2 * Real.pi))) :=
      hO.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))
    unfold offsetCurve
    have := continuous_polyCurve v i
    fun_prop
  · simp only [offsetCurve]
    rw [add_mul, show 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m by field_simp,
      periodic_polyCurve v i, hper u]
  · have hper' : Function.Periodic (fun x => polyCurve v i x +
        ((1 - u) * ε + u * ε') • O u x) (m : ℝ) := fun x => by
      simp only [periodic_polyCurve v i x, hper u x]
    obtain ⟨s, hs, hse⟩ := hper'.exists_mem_Ico₀ hm (t * (m / (2 * Real.pi)))
    simp only [offsetCurve] at hse ⊢
    rw [hse]
    exact hmiss _ (convex_Ioc (0 : ℝ) ε₀ hε hε' (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u))
      (s, O u s) ⟨(u, s), ⟨hu, hs.1, hs.2.le⟩, rfl⟩

end LowDimensionalTopology.Tower
