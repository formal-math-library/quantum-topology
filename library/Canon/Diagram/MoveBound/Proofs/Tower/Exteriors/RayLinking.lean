/-
The rays of a thin tube and the linking of the line of its first corners.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.LinkingInvariance
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.OffsetLinking
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.RoundedRays
import Canon.Lemmas.LowDimensionalTopology.Tower.RayTube.Straightening

/-!
# The rays of a thin tube and the line of its first corners

In a thin tube short rays from the polygon do not meet.  The line of the first corners of the
sides moves inwards along the solid torus to a loop of rays and then with the polygon to the same
rays from a rounding, off every small rounding, so the two loops link it equally often.

## Main results

* `LowDimensionalTopology.Tower.Tube.exists_polygon_ray_eq_torusMap`, `injOn_polygon_rays`.
* `LowDimensionalTopology.Tower.Tube.eventually_loopLinking_cornerLoop`.
-/

open Set Filter Reidemeister Topology
open scoped Real

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {k n : ℕ} {v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
  {o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)}

/-- The line of the first corners is on the torus of radius one. -/
theorem cornerLoop_eq_torusMap (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
    (o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : Fin k) (u : ℝ) :
    cornerLoop v o ε i u = torusMap v o ε i (Circle.exp u, ((1 : Circle) : ℂ)) := by
  have hm : max (-1 / 2 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  have hu : unitWeightPoint 1 = ((1 : ℝ), (0 : ℝ)) := by
    simp [unitWeightPoint, planeCoord, planeGauge, planeWeights, hm]
  have hw : planeWeights (1, 0) = ![1, 0, 0] := by
    funext j
    fin_cases j <;> simp [planeWeights, hm]
  rw [cornerLoop, torusMap_circle, hu, hw,
    ← coreLoop_exp (fun x => v x + ε • o x 0) i u, coreLoop, polyCurve_eq_edgePoint,
    edgePoint_eq_add]
  set t := Int.fract (Complex.arg (Circle.exp u : ℂ) * (n / (2 * π)))
  have ht : t ≤ 1 := (Int.fract_lt_one _).le
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  simp [tubePoint, prismPoint, Fin.sum_univ_three, upperShare, shareRest, max_eq_right ht0,
    min_eq_right ht, min_eq_left ht0]
  module

/-- **Short rays from the polygon run inside the solid torus.** -/
theorem exists_polygon_ray_eq_torusMap {ε : ℝ} (hε : 0 < ε) (i : Fin k) (x : Circle × Circle)
    {s : ℝ} (hs : s ∈ Icc 0 (ε / 2)) :
    coreLoop v i x.1 + s • rayVel o i x =
      torusMap v o ε i (x.1, (s / (2 * ε - s)) • (x.2 : ℂ)) := by
  have hd : 0 < 2 * ε - s := by linarith [hs.2]
  rw [torusMap_polar v o ε i x.1 x.2 ⟨div_nonneg hs.1 hd.le,
    by rw [div_le_iff₀ hd]; linarith [hs.2]⟩]
  congr 2
  field_simp
  ring

/-- **Short rays from the polygon do not meet**, and miss the polygon off their feet. -/
theorem injOn_polygon_rays {ε : ℝ} (hε : 0 < ε) {τ : SolidTori k} (hτ : τ.map = torusMap v o ε)
    {i l : Fin k} {x y : Circle × Circle} {s t : ℝ} (hs : s ∈ Ioc 0 (ε / 2))
    (ht : t ∈ Icc 0 (ε / 2))
    (h : coreLoop v i x.1 + s • rayVel o i x = coreLoop v l y.1 + t • rayVel o l y) :
    i = l ∧ x = y ∧ s = t := by
  rw [exists_polygon_ray_eq_torusMap hε i x ⟨hs.1.le, hs.2⟩,
    exists_polygon_ray_eq_torusMap hε l y ht, ← hτ] at h
  obtain rfl : i = l := by_contra fun hne =>
    disjoint_left.1 (τ.disjoint i l hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
  have hs0 : 0 < s / (2 * ε - s) := div_pos hs.1 (by linarith [hs.2, hε])
  have ht0 : 0 ≤ t / (2 * ε - t) := div_nonneg ht.1 (by linarith [ht.2, hε])
  have e := eq_of_polarPoint_eq (p := (x, s / (2 * ε - s))) (p' := (y, t / (2 * ε - t))) hs0 ht0
    ((τ.isOpenEmbedding i).injective h)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  refine ⟨rfl, e₁, ?_⟩
  have h1 : 0 < 2 * ε - s := by linarith [hs.2]
  have h2 : 0 < 2 * ε - t := by linarith [ht.2]
  simp only at e₂
  rw [div_eq_div_iff h1.ne' h2.ne'] at e₂
  nlinarith

/-- The core loop is continuous. -/
theorem continuous_coreLoop [NeZero n] (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
    (o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)) (i : Fin k) :
    Continuous (coreLoop v i) :=
  ((continuous_torusMap v o 0 i).comp (continuous_id.prodMk continuous_const)).congr fun z =>
    torusMap_zero v o 0 i z

/-- The rounded loop is continuous. -/
theorem continuous_roundLoop {e : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 4)
    (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)) (i : Fin k) : Continuous (roundLoop v e i) := by
  have hq : IsOpenQuotientMap Circle.exp := ⟨Circle.exp_surjective, Circle.exp.continuous,
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  refine hq.continuous_comp_iff.1 ?_
  rw [show roundLoop v e i ∘ Circle.exp = fun θ => roundedCurve e v i (θ * (n / (2 * π))) from
    funext (roundLoop_exp v e i)]
  exact (contDiff_roundedCurve he he4 v i).continuous.comp (by fun_prop)

/-- The loop at a distance along the rays from a curve. -/
theorem exists_rayLoop {K : ℝ → EuclideanSpace ℝ (Fin 3)} {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : Continuous f) (h : ∀ z, f z ∉ range K) :
    ∃ l : C(Circle, ↥(range K)ᶜ), ∀ z, (l z : EuclideanSpace ℝ (Fin 3)) = f z :=
  ⟨⟨fun z => ⟨f z, h z⟩, hf.subtype_mk _⟩, fun _ => rfl⟩

/-- **The line of the first corners links small roundings as the rays from them do.** -/
theorem eventually_loopLinking_cornerLoop [NeZero n] {ε : ℝ} {τ : SolidTori k}
    (hτ : τ.map = torusMap v o ε) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (i : Fin k) (K : ℝ → EuclideanSpace ℝ (Fin 3)) (hK : ContDiff ℝ 1 K)
      (hp : Function.Periodic K (2 * π)),
      (∀ u, K u = roundedCurve e v i (u * (n / (2 * π)))) →
      ∃ l l' : C(Circle, ↥(range K)ᶜ),
        (∀ u, (l (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) = cornerLoop v o ε i u) ∧
        (∀ z, (l' z : EuclideanSpace ℝ (Fin 3)) =
          roundLoop v e i z + (ε / 2) • rayVel o i (z, 1)) ∧
        Knot.loopLinking hK hp l = Knot.loopLinking hK hp l' := by
  refine eventually_all.2 fun i => ?_
  have hcl := continuous_coreLoop v o i
  let P : ℝ × Circle → EuclideanSpace ℝ (Fin 3) := fun p => torusMap v o ε i (p.2, (p.1 : ℂ))
  have hPc : Continuous P :=
    (continuous_torusMap v o ε i).comp (continuous_snd.prodMk (by fun_prop))
  set C := P '' (Icc (1 / 3) 1 ×ˢ univ) with hCdef
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_univ).image hPc
  have hd : Disjoint C (range (polyCurve v i)) := by
    rw [disjoint_left]
    rintro _ ⟨⟨r, z⟩, ⟨hr, -⟩, rfl⟩ ⟨x, hx⟩
    have hcore : polyCurve v i x = τ.map i (Circle.exp (x * (2 * π / n)), 0) := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
      rw [hτ, torusMap_zero, coreLoop_exp]
      congr 1
      field_simp
    rw [hcore, show P (r, z) = τ.map i (z, (r : ℂ)) by rw [hτ]] at hx
    have h0 := congrArg Prod.snd ((τ.isOpenEmbedding i).injective hx)
    simp only at h0
    have : r = 0 := by exact_mod_cast h0.symm
    linarith [hr.1]
  have hP : IsCompact (range (polyCurve v i)) := by
    rw [← (periodic_polyCurve v i).image_Icc (Nat.cast_pos.2 (NeZero.pos n)) 0]
    exact isCompact_Icc.image (continuous_polyCurve v i)
  obtain ⟨η, hη, hdist⟩ := Metric.exists_pos_forall_lt_edist hC hP.isClosed hd
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_isNearPolygon_roundedCurve v
    (show 0 < (η : ℝ) / 3 by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ₀,
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)) fun e he => he]
    with e he he4 K hK hp hKe
  have hclose : ∀ x, ‖roundedCurve e v i x - polyCurve v i x‖ ≤ η / 3 := fun x =>
    (hnear e he v fun a => by simpa using hδ₀).norm_sub_le i x
  have hKr : ∀ p ∈ range K, ∃ x, p = roundedCurve e v i x := by
    rintro _ ⟨u, rfl⟩; exact ⟨_, hKe u⟩
  have hclose' : ∀ z, ‖roundLoop v e i z - coreLoop v i z‖ ≤ η / 3 := fun z => hclose _
  -- the moving loop
  let ρ : ℝ → ℝ := fun u => 1 - 2 / 3 * max 0 (min 1 (2 * u))
  let σ : ℝ → ℝ := fun u => max 0 (min 1 (2 * u - 1))
  let M : C(ℝ × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => P (ρ p.1, p.2) + σ p.1 • (roundLoop v e i p.2 - coreLoop v i p.2), by
      have := continuous_roundLoop he4.1 he4.2.le v i
      fun_prop⟩
  have hρ : ∀ u, ρ u ∈ Icc (1 / 3 : ℝ) 1 := fun u => by
    have h0 : (0 : ℝ) ≤ max 0 (min 1 (2 * u)) := le_max_left _ _
    have h1 : max 0 (min 1 (2 * u)) ≤ (1 : ℝ) := max_le zero_le_one (min_le_left _ _)
    constructor <;> simp only [ρ] <;> linarith
  have hmiss : ∀ p, M p ∉ range K := by
    rintro ⟨u, z⟩ hmem
    obtain ⟨x, hx⟩ := hKr _ hmem
    have h := hdist _ ⟨(ρ u, z), ⟨hρ u, mem_univ z⟩, rfl⟩ _ (mem_range_self x)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg η.coe_nonneg, dist_eq_norm] at h
    have hσ : ‖σ u • (roundLoop v e i z - coreLoop v i z)‖ ≤ η / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans
        (hclose' z)
    have e1 : P (ρ u, z) - polyCurve v i x = (roundedCurve e v i x - polyCurve v i x) -
        σ u • (roundLoop v e i z - coreLoop v i z) := by
      rw [← hx]
      simp [M]
      abel
    have := norm_sub_le (roundedCurve e v i x - polyCurve v i x)
      (σ u • (roundLoop v e i z - coreLoop v i z))
    rw [← e1] at this
    linarith [hclose x, (NNReal.coe_pos.2 hη)]
  have hρ1 : ρ 1 = 1 / 3 := by norm_num [ρ]
  have hM0 : ∀ u, M (0, Circle.exp u) = cornerLoop v o ε i u := fun u => by
    simp [M, P, ρ, σ, cornerLoop_eq_torusMap]
  have hM1 : ∀ z, M (1, z) = roundLoop v e i z + (ε / 2) • rayVel o i (z, 1) := fun z => by
    have h := torusMap_polar v o ε i z 1 (s := 1 / 3) ⟨by norm_num, le_rfl⟩
    rw [Complex.real_smul, Circle.coe_one, mul_one,
      show 2 * ε * (1 / 3 / (1 + 1 / 3)) = ε / 2 by ring] at h
    show P (ρ 1, z) + σ 1 • _ = _
    simp only [P, hρ1, h]
    norm_num [σ]
    abel
  obtain ⟨l, hl⟩ := exists_rayLoop (K := K) (f := fun z => M (0, z)) (by fun_prop) fun z => hmiss _
  obtain ⟨l', hl'⟩ := exists_rayLoop (K := K) (f := fun z => M (1, z)) (by fun_prop)
    fun z => hmiss _
  refine ⟨l, l', fun u => (hl _).trans (hM0 u), fun z => (hl' z).trans (hM1 z), ?_⟩
  exact (loopLinking_eq_of_homotopy hK hp hK hp
    ⟨fun p => K p.2, hK.continuous.comp continuous_snd⟩ M (fun _ s => hp s)
    (fun u _ s z h => hmiss (u, z) ⟨s, h⟩) (fun _ => rfl) (fun _ => rfl)
    l (fun z => (hl z).symm) l' fun z => (hl' z).symm).symm

end LowDimensionalTopology.Tower.Tube
