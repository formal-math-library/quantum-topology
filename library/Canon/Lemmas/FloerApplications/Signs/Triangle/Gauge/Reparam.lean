/-
Representatives read in changed coordinates of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Transverse.StripBounds

/-!
# Representatives in changed coordinates

An end of a representative is an end of one that agrees with it there up to a reflection in time,
and a smooth representative with edges on two subsets and ends at common points lies over a class
of Whitney disks.

## Main definitions

* `FarFloer.Signs.reparam`: a representative composed with a map of the plane.

## Main results

* `FarFloer.Signs.hasEnd_of_endMap`: the ends of such a representative.
* `FarFloer.Signs.exists_isOver_of_ends`: the class of a representative.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply)

noncomputable section

namespace FarFloer.Signs

/-- A function that agrees at an end with one read through a reflection in time converges there
with it. -/
theorem convergesAtEnd_of_endMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → F} {l : ℝ → F} {σ ε : ℤˣ} (h : ConvergesAtEnd f l (σ * ε)) {T : ℝ}
    (he : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → g p = f (endMap ε p)) :
    ConvergesAtEnd g l σ := by
  intro n
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  refine ⟨δ, hδ, C, max R (T + 1), fun p hp hpR => ?_⟩
  have hev : (fun q => g q - l q.1) =ᶠ[𝓝[strip] p] (fun q => f q - l q.1) ∘ endMap ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const
        ((continuous_const (y := ((σ : ℤ) : ℝ))).mul continuous_snd)).mem_nhds
        (show T < ((σ : ℤ) : ℝ) * p.2 by linarith [le_max_right R (T + 1)]))] with q hq hqT
    rw [Function.comp_apply, endMap_fst, he q hq (le_of_lt hqT)]
  have hval : g p - l p.1 = ((fun q => f q - l q.1) ∘ endMap ε) p := by
    rw [Function.comp_apply, endMap_fst, he p hp (by linarith [le_max_right R (T + 1)])]
  rw [hev.iteratedFDerivWithin_eq hval n, Transverse.norm_iteratedFDerivWithin_endMap _ ε n hp]
  have h2 := hC (endMap ε p) (Transverse.endMap_mem_strip ε hp) (by
    refine ((le_max_left R (T + 1)).trans hpR).trans_eq ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [endMap_apply])
  refine h2.trans_eq ?_
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [endMap_apply]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A representative composed with a map of the plane. -/
def reparam (r : StripRep d X) (ι : ℝ × ℝ → ℝ × ℝ) : StripRep d X :=
  (r.map ∘ ι, r.frame ∘ ι, r.coframe ∘ ι, r.potential ∘ ι)

/-- An end of a representative is one of every representative that agrees with it there up to a
reflection in time. -/
theorem hasEnd_of_endMap {r r' : StripRep d X} {x : X} {σ ε : ℤˣ} (h : r.HasEnd x (σ * ε)) {T : ℝ}
    (he : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → r'.map p = r.map (endMap ε p) ∧
      r'.frame p = r.frame (endMap ε p) ∧ r'.potential p = r.potential (endMap ε p)) :
    r'.HasEnd x σ := by
  obtain ⟨l, l', hll, hl, ⟨R, hR⟩, hm, hf, hp⟩ := h
  refine ⟨l, l', hll, hl, ⟨max R T, fun p hps hpT => ?_⟩,
    convergesAtEnd_of_endMap (T := T) hm fun p hps hpT => by rw [(he p hps hpT).1],
    convergesAtEnd_of_endMap (T := T) hf fun p hps hpT => by
      rw [frameInChart_eq, frameInChart_eq, (he p hps hpT).1, (he p hps hpT).2.1],
    convergesAtEnd_of_endMap (T := T) hp fun p hps hpT => (he p hps hpT).2.2⟩
  rw [(he p hps ((le_max_right R T).trans hpT)).1]
  refine hR _ (Transverse.endMap_mem_strip ε hps) (((le_max_left R T).trans hpT).trans_eq ?_)
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [endMap_apply]

/-- Near an end the map is near the point there. -/
theorem exists_map_mem_of_hasEnd {r : StripRep d X} {x : X} {σ : ℤˣ} (h : r.HasEnd x σ)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → r.map p ∈ U := by
  obtain ⟨l, l', -, -, ⟨R, hR⟩, hm, -, -⟩ := h
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) x with he
  have hsym : ContinuousAt e.symm (e x) :=
    continuousAt_extChartAt_symm' (mem_extChartAt_source x)
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    hsym.preimage_mem_nhds (by rwa [he, extChartAt_to_inv])
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨δ, hδ, C, R', hC⟩ := hm 0
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Filter.Tendsto.eventually
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hδ)).const_mul |C|)
    (gt_mem_nhds (show |C| * 0 < ρ by simpa using hρ)))
  refine ⟨max R (max R' M), fun p hp hpR => ?_⟩
  have habs : M ≤ |p.2| := by
    refine (((le_max_right R' M).trans (le_max_right R _)).trans hpR).trans ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  have h1 := hC p hp (((le_max_left R' M).trans (le_max_right R _)).trans hpR)
  rw [norm_iteratedFDerivWithin_zero] at h1
  have h2 : e (r.map p) ∈ Metric.ball (e x) ρ := by
    refine mem_ball_iff_norm.2 ((h1.trans ?_).trans_lt (hM |p.2| habs))
    simp only [Function.comp, id, neg_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)
  have h3 := hball h2
  rwa [mem_preimage, e.left_inv (hR p hp ((le_max_left _ _).trans hpR))] at h3

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A representative with a smooth frame is continuous. -/
theorem continuousOn_map_of_contMDiffOn {r : StripRep d X} {S : Set (ℝ × ℝ)}
    (h : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (S ×ˢ univ)) : ContinuousOn r.map S := by
  intro p hp
  have h3 : ContinuousWithinAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => r.map a.1) (S ×ˢ univ) (p, 0) :=
    (FiberBundle.continuous_proj (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).continuousAt.comp_continuousWithinAt
      (h.continuousOn (p, 0) ⟨hp, mem_univ _⟩)
  exact h3.comp (f := fun q => (q, (0 : Fin d → ℂ)))
    (continuous_id.prodMk continuous_const).continuousWithinAt fun q hq => ⟨hq, mem_univ _⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A point where the frame carries `ℝ^d` to the tangent space of a subset lies in it. -/
theorem map_mem_of_image_eq {r : StripRep d X} {T : Set X} {p : ℝ × ℝ}
    (h : r.frame p '' realVectors d = tangentVectors T (r.map p)) : r.map p ∈ T := by
  obtain ⟨c, -, hc, hc0, -⟩ : r.frame p 0 ∈ tangentVectors T (r.map p) :=
    h ▸ mem_image_of_mem _ (show (0 : Fin d → ℂ) ∈ realVectors d from fun k => rfl)
  exact hc0 ▸ hc (mem_range_self 0)

/-- **The class of a representative.** A smooth representative with invertible frame, edges on
two subsets and ends at common points lies over a class of Whitney disks. -/
theorem exists_isOver_of_ends {r : StripRep d X} {Tα Tβ : Set X} {x y : X}
    (hinv : ∀ p ∈ strip, (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _)
    (hsm : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (strip ×ˢ univ))
    (hpot : ContDiffOn ℝ ∞ r.potential strip)
    (hedge : ∀ t : ℝ, r.frame (1, t) '' realVectors d = tangentVectors Tα (r.map (1, t)) ∧
      r.frame (0, t) '' realVectors d = tangentVectors Tβ (r.map (0, t)))
    (hx : r.HasEnd x (-1)) (hy : r.HasEnd y 1) (hxT : x ∈ Tα ∩ Tβ) (hyT : y ∈ Tα ∩ Tβ) :
    ∃ φ : WhitneyClass Tα Tβ x y, r.IsOver φ := by
  obtain ⟨u, hub, hut, hu⟩ := exists_disc_of_strip
    (continuousOn_map_of_contMDiffOn hsm) (x := x) (y := y)
    (fun U hU => by
      obtain ⟨R, hR⟩ := exists_map_mem_of_hasEnd hx hU
      exact ⟨-R, fun z hz => hR z ⟨hz.1, mem_univ _⟩
        (by simp; linarith [show z.2 ≤ -R from hz.2])⟩)
    (fun U hU => by
      obtain ⟨R, hR⟩ := exists_map_mem_of_hasEnd hy hU
      exact ⟨R, fun z hz => hR z ⟨hz.1, mem_univ _⟩ (by simpa using hz.2)⟩)
  have hd : IsWhitneyDisk Tα Tβ x y u := by
    refine StripPath.isWhitneyDisk_of_stripArc hub hut hxT hyT (fun t => ?_) fun t => ?_
    · rw [StripPath.stripArc_eq_stripForm, hu _ ⟨by norm_num, mem_univ _⟩]
      exact map_mem_of_image_eq (hedge t).2
    · rw [StripPath.stripArc_eq_stripForm, hu _ ⟨by norm_num, mem_univ _⟩]
      exact map_mem_of_image_eq (hedge t).1
  refine ⟨Quot.mk _ ⟨u, hd⟩, ⟨u, hd, rfl, fun p hp => ?_⟩, hinv, hsm, hpot, hedge, hx, hy⟩
  rw [← hu p hp]
  simp only [FloerAnalysis.stripForm, HeegaardFloer.stripPoint, HeegaardFloer.stripMap,
    mul_comm Complex.I, mul_assoc]

end FarFloer.Signs
