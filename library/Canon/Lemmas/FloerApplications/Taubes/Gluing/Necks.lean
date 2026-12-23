/-
The necks of a punctured surface: the parts near given punctures, in the coordinates of the ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.Transfers
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareEnds
import Canon.Lemmas.FloerApplications.Taubes.Surface.SurfaceRellich

/-!
# Necks

Near each of finitely many punctures a punctured surface is a part of the cylinder, with a height
that tends to infinity at this puncture and is small elsewhere.

## Main definition

* `FarFloer.Taubes.AreNecks σ l X e K H R`: the parts near the punctures `e k` above the height `R`.

## Main result

* `FarFloer.Taubes.exists_areNecks`: necks exist.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {κ : Type*} {e : κ → v.Domain} {K : κ → Set v.Domain}
  {H : κ → v.Domain → ℝ} {R : ℝ}

variable (σ l X e K H R) in
/-- Above the height `R` the function `H k` is the height of the end at the puncture `e k`, in the
tube `K k`, and there the other heights are smaller. -/
structure AreNecks : Prop where
  pos : 0 < R
  mem (k : κ) : e k ∈ v.punctures
  mem_nhds (k : κ) : K k ∈ 𝓝 (e k)
  isTube (k : κ) : IsTube v (e k) (chartAt ℂ (e k) (e k)) (K k)
  contMDiffOn (k : κ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (H k) v.interior
  tendsto (k : κ) : Tendsto (H k) (𝓝[≠] (e k)) atTop
  eventually_eq_zero (k : κ) {p : v.Domain} : p ∈ v.punctures → p ≠ e k →
    ∀ᶠ z in 𝓝[≠] p, H k z = 0
  eq_of_lt {j k : κ} {z : v.Domain} : z ∈ v.interior → R < H j z → R < H k z → j = k
  far (k : κ) {z : v.Domain} : z ∈ v.interior → R < H k z → z ∈ K k ∧
    (tubeCoordinate (e k) (chartAt ℂ (e k) (e k)) z).1 = H k z ∧
    tubeFactor X (e k) (chartAt ℂ (e k) (e k)) z =
      (σ (e k) : ℤ) * endTurn v (e k) (σ (e k)) (l (e k)) z ∧
    ‖surfaceOperator v X 0 (fun z => (H k z : ℂ)) z‖ ≤ 1
  point (k : κ) {q : ℝ × ℝ} : R < q.1 →
    annulus (chartAt ℂ (e k) (e k)) (q.1 + q.2 * I) ∈ (chartAt ℂ (e k)).target ∧
    tubePoint (e k) (chartAt ℂ (e k) (e k)) q ∈ v.interior ∧
    H k (tubePoint (e k) (chartAt ℂ (e k) (e k)) q) = q.1

private theorem units_mul_self (s : ℤˣ) : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

/-- The height of an end in the two coordinates. -/
theorem tubeCoordinate_fst (p : v.Domain) (s : ℤˣ) (z : v.Domain) :
    (tubeCoordinate p (chartAt ℂ p p) z).1 = (s : ℤ) * (endCoordinate v p s z).re := by
  have h1 : (tubeCoordinate p (chartAt ℂ p p) z).1 = (endCoordinate v p 1 z).re := by
    simp [tubeCoordinate, endCoordinate]
  rw [h1, re_endCoordinate, re_endCoordinate, Units.val_one, Int.cast_one]
  linear_combination (2 * Real.pi)⁻¹ * Real.log ‖chartAt ℂ p z - chartAt ℂ p p‖ * units_mul_self s

variable (e) in
/-- **Necks exist.** -/
theorem exists_areNecks [Finite κ] [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) (he : Function.Injective e)
    (hp : ∀ k, e k ∈ v.punctures) : ∃ K H R, AreNecks σ l X e K H R := by
  classical
  obtain ⟨U, hU, hUd⟩ := v.punctures.finite_toSet.t2_separation
  choose w K hK hKz hKp using fun k => exists_isTube (e k)
  obtain rfl : w = fun k => chartAt ℂ (e k) (e k) :=
    funext fun k => (hKp k _ (mem_of_mem_nhds (hKz k)) (hp k)).2
  choose H hH using fun k => exists_isHeight v σ fun p => if p = e k then ((σ p : ℤ) : ℝ) else 0
  have h1 (k : κ) : ∀ᶠ z in 𝓝[≠] (e k),
      H k z = (tubeCoordinate (e k) (chartAt ℂ (e k) (e k)) z).1 := by
    filter_upwards [(hH k).eventually_eq _ (hp k)] with z hz
    rw [hz, if_pos rfl, tubeCoordinate_fst _ (σ (e k))]
  have h2 (k : κ) {p : v.Domain} (hpp : p ∈ v.punctures) (hpk : p ≠ e k) :
      ∀ᶠ z in 𝓝[≠] p, H k z = 0 := by
    filter_upwards [(hH k).eventually_eq p hpp] with z hz
    rw [hz, if_neg hpk, zero_mul]
  have h3 (k : κ) : ∃ R, ∀ z ∈ v.interior, R < H k z → 0 < H k z → z ∈ K k ∧ z ∈ U (e k) ∧
      (tubeCoordinate (e k) (chartAt ℂ (e k) (e k)) z).1 = H k z ∧
      tubeFactor X (e k) (chartAt ℂ (e k) (e k)) z =
        (σ (e k) : ℤ) * endTurn v (e k) (σ (e k)) (l (e k)) z ∧
      ‖surfaceOperator v X 0 (fun z => (H k z : ℂ)) z‖ ≤ 1 := by
    refine (hH k).exists_forall_lt fun p hpp => ?_
    by_cases hpk : p = e k
    · subst hpk
      filter_upwards [h1 k, nhdsWithin_le_nhds (hKz k),
        nhdsWithin_le_nhds ((hU (e k)).2.mem_nhds (hU (e k)).1), eventually_tubeFactor hX hpp,
        (hH k).eventually_surfaceOperator hX hpp] with z g1 g2 g3 g4 g5 _
      refine ⟨g2, g3, g1.symm, g4, ?_⟩
      rw [g5, if_pos rfl, norm_mul, norm_conj, norm_endTurn, mul_one]
      rcases Int.units_eq_one_or (σ (e k)) with h | h <;> simp [h]
    · exact (h2 k hpp hpk).mono fun z hz h => (h.ne' hz).elim
  have h4 (k : κ) : ∃ R, ∀ q : ℝ × ℝ, R < q.1 →
      annulus (chartAt ℂ (e k) (e k)) (q.1 + q.2 * I) ∈ (chartAt ℂ (e k)).target ∧
      tubePoint (e k) (chartAt ℂ (e k) (e k)) q ∈ v.interior ∧
      H k (tubePoint (e k) (chartAt ℂ (e k) (e k)) q) = q.1 := by
    obtain ⟨R, hR⟩ := exists_endMap 1 ((h1 k).and (eventually_mem_interior (e k)))
    refine ⟨R, fun q hq => ?_⟩
    obtain ⟨g1, -, g2, g3⟩ := hR (q.1 + q.2 * I) (by simpa using hq)
    have g4 : endMap v (e k) 1 (q.1 + q.2 * I) = tubePoint (e k) (chartAt ℂ (e k) (e k)) q := by
      simp [endMap_eq, tubePoint, annulus]
    have g5 : annulus (chartAt ℂ (e k) (e k)) (q.1 + q.2 * I) ∈ (chartAt ℂ (e k)).target := by
      simpa [annulus] using g1
    obtain ⟨n, hn⟩ := exists_tubeCoordinate_tubePoint g5
    rw [g4] at g2 g3
    exact ⟨g5, g3, g2.trans (by rw [hn])⟩
  choose R₁ h3 using h3
  choose R₂ h4 using h4
  obtain ⟨C₁, hC₁⟩ := (finite_range R₁).bddAbove
  obtain ⟨C₂, hC₂⟩ := (finite_range R₂).bddAbove
  have k1 (k : κ) {x : ℝ} (h : max (max C₁ C₂) 1 < x) : R₁ k < x ∧ R₂ k < x ∧ 0 < x := by
    rw [max_lt_iff, max_lt_iff] at h
    exact ⟨(hC₁ ⟨k, rfl⟩).trans_lt h.1.1, (hC₂ ⟨k, rfl⟩).trans_lt h.1.2, one_pos.trans h.2⟩
  refine ⟨K, H, max (max C₁ C₂) 1, lt_max_of_lt_right one_pos, hp, hKz, hK,
    fun k => (hH k).contMDiffOn, fun k => ?_, fun k p => h2 k, fun {j k z} hz hj hk => ?_,
    fun k z hz hk => ?_, fun k q hq => h4 k q (k1 k hq).2.1⟩
  · refine (tendsto_re_endCoordinate (e k) (σ (e k))).congr' ?_
    filter_upwards [h1 k] with z hz
    rw [hz, tubeCoordinate_fst _ (σ (e k))]
  · have g1 := h3 j z hz (k1 j hj).1 (k1 j hj).2.2
    have g2 := h3 k z hz (k1 k hk).1 (k1 k hk).2.2
    by_contra hjk
    exact (disjoint_left.1 (hUd (hp j) (hp k) (he.ne hjk))) g1.2.1 g2.2.1
  · obtain ⟨g1, -, g2⟩ := h3 k z hz (k1 k hk).1 (k1 k hk).2.2
    exact ⟨g1, g2⟩

end FarFloer.Taubes
