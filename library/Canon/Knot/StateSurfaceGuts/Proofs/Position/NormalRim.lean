/-
The rims of a disc system and sets straight at them.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Basic

/-!
# Rims

A point over a rim lies in `P` off the parabolic part exactly over the inside of an edge.  A set
that agrees with one straight at the rims on an open set round all its rim crossings is straight
at the rims.

## Main results

* `SkeinStructure.Guts.DiscSystem.slab_rimPoint_mem_iff`.
* `SkeinStructure.Guts.DiscSystem.sin_pos_of_mem_Icc`: a part of an edge between two inner points
  has inner points only.
* `SkeinStructure.Guts.DiscSystem.isRimStraight_of_eqOn`.
-/

open Set Topology Metric Filter

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The powers of a rim point. -/
theorem im_pow_rimPoint (θ : ℝ) (k : ℕ) :
    (((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) ^ k).im = Real.sin (k * θ) := by
  simp only [rimPoint]
  rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]

/-- Every rim point has an angle. -/
theorem exists_eq_rimPoint {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ θ, z = rimPoint θ := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩
  exact ⟨θ, Subtype.ext (congrArg Subtype.val hθ.symm :)⟩

/-- Arbitrarily near a zero of `sin (k * ·)` it is negative. -/
theorem exists_sin_neg {k : ℕ} (hk : k ≠ 0) {θ : ℝ} (h : Real.sin (k * θ) = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ θ', |θ' - θ| < ε ∧ Real.sin (k * θ') < 0 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hk' : (0 : ℝ) < k := by positivity
  set δ : ℝ := min (ε / 2) (Real.pi / (2 * k)) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ1 : k * δ < Real.pi := by
    calc k * δ ≤ k * (Real.pi / (2 * k)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk'.le
      _ = Real.pi / 2 := by field_simp
      _ < Real.pi := by linarith [Real.pi_pos]
  have hs : 0 < Real.sin (k * δ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hδ1
  have hε' : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  rcases Int.even_or_odd n with he | ho
  · refine ⟨θ - δ, by rw [abs_lt]; constructor <;> linarith, ?_⟩
    rw [mul_sub, ← hn, Real.sin_int_mul_pi_sub, he.neg_one_zpow]
    linarith
  · refine ⟨θ + δ, by rw [abs_lt]; constructor <;> linarith, ?_⟩
    rw [mul_add, ← hn, add_comm, Real.sin_add_int_mul_pi, ho.neg_one_zpow]
    linarith

/-- A point over a rim lies in `P` off the parabolic part exactly over the inside of an edge. -/
theorem slab_rimPoint_mem_iff {i : Fin m} (hk : D.sides i ≠ 0) (θ t : ℝ) :
    D.slab i (rimPoint θ, t) ∈ P \ parabolic P ↔ 0 < Real.sin (D.sides i * θ) := by
  have hn : ‖((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := Circle.norm_coe _
  refine ⟨fun ⟨hP, hnp⟩ => ?_, fun h => ⟨(D.slab_mem_iff i _).2 ⟨hn, ?_⟩, fun hp => ?_⟩⟩
  · have h0 : 0 ≤ Real.sin (D.sides i * θ) := im_pow_rimPoint θ _ ▸ ((D.slab_mem_iff i _).1 hP).2
    refine h0.lt_of_ne fun h => hnp ?_
    have hc : Continuous fun θ' => D.slab i (rimPoint θ', t) :=
      (D.isOpenEmbedding_slab i).continuous.comp (continuous_rimPoint.prodMk continuous_const)
    refine map_mem_closure hc (s := {θ' | Real.sin (D.sides i * θ') < 0}) ?_ fun θ' h' => ?_
    · refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨θ', h1, h2⟩ := exists_sin_neg hk h.symm hε
      exact ⟨θ', h2, by rwa [Real.dist_eq, abs_sub_comm]⟩
    · refine ⟨(D.slab_mem_boundary_iff i _).2 (Circle.norm_coe _), fun hP' => ?_⟩
      have := ((D.slab_mem_iff i _).1 hP').2
      rw [im_pow_rimPoint] at this
      exact h'.not_ge this
  · rw [im_pow_rimPoint]
    exact h.le
  · set O : Set X := D.slab i '' {p | 0 < ((p.1 : ℂ) ^ D.sides i).im}
    have hO : IsOpen O := (D.isOpenEmbedding_slab i).isOpenMap _
      (isOpen_lt continuous_const (by fun_prop))
    obtain ⟨_, ⟨p, hp, rfl⟩, hb, hP⟩ := mem_closure_iff.1 hp O hO
      ⟨_, show 0 < ((rimPoint θ : ℂ) ^ D.sides i).im by rwa [im_pow_rimPoint], rfl⟩
    exact hP ((D.slab_mem_iff i p).2 ⟨(D.slab_mem_boundary_iff i p).1 hb, le_of_lt hp⟩)

/-- A part of the edges between two inner points of them has inner points only. -/
theorem sin_pos_of_mem_Icc {k : ℕ} (hk : k ≠ 0) {a b : ℝ}
    (h : ∀ θ ∈ Icc a b, 0 ≤ Real.sin (k * θ)) (ha : 0 < Real.sin (k * a))
    (hb : 0 < Real.sin (k * b)) {θ : ℝ} (hθ : θ ∈ Icc a b) : 0 < Real.sin (k * θ) := by
  refine (h θ hθ).lt_of_ne fun he => ?_
  have h1 : a < θ := hθ.1.lt_of_ne fun e => ha.ne' (e ▸ he.symm)
  have h2 : θ < b := hθ.2.lt_of_ne fun e => hb.ne' (e ▸ he.symm)
  obtain ⟨θ', h3, h4⟩ := exists_sin_neg hk he.symm (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
  obtain ⟨h5, h6⟩ := abs_lt.1 h3
  exact h4.not_ge (h θ' ⟨by linarith [min_le_left (θ - a) (b - θ)],
    by linarith [min_le_right (θ - a) (b - θ)]⟩)

/-- A closed set that agrees with one straight at the rims on an open set round all its own rim
crossings is straight at the rims. -/
theorem isRimStraight_of_eqOn {T T' : Set X} (hT : D.IsRimStraight T) (hT' : IsClosed T')
    (hc : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      ((z : ℂ) ^ D.sides i).im = 0 → D.slab i (z, 0) ∉ T') {O : Set X} (hO : IsOpen O)
    (hsub : D.rimCrossings T' ⊆ O)
    (heq : ∀ x ∈ O ∩ TopManifold.boundary 3 X, x ∈ T' ↔ x ∈ T) : D.IsRimStraight T' where
  notMem_corner := hc
  finite := hT.finite.subset fun x hx =>
    ⟨⟨(heq x ⟨hsub hx, hx.2⟩).1 hx.1.1, hx.1.2⟩, hx.2⟩
  exists_width := by
    obtain ⟨ε, hε, H⟩ := hT.exists_width
    have key : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        (D.slab i (z, t) ∈ T' ↔ D.slab i (z, 0) ∈ T') := by
      intro i
      have hloc : ∀ z : closedBall (0 : ℂ) 1, ∀ᶠ p : ℝ × closedBall (0 : ℂ) 1 in 𝓝 (0, z),
          ‖(p.2 : ℂ)‖ = 1 → (D.slab i (p.2, p.1) ∈ T' ↔ D.slab i (p.2, 0) ∈ T') := by
        intro z
        have hs : Continuous fun p : ℝ × closedBall (0 : ℂ) 1 => D.slab i (p.2, p.1) :=
          (D.isOpenEmbedding_slab i).continuous.comp continuous_swap
        have hs0 : Continuous fun p : ℝ × closedBall (0 : ℂ) 1 => D.slab i (p.2, 0) :=
          (D.isOpenEmbedding_slab i).continuous.comp (continuous_snd.prodMk continuous_const)
        by_cases hz : D.slab i (z, 0) ∈ T' ∧ ‖(z : ℂ)‖ = 1
        · have hzO : D.slab i (z, 0) ∈ O := hsub ⟨⟨hz.1, mem_iUnion.2 ⟨i, _, rfl, rfl⟩⟩,
            (D.slab_mem_boundary_iff i _).2 hz.2⟩
          filter_upwards [hs.continuousAt.eventually (hO.mem_nhds hzO),
            hs0.continuousAt.eventually (hO.mem_nhds hzO),
            continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)]
            with p hp hp0 hpt hpn
          rw [heq _ ⟨hp, (D.slab_mem_boundary_iff i _).2 hpn⟩,
            heq _ ⟨hp0, (D.slab_mem_boundary_iff i _).2 hpn⟩]
          exact H i p.2 p.1 hpn (le_of_lt (by simpa using hpt))
        · by_cases hz1 : ‖(z : ℂ)‖ = 1
          · have hzT : D.slab i (z, 0) ∈ T'ᶜ := fun h => hz ⟨h, hz1⟩
            filter_upwards [hs.continuousAt.eventually (hT'.isOpen_compl.mem_nhds hzT),
              hs0.continuousAt.eventually (hT'.isOpen_compl.mem_nhds hzT)] with p hp hp0 _
            exact iff_of_false hp hp0
          · filter_upwards [((continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
              |>.continuousAt (x := ((0 : ℝ), z))).eventually (isOpen_ne.mem_nhds hz1)] with p hp h
            exact absurd h hp
      have h := IsCompact.eventually_forall_of_forall_eventually
        (x₀ := (0 : ℝ)) (P := fun t z => ‖(z : ℂ)‖ = 1 →
          (D.slab i (z, t) ∈ T' ↔ D.slab i (z, 0) ∈ T')) (isCompact_univ (X := closedBall (0 : ℂ) 1)) (fun z _ => hloc z)
      filter_upwards [h] with t ht z hz
      exact ht z (mem_univ z) hz
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
    exact ⟨δ / 2, half_pos hδ, fun i z t hz ht =>
      hball (by rw [Real.dist_eq, sub_zero]; linarith) i z hz⟩

end SkeinStructure.Guts.DiscSystem

end
