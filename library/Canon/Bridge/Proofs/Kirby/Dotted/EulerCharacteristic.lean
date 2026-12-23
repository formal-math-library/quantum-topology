/-
The Euler characteristic of a closed manifold presented by a link with dots.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.ClosingGroup
import Canon.Bridge.Proofs.Kirby.Dotted.DiscFibration
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.SingularHomology.EulerFlowCollar
import Canon.Lemmas.SingularHomology.EulerHandles

/-!
# The Euler characteristic of a closed manifold presented by a link with dots

The ball is the hollow ball of a configuration of `k` discs with `k` handles `D² × D²`, so the
hollow ball has Euler characteristic `1 - k`, and in the same way its boundary has Euler
characteristic zero.  A hollowed trace with `m` handles has Euler characteristic `1 - k + m`, and
closing it up by a hollow ball of `k'` discs gives `2 - k + m - k'`.

## Main results

* `Kirby.IsDotConfiguration.eulerCharacteristic_hollowBall`
* `Kirby.IsDotConfiguration.eulerCharacteristic_hollowSphere`
* `Kirby.eulerCharacteristic_of_closing`
-/

open Set Metric Topology Kirby.Straightening AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev D2 := closedBall (0 : ℂ) 1

private instance : ContractibleSpace D2 :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

namespace IsDotConfiguration

variable {S : Set ℂ} {ε : ℝ} {a : ℂ}

/-- A point of a disc of a configuration is in the open unit disc. -/
theorem norm_add_mul_lt_one (h : IsDotConfiguration S ε) (ha : a ∈ S) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖a + ε * b‖ < 1 := by
  have h1 := norm_add_le a ((ε : ℂ) * b)
  have h2 : ‖(ε : ℂ) * b‖ ≤ ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.2.1.le]
    exact mul_le_of_le_one_right h.2.1.le hb
  linarith [h.2.2.1 a ha]

/-- A point of a disc is outside every open disc of the configuration exactly if it is on the
circle of its own. -/
theorem forall_le_iff_norm_eq_one (h : IsDotConfiguration S ε) (ha : a ∈ S) {b : ℂ}
    (hb : ‖b‖ ≤ 1) : (∀ a' ∈ S, ε ≤ ‖a + ε * b - a'‖) ↔ ‖b‖ = 1 := by
  have he := h.2.1
  have hn : ‖(ε : ℂ) * b‖ = ε * ‖b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le]
  refine ⟨fun hall => le_antisymm hb ?_, fun h1 a' ha' => ?_⟩
  · have := hall a ha
    rw [add_sub_cancel_left, hn] at this
    exact (le_mul_iff_one_le_right he).1 this
  · rcases eq_or_ne a a' with rfl | hne
    · rw [add_sub_cancel_left, hn, h1, mul_one]
    · have h2 := h.2.2.2 a ha a' ha' hne
      have h3 := norm_sub_le (a + ε * b - a') ((ε : ℂ) * b)
      rw [show a + (ε : ℂ) * b - a' - ε * b = a - a' by ring, hn, h1, mul_one] at h3
      linarith

/-- Two discs of a configuration are disjoint. -/
theorem eq_of_add_mul_eq (h : IsDotConfiguration S ε) {a' : ℂ} (ha : a ∈ S) (ha' : a' ∈ S)
    {b b' : ℂ} (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (e : a + ε * b = a' + ε * b') :
    a = a' ∧ b = b' := by
  have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.2.1.ne'
  obtain rfl : a = a' := by
    by_contra hne
    have h2 := h.2.2.2 a ha a' ha' hne
    have h3 : a - a' = ε * b' - ε * b := by linear_combination e
    have h4 := norm_sub_le ((ε : ℂ) * b') (ε * b)
    rw [← h3, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.2.1.le] at h4
    nlinarith [h.2.1]
  exact ⟨rfl, mul_left_cancel₀ he (by linear_combination e)⟩

/-- A point in the disc about a centre is written with a point of the unit disc. -/
theorem exists_add_mul_eq (h : IsDotConfiguration S ε) {w : ℂ} (hw : ‖w - a‖ ≤ ε) :
    ∃ b : D2, a + ε * (b : ℂ) = w := by
  have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.2.1.ne'
  refine ⟨⟨(w - a) / ε, mem_closedBall_zero_iff.2 ?_⟩, by field_simp; ring⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.2.1.le, div_le_one h.2.1]
  exact hw

/-- The radius of a fibre over an interior point is positive. -/
theorem fibreRadius_pos_of_lt {w : ℂ} (hw : ‖w‖ < 1) : 0 < fibreRadius w :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg w])

end IsDotConfiguration

/-- A sphere of odd dimension has Euler characteristic zero. -/
theorem eulerCharacteristic_sphere_of_odd {d : ℕ} (hd : Odd d) :
    eulerCharacteristic (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0 := by
  rw [eulerCharacteristic_eq_of_homeomorph
      (Homeomorph.punitProd (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).symm,
    ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere d).2, hd.neg_one_pow]
  ring

/-- The circle has Euler characteristic zero. -/
theorem eulerCharacteristic_circle_eq_zero : eulerCharacteristic Circle = 0 :=
  (eulerCharacteristic_eq_of_homeomorph Circle.homeomorphEuclideanSphere).trans
    (eulerCharacteristic_sphere_of_odd (d := 1) odd_one)

/-- The point of the fibre over `w` at the relative position `v`. -/
def fibrePoint (w v : ℂ) : E4 := join (fibreRadius w * v) w

/-- The point of a fibre depends continuously on its position. -/
theorem continuous_fibrePoint : Continuous fun q : ℂ × ℂ => fibrePoint q.1 q.2 :=
  continuous_join.comp (((Complex.continuous_ofReal.comp (continuous_fibreRadius.comp
    continuous_fst)).mul continuous_snd).prodMk continuous_fst)

/-- Over an interior point the relative position is determined and every point of the ball has
one, of length one exactly on the sphere. -/
theorem fibrePoint_spec {w : ℂ} (hw : ‖w‖ < 1) :
    (∀ v v', fibrePoint w v = fibrePoint w v' → v = v') ∧
      (∀ v : ℂ, ‖v‖ ≤ 1 → ‖fibrePoint w v‖ ≤ 1 ∧ (‖fibrePoint w v‖ = 1 ↔ ‖v‖ = 1)) ∧
      ∀ p : E4, ‖p‖ ≤ 1 → secondCoord p = w →
        ∃ v : D2, fibrePoint w v = p ∧ (‖p‖ = 1 → ‖(v : ℂ)‖ = 1) := by
  have hR := IsDotConfiguration.fibreRadius_pos_of_lt hw
  have hR' : (fibreRadius w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  refine ⟨fun v v' h => ?_, fun v hv => ⟨(norm_join_le_one hw.le hv).1, ?_, ?_⟩, fun p hp hpw => ?_⟩
  · exact mul_left_cancel₀ hR' (by simpa [fibrePoint] using congrArg firstCoord h)
  · intro h1
    have h := norm_sq_join (fibreRadius w * v) w
    rw [show join (fibreRadius w * v) w = fibrePoint w v from rfl, h1, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow, fibreRadius,
      Real.sq_sqrt (by nlinarith [norm_nonneg w])] at h
    have h2 : (1 - ‖w‖ ^ 2) * (‖v‖ ^ 2 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> nlinarith [norm_nonneg v, norm_nonneg w]
  · exact (norm_join_le_one hw.le hv).2
  · obtain ⟨h1, h2⟩ := norm_firstCoord_le hp
    rw [hpw] at h1 h2
    refine ⟨⟨firstCoord p / fibreRadius w, mem_closedBall_zero_iff.2 ?_⟩, ?_, fun h => ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
      exact h1
    · simp only [fibrePoint, mul_div_cancel₀ _ hR']
      rw [← hpw, join_coords]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, h2 h, div_self hR.ne']

/-- The Euler characteristic of the part of the sphere in the hollow ball is zero. -/
theorem IsDotConfiguration.eulerCharacteristic_spherePart {S : Set ℂ} {ε : ℝ}
    (h : IsDotConfiguration S ε) :
    (∃ N, IsHomologyFinite ↥{p : E4 | p ∈ hollowBall S ε ∧ ‖p‖ = 1} N) ∧
      eulerCharacteristic ↥{p : E4 | p ∈ hollowBall S ε ∧ ‖p‖ = 1} = 0 := by
  obtain ⟨k, c, hc, rfl⟩ := h.1.fin_param
  let e : Fin k → D2 × Circle → sphere (0 : E4) 1 := fun i q =>
    ⟨fibrePoint (c i + ε * (q.1 : ℂ)) q.2, mem_sphere_zero_iff_norm.2
      (((fibrePoint_spec (h.norm_add_mul_lt_one (mem_range_self i)
        (mem_closedBall_zero_iff.1 q.1.2))).2.1 _ q.2.norm_coe.le).2.2 q.2.norm_coe)⟩
  let A : Set (sphere (0 : E4) 1) := Subtype.val ⁻¹' hollowBall (range c) ε
  have hwe : ∀ i q, secondCoord (e i q : E4) = c i + ε * (q.1 : ℂ) := fun i q =>
    secondCoord_join _ _
  have hec : ∀ i, Continuous (e i) := fun i => (continuous_fibrePoint.comp ((continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  obtain ⟨hiff, hχ⟩ := eulerCharacteristic_of_handles (A := A)
    ((isClosed_hollowBall _ _).preimage continuous_subtype_val) e
    hec
    (fun i j p q hpq => by
      have h1 : c i + ε * (p.1 : ℂ) = c j + ε * (q.1 : ℂ) := by rw [← hwe, hpq, hwe]
      obtain ⟨h2, h3⟩ := h.eq_of_add_mul_eq (mem_range_self i) (mem_range_self j)
        (mem_closedBall_zero_iff.1 p.1.2) (mem_closedBall_zero_iff.1 q.1.2) h1
      refine ⟨hc h2, Prod.ext (Subtype.ext h3) (Subtype.ext ?_)⟩
      have h4 : fibrePoint (c i + ε * (p.1 : ℂ)) (p.2 : ℂ) =
          fibrePoint (c j + ε * (q.1 : ℂ)) (q.2 : ℂ) := congrArg Subtype.val hpq
      rw [← h1] at h4
      exact (fibrePoint_spec (h.norm_add_mul_lt_one (mem_range_self i)
        (mem_closedBall_zero_iff.1 p.1.2))).1 _ _ h4)
    (fun p => by
      by_cases hp : ∀ a ∈ range c, ε ≤ ‖secondCoord (p : E4) - a‖
      · exact Or.inl ⟨(mem_sphere_zero_iff_norm.1 p.2).le, hp⟩
      push Not at hp
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hp
      obtain ⟨b, hb⟩ := h.exists_add_mul_eq hi.le
      obtain ⟨v, hv, hv1⟩ := (fibrePoint_spec (h.norm_add_mul_lt_one (mem_range_self i)
        (mem_closedBall_zero_iff.1 b.2))).2.2 p (mem_sphere_zero_iff_norm.1 p.2).le hb.symm
      exact Or.inr ⟨i, (b, ⟨v, mem_sphere_zero_iff_norm.2 (hv1 (mem_sphere_zero_iff_norm.1 p.2))⟩),
        Subtype.ext hv⟩)
    (fun i q => by
      rw [← h.forall_le_iff_norm_eq_one (mem_range_self i) (mem_closedBall_zero_iff.1 q.1.2),
        ← hwe i q]
      exact ⟨fun hA => hA.2, fun hA => ⟨(mem_sphere_zero_iff_norm.1 (e i q).2).le, hA⟩⟩)
    ((Manifold.isHomologyFinite_sphere 1).of_homeomorph Circle.homeomorphEuclideanSphere.symm)
  obtain ⟨M, hM⟩ := hiff.2 ⟨_, Manifold.isHomologyFinite_sphere 3⟩
  have h3 : eulerCharacteristic (sphere (0 : E4) 1) = 0 :=
    (eulerCharacteristic_sphere_of_odd (d := 3) ⟨1, rfl⟩)
  have h1 := eulerCharacteristic_circle_eq_zero
  let eA : A ≃ₜ ↥{p : E4 | p ∈ hollowBall (range c) ε ∧ ‖p‖ = 1} :=
    { toFun := fun p => ⟨p.1.1, p.2, mem_sphere_zero_iff_norm.1 p.1.2⟩
      invFun := fun p => ⟨⟨p.1, mem_sphere_zero_iff_norm.2 p.2.2⟩, p.2.1⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨⟨M, hM.of_homeomorph eA⟩, ?_⟩
  have := hχ ⟨M, hM⟩
  rw [h3, h1, mul_zero, add_zero] at this
  rw [← eulerCharacteristic_eq_of_homeomorph eA, ← this]

/-- The boundary of the hollow ball has Euler characteristic zero. -/
theorem IsDotConfiguration.eulerCharacteristic_hollowSphere {S : Set ℂ} {ε : ℝ}
    (h : IsDotConfiguration S ε) :
    (∃ N, IsHomologyFinite ↥(hollowSphere S ε) N) ∧
      eulerCharacteristic ↥(hollowSphere S ε) = 0 := by
  obtain ⟨⟨N, hN⟩, hχE⟩ := h.eulerCharacteristic_spherePart
  obtain ⟨k, c, hc, rfl⟩ := h.1.fin_param
  have hlt : ∀ i (u : Circle), ‖c i + ε * (u : ℂ)‖ < 1 := fun i u =>
    h.norm_add_mul_lt_one (mem_range_self i) u.norm_coe.le
  let e : Fin k → D2 × Circle → hollowSphere (range c) ε := fun i q =>
    ⟨fibrePoint (c i + ε * (q.2 : ℂ)) q.1,
      ⟨((fibrePoint_spec (hlt i q.2)).2.1 _ (mem_closedBall_zero_iff.1 q.1.2)).1, by
        rw [fibrePoint, secondCoord_join]
        exact (h.forall_le_iff_norm_eq_one (mem_range_self i) q.2.norm_coe.le).2 q.2.norm_coe⟩,
      Or.inr ⟨c i, mem_range_self i, by
        rw [fibrePoint, secondCoord_join, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h.2.1.le, q.2.norm_coe, mul_one]⟩⟩
  let A : Set (hollowSphere (range c) ε) := {p | ‖(p : E4)‖ = 1}
  have hwe : ∀ i q, secondCoord (e i q : E4) = c i + ε * (q.2 : ℂ) := fun i q =>
    secondCoord_join _ _
  have hec : ∀ i, Continuous (e i) := fun i => (continuous_fibrePoint.comp ((continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  obtain ⟨hiff, hχ⟩ := eulerCharacteristic_of_handles (A := A)
    (isClosed_eq continuous_subtype_val.norm continuous_const) e
    hec
    (fun i j p q hpq => by
      have h1 : c i + ε * (p.2 : ℂ) = c j + ε * (q.2 : ℂ) := by rw [← hwe, hpq, hwe]
      obtain ⟨h2, h3⟩ := h.eq_of_add_mul_eq (mem_range_self i) (mem_range_self j)
        p.2.norm_coe.le q.2.norm_coe.le h1
      refine ⟨hc h2, Prod.ext (Subtype.ext ?_) (Subtype.ext h3)⟩
      have h4 : fibrePoint (c i + ε * (p.2 : ℂ)) (p.1 : ℂ) =
          fibrePoint (c j + ε * (q.2 : ℂ)) (q.1 : ℂ) := congrArg Subtype.val hpq
      rw [← h1] at h4
      exact (fibrePoint_spec (hlt i p.2)).1 _ _ h4)
    (fun p => p.2.2.imp id fun hp => by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hp
      obtain ⟨b, hb⟩ := h.exists_add_mul_eq hi.le
      have hb1 : ‖(b : ℂ)‖ = 1 :=
        (h.forall_le_iff_norm_eq_one (mem_range_self i) (mem_closedBall_zero_iff.1 b.2)).1
          (hb.symm ▸ p.2.1.2)
      let u : Circle := ⟨b, mem_sphere_zero_iff_norm.2 hb1⟩
      obtain ⟨v, hv, -⟩ := (fibrePoint_spec (hlt i u)).2.2 p p.2.1.1 hb.symm
      exact ⟨i, (v, u), Subtype.ext hv⟩)
    (fun i q => ((fibrePoint_spec (hlt i q.2)).2.1 _ (mem_closedBall_zero_iff.1 q.1.2)).2)
    ((Manifold.isHomologyFinite_sphere 1).of_homeomorph Circle.homeomorphEuclideanSphere.symm)
  let eA : A ≃ₜ ↥{p : E4 | p ∈ hollowBall (range c) ε ∧ ‖p‖ = 1} :=
    { toFun := fun p => ⟨p.1.1, p.1.2.1, p.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1, Or.inl p.2.2⟩, p.2.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have h1 := eulerCharacteristic_circle_eq_zero
  refine ⟨hiff.1 ⟨N, hN.of_homeomorph eA.symm⟩, ?_⟩
  rw [hχ ⟨N, hN.of_homeomorph eA.symm⟩, h1, mul_zero, add_zero,
    eulerCharacteristic_eq_of_homeomorph eA, hχE]

/-- The hollow ball of `k` discs has Euler characteristic `1 - k`. -/
theorem IsDotConfiguration.eulerCharacteristic_hollowBall {S : Set ℂ} {ε : ℝ}
    (h : IsDotConfiguration S ε) :
    (∃ N, IsHomologyFinite ↥(hollowBall S ε) N) ∧
      eulerCharacteristic ↥(hollowBall S ε) = 1 - S.ncard := by
  obtain ⟨k, c, hc, rfl⟩ := h.1.fin_param
  rw [ncard_range_of_injective hc, Nat.card_eq_fintype_card, Fintype.card_fin]
  let e : Fin k → D2 × D2 → closedBall (0 : E4) 1 := fun i q =>
    ⟨fibrePoint (c i + ε * (q.1 : ℂ)) q.2, mem_closedBall_zero_iff.2
      ((fibrePoint_spec (h.norm_add_mul_lt_one (mem_range_self i)
        (mem_closedBall_zero_iff.1 q.1.2))).2.1 _ (mem_closedBall_zero_iff.1 q.2.2)).1⟩
  let A : Set (closedBall (0 : E4) 1) := Subtype.val ⁻¹' hollowBall (range c) ε
  have hwe : ∀ i q, secondCoord (e i q : E4) = c i + ε * (q.1 : ℂ) := fun i q =>
    secondCoord_join _ _
  obtain ⟨hiff, hχ⟩ := eulerCharacteristic_of_handles (A := A)
    ((isClosed_hollowBall _ _).preimage continuous_subtype_val) e
    (fun i => (continuous_fibrePoint.comp ((continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    (fun i j p q hpq => by
      have h1 : c i + ε * (p.1 : ℂ) = c j + ε * (q.1 : ℂ) := by rw [← hwe, hpq, hwe]
      obtain ⟨h2, h3⟩ := h.eq_of_add_mul_eq (mem_range_self i) (mem_range_self j)
        (mem_closedBall_zero_iff.1 p.1.2) (mem_closedBall_zero_iff.1 q.1.2) h1
      refine ⟨hc h2, Prod.ext (Subtype.ext h3) (Subtype.ext ?_)⟩
      have h4 : fibrePoint (c i + ε * (p.1 : ℂ)) (p.2 : ℂ) =
          fibrePoint (c j + ε * (q.1 : ℂ)) (q.2 : ℂ) := congrArg Subtype.val hpq
      rw [← h1] at h4
      exact (fibrePoint_spec (h.norm_add_mul_lt_one (mem_range_self i)
        (mem_closedBall_zero_iff.1 p.1.2))).1 _ _ h4)
    (fun p => by
      by_cases hp : ∀ a ∈ range c, ε ≤ ‖secondCoord (p : E4) - a‖
      · exact Or.inl ⟨mem_closedBall_zero_iff.1 p.2, hp⟩
      push Not at hp
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hp
      obtain ⟨b, hb⟩ := h.exists_add_mul_eq hi.le
      obtain ⟨v, hv, -⟩ := (fibrePoint_spec (h.norm_add_mul_lt_one (mem_range_self i)
        (mem_closedBall_zero_iff.1 b.2))).2.2 p (mem_closedBall_zero_iff.1 p.2) hb.symm
      exact Or.inr ⟨i, (b, v), Subtype.ext hv⟩)
    (fun i q => by
      rw [← h.forall_le_iff_norm_eq_one (mem_range_self i) (mem_closedBall_zero_iff.1 q.1.2),
        ← hwe i q]
      exact ⟨fun hA => hA.2, fun hA => ⟨mem_closedBall_zero_iff.1 (e i q).2, hA⟩⟩)
    isHomologyFinite_of_contractibleSpace
  have := (convex_closedBall (0 : E4) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨M, hM⟩ := hiff.2 ⟨_, isHomologyFinite_of_contractibleSpace⟩
  let eA : A ≃ₜ hollowBall (range c) ε :=
    { toFun := fun p => ⟨p.1.1, p.2⟩
      invFun := fun p => ⟨⟨p.1, mem_closedBall_zero_iff.2 p.2.1⟩, p.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have h4 := hχ ⟨M, hM⟩
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace (closedBall (0 : E4) 1),
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace D2, mul_one,
    eulerCharacteristic_eq_of_homeomorph eA] at h4
  exact ⟨⟨M, hM.of_homeomorph eA⟩, by omega⟩

/-- A hollowed trace with `m` handles, in a Hausdorff copy, has Euler characteristic that of its
hollow ball plus `m`. -/
theorem Trace.eulerCharacteristic_hollow {m : ℕ}
    {t : Fin m → Circle × D2 → sphere (0 : E4) 1} {S : Set ℂ} {ε : ℝ}
    (h : IsDotConfiguration S ε)
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q)
    (hmem : ∀ i p, (t i p : E4) ∈ hollowBall S ε) [T2Space (Trace.hollow t S ε)] :
    (∃ N, IsHomologyFinite (Trace.hollow t S ε) N) ∧
      eulerCharacteristic (Trace.hollow t S ε) = 1 - S.ncard + m := by
  obtain ⟨⟨N, hN⟩, hχB⟩ := h.eulerCharacteristic_hollowBall
  have : CompactSpace (hollowBall S ε) := isCompact_iff_compactSpace.1 (isCompact_hollowBall S ε)
  let b : hollowBall S ε → Trace.hollow t S ε := fun p =>
    ⟨ball t ⟨p.1, mem_closedBall_zero_iff.2 p.2.1⟩, (hollow_eq_image t S ε hmem).symm.subset
      ⟨_, Or.inl ⟨⟨p.1, mem_closedBall_zero_iff.2 p.2.1⟩, p.2, rfl⟩, rfl⟩⟩
  have hb : IsClosedEmbedding b := Continuous.isClosedEmbedding
    (((continuous_ball t).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _) fun p q hpq =>
      Subtype.ext (congrArg (Subtype.val : closedBall (0 : E4) 1 → E4)
        (ball_injective t (congrArg Subtype.val hpq)))
  let e : Fin m → D2 × D2 → Trace.hollow t S ε := fun j q =>
    ⟨handle t j q, (hollow_eq_image t S ε hmem).symm.subset
      ⟨Sum.inr (j, q), Or.inr (mem_range_self _), rfl⟩⟩
  obtain ⟨hiff, hχ⟩ := eulerCharacteristic_of_handles (A := range b) hb.isClosed_range e
    (fun j => (continuous_handle t j).subtype_mk _)
    (fun i j p q hpq => handle_injective t hinj (congrArg Subtype.val hpq))
    (fun x => by
      obtain ⟨_, (⟨p, hp, rfl⟩ | ⟨⟨j, q⟩, rfl⟩), hx⟩ := (hollow_eq_image t S ε hmem).subset x.2
      · exact Or.inl ⟨⟨p.1, hp⟩, Subtype.ext hx⟩
      · exact Or.inr ⟨j, q, Subtype.ext hx⟩)
    (fun j q => by
      constructor
      · rintro ⟨p, hp⟩
        exact ((ball_eq_handle_iff t).1 (congrArg Subtype.val hp)).1
      · intro h1
        refine ⟨⟨_, hmem j (⟨(q.1 : ℂ), mem_sphere_zero_iff_norm.2 h1⟩, q.2)⟩, Subtype.ext ?_⟩
        exact (ball_eq_handle_iff_exists t).2 ⟨h1, rfl⟩)
    isHomologyFinite_of_contractibleSpace
  let eA := hb.isEmbedding.toHomeomorph
  refine ⟨hiff.1 ⟨N, hN.of_homeomorph eA⟩, ?_⟩
  rw [hχ ⟨N, hN.of_homeomorph eA⟩, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace D2,
    mul_one, ← eulerCharacteristic_eq_of_homeomorph eA, hχB]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]

/-- A hollowed trace with `m` handles closed up by a hollow ball has Euler characteristic
`2 - k + m - k'`, where `k` and `k'` are the numbers of discs. -/
theorem eulerCharacteristic_of_closing {m : ℕ} {t : Fin m → Circle × D2 → sphere (0 : E4) 1}
    {S S' : Set ℂ} {ε ε' : ℝ} (hS : IsDotConfiguration S ε) (hS' : IsDotConfiguration S' ε')
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q)
    (hmem : ∀ i p, (t i p : E4) ∈ hollowBall S ε)
    {φ : Trace.hollow t S ε → W} (hφ : IsClosedEmbedding φ)
    {ψ : hollowBall S' ε' → W} (hψ : IsClosedEmbedding ψ)
    (hun : range φ ∪ range ψ = univ)
    (hin : range φ ∩ range ψ = ψ '' {p | (p : E4) ∈ hollowSphere S' ε'})
    (hb : I.boundary W = ∅) (hE : Module.finrank ℝ E = 4)
    (hcopy : IsSmoothCopy I (range ψ) (hollowBall S' ε')) :
    eulerCharacteristic W = 2 - S.ncard + m - S'.ncard := by
  obtain ⟨k, θ, -, -, -, hθ, hθ0, hθadd, hθC, -, -, -⟩ := hcopy
  set C := range ψ
  have hC : IsClosed C := hψ.isClosed_range
  have hA : (interior C)ᶜ = range φ := by
    refine Subset.antisymm (fun w hw => ?_) fun w hw hwi => ?_
    · rcases (eq_univ_iff_forall.1 hun w) with h | h
      · exact h
      · have hfr : w ∈ closure Cᶜ := by rw [closure_compl]; exact hw
        refine closure_minimal (fun v hv => ?_) hφ.isClosed_range hfr
        exact (eq_univ_iff_forall.1 hun v).resolve_right hv
    · obtain ⟨p, hp, rfl⟩ := hin.subset ⟨hw, interior_subset hwi⟩
      exact notMem_interior_range_of_mem_hollowSphere hS' hψ hb hE hp hwi
  have hB : frontier C = range fun p : hollowSphere S' ε' => ψ (hollowSphereIncl S' ε' p) := by
    rw [hC.frontier_eq, sdiff_eq, hA, inter_comm, hin]
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.1, hp⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨hollowSphereIncl S' ε' p, p.2, rfl⟩
  have := hφ.isEmbedding.t2Space
  obtain ⟨⟨N₁, h₁⟩, e₁⟩ := Trace.eulerCharacteristic_hollow hS hinj hmem
  obtain ⟨⟨N₂, h₂⟩, e₂⟩ := hS'.eulerCharacteristic_hollowBall
  obtain ⟨⟨N₃, h₃⟩, e₃⟩ := hS'.eulerCharacteristic_hollowSphere
  let f₁ : Trace.hollow t S ε ≃ₜ ↥(interior C)ᶜ :=
    hφ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hA.symm)
  let f₂ : hollowBall S' ε' ≃ₜ C := hψ.isEmbedding.toHomeomorph
  let f₃ : hollowSphere S' ε' ≃ₜ frontier C :=
    (hψ.isEmbedding.comp (IsEmbedding.inclusion fun _ h => h.1)).toHomeomorph.trans
      (Homeomorph.setCongr hB.symm)
  rw [eulerCharacteristic_of_flow hθ.continuous hθ0 hθadd hC hθC (N := N₁ + N₂ + N₃)
    ((h₁.mono (by omega)).of_homeomorph f₁) ((h₂.mono (by omega)).of_homeomorph f₂)
    ((h₃.mono (by omega)).of_homeomorph f₃), ← eulerCharacteristic_eq_of_homeomorph f₁,
    ← eulerCharacteristic_eq_of_homeomorph f₂, ← eulerCharacteristic_eq_of_homeomorph f₃,
    e₁, e₂, e₃]
  ring

end Kirby

end
