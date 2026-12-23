import Canon.Lemmas.Braid.Homological.Winding
import Canon.Lemmas.Topology.DiscPush

/-!
# The braid group of the disc with at most two punctures

Let `h` be a homeomorphism of the closed unit disc that fixes the boundary circle and permutes
the marked points.  Along the Alexander isotopy from the identity to `h` the marked points
move.  If a second family of bijections of the disc that fix the boundary circle moves a fixed
model set of points in the same way and returns to its start, then composing the Alexander
isotopy with the inverses of this family gives an isotopy from the identity to `h` through
homeomorphisms that fix the marked points (`Braid.isotopicThrough_one_of_straightening`).

For one marked point the cone maps provide such a family, so the braid group is trivial.  For
two marked points a cone map after a polar map moves the model points `0` and `1 / 2` to the
two moving points, provided that the argument of the second point is followed continuously;
the family returns to its start exactly when the total winding number of `h` vanishes.  Hence
the total winding number is injective on the braid group of the disc with two marked points.

## Main results

* `Braid.isotopicThrough_one_of_punctures_eq_singleton`: with one marked point every member of
  the group is isotopic to the identity through the group.
* `Braid.discWinding_injective_of_card_eq_two`: with two marked points the total winding number
  `Braid.discWinding` is injective.
-/

open Metric Set

open scoped Real

namespace AlexanderTrick

/-- An injective self-map of the ball that fixes the sphere maps the open ball into itself. -/
theorem norm_lt_one_of_injective {E : Type*} [NormedAddCommGroup E]
    {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : Function.Injective k)
    (hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) (u : closedBall (0 : E) 1)
    (hu : ‖(u : E)‖ < 1) : ‖(k u : E)‖ < 1 := by
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (k u).2) fun h1 => ?_
  have h2 : k u = u := hk (hfix (k u) h1)
  rw [h2] at h1
  exact absurd h1 hu.ne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `0 ≤ t ≤ 1` the Alexander family of an injective map that fixes the sphere maps the
open unit ball into itself. -/
theorem norm_family_lt {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : Function.Injective k)
    (hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {x : E} (hx : ‖x‖ < 1) : ‖family k (t, x)‖ < 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht
  · rwa [family_zero]
  · rw [family_of_ne_zero k ht.ne']
    rcases lt_or_ge ‖t⁻¹ • x‖ 1 with hy | hy
    · rw [ext_of_norm_le k hy.le, norm_smul, Real.norm_of_nonneg ht0]
      have h1 := norm_lt_one_of_injective hk hfix ⟨t⁻¹ • x, by simpa using hy.le⟩ hy
      nlinarith
    · rwa [ext_of_one_le hfix hy, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

end AlexanderTrick

namespace Braid

/-! ### Straightening the Alexander isotopy -/

/-- The Alexander families of a homeomorphism that fixes the sphere and of its inverse are
inverse to each other. -/
theorem family_symm_family {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hfix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → h z = z) (t : ℝ) (x : ℂ) :
    AlexanderTrick.family h.symm (t, AlexanderTrick.family h (t, x)) = x := by
  have hfix' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → h.symm z = z := by
    intro z hz
    rw [Homeomorph.symm_apply_eq, hfix z hz]
  have e : (h.symm : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) ∘ h = fun z => z :=
    funext fun z => h.symm_apply_apply z
  rw [AlexanderTrick.family_comp hfix' hfix, e, AlexanderTrick.family_id]

/-- Straightening.  Let `h` be a member of the group of the punctured disc, and let `T s`,
`0 ≤ s ≤ 1`, be a continuous family of bijections of the disc that fix the boundary circle,
such that `T s` maps a fixed set `Q` onto the positions of the marked points at the time `s` of
the Alexander isotopy of `h`, and such that `T 1 = T 0`.  Then `h` is isotopic to the identity
through the group: the isotopy is `T 0 ∘ (T s)⁻¹ ∘ h_s`. -/
theorem isotopicThrough_one_of_straightening {P : Finset (ball (0 : ℂ) 1)}
    {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} (hh : h ∈ discHomeoGroup P)
    {T : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1} (hT : Continuous T)
    (hbij : ∀ s, Function.Bijective fun z => T (s, z))
    (hfix : ∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → T (s, z) = z)
    {Q : Set ℂ}
    (hQ : ∀ (s : unitInterval) (w : closedBall (0 : ℂ) 1),
      (T (s, w) : ℂ) ∈ (fun x => AlexanderTrick.family h ((s : ℝ), x)) '' punctures P ↔
        (w : ℂ) ∈ Q)
    (hend : ∀ w, T (1, w) = T (0, w)) :
    Homeomorph.IsotopicThrough (discHomeoGroup P) 1 h := by
  have hfix' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → h.symm z = z := by
    intro z hz
    rw [Homeomorph.symm_apply_eq, hh.1 z hz]
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  -- the Alexander families of `h` and of its inverse as maps of the disc
  let A : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun a =>
    ⟨AlexanderTrick.family h ((a.1 : ℝ), (a.2 : ℂ)), mem_closedBall_zero_iff.2
      (AlexanderTrick.norm_family_le hh.1 a.1.2.1 a.1.2.2 (hle a.2))⟩
  let B : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun a =>
    ⟨AlexanderTrick.family h.symm ((a.1 : ℝ), (a.2 : ℂ)), mem_closedBall_zero_iff.2
      (AlexanderTrick.norm_family_le hfix' a.1.2.1 a.1.2.2 (hle a.2))⟩
  have hA : Continuous A :=
    ((AlexanderTrick.continuous_family h.continuous).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hB : Continuous B :=
    ((AlexanderTrick.continuous_family h.symm.continuous).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hBA : ∀ s z, B (s, A (s, z)) = z := fun s z =>
    Subtype.ext (family_symm_family hh.1 (s : ℝ) (z : ℂ))
  have hAB : ∀ s z, A (s, B (s, z)) = z := fun s z => by
    have h1 := family_symm_family (h := h.symm) hfix' (s : ℝ) (z : ℂ)
    exact Subtype.ext h1
  obtain ⟨Tinv, hTinv, hl, hr⟩ := DiscPush.exists_continuous_inverse hT hbij
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun a => T (0, Tinv (a.1, A a)), hT.comp (continuous_const.prodMk
      (hTinv.comp (continuous_fst.prodMk hA)))⟩, fun z => ?_, fun z => ?_, fun t => ?_⟩
  · show T (0, Tinv (0, A (0, z))) = z
    have hA0 : A (0, z) = z := Subtype.ext (AlexanderTrick.family_zero _ _)
    rw [hA0, hr]
  · show T (0, Tinv (1, A (1, z))) = h z
    have hA1 : A (1, z) = h z := Subtype.ext (by
      show AlexanderTrick.family h ((1 : ℝ), (z : ℂ)) = h z
      rw [AlexanderTrick.family_one, AlexanderTrick.ext_of_norm_le _ (hle z)])
    rw [hA1, ← hend, hr]
  · refine ⟨{ toFun := fun z => T (0, Tinv (t, A (t, z)))
              invFun := fun w => B (t, T (t, Tinv (0, w)))
              left_inv := fun z => by simp only [hl, hr, hBA]
              right_inv := fun w => by simp only [hl, hr, hAB]
              continuous_toFun := hT.comp (continuous_const.prodMk
                (hTinv.comp (continuous_const.prodMk (hA.comp
                  (continuous_const.prodMk continuous_id)))))
              continuous_invFun := hB.comp (continuous_const.prodMk (hT.comp
                (continuous_const.prodMk (hTinv.comp
                  (continuous_const.prodMk continuous_id))))) }, ⟨fun z hz => ?_, fun z => ?_⟩,
      fun z => rfl⟩
    · show T (0, Tinv (t, A (t, z))) = z
      have hAz : A (t, z) = z :=
        Subtype.ext (AlexanderTrick.family_of_norm_eq_one hh.1 t.2.1 t.2.2 hz)
      have hTz : Tinv (t, z) = z := by
        have h1 := hl t z
        rwa [hfix t z hz] at h1
      rw [hAz, hTz, hfix 0 z hz]
    · show (T (0, Tinv (t, A (t, z))) : ℂ) ∈ punctures P ↔ (z : ℂ) ∈ punctures P
      have h0 : (fun x => AlexanderTrick.family h (((0 : unitInterval) : ℝ), x)) '' punctures P =
          punctures P := by
        simp [AlexanderTrick.family_zero]
      have h1 := hQ 0 (Tinv (t, A (t, z)))
      rw [h0] at h1
      have h2 := hQ t (Tinv (t, A (t, z)))
      rw [hr] at h2
      rw [h1, ← h2]
      exact (AlexanderTrick.family_injective h.injective hh.1 (t : ℝ)).mem_set_image

/-! ### One marked point -/

/-- The marked points lie in the open unit disc. -/
theorem norm_lt_one_of_mem_punctures {P : Finset (ball (0 : ℂ) 1)} {x : ℂ}
    (hx : x ∈ punctures P) : ‖x‖ < 1 := by
  obtain ⟨p, -, rfl⟩ := hx
  exact mem_ball_zero_iff.1 p.2

/-- With one marked point every member of the group of the punctured disc is isotopic to the
identity through the group: the cone maps follow the marked point along the Alexander
isotopy. -/
theorem isotopicThrough_one_of_punctures_eq_singleton {P : Finset (ball (0 : ℂ) 1)} {p : ℂ}
    (hP : punctures P = {p}) {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hh : h ∈ discHomeoGroup P) : Homeomorph.IsotopicThrough (discHomeoGroup P) 1 h := by
  have hp : ‖p‖ < 1 := norm_lt_one_of_mem_punctures (P := P) (by rw [hP]; exact mem_singleton p)
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hx1 : ∀ s : unitInterval, ‖AlexanderTrick.family h ((s : ℝ), p)‖ < 1 := fun s =>
    AlexanderTrick.norm_family_lt h.injective hh.1 s.2.1 s.2.2 hp
  have hxc : Continuous fun s : unitInterval => AlexanderTrick.family h ((s : ℝ), p) :=
    (AlexanderTrick.continuous_family h.continuous).comp
      (continuous_subtype_val.prodMk continuous_const)
  let T : unitInterval × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun a =>
    ⟨DiscPush.cone (AlexanderTrick.family h ((a.1 : ℝ), p)) a.2, mem_closedBall_zero_iff.2
      (DiscPush.norm_cone_le (hx1 a.1).le (hle a.2))⟩
  have hT : Continuous T :=
    (DiscPush.continuous_cone.comp ((hxc.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hbij : ∀ s, Function.Bijective fun z => T (s, z) := by
    intro s
    constructor
    · intro z z' hzz'
      exact Subtype.ext (DiscPush.cone_injective (hx1 s) (congrArg Subtype.val hzz'))
    · intro w
      obtain ⟨z, hz, hzw⟩ := DiscPush.exists_cone_eq (AlexanderTrick.family h ((s : ℝ), p))
        (hle w)
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, Subtype.ext hzw⟩
  have hfix : ∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → T (s, z) = z :=
    fun s z hz => Subtype.ext (DiscPush.cone_of_norm_eq_one _ hz)
  have hhp : (h ⟨p, mem_closedBall_zero_iff.2 hp.le⟩ : ℂ) = p := by
    have h1 := (hh.2 ⟨p, mem_closedBall_zero_iff.2 hp.le⟩).2 (by rw [hP]; exact mem_singleton p)
    rw [hP] at h1
    exact h1
  refine isotopicThrough_one_of_straightening hh hT hbij hfix (Q := {0}) (fun s w => ?_)
    fun w => ?_
  · rw [hP, image_singleton, mem_singleton_iff, mem_singleton_iff]
    constructor
    · intro h1
      have h2 : DiscPush.cone (AlexanderTrick.family h ((s : ℝ), p)) (w : ℂ) =
          DiscPush.cone (AlexanderTrick.family h ((s : ℝ), p)) 0 := by
        rw [DiscPush.cone_zero]
        exact h1
      exact DiscPush.cone_injective (hx1 s) h2
    · intro h1
      show DiscPush.cone (AlexanderTrick.family h ((s : ℝ), p)) (w : ℂ) = _
      rw [h1, DiscPush.cone_zero]
  · apply Subtype.ext
    show DiscPush.cone (AlexanderTrick.family h (((1 : unitInterval) : ℝ), p)) (w : ℂ) =
      DiscPush.cone (AlexanderTrick.family h (((0 : unitInterval) : ℝ), p)) (w : ℂ)
    rw [Set.Icc.coe_one, Set.Icc.coe_zero, AlexanderTrick.family_zero, AlexanderTrick.family_one,
      AlexanderTrick.ext_of_norm_le _ hp.le, hhp]

/-! ### Two marked points -/

/-- The product over the pairs of a set of two points. -/
theorem pairProd_pair {p q : ℂ} (hpq : p ≠ q) (φ : ℂ → ℂ) :
    pairProd {p, q} φ = (φ p - φ q) * (φ q - φ p) := by
  have hp : p ∉ ({q} : Finset ℂ) := by simpa using hpq
  rw [pairProd_insert hp, Finset.prod_singleton]
  unfold pairProd
  rw [Finset.offDiag_singleton, Finset.prod_empty, one_mul]

/-- Along a curve without zeros that ends at the opposite of its starting point the logarithm
changes. -/
theorem logChange_ne_zero_of_eq_neg {d : unitInterval → ℂ} (hd : Continuous d)
    (h0 : ∀ s, d s ≠ 0) (h : d 1 = -d 0) : Complex.logChange d ≠ 0 := by
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hd h0
  rw [Complex.logChange_eq hℓ hexp]
  intro h1
  have h2 : d 1 = d 0 := by rw [← hexp 1, ← hexp 0, sub_eq_zero.1 h1]
  rw [h] at h2
  have h3 : d 0 = 0 := by linear_combination (-1 / 2 : ℂ) * h2
  exact h0 0 h3

/-- With two marked points, a member of the group of the punctured disc whose total winding
number vanishes is isotopic to the identity through the group. -/
theorem isotopicThrough_one_of_windingOfHomeo_eq_zero {P : Finset (ball (0 : ℂ) 1)} {p q : ℂ}
    (hpq : p ≠ q) (hP : punctures P = {p, q})
    {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} (hh : h ∈ discHomeoGroup P)
    (hW : windingOfHomeo P h = 0) : Homeomorph.IsotopicThrough (discHomeoGroup P) 1 h := by
  have hp : ‖p‖ < 1 := norm_lt_one_of_mem_punctures (P := P) (by rw [hP]; simp)
  have hq : ‖q‖ < 1 := norm_lt_one_of_mem_punctures (P := P) (by rw [hP]; simp)
  have hS : punctureFinset P = {p, q} := by
    apply Finset.coe_injective
    rw [coe_punctureFinset, hP, Finset.coe_pair]
  -- the two marked points along the Alexander isotopy
  obtain ⟨x, hxdef⟩ : ∃ x : unitInterval → ℂ,
      x = fun s : unitInterval => AlexanderTrick.family h ((s : ℝ), p) := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : unitInterval → ℂ,
      y = fun s : unitInterval => AlexanderTrick.family h ((s : ℝ), q) := ⟨_, rfl⟩
  have hxc : Continuous x := by
    rw [hxdef]
    exact (AlexanderTrick.continuous_family h.continuous).comp
      (continuous_subtype_val.prodMk continuous_const)
  have hyc : Continuous y := by
    rw [hydef]
    exact (AlexanderTrick.continuous_family h.continuous).comp
      (continuous_subtype_val.prodMk continuous_const)
  have hx1 : ∀ s, ‖x s‖ < 1 := by
    intro s
    rw [hxdef]
    exact AlexanderTrick.norm_family_lt h.injective hh.1 s.2.1 s.2.2 hp
  have hy1 : ∀ s, ‖y s‖ < 1 := by
    intro s
    rw [hydef]
    exact AlexanderTrick.norm_family_lt h.injective hh.1 s.2.1 s.2.2 hq
  have hxy : ∀ s, x s ≠ y s := by
    intro s hs
    rw [hxdef, hydef] at hs
    exact hpq (AlexanderTrick.family_injective h.injective hh.1 (s : ℝ) hs)
  have hx0 : x 0 = p := by
    rw [hxdef]
    exact AlexanderTrick.family_zero _ _
  have hy0 : y 0 = q := by
    rw [hydef]
    exact AlexanderTrick.family_zero _ _
  have hx1' : x 1 = h ⟨p, mem_closedBall_zero_iff.2 hp.le⟩ := by
    rw [hxdef]
    show AlexanderTrick.family h ((1 : ℝ), p) = _
    rw [AlexanderTrick.family_one, AlexanderTrick.ext_of_norm_le _ hp.le]
  have hy1' : y 1 = h ⟨q, mem_closedBall_zero_iff.2 hq.le⟩ := by
    rw [hydef]
    show AlexanderTrick.family h ((1 : ℝ), q) = _
    rw [AlexanderTrick.family_one, AlexanderTrick.ext_of_norm_le _ hq.le]
  -- the logarithm of the difference does not change
  have hdc : Continuous fun s => y s - x s := hyc.sub hxc
  have hd0 : ∀ s, y s - x s ≠ 0 := fun s => sub_ne_zero.2 (hxy s).symm
  have hcurve : alexanderCurve (punctureFinset P) h =
      fun s => (-1 : ℂ) * ((y s - x s) * (y s - x s)) := by
    funext s
    rw [alexanderCurve, hS, pairProd_pair hpq, hxdef, hydef]
    ring
  have hlog : Complex.logChange (fun s => y s - x s) = 0 := by
    have h1 := logChange_alexanderCurve_of_mem hh
    have hstep : Complex.logChange (fun s => (-1 : ℂ) * ((y s - x s) * (y s - x s))) =
        Complex.logChange (fun s => (y s - x s) * (y s - x s)) :=
      Complex.logChange_const_mul (by norm_num) (hdc.mul hdc)
        fun s => mul_ne_zero (hd0 s) (hd0 s)
    rw [hW, hcurve, hstep, Complex.logChange_mul hdc hd0 hdc hd0] at h1
    have h2 : (2 : ℂ) * Complex.logChange (fun s => y s - x s) = 0 := by
      rw [two_mul, h1]
      simp
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 two_ne_zero
    · exact h3
  -- the homeomorphism fixes both marked points
  have hpmem : (h ⟨p, mem_closedBall_zero_iff.2 hp.le⟩ : ℂ) ∈ ({p, q} : Set ℂ) := by
    rw [← hP]
    exact (hh.2 _).2 (by rw [hP]; simp)
  have hqmem : (h ⟨q, mem_closedBall_zero_iff.2 hq.le⟩ : ℂ) ∈ ({p, q} : Set ℂ) := by
    rw [← hP]
    exact (hh.2 _).2 (by rw [hP]; simp)
  have hne : (h ⟨p, mem_closedBall_zero_iff.2 hp.le⟩ : ℂ) ≠
      h ⟨q, mem_closedBall_zero_iff.2 hq.le⟩ := by
    intro h1
    have h2 := h.injective (Subtype.ext h1)
    exact hpq (congrArg Subtype.val h2)
  have hpp : (h ⟨p, mem_closedBall_zero_iff.2 hp.le⟩ : ℂ) = p := by
    rcases hpmem with h1 | h1
    · exact h1
    · exfalso
      have h2 : (h ⟨q, mem_closedBall_zero_iff.2 hq.le⟩ : ℂ) = p := by
        rcases hqmem with h3 | h3
        · exact h3
        · exact absurd (h1.trans h3.symm) hne
      refine logChange_ne_zero_of_eq_neg hdc hd0 ?_ hlog
      rw [hx1', hy1', hx0, hy0, h1, h2]
      ring
  have hqq : (h ⟨q, mem_closedBall_zero_iff.2 hq.le⟩ : ℂ) = q := by
    rcases hqmem with h3 | h3
    · exact absurd (hpp.trans h3.symm) hne
    · exact h3
  -- the family that follows the two points
  obtain ⟨T, hT, hbij, hfix, hT0, hThalf, hTend⟩ :=
    DiscPush.exists_pair_push hxc hyc hx1 hy1 hxy
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hhalf : (1 / 2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  refine isotopicThrough_one_of_straightening hh hT hbij hfix (Q := {0, 1 / 2}) (fun s w => ?_)
    (hTend (by rw [hx1', hx0, hpp]) (by rw [hy1', hy0, hqq]) hlog)
  have himg : (fun z => AlexanderTrick.family h ((s : ℝ), z)) '' punctures P = {x s, y s} := by
    rw [hP, image_pair, hxdef, hydef]
  rw [himg]
  constructor
  · rintro (h1 | h1)
    · left
      have h2 : T (s, w) = T (s, ⟨0, hzero⟩) := Subtype.ext (h1.trans (hT0 s _ rfl).symm)
      exact congrArg Subtype.val ((hbij s).1 h2)
    · right
      have h2 : T (s, w) = T (s, ⟨1 / 2, hhalf⟩) := Subtype.ext (h1.trans (hThalf s _ rfl).symm)
      exact congrArg Subtype.val ((hbij s).1 h2)
  · rintro (h1 | h1)
    · exact Or.inl (hT0 s w h1)
    · exact Or.inr (hThalf s w h1)

/-- With two marked points the total winding number is injective: a braid of the disc with two
punctures is determined by the number of half turns that the two punctures make around each
other. -/
theorem discWinding_injective_of_punctures_eq_pair {P : Finset (ball (0 : ℂ) 1)} {p q : ℂ}
    (hpq : p ≠ q) (hP : punctures P = {p, q}) : Function.Injective (discWinding P) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  rw [discWinding_mk] at ha
  have hW : windingOfHomeo P g.1 = 0 := Multiplicative.ofAdd.injective ha
  have hiso := isotopicThrough_one_of_windingOfHomeo_eq_zero hpq hP g.2 hW
  exact (QuotientGroup.eq_one_iff g).2 (Homeomorph.mem_isotopicToOne.2 hiso.symm)

/-- With exactly two marked points the total winding number is injective. -/
theorem discWinding_injective_of_card_eq_two {P : Finset (ball (0 : ℂ) 1)} (hP : P.card = 2) :
    Function.Injective (discWinding P) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hP
  refine discWinding_injective_of_punctures_eq_pair (p := (a : ℂ)) (q := (b : ℂ))
    (fun h => hab (Subtype.ext h)) ?_
  simp [punctures, image_pair]

/-- With exactly one marked point the braid group of the punctured disc is trivial. -/
theorem subsingleton_discBraidGroup_of_card_eq_one {P : Finset (ball (0 : ℂ) 1)}
    (hP : P.card = 1) : Subsingleton (DiscBraidGroup P) := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hP
  have hpunct : punctures {a} = {(a : ℂ)} := by simp [punctures]
  have key : ∀ g : discHomeoGroup {a}, (QuotientGroup.mk g : DiscBraidGroup {a}) = 1 := fun g =>
    (QuotientGroup.eq_one_iff g).2 (Homeomorph.mem_isotopicToOne.2
      (isotopicThrough_one_of_punctures_eq_singleton hpunct g.2).symm)
  constructor
  intro x y
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rw [key f, key g]

end Braid
