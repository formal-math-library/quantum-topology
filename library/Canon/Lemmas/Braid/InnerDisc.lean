/-
Homeomorphisms of the disc supported in a small disc around two punctures.
-/
import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.Braid.Homological.Winding
import Canon.Lemmas.Braid.PureGenerators

/-!
# Homeomorphisms supported around two neighbouring punctures

A homeomorphism of the disc with two punctures, shrunk to a small disc around two neighbouring
punctures of the disc with `n` punctures and extended by the identity, is a homeomorphism of the
latter.  This is a homomorphism that respects isotopy and carries the half twist to the half twist.
As the braids on two strands are the powers of their generator, every homeomorphism of the disc with
`n` punctures that is the identity outside the small disc is isotopic to a power of the half twist.

## Main results

* `Braid.exists_mk_eq_zpow_of_support`: homeomorphisms supported around two neighbouring punctures.
-/

noncomputable section

open Metric AlexanderTrick

namespace Braid

/-- The map `k` of the unit disc, shrunk to the disc of radius `s` about `m` and extended by the
identity. -/
def shrink (m : ℂ) (s : ℝ) (k : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (z : ℂ) : ℂ :=
  m + s * ext k ((z - m) / s)

variable {m : ℂ} {s : ℝ} {k k' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1}

/-- The norm in the coordinate of the small disc. -/
theorem norm_sub_div (hs : 0 < s) (z : ℂ) : ‖(z - m) / s‖ = ‖z - m‖ / s := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]

/-- Outside the small disc nothing moves. -/
theorem shrink_of_le (hs : 0 < s) (hk : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x) {z : ℂ}
    (hz : s ≤ ‖z - m‖) : shrink m s k z = z := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [shrink, ext_of_one_le hk (by rwa [norm_sub_div hs, one_le_div hs]), mul_div_cancel₀ _ hs',
    add_sub_cancel]

/-- In the small disc the map is `k` in its coordinate. -/
theorem shrink_add_mul (hs : 0 < s) (x : closedBall (0 : ℂ) 1) :
    shrink m s k (m + s * x) = m + s * k x := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [shrink, add_sub_cancel_left, mul_div_cancel_left₀ _ hs',
    ext_of_norm_le k (mem_closedBall_zero_iff.1 x.2)]

/-- Points of the small disc have a coordinate. -/
theorem exists_coord (hs : 0 < s) {z : ℂ} (hz : ‖z - m‖ ≤ s) :
    ∃ x : closedBall (0 : ℂ) 1, m + s * x = z := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  refine ⟨⟨(z - m) / s, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
  · rwa [norm_sub_div hs, div_le_one hs]
  · rw [mul_div_cancel₀ _ hs', add_sub_cancel]

/-- Points with a coordinate lie in the small disc. -/
theorem norm_add_mul_sub (hs : 0 < s) (x : closedBall (0 : ℂ) 1) :
    ‖m + s * (x : ℂ) - m‖ = s * ‖(x : ℂ)‖ := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]

/-- The unit disc is mapped to itself. -/
theorem norm_shrink_le (hs : 0 < s) (hm : ‖m‖ + s ≤ 1)
    (hk : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖shrink m s k z‖ ≤ 1 := by
  rcases le_total s ‖z - m‖ with h | h
  · rwa [shrink_of_le hs hk h]
  · obtain ⟨x, rfl⟩ := exists_coord hs h
    rw [shrink_add_mul hs]
    refine (norm_add_le _ _).trans (le_trans ?_ hm)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have := mem_closedBall_zero_iff.1 (k x).2
    gcongr
    exact mul_le_of_le_one_right hs.le this

/-- Composites. -/
theorem shrink_comp (hs : 0 < s) (hk : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x)
    (hk' : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k' x = x) (z : ℂ) :
    shrink m s k (shrink m s k' z) = shrink m s (k ∘ k') z := by
  rcases le_total s ‖z - m‖ with h | h
  · rw [shrink_of_le hs hk' h, shrink_of_le hs hk h, shrink_of_le hs (fun x hx => ?_) h]
    rw [Function.comp_apply, hk' x hx, hk x hx]
  · obtain ⟨x, rfl⟩ := exists_coord hs h
    rw [shrink_add_mul hs, shrink_add_mul hs, shrink_add_mul hs, Function.comp_apply]

/-- The identity. -/
theorem shrink_id (hs : 0 < s) (z : ℂ) :
    shrink m s (id : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) z = z := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [shrink, ext_id, mul_div_cancel₀ _ hs', add_sub_cancel]

/-- A continuous family of maps stays continuous. -/
theorem continuous_shrink {A : Type*} [TopologicalSpace A]
    {K : A × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1} (hK : Continuous K) :
    Continuous fun p : A × ℂ => shrink m s (fun x => K (p.1, x)) p.2 := by
  have h : Continuous fun p : A × ℂ => ext (fun x => K (p.1, x)) ((p.2 - m) / s) := by
    have := (continuous_family_param hK).comp (f := fun p : A × ℂ => (p.1, (1 : ℝ), (p.2 - m) / s))
      (by fun_prop)
    simpa only [Function.comp_def, family_one] using this
  unfold shrink
  fun_prop

/-- The homeomorphism of the disc made from one that fixes the boundary. -/
def shrinkHomeo (hs : 0 < s) (hm : ‖m‖ + s ≤ 1) (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hfix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → h x = x) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  have hfix' : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → h.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hfix x hx]
  { toFun := fun z => ⟨shrink m s h z, mem_closedBall_zero_iff.2
      (norm_shrink_le hs hm hfix (mem_closedBall_zero_iff.1 z.2))⟩
    invFun := fun z => ⟨shrink m s h.symm z, mem_closedBall_zero_iff.2
      (norm_shrink_le hs hm hfix' (mem_closedBall_zero_iff.1 z.2))⟩
    left_inv := fun z => Subtype.ext <| by
      change shrink m s h.symm (shrink m s h z) = z
      rw [shrink_comp hs hfix' hfix, h.symm_comp_self, shrink_id hs]
    right_inv := fun z => Subtype.ext <| by
      change shrink m s h (shrink m s h.symm z) = z
      rw [shrink_comp hs hfix hfix', h.self_comp_symm, shrink_id hs]
    continuous_toFun := ((continuous_shrink (A := Unit) (m := m) (s := s) (h.continuous.comp
      continuous_snd)).comp (f := fun z : closedBall (0 : ℂ) 1 => ((), (z : ℂ)))
        (by fun_prop)).subtype_mk _
    continuous_invFun := ((continuous_shrink (A := Unit) (m := m) (s := s) (h.symm.continuous.comp
      continuous_snd)).comp (f := fun z : closedBall (0 : ℂ) 1 => ((), (z : ℂ)))
        (by fun_prop)).subtype_mk _ }

/-! ### The disc around two neighbouring punctures -/

/-- The centre of the disc. -/
abbrev innerCentre (n i : ℕ) : ℂ := standardMid n i

/-- The radius of the disc. -/
abbrev innerRadius (n : ℕ) : ℝ := 3 / ((n : ℝ) + 1)

/-- The radius is positive. -/
theorem innerRadius_pos (n : ℕ) : 0 < innerRadius n := by positivity

/-- In the open disc there are only the two punctures. -/
theorem add_mul_mem_punctures_iff {n i : ℕ} (hi : i < n - 1) {x : ℂ} (hx : ‖x‖ < 1) :
    innerCentre n i + innerRadius n * x ∈ punctures (standardPunctures n) ↔
      x ∈ punctures (standardPunctures 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn' : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∀ j : ℕ, innerCentre n i + innerRadius n * (standardCoord 2 j : ℂ) =
      standardCoord n (i + j) := fun j => by
    simp only [innerCentre, innerRadius, standardMid, standardCoord]
    push_cast
    field_simp
    ring
  rw [mem_punctures_standardPunctures, mem_punctures_standardPunctures]
  constructor
  · rintro ⟨l, hl⟩
    have h1 : |2 * ((l : ℝ) - i) - 1| < 3 := by
      have h := norm_standardCoord_sub_standardMid n l i
      rw [hl, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (innerRadius_pos n).le, eq_div_iff hn.ne'] at h
      rw [← h, innerRadius]
      have : 3 / ((n : ℝ) + 1) * ‖x‖ * (n + 1) = 3 * ‖x‖ := by field_simp
      linarith
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    have h4 : (i : ℤ) ≤ l := by
      have : ((i : ℤ) : ℝ) < ((l : ℤ) + 1 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
    have h5 : (l : ℤ) ≤ i + 1 := by
      have : ((l : ℤ) : ℝ) < ((i : ℤ) + 2 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
    refine ⟨⟨l - i, by omega⟩, ?_⟩
    have h6 := key (l - i)
    rw [show i + (l - i : ℕ) = l by omega, hl] at h6
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (innerRadius_pos n).ne')
      (add_left_cancel h6)
  · rintro ⟨j, rfl⟩
    exact ⟨⟨i + j, by omega⟩, (key j).symm⟩

/-- A homeomorphism that fixes the boundary keeps the open disc. -/
theorem norm_apply_lt {h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hfix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → h x = x) {x : closedBall (0 : ℂ) 1}
    (hx : ‖(x : ℂ)‖ < 1) : ‖(h x : ℂ)‖ < 1 := by
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (h x).2) fun h1 => ?_
  rw [h.injective (hfix (h x) h1)] at h1
  exact hx.ne h1

/-- Shrinking a homeomorphism of the disc with two punctures to the disc around the punctures
`i` and `i + 1`. -/
def innerHom (n : ℕ) (i : Fin (n - 1)) :
    discHomeoGroup (standardPunctures 2) →* discHomeoGroup (standardPunctures n) where
  toFun h := ⟨shrinkHomeo (m := innerCentre n i) (innerRadius_pos n)
      (norm_standardMid_add_le i.isLt le_rfl) h.1 h.2.1, fun z hz => Subtype.ext <|
        shrink_of_le (innerRadius_pos n) h.2.1 (by
          have h1 := norm_standardMid_add_le i.isLt (le_refl (innerRadius n))
          have h2 := norm_sub_norm_le (z : ℂ) (innerCentre n i)
          simp only [innerCentre] at h2 ⊢
          linarith), fun z => by
    change shrink (innerCentre n i) (innerRadius n) h.1 z ∈ _ ↔ _
    rcases lt_or_ge ‖(z : ℂ) - innerCentre n i‖ (innerRadius n) with hz | hz
    · obtain ⟨x, hx⟩ := exists_coord (innerRadius_pos n) hz.le
      have hx1 : ‖(x : ℂ)‖ < 1 := by
        rw [← hx, norm_add_mul_sub (innerRadius_pos n)] at hz
        by_contra hc
        exact absurd hz (not_lt.2 (le_mul_of_one_le_right (innerRadius_pos n).le (not_lt.1 hc)))
      rw [← hx, shrink_add_mul (innerRadius_pos n), add_mul_mem_punctures_iff i.isLt hx1,
        add_mul_mem_punctures_iff i.isLt (norm_apply_lt h.2.1 hx1)]
      exact h.2.2 x
    · rw [shrink_of_le (innerRadius_pos n) h.2.1 hz]⟩
  map_one' := Subtype.ext <| Homeomorph.ext fun z => Subtype.ext (shrink_id (innerRadius_pos n) _)
  map_mul' h h' := Subtype.ext <| Homeomorph.ext fun z => Subtype.ext
    (shrink_comp (innerRadius_pos n) h.2.1 h'.2.1 _).symm

/-- The value of the shrunk homeomorphism. -/
theorem innerHom_apply (n : ℕ) (i : Fin (n - 1)) (h : discHomeoGroup (standardPunctures 2))
    (z : closedBall (0 : ℂ) 1) :
    ((innerHom n i h).1 z : ℂ) = shrink (innerCentre n i) (innerRadius n) h.1 z := rfl

/-- The half twist of the two punctures becomes that of `i` and `i + 1`. -/
theorem innerHom_halfTwist (n : ℕ) (i : Fin (n - 1)) :
    innerHom n i (halfTwist 2 (0 : Fin 1)) = halfTwist n i := by
  refine Subtype.ext <| Homeomorph.ext fun z => Subtype.ext ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  rw [innerHom_apply]
  change _ = DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) Real.pi z
  rcases le_total (innerRadius n) ‖(z : ℂ) - innerCentre n i‖ with hz | hz
  · rw [shrink_of_le (innerRadius_pos n) (halfTwist 2 (0 : Fin 1)).2.1 hz,
      DiscTwist.rotate_of_le h2 _ ((two_div_le_three_div n).trans hz)]
  · obtain ⟨x, hx⟩ := exists_coord (innerRadius_pos n) hz
    rw [← hx, shrink_add_mul (innerRadius_pos n)]
    change innerCentre n i + innerRadius n *
      DiscTwist.rotate (standardMid 2 0) (2 / ((2 : ℕ) + 1)) Real.pi x = _
    have h0 : standardMid 2 0 = 0 := by simp [standardMid]
    have hp : DiscTwist.profile (2 / ((n : ℝ) + 1)) (innerRadius n * ‖(x : ℂ)‖) =
        DiscTwist.profile (2 / ((2 : ℕ) + 1)) ‖(x : ℂ)‖ := by
      simp only [DiscTwist.profile, innerRadius]
      congr 2
      push_cast
      field_simp
      ring
    rw [DiscTwist.rotate, DiscTwist.rotate, norm_add_mul_sub (innerRadius_pos n), hp, h0]
    simp [mul_assoc]

/-- Isotopic homeomorphisms stay isotopic. -/
theorem mk_innerHom_eq {n : ℕ} (i : Fin (n - 1)) {h h' : discHomeoGroup (standardPunctures 2)}
    (e : (QuotientGroup.mk h : DiscBraidGroup (standardPunctures 2)) = QuotientGroup.mk h') :
    (QuotientGroup.mk (innerHom n i h) : DiscBraidGroup (standardPunctures n)) =
      QuotientGroup.mk (innerHom n i h') := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (Homeomorph.mk_eq_mk_iff_isotopicThrough.1 e)
  have hfix : ∀ (t : unitInterval) (x : closedBall (0 : ℂ) 1), ‖(x : ℂ)‖ = 1 → F (t, x) = x :=
    fun t x hx => by
      obtain ⟨k, hk, hkF⟩ := hF t
      rw [← hkF, hk.1 x hx]
  refine Homeomorph.mk_eq_mk_iff_isotopicThrough.2 <| Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => ⟨shrink (innerCentre n i) (innerRadius n) (fun x => F (p.1, x)) p.2,
      mem_closedBall_zero_iff.2 (norm_shrink_le (innerRadius_pos n)
        (norm_standardMid_add_le i.isLt le_rfl) (hfix p.1) (mem_closedBall_zero_iff.1 p.2.2))⟩,
      ((continuous_shrink F.continuous).comp (f := fun p : unitInterval × closedBall (0 : ℂ) 1 =>
        (p.1, (p.2 : ℂ))) (by fun_prop)).subtype_mk _⟩, fun z => Subtype.ext ?_,
      fun z => Subtype.ext ?_, fun t => ?_⟩
  · change shrink _ _ (fun x => F (0, x)) (z : ℂ) = shrink _ _ h.1 z
    rw [show (fun x => F (0, x)) = h.1 from funext h0]
  · change shrink _ _ (fun x => F (1, x)) (z : ℂ) = shrink _ _ h'.1 z
    rw [show (fun x => F (1, x)) = h'.1 from funext h1]
  · obtain ⟨k, hk, hkF⟩ := hF t
    refine ⟨(innerHom n i ⟨k, hk⟩).1, (innerHom n i ⟨k, hk⟩).2, fun z => Subtype.ext ?_⟩
    change shrink _ _ k (z : ℂ) = shrink _ _ (fun x => F (t, x)) z
    rw [show (fun x => F (t, x)) = k from funext fun x => (hkF x).symm]

/-- A homeomorphism of the disc that is the identity outside the small disc keeps the latter. -/
theorem norm_apply_sub_le {n : ℕ} {i : ℕ} {g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hg : ∀ z : closedBall (0 : ℂ) 1, innerRadius n ≤ ‖(z : ℂ) - innerCentre n i‖ → g z = z)
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ) - innerCentre n i‖ ≤ innerRadius n) :
    ‖(g z : ℂ) - innerCentre n i‖ ≤ innerRadius n := by
  by_contra hc
  rw [g.injective (hg (g z) (not_le.1 hc).le)] at hc
  exact hc hz

/-- Such a homeomorphism comes from one of the disc with two punctures. -/
theorem exists_innerHom_eq {n : ℕ} (i : Fin (n - 1)) {g : discHomeoGroup (standardPunctures n)}
    (hg : ∀ z : closedBall (0 : ℂ) 1, innerRadius n ≤ ‖(z : ℂ) - innerCentre n i‖ → g.1 z = z) :
    ∃ h, innerHom n i h = g := by
  have hs := innerRadius_pos n
  have hs' : (innerRadius n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hm := norm_standardMid_add_le i.isLt (le_refl (innerRadius n))
  have hg' : ∀ z : closedBall (0 : ℂ) 1,
      innerRadius n ≤ ‖(z : ℂ) - innerCentre n i‖ → g.1.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hg z hz]
  -- the point of the small disc with a given coordinate
  let p : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x =>
    ⟨innerCentre n i + innerRadius n * x, mem_closedBall_zero_iff.2 <|
      (norm_add_le _ _).trans <| le_trans (by
        rw [norm_mul, Complex.norm_real (innerRadius n), Real.norm_of_nonneg hs.le]
        have := mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.1 x.2)
        gcongr) hm⟩
  have hp : Continuous p := by fun_prop
  have hpn : ∀ x, ‖(p x : ℂ) - innerCentre n i‖ = innerRadius n * ‖(x : ℂ)‖ :=
    norm_add_mul_sub hs
  have hple : ∀ x, ‖(p x : ℂ) - innerCentre n i‖ ≤ innerRadius n := fun x => by
    rw [hpn]
    exact mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.1 x.2)
  -- the coordinate of a point of the small disc
  let c : ∀ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, innerRadius n ≤ ‖(z : ℂ) - innerCentre n i‖ → k z = z) →
      closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun k hk x =>
    ⟨((k (p x) : ℂ) - innerCentre n i) / innerRadius n, mem_closedBall_zero_iff.2 <| by
      rw [norm_sub_div hs, div_le_one hs]
      exact norm_apply_sub_le hk (hple x)⟩
  have hpc : ∀ k hk x, p (c k hk x) = k (p x) := fun k hk x => Subtype.ext <| by
    change innerCentre n i + innerRadius n *
      (((k (p x) : ℂ) - innerCentre n i) / innerRadius n) = _
    rw [mul_div_cancel₀ _ hs', add_sub_cancel]
  have hcc : ∀ k hk, Continuous (c k hk) := fun k hk => Continuous.subtype_mk
    (((continuous_subtype_val.comp (k.continuous.comp hp)).sub continuous_const).div_const _) _
  have hpi : Function.Injective p := fun x y hxy => Subtype.ext <|
    mul_left_cancel₀ hs' (add_left_cancel (congrArg Subtype.val hxy))
  let h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    { toFun := c g.1 hg
      invFun := c g.1.symm hg'
      left_inv := fun x => hpi (by
        rw [hpc g.1.symm hg', hpc g.1 hg, Homeomorph.symm_apply_apply])
      right_inv := fun x => hpi (by
        rw [hpc g.1 hg, hpc g.1.symm hg', Homeomorph.apply_symm_apply])
      continuous_toFun := hcc g.1 hg
      continuous_invFun := hcc g.1.symm hg' }
  have hph : ∀ x, p (h x) = g.1 (p x) := hpc g.1 hg
  have hfix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → h x = x := fun x hx => hpi <| by
    rw [hph, hg _ (by rw [hpn, hx, mul_one])]
  refine ⟨⟨h, hfix, fun x => ?_⟩, Subtype.ext <| Homeomorph.ext fun z => Subtype.ext ?_⟩
  · rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hx | hx
    · rw [← add_mul_mem_punctures_iff i.isLt hx,
        ← add_mul_mem_punctures_iff i.isLt (norm_apply_lt hfix hx)]
      exact (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ) ∈ punctures (standardPunctures n))
        (hph x)).to_iff.trans (g.2.2 (p x))
    · rw [hfix x hx]
  · rw [innerHom_apply]
    rcases le_total (innerRadius n) ‖(z : ℂ) - innerCentre n i‖ with hz | hz
    · rw [shrink_of_le hs hfix hz, hg z hz]
    · obtain ⟨x, hx⟩ := exists_coord hs hz
      have hx' : p x = z := Subtype.ext hx
      rw [← hx, shrink_add_mul hs, ← hx']
      exact congrArg Subtype.val (hph x)

/-- **Homeomorphisms supported around two neighbouring punctures** are isotopic to powers of their
half twist. -/
theorem exists_mk_eq_zpow_of_support {n : ℕ} (i : Fin (n - 1))
    {g : discHomeoGroup (standardPunctures n)}
    (hg : ∀ z : closedBall (0 : ℂ) 1,
      3 / ((n : ℝ) + 1) ≤ ‖(z : ℂ) - standardMid n i‖ → g.1 z = z) :
    ∃ k : ℤ, (QuotientGroup.mk g : DiscBraidGroup (standardPunctures n)) =
      QuotientGroup.mk (halfTwist n i) ^ k := by
  obtain ⟨h, rfl⟩ := exists_innerHom_eq i hg
  obtain ⟨f, hf, hσ⟩ := exists_braidGroup_hom_surjective 2
  obtain ⟨b, hb⟩ := hf (QuotientGroup.mk h)
  obtain ⟨k, rfl⟩ := PureBraidGroup.exists_zpow_eq_of_two b
  refine ⟨k, ?_⟩
  rw [map_zpow] at hb
  have e : (QuotientGroup.mk h : DiscBraidGroup (standardPunctures 2)) =
      QuotientGroup.mk (halfTwist 2 (0 : Fin 1) ^ k) := by
    rw [← hb, QuotientGroup.mk_zpow]
    exact congrArg (· ^ k) (hσ (0 : Fin 1))
  rw [mk_innerHom_eq i e, map_zpow, innerHom_halfTwist, QuotientGroup.mk_zpow]

end Braid
