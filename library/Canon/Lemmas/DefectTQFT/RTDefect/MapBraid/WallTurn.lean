/-
The walls at the punctures under maps of decorated spheres.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallPieces
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RadialChart
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.TurnedMap
import Canon.Lemmas.Topology.IsotopyTransport

/-!
# Maps of a decorated sphere turn the walls at the punctures

In a radial chart the walls at a puncture are radii of a small disc.  A map of the sphere that is
isotopic to the identity, keeps the labels and carries a puncture to a like one carries small radii
into small radii.  In polar coordinates, followed along the isotopy, it moves all of them by one
number of places.

## Main results

* `DefectTQFT.RTDefect.IsRadialChart.exists_turn`: this number, with the lift to polar coordinates.
* `DefectTQFT.RTDefect.IsRadialChart.eventually_support_eq`: the walls at the image of a puncture.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat
open scoped OnePoint

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} {c : d.sphere.Space ≃ₜ OnePoint ℂ}
  {t : Puncture d.marks → ℤ → ℝ} {ε : ℝ}

namespace IsRadialChart

variable (hc : IsRadialChart h c t ε)

include hc

/-- The radii in polar coordinates. -/
theorem support_eq (q : Puncture d.marks) {x : d.sphere.Space} {w : ℂ}
    (hw : Real.exp w.re ≤ ε) (hx : c x = ((place q + Complex.exp w : ℂ) : OnePoint ℂ)) {m : ℤ}
    (hm : w.im = sideAngle q.1 (t q m)) {u : ℕ}
    (hu : (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u) :
    d.sphere.support x.1 = {(d.marks q.1)[q.2], u} := by
  obtain ⟨⟨hpu, l, hl⟩, -⟩ := isInward_of_getElem? q hu
  have hf : {(d.marks q.1)[q.2], u} ∈ d.sphere.faces := mem_faces.2 (by rw [hl]; rfl)
  have hr : Real.exp w.re ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by linarith [hc.le]⟩
  have hs := support_edgePoint hf hpu hr
  have hy := edgePoint_right hf hpu (Ioo_subset_Icc_self hr)
  have h := hc.radius q m u (edgePoint hf (Real.exp w.re)) hu hs.le (by rwa [hy])
  rw [hy, ← hm, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, ← hx] at h
  rw [← c.injective h, hs]

/-- The angles after some full turns. -/
theorem angle_add (q : Puncture d.marks) (hT : 0 < (d.around q.1 q.2).length) (m k : ℤ) :
    t q (m + k * (d.around q.1 q.2).length) = t q m + k * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h := (hc.angles q hT).add (m + i * (d.around q.1 q.2).length)
    rw [ih] at h
    rw [add_mul, one_mul, ← add_assoc, h]
    push_cast
    ring
  | pred i ih =>
    have h := (hc.angles q hT).add (m + (-i - 1) * (d.around q.1 q.2).length)
    rw [add_assoc, show (-i - 1 : ℤ) * (d.around q.1 q.2).length + (d.around q.1 q.2).length =
      -i * (d.around q.1 q.2).length by ring, ih] at h
    push_cast at h ⊢
    linarith

/-- The points of walls near a puncture are on its radii. -/
theorem exists_angle (q : Puncture d.marks) {x : d.sphere.Space} {w : ℂ}
    (hw : Real.exp w.re ≤ ε) (hx : c x = ((place q + Complex.exp w : ℂ) : OnePoint ℂ))
    (hxr : ∀ l, d.sphere.labelAt x ≠ some ⟨3, l⟩) : ∃ m, w.im = sideAngle q.1 (t q m) := by
  rcases hc.near q x _ hx (by rwa [add_sub_cancel_left, Complex.norm_exp]) hxr with
    hs | ⟨u, hu, hs, hxu⟩
  · have h := OnePoint.coe_injective (hx.symm.trans (hc.isEquatorChart.2.2.1 x q hs))
    simp [Complex.exp_ne_zero] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
  have hT : 0 < (d.around q.1 q.2).length := by omega
  have h := hc.radius q i _ x (by
    rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi])
    hs hxu
  have h := add_left_cancel (OnePoint.coe_injective (hx.symm.trans h))
  have h₀ : x.1 (d.around q.1 q.2)[i] ≠ 0 := fun h₀ => by simp [h₀, Complex.exp_ne_zero] at h
  have h₁ : 0 < x.1 (d.around q.1 q.2)[i] := (x.2.1 _).lt_of_ne' h₀
  rw [← Real.exp_log h₁, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, rfl⟩ := h
  refine ⟨i + (if q.1 then k else -k) * (d.around q.1 q.2).length, ?_⟩
  rw [hc.angle_add q hT, sideAngle, sideAngle]
  split_ifs
  · simp
  · simp
    ring

/-- The walls at a puncture have increasing angles, counted in the right direction. -/
theorem strictMono_angle (q : Puncture d.marks) (hT : 0 < (d.around q.1 q.2).length) (b : Bool) :
    StrictMono (fun m : ℤ => sideAngle b (t q (if b then m else -m))) ∧
      ∀ m : ℤ, sideAngle b (t q (if b then m + (d.around q.1 q.2).length else
        -(m + (d.around q.1 q.2).length))) =
          sideAngle b (t q (if b then m else -m)) + 2 * Real.pi := by
  obtain ⟨h₁, h₂, -⟩ := hc.angles q hT
  cases b
  · refine ⟨fun m n h => ?_, fun m => ?_⟩
    · have := h₁ (neg_lt_neg h)
      simp only [sideAngle]
      simpa using this
    · have := h₂ (-(m + (d.around q.1 q.2).length))
      rw [neg_add_rev, add_comm, add_neg_cancel_left] at this
      simp only [sideAngle, Bool.false_eq_true, if_false, neg_add_rev, this]
      ring
  · exact ⟨h₁, h₂⟩

/-- A map of the decorated sphere that is isotopic to the identity and carries a puncture to a like
one turns all walls there alike. -/
theorem exists_turn {f : d.sphere.Space ≃ₜ d.sphere.Space}
    (hiso : Homeomorph.IsotopicThrough ⊤ 1 f)
    (hf : ∀ x, d.sphere.labelAt (f x) = d.sphere.labelAt x) {q q' : Puncture d.marks}
    (hq : q'.1 = q.1) (hqs : d.strand q'.1 q'.2 = d.strand q.1 q.2)
    (hfq : ∀ x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} →
      d.sphere.support (f x).1 = {(d.marks q'.1)[q'.2]}) :
    ∃ (ρ : ℝ) (Λ : ℂ → ℂ) (r : ℤ),
      IsPolarLift ((c.symm.trans f).trans c) (place q) (place q') ρ Λ ∧
        ∀ w : ℂ, w.re < ρ → Real.exp (Λ w).re ≤ ε ∧ (0 < (d.around q.1 q.2).length →
          ∀ m, w.im = sideAngle q.1 (t q m) → (Λ w).im = sideAngle q.1 (t q' (m + r))) := by
  obtain ⟨x₀, hx₀⟩ := exists_support_eq_mark d q
  set G := (c.symm.trans f).trans c
  have hG : Homeomorph.IsotopicThrough ⊤ 1 G := hiso.transport c
  have hj : G ((place q : ℂ) : OnePoint ℂ) = ((place q' : ℂ) : OnePoint ℂ) := by
    rw [← hc.isEquatorChart.2.2.1 x₀ q hx₀, ← hc.isEquatorChart.2.2.1 _ q' (hfq x₀ hx₀)]
    exact congrArg (fun x => c (f x)) (c.symm_apply_apply x₀)
  have hε : Real.log ε ≤ 0 := Real.log_nonpos hc.pos.le (by linarith [hc.le])
  obtain ⟨ρ, hρ, Λ, hΛ, hΛε⟩ := exists_isPolarLift hG hj hε
  have hexp {w : ℂ} (hw : w.re < ρ) : Real.exp (Λ w).re ≤ ε :=
    ((Real.lt_log_iff_exp_lt hc.pos).1 (hΛε w hw)).le
  by_cases hT : 0 < (d.around q.1 q.2).length
  swap
  · exact ⟨ρ, Λ, 0, hΛ, fun w hw => ⟨hexp hw, fun h => (hT h).elim⟩⟩
  have hlen : (d.around q'.1 q'.2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture q'.1 q'.2).label_ends.length_eq, hqs,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  obtain ⟨hφ, hφT⟩ := hc.strictMono_angle q hT q.1
  obtain ⟨hφ', hφT'⟩ := hc.strictMono_angle q' (hlen ▸ hT) q.1
  rw [hlen] at hφT'
  -- the points of walls are on the radii
  have key (p : Puncture d.marks) (hp : p.1 = q.1) (hT : 0 < (d.around p.1 p.2).length)
      {y : d.sphere.Space} {v : ℂ} (hv : Real.exp v.re ≤ ε)
      (hy : c y = ((place p + Complex.exp v : ℂ) : OnePoint ℂ)) :
      v.im ∈ range (fun m : ℤ => sideAngle q.1 (t p (if q.1 then m else -m))) ↔
        ∀ l, d.sphere.labelAt y ≠ some ⟨3, l⟩ := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨m, hm⟩
      dsimp only at hm
      generalize (if q.1 then m else -m) = n at hm
      have hn : (n % (d.around p.1 p.2).length).toNat < (d.around p.1 p.2).length := by
        have h₁ := Int.emod_nonneg n (by omega : ((d.around p.1 p.2).length : ℤ) ≠ 0)
        have h₂ := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < (d.around p.1 p.2).length)
        omega
      have hu := List.getElem?_eq_getElem hn
      have hs := hc.support_eq p hv hy (m := n) (by rw [hp, hm]) hu
      obtain ⟨⟨-, w, hw⟩, -⟩ := isInward_of_getElem? p hu
      exact labelAt_ne (by rw [labelAt, hs, hw]) (by decide)
    · obtain ⟨m, hm⟩ := hc.exists_angle p hv hy h
      refine ⟨if q.1 then m else -m, ?_⟩
      rw [hm, hp]
      simp only
      split_ifs <;> simp
  obtain ⟨r, hr⟩ := Homeomorph.exists_turn hΛ.continuous hΛ.add_two_pi hφ hφ' hφT hφT'
    (ρ := ρ - 1) fun w hw => by
      replace hw : w.re < ρ := by linarith
      have hx := c.apply_symm_apply ((place q + Complex.exp w : ℂ) : OnePoint ℂ)
      rw [key q rfl hT ((Real.lt_log_iff_exp_lt hc.pos).1 (hw.trans_le hρ)).le hx,
        key q' hq (hlen ▸ hT) (y := f (c.symm _)) (hexp hw) (hΛ.apply_eq w hw)]
      exact forall_congr' fun l => not_congr (by rw [hf])
  refine ⟨ρ - 1, Λ, if q.1 then r else -r, hΛ.mono (by linarith), fun w hw =>
    ⟨hexp (by linarith), fun _ m hm => ?_⟩⟩
  rw [hr w (if q.1 then m else -m) hw.le (by rw [hm]; split_ifs <;> simp)]
  split_ifs
  · rfl
  · rw [neg_add, neg_neg]

/-- The points of walls near a puncture in polar coordinates. -/
theorem eventually_polar (q : Puncture d.marks) (σ : ℝ) {x₀ : d.sphere.Space}
    (hx₀ : d.sphere.support x₀.1 = {(d.marks q.1)[q.2]}) :
    ∀ᶠ x in 𝓝 x₀, ∀ (m : ℤ) u,
      (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u →
        d.sphere.support x.1 = {(d.marks q.1)[q.2], u} → ∃ w : ℂ, w.re < σ ∧
          w.im = sideAngle q.1 (t q m) ∧ c x = ((place q + Complex.exp w : ℂ) : OnePoint ℂ) := by
  have hv : x₀.1 (d.marks q.1)[q.2] = 1 := by
    simpa using sum_eq_one d.sphere x₀ (subset_vertexFinset (hx₀ ▸ x₀.2.2.2.1)) hx₀.le
  have hnear : ∀ᶠ x in 𝓝 x₀, 1 - x.1 (d.marks q.1)[q.2] < min ε (Real.exp σ) := by
    refine (isOpen_lt (continuous_const.sub ((continuous_apply _).comp continuous_subtype_val))
      continuous_const).mem_nhds ?_
    change 1 - x₀.1 (d.marks q.1)[q.2] < _
    rw [hv, sub_self]
    exact lt_min hc.pos (Real.exp_pos σ)
  filter_upwards [hnear] with x hx m u hu hs
  obtain ⟨⟨hpu, l, hl⟩, -⟩ := isInward_of_getElem? q hu
  have h₁ := sum_eq_one d.sphere x (subset_vertexFinset (hs ▸ x.2.2.2.1)) hs.le
  rw [Finset.sum_pair hpu, ← eq_sub_iff_add_eq'] at h₁
  rw [← h₁, lt_min_iff] at hx
  have h₀ : 0 < x.1 u := (x.2.1 u).lt_of_ne' ((ne_zero_iff_mem_support x u).2 (by simp [hs]))
  refine ⟨Real.log (x.1 u) + sideAngle q.1 (t q m) * Complex.I,
    by simpa using (Real.log_lt_iff_lt_exp h₀).2 hx.2, by simp, ?_⟩
  rw [hc.radius q m u x hu hs.le hx.1.le, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h₀]

/-- The walls at the image of a puncture. -/
theorem eventually_support_eq {f : d.sphere.Space ≃ₜ d.sphere.Space} {q q' : Puncture d.marks}
    (hq : q'.1 = q.1) (hqs : d.strand q'.1 q'.2 = d.strand q.1 q.2) {ρ : ℝ} {Λ : ℂ → ℂ} {r : ℤ}
    (hΛ : IsPolarLift ((c.symm.trans f).trans c) (place q) (place q') ρ Λ)
    (hr : ∀ w : ℂ, w.re < ρ → Real.exp (Λ w).re ≤ ε ∧ (0 < (d.around q.1 q.2).length →
      ∀ m, w.im = sideAngle q.1 (t q m) → (Λ w).im = sideAngle q.1 (t q' (m + r))))
    {x₀ : d.sphere.Space} (hx₀ : d.sphere.support x₀.1 = {(d.marks q.1)[q.2]}) :
    ∀ᶠ x in 𝓝 x₀, ∀ (m : ℤ) u,
      (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u →
        d.sphere.support x.1 = {(d.marks q.1)[q.2], u} →
          ∃ u', (d.around q'.1 q'.2)[((m + r) % (d.around q.1 q.2).length).toNat]? = some u' ∧
            d.sphere.support (f x).1 = {(d.marks q'.1)[q'.2], u'} := by
  filter_upwards [hc.eventually_polar q ρ hx₀] with x hx m u hu hs
  obtain ⟨w, hwr, hwm, hcx⟩ := hx m u hu hs
  obtain ⟨hε, hm⟩ := hr w hwr
  have hT : 0 < (d.around q.1 q.2).length := by
    have := (List.getElem?_eq_some_iff.1 hu).1
    omega
  have hlen : (d.around q'.1 q'.2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture q'.1 q'.2).label_ends.length_eq, hqs,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  have hn : ((m + r) % (d.around q.1 q.2).length).toNat < (d.around q'.1 q'.2).length := by
    have h₁ := Int.emod_nonneg (m + r) (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos (m + r) (by omega : (0 : ℤ) < (d.around q.1 q.2).length)
    omega
  have hfx := hΛ.apply_eq w hwr
  rw [← hcx] at hfx
  refine ⟨_, List.getElem?_eq_getElem hn, hc.support_eq q' hε ?_ (m := m + r) ?_ ?_⟩
  · rw [← hfx]
    exact (congrArg (fun x => c (f x)) (c.symm_apply_apply x)).symm
  · rw [hq]
    exact hm hT m hwm
  · rw [hlen]
    exact List.getElem?_eq_getElem hn

end IsRadialChart

end DefectTQFT.RTDefect
