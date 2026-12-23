import Canon.Lemmas.Checks.Surface.SideReparam
import Canon.Lemmas.Checks.Surface.TriangleSign
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# Triangles with their sides on given arcs

A closed triangle mapped to an oriented surface so that its open sides run along given arcs can be
parametrised anew so that it preserves the orientation and runs along the arcs with their own
parameters, forwards or backwards.  Two such triangles on the same side of an arc overlap.

* `Checks.PositiveTriangle.exists_isPositive`: the new parametrisation.
* `Checks.PositiveTriangle.IsPositive.false_of_same`: different triangles run along an arc in
  opposite directions.
-/

open Filter Set Topology Surface Checks.MapSign Checks.TriangleSign
open scoped Manifold

noncomputable section

namespace Checks.PositiveTriangle

/-- The closed side `k` of the closed triangle, from the vertex `k` to the vertex `k + 1`. -/
def closedSide (k : Fin 3) : C(unitInterval, stdSimplex ℝ (Fin 3)) where
  toFun t := ⟨sideAt k t, by
    refine ⟨fun i => ?_, ?_⟩
    · unfold sideAt
      split_ifs
      exacts [le_rfl, t.2.1, sub_nonneg.2 t.2.2]
    · rw [Fin.sum_univ_three]
      fin_cases k <;> simp [sideAt]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    unfold sideAt
    split_ifs <;> fun_prop

/-- A parameter, read forwards or backwards. -/
def turn (b : Bool) (t : unitInterval) : unitInterval := cond b t (unitInterval.symm t)

variable {K E : Type*} [TopologicalSpace K]

/-- Two parametrisations of an open arc differ by an increasing change of parameter, forwards or
backwards. -/
theorem exists_turn [T2Space K] {a b : C(unitInterval, K)} (ha : InjOn a (Ioo 0 1))
    (hb : InjOn b (Ioo 0 1)) (hab : a '' Ioo 0 1 = b '' Ioo 0 1) (h0 : a 0 ∉ a '' Ioo 0 1)
    (h1 : a 1 ∉ a '' Ioo 0 1) :
    ∃ (σ : unitInterval ≃o unitInterval) (c : Bool), ∀ t ∈ Ioo (0 : unitInterval) 1,
      a (σ t) = b (turn c t) := by
  have key : ∀ c : C(unitInterval, K),
      (IccExtend zero_le_one c : ℝ → K) '' Ioo 0 1 = c '' Ioo 0 1 := by
    intro c
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht, (IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, IccExtend_val _ _ t⟩
  have kinj : ∀ c : C(unitInterval, K), InjOn c (Ioo 0 1) →
      InjOn (IccExtend zero_le_one c : ℝ → K) (Ioo 0 1) := by
    intro c hc s hs t ht hst
    rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs),
      IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)] at hst
    exact congrArg Subtype.val (hc (x₁ := ⟨s, _⟩) (x₂ := ⟨t, _⟩) hs ht hst)
  have kcont : ∀ c : C(unitInterval, K), Continuous (IccExtend zero_le_one c : ℝ → K) := fun c =>
    c.continuous.Icc_extend'
  obtain ⟨σ, h | h⟩ := SideReparam.exists_orderIso (a := IccExtend zero_le_one a)
    (b := IccExtend zero_le_one b) (kcont a).continuousOn (kcont b).continuousOn (kinj a ha)
    (kinj b hb) (by rw [key, key, hab]) (by rw [key, IccExtend_left]; exact h0)
    (by rw [key, IccExtend_right]; exact h1)
  · refine ⟨σ, true, fun t ht => ?_⟩
    have := h t ht
    rwa [IccExtend_val, IccExtend_val] at this
  · refine ⟨σ, false, fun t ht => ?_⟩
    have := h t ht
    rw [IccExtend_val] at this
    rw [this]
    exact IccExtend_val _ _ (unitInterval.symm t)

/-- The sides of a closed triangle that run along given arcs get the parameters of these arcs,
forwards or backwards. -/
theorem exists_reparam [T2Space K] {γ : E → C(unitInterval, K)} (hγ : ∀ e, InjOn (γ e) (Ioo 0 1))
    {φ : C(stdSimplex ℝ (Fin 3), K)} {side : Fin 3 → E}
    (hφ : ∀ k, InjOn (φ.comp (closedSide k)) (Ioo 0 1))
    (himg : ∀ k, φ.comp (closedSide k) '' Ioo 0 1 = γ (side k) '' Ioo 0 1)
    (h0 : ∀ k, φ (closedSide k 0) ∉ γ (side k) '' Ioo 0 1)
    (h1 : ∀ k, φ (closedSide k 1) ∉ γ (side k) '' Ioo 0 1) :
    ∃ (θ : idealTriangle ≃ₜ idealTriangle) (b : Fin 3 → Bool),
      (∀ x : idealTriangle, (∀ i, 0 < (θ x : Fin 3 → ℝ) i) ↔ ∀ i, 0 < (x : Fin 3 → ℝ) i) ∧
      ∀ k (t : unitInterval) (x : idealTriangle), (x : Fin 3 → ℝ) = sideAt k t →
        φ (toSimplex (θ x)) = γ (side k) (turn (b k) t) := by
  choose σ b hσ using fun k => exists_turn (hφ k) (hγ (side k)) (himg k)
    (by rw [himg]; exact h0 k) (by rw [himg]; exact h1 k)
  obtain ⟨θ, hθ, hpos⟩ := SideReparam.exists_homeomorph σ
  refine ⟨θ, b, hpos, fun k t x hx => ?_⟩
  have ht : t ∈ Ioo (0 : unitInterval) 1 := by
    have h := idealTriangle_pos_of_side (k := k) x.2 (by rw [hx, sideAt_add_two])
    have h' := idealTriangle_lt_one x.2 (k + 1)
    rw [hx, sideAt_add_one] at h h'
    exact ⟨h.2, h'⟩
  rw [← hσ k t ht]
  exact congrArg φ (Subtype.ext (hθ k t x hx))

/-- The reflection reads the sides backwards. -/
theorem mirror_side {k : Fin 3} {t : unitInterval} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) = sideAt k t) :
    (IdealTriangulation.mirror x : Fin 3 → ℝ) = sideAt (-k) (unitInterval.symm t) := by
  have e1 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 2) = k + 2 := by decide
  have e2 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k) = k + 1 := by decide
  have e3 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 1) = k := by decide
  refine fin3_ext_cyclic (-k) ?_ ?_ ?_ <;> rw [IdealTriangulation.mirror_apply, hx]
  · rw [e2, sideAt_add_one, sideAt_self]
    simp
  · rw [e3, sideAt_self, sideAt_add_one]
    simp
  · rw [e1, sideAt_add_two, sideAt_add_two]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M} {γ : E → C(unitInterval, M)}

/-- A map of the ideal triangle into an oriented surface that preserves the orientation, is
injective on the open triangle, keeps it off the given arcs, and runs on the side `k` along the arc
`side k` with its parameter, forwards or backwards. -/
structure IsPositive (o : Manifold.Orientation I M) (γ : E → C(unitInterval, M))
    (χ : idealTriangle → M) (side : Fin 3 → E) (b : Fin 3 → Bool) : Prop where
  continuous : Continuous χ
  injOn : InjOn χ {x | ∀ i, 0 < (x : Fin 3 → ℝ) i}
  sign : triSign o χ = 1
  off : ∀ x : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) → ∀ e, χ x ∉ γ e '' Ioo 0 1
  side : ∀ k (t : unitInterval) (x : idealTriangle), (x : Fin 3 → ℝ) = sideAt k t →
    χ x = γ (side k) (turn (b k) t)

/-- **The new parametrisation.** -/
theorem exists_isPositive [T2Space M] (o : Manifold.Orientation I M)
    (hγ : ∀ e, InjOn (γ e) (Ioo 0 1))
    {φ : C(stdSimplex ℝ (Fin 3), M)} (hφi : InjOn φ {x | ∀ i, 0 < x i})
    (hoff : ∀ x : stdSimplex ℝ (Fin 3), (∀ i, 0 < x i) → ∀ e, φ x ∉ γ e '' Ioo 0 1)
    {side : Fin 3 → E} (hφ : ∀ k, InjOn (φ.comp (closedSide k)) (Ioo 0 1))
    (himg : ∀ k, φ.comp (closedSide k) '' Ioo 0 1 = γ (side k) '' Ioo 0 1)
    (h0 : ∀ k, φ (closedSide k 0) ∉ γ (side k) '' Ioo 0 1)
    (h1 : ∀ k, φ (closedSide k 1) ∉ γ (side k) '' Ioo 0 1) :
    ∃ (θ : idealTriangle ≃ₜ idealTriangle) (side' : Fin 3 → E) (b : Fin 3 → Bool),
      (∀ x : idealTriangle, (∀ i, 0 < (θ x : Fin 3 → ℝ) i) ↔ ∀ i, 0 < (x : Fin 3 → ℝ) i) ∧
      IsPositive o γ (fun x => φ (toSimplex (θ x))) side' b := by
  obtain ⟨θ, b, hpos, hθ⟩ := exists_reparam hγ hφ himg h0 h1
  have hc : Continuous fun x => φ (toSimplex (θ x)) :=
    φ.continuous.comp (continuous_toSimplex.comp θ.continuous)
  have hi : InjOn (fun x => φ (toSimplex (θ x))) {x | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
    intro x hx y hy hxy
    have := hφi (x₁ := toSimplex (θ x)) (x₂ := toSimplex (θ y)) ((hpos x).2 hx) ((hpos y).2 hy) hxy
    exact θ.injective (Subtype.ext
      (congrArg (fun z : stdSimplex ℝ (Fin 3) => (z : Fin 3 → ℝ)) this))
  rcases mapSign_eq_one_or o (fun v => φ (toSimplex (θ (pt 0 v)))) ⟨1 / 4, 1 / 4⟩ with h | h
  · exact ⟨θ, side, b, hpos, hc, hi, h, fun x hx => hoff _ ((hpos x).2 hx), hθ⟩
  · have hm : ∀ x : idealTriangle, (∀ i, 0 < (IdealTriangulation.mirror x : Fin 3 → ℝ) i) ↔
        ∀ i, 0 < (x : Fin 3 → ℝ) i := fun x => by
      simp only [IdealTriangulation.mirror_apply]
      exact (Equiv.swap (0 : Fin 3) 1).forall_congr_right (q := fun i => 0 < (x : Fin 3 → ℝ) i)
    refine ⟨IdealTriangulation.mirror.trans θ, fun k => side (-k), fun k => !b (-k),
      fun x => (hpos _).trans (hm x), hc.comp IdealTriangulation.mirror.continuous, ?_, ?_,
      fun x hx => hoff _ ((hpos _).2 ((hm x).2 hx)), fun k t x hx => ?_⟩
    · exact hi.comp IdealTriangulation.mirror.injective.injOn fun x hx => (hm x).2 hx
    · have := triSign_mirror (o := o) hc hi
      rw [show triSign o (fun x => φ (toSimplex (θ x))) = -1 from h, neg_neg] at this
      exact this
    · have := hθ (-k) _ _ (mirror_side hx)
      refine Eq.trans this ?_
      cases b (-k) <;> simp [turn]

/-- A point of the triangle near the middle of a side is on the side or in the open triangle. -/
theorem pt_real {k : Fin 3} {v : ℂ} (hv : v ∈ disc) (h0 : v.im = 0) :
    ∃ t ∈ Ioo (0 : unitInterval) 1, (t : ℝ) = v.re ∧ (pt k v : Fin 3 → ℝ) = sideAt k t := by
  obtain ⟨h1, h2, h3⟩ := mem_halfOpen_of_disc hv h0.ge
  refine ⟨⟨v.re, h1.le, by linarith⟩, ⟨h1, ?_⟩, rfl, ?_⟩
  · show v.re < 1
    linarith
  · rw [coe_pt k ⟨h1, h2, h3⟩]
    refine fin3_ext_cyclic k ?_ ?_ ?_
    · rw [coords_self, sideAt_self]
      exact (congrArg (1 - v.re - ·) h0).trans (sub_zero _)
    · rw [coords_add_one, sideAt_add_one]
    · rw [coords_add_two, sideAt_add_two, h0]

/-- Two different sides of a triangle follow each other. -/
theorem three : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ k = l + 1 := by decide

/-- Inner parameters stay inner parameters. -/
theorem turn_mem {b : Bool} {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    turn b t ∈ Ioo (0 : unitInterval) 1 := by
  have h0 : (0 : ℝ) < t := ht.1
  have h1 : (t : ℝ) < 1 := ht.2
  cases b
  · refine ⟨?_, ?_⟩
    · show (0 : ℝ) < 1 - t
      linarith
    · show 1 - (t : ℝ) < 1
      linarith
  · exact ht

/-- Reading a parameter backwards is injective. -/
theorem turn_injective (b : Bool) : Function.Injective (turn b) := by
  cases b
  · exact unitInterval.symm_bijective.injective
  · exact Function.injective_id

namespace IsPositive

variable {χ ψ : idealTriangle → M} {side side' : Fin 3 → E} {b b' : Fin 3 → Bool}

omit [BoundarylessManifold I M] in
/-- A positive triangle is injective near the middle of a side. -/
theorem injOn_disc (h : IsPositive o γ χ side b) (hγ : ∀ e, InjOn (γ e) (Ioo 0 1)) (k : Fin 3) :
    InjOn (fun v => χ (pt k v)) (disc ∩ {v | 0 ≤ v.im}) := by
  have hmix : ∀ v ∈ disc, v.im = 0 → ∀ w ∈ disc, 0 < w.im → χ (pt k v) ≠ χ (pt k w) := by
    intro v hv h0 w hw hw0 e
    obtain ⟨t, ht, -, hx⟩ := pt_real (k := k) hv h0
    refine h.off (pt k w) (pt_pos k ?_) (side k) ⟨_, turn_mem ht, (h.side k t _ hx).symm.trans e⟩
    have := mem_halfOpen_of_disc hw hw0.le
    exact ⟨this.1, hw0, this.2.2⟩
  rintro v ⟨hv, hv0⟩ w ⟨hw, hw0⟩ e
  rcases (show 0 ≤ v.im from hv0).eq_or_lt with a | a <;>
    rcases (show 0 ≤ w.im from hw0).eq_or_lt with c | c
  · obtain ⟨s, hs, hsv, hx⟩ := pt_real (k := k) hv a.symm
    obtain ⟨t, ht, htw, hy⟩ := pt_real (k := k) hw c.symm
    have := hγ _ (turn_mem hs) (turn_mem ht)
      ((h.side k s _ hx).symm.trans (e.trans (h.side k t _ hy)))
    rw [turn_injective _ this] at hsv
    exact Complex.ext (hsv.symm.trans htw) (a.symm.trans c)
  · exact absurd e (hmix v hv a.symm w hw c)
  · exact absurd e.symm (hmix w hw c.symm v hv a)
  · have hv' := mem_halfOpen_of_disc hv a.le
    have hw' := mem_halfOpen_of_disc hw c.le
    exact injOn_comp_pt h.injOn k ⟨hv'.1, a, hv'.2.2⟩ ⟨hw'.1, c, hw'.2.2⟩ e

/-- **Triangles along an arc run in opposite directions.**  Two positive triangles that have no
common points off the arcs, or one such triangle with two of its sides, do not run along one arc in
the same direction. -/
theorem false_of_same (hχ : IsPositive o γ χ side b) (hψ : IsPositive o γ ψ side' b')
    (hγ : ∀ e, InjOn (γ e) (Ioo 0 1)) {k l : Fin 3} (he : side k = side' l) (hb : b k = b' l)
    (hne : ∀ x y : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) → (∀ i, 0 < (y : Fin 3 → ℝ) i) →
      χ x = ψ y → x = y ∧ k ≠ l) : False := by
  have h := triSign_eq_neg (o := o) hχ.continuous hψ.continuous hχ.injOn hψ.injOn (k := k) (l := l)
    (fun v hv h0 => by
      obtain ⟨t, ht, htv, hx⟩ := pt_real (k := k) hv h0
      obtain ⟨s, hs, hsv, hy⟩ := pt_real (k := l) hv h0
      obtain rfl : s = t := Subtype.ext (hsv.trans htv.symm)
      rw [hχ.side k s _ hx, hψ.side l s _ hy, he, hb])
    (hχ.injOn_disc hγ k) (hψ.injOn_disc hγ l) (fun v hv hv0 w hw hw0 e => by
      have hw' := mem_halfOpen_of_disc hw hw0.le
      have hwp := pt_pos l (v := w) ⟨hw'.1, hw0, hw'.2.2⟩
      rcases hv0.eq_or_lt with a | a
      · obtain ⟨t, ht, -, hx⟩ := pt_real (k := k) hv a.symm
        exact hψ.off _ hwp _ ⟨_, turn_mem ht, (hχ.side k t _ hx).symm.trans e⟩
      · have hv' := mem_halfOpen_of_disc hv a.le
        obtain ⟨hp, hkl⟩ := hne _ _ (pt_pos k (v := v) ⟨hv'.1, a, hv'.2.2⟩) hwp e
        have hc := congrArg (Subtype.val : idealTriangle → Fin 3 → ℝ) hp
        rw [coe_pt k hv', coe_pt l hw'] at hc
        obtain ⟨v1, v2⟩ := abs_lt_of_mem_disc hv
        obtain ⟨w1, w2⟩ := abs_lt_of_mem_disc hw
        rw [abs_lt] at v1 v2 w1 w2
        have hcase : l = k + 1 ∨ k = l + 1 := three k l hkl
        rcases hcase with rfl | rfl
        · have := congrFun hc (k + 1 + 1)
          rw [coords_add_one, show k + 1 + 1 = k + 2 by fin_cases k <;> rfl, coords_add_two] at this
          linarith
        · have := congrFun hc (l + 1 + 1)
          rw [coords_add_one, show l + 1 + 1 = l + 2 by fin_cases l <;> rfl, coords_add_two] at this
          linarith)
  rw [hχ.sign, hψ.sign] at h
  norm_num at h

end IsPositive

end Checks.PositiveTriangle

end
