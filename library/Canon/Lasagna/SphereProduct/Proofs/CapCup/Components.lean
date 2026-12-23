/-
The cobordisms that cap a pair off and bear it anew commute over different components.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Levels
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Folds
import Canon.Lemmas.StatementNotions.CapCup.Map
import Canon.Lemmas.StatementNotions.StrandPermutation.ExactlyOne
import Canon.Models.StatementNotions.CapCup

/-!
# Cup after cap over different components

The cobordisms `⌣ ∘ ⌢` of the last pairs of parallels of two different components commute.

## Main results

* `StatementNotions.mem_capCup_iff`: the cobordism stands still over the other components and near
  the spheres.
* `StatementNotions.IsCapCupMap.comm`: the maps commute.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna Lasagna.Shape

noncomputable section

namespace StatementNotions

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- Low sines along a half turn are taken near its ends. -/
theorem le_or_le_of_sin_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : Real.sin (Real.pi * s) ≤ 1 / 2) :
    s ≤ 1 / 4 ∨ 3 / 4 ≤ s := by
  by_contra! h'
  have := two_mul_le_sin (η := min s (1 - s)) (le_min hs.1 (by linarith [hs.2])) (u := s)
    ⟨min_le_left _ _, by linarith [min_le_right s (1 - s)]⟩
  have : 1 / 4 < min s (1 - s) := lt_min h'.1 (by linarith [h'.2])
  linarith

/-- Near its ends the arc stands still at the places of the pair. -/
theorem pairArc_rest {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s ≤ 1 / 4 → pairArc k i s = (Strand.newPos k i).point ∧ deriv (pairArc k i) s = 0 ∧
      0 < (Strand.newPos k i).direction * Real.cos (Real.pi * s)) ∧
    (3 / 4 ≤ s → pairArc k i s = (Strand.newNeg k i).point ∧ deriv (pairArc k i) s = 0 ∧
      0 < (Strand.newNeg k i).direction * Real.cos (Real.pi * s)) := by
  constructor <;> intro hs'
  · have e : ∀ u < (1 / 3 : ℝ), pairArc k i u = pairArc k i 0 := fun u hu => by
      rw [pairArc, pairArc, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by norm_num)]
    refine ⟨(e s (by linarith)).trans (pairArc_ends k i).1, ?_, ?_⟩
    · have : pairArc k i =ᶠ[nhds s] fun _ => pairArc k i 0 := by
        filter_upwards [Iio_mem_nhds (show s < 1 / 3 by linarith)] with u hu using e u hu
      rw [this.deriv_eq, deriv_const]
    · rw [(Strand.direction_new k i).1, one_mul]
      exact Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos]⟩
  · have e : ∀ u, (2 / 3 : ℝ) < u → pairArc k i u = pairArc k i 1 := fun u hu => by
      rw [pairArc, pairArc, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by norm_num)]
    refine ⟨(e s (by linarith)).trans (pairArc_ends k i).2, ?_, ?_⟩
    · have : pairArc k i =ᶠ[nhds s] fun _ => pairArc k i 1 := by
        filter_upwards [Ioi_mem_nhds (show 2 / 3 < s by linarith)] with u hu using e u hu
      rw [this.deriv_eq, deriv_const]
    · rw [(Strand.direction_new k i).2, neg_one_mul]
      exact neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, hs.2]))

/-- Every low sine is taken at either place of the pair. -/
theorem exists_sin_eq {a : Strand (addPair k i)}
    (ha : a = Strand.newPos k i ∨ a = Strand.newNeg k i) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    ∃ s ∈ Icc (0 : ℝ) 1, Real.sin (Real.pi * s) = y ∧
      pairArc k i s = a.point ∧ deriv (pairArc k i) s = 0 ∧
        0 < a.direction * Real.cos (Real.pi * s) := by
  set u := Real.arcsin y / Real.pi with hu
  have hpu : Real.pi * u = Real.arcsin y := by rw [hu]; field_simp
  have hs : Real.sin (Real.pi * u) = y := by
    rw [hpu, Real.sin_arcsin (by linarith [hy.1]) (by linarith [hy.2])]
  have hu0 : 0 ≤ u := div_nonneg (Real.arcsin_nonneg.2 hy.1) Real.pi_pos.le
  have hu2 : u ≤ 1 / 2 := by
    have := Real.arcsin_le_pi_div_two y
    rw [← hpu] at this
    nlinarith [Real.pi_pos]
  have hu4 : u ≤ 1 / 4 := (le_or_le_of_sin_le ⟨hu0, by linarith⟩ (hs.trans_le hy.2)).resolve_right
    fun h => by linarith
  rcases ha with rfl | rfl
  · exact ⟨u, ⟨hu0, by linarith⟩, hs, (pairArc_rest k i ⟨hu0, by linarith⟩).1 hu4⟩
  · refine ⟨1 - u, ⟨by linarith, by linarith⟩, ?_,
      (pairArc_rest k i ⟨by linarith, by linarith⟩).2 (by linarith)⟩
    rw [mul_sub, mul_one, Real.sin_pi_sub, hs]

/-- **The cobordism stands still** over the other components and near the spheres. -/
theorem mem_capCup_iff {l : Fin m} {p v : ℝ × ℂ} (h : l ≠ i ∨ p.1 ≤ 9 / 16 ∨ 7 / 8 ≤ p.1) :
    (l, p, v) ∈ ofCurves (capCupComp k i) (capCupCurve k i) ↔
      (l, p, v) ∈ uprights (addPair k i) := by
  -- the two annuli near their ends
  have arc : ∀ s ∈ Icc (0 : ℝ) 1, Real.sin (Real.pi * s) ≤ 1 / 2 → ∃ a : Strand (addPair k i),
      a.1 = i ∧ pairArc k i s = a.point ∧ deriv (pairArc k i) s = 0 ∧
        0 < a.direction * Real.cos (Real.pi * s) := fun s hs h => by
    rcases le_or_le_of_sin_le hs h with h' | h'
    exacts [⟨_, rfl, (pairArc_rest k i hs).1 h'⟩, ⟨_, rfl, (pairArc_rest k i hs).2 h'⟩]
  constructor
  · rintro ⟨α, u, hu, x, hx, e⟩
    rw [(hasDerivAt_capCupCurve k i α u).deriv] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    refine ⟨capCupCurve_mem_Icc k i α hu, ?_⟩
    rcases α with a | _ | _
    · refine ⟨smul_zero _, Strand.old i a, (Strand.old_spec k i a).1,
        (Strand.old_spec k i a).2.1.symm, ?_⟩
      rw [(Strand.old_spec k i a).2.2]
      simp only [Prod.smul_fst, smul_eq_mul]
      rcases a.direction_eq with h | h <;> rw [h] <;> linarith
    · have h' := h.resolve_left fun h => h rfl
      simp only [capCupCurve, cappedRadius] at h'
      have h1 := Real.sin_le_one (Real.pi * u)
      obtain ⟨a, ha, h2, h3, h4⟩ := arc u hu (by rcases h' with h' | h' <;> linarith)
      refine ⟨by simp [h3], a, ha, h2, ?_⟩
      have : a.direction * (x * (Real.pi * Real.cos (Real.pi * u) / 8)) =
        x * Real.pi / 8 * (a.direction * Real.cos (Real.pi * u)) := by ring
      exact this ▸ mul_pos (by positivity) h4
    · have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h' := h.resolve_left fun h => h rfl
      simp only [capCupCurve, bornRadius] at h'
      have h1 := Real.sin_le_one (Real.pi * (1 - u))
      obtain ⟨a, ha, h2, h3, h4⟩ := arc _ hu' (by rcases h' with h' | h' <;> linarith)
      refine ⟨by simp [h3], a, ha, h2, ?_⟩
      have : a.direction * (x * (Real.pi * Real.cos (Real.pi * (1 - u)) / 4)) =
        x * Real.pi / 4 * (a.direction * Real.cos (Real.pi * (1 - u))) := by ring
      exact this ▸ mul_pos (by positivity) h4
  · rintro ⟨hp, hv, a, rfl, hpa, hd⟩
    obtain ⟨p, z⟩ := p
    obtain ⟨v, w⟩ := v
    simp only at hp hv hpa hd h
    subst hv hpa
    rcases Strand.old_or_new k i a with ⟨b, rfl⟩ | ha
    · obtain ⟨u, hu, e⟩ := exists_shellRadius_eq b hp
      rw [(Strand.old_spec k i b).2.2] at hd
      refine ⟨.inl b, u, hu, 2 * (b.direction * v), by linarith, ?_⟩
      rw [(hasDerivAt_capCupCurve k i _ u).deriv, (Strand.old_spec k i b).2.1]
      refine Prod.ext (Strand.old_spec k i b).1 (Prod.ext (Prod.ext e.symm rfl) (Prod.ext ?_ ?_))
      · simp only [Prod.smul_fst, smul_eq_mul]
        rcases b.direction_eq with h | h <;> rw [h] <;> ring
      · simp
    · have hi : a.1 = i := by rcases ha with rfl | rfl <;> rfl
      have hx : ∀ y, 0 < a.direction * y → 0 < v / y := fun y hy => by
        have : v / y = (a.direction * v) / (a.direction * y) := by
          rw [mul_div_mul_left _ _ a.direction_ne_zero]
        exact this ▸ div_pos hd hy
      have hne : ∀ y, 0 < a.direction * y → y ≠ 0 := fun y hy e => by simp [e] at hy
      rcases h.resolve_left fun h => h hi with h' | h'
      · obtain ⟨s, hs, e1, e2, e3, e4⟩ := exists_sin_eq k i ha (y := 8 * (p - 1 / 2))
          ⟨by linarith [hp.1], by linarith⟩
        have h0 : 0 < a.direction * (Real.pi * Real.cos (Real.pi * s) / 8) := by
          have : a.direction * (Real.pi * Real.cos (Real.pi * s) / 8) =
            Real.pi / 8 * (a.direction * Real.cos (Real.pi * s)) := by ring
          exact this ▸ mul_pos (by positivity) e4
        refine ⟨.inr false, s, hs, _, hx _ h0, ?_⟩
        rw [(hasDerivAt_capCupCurve k i _ s).deriv]
        refine Prod.ext hi (Prod.ext (Prod.ext ?_ e2.symm) (Prod.ext ?_ ?_))
        · simp only [capCupCurve, cappedRadius, e1]
          ring
        · simp only [Prod.smul_fst, smul_eq_mul]
          rw [div_mul_cancel₀ _ (hne _ h0)]
        · simp [e3]
      · obtain ⟨s, hs, e1, e2, e3, e4⟩ := exists_sin_eq k i ha (y := 4 * (1 - p))
          ⟨by linarith [hp.2], by linarith⟩
        have h0 : 0 < a.direction * (Real.pi * Real.cos (Real.pi * s) / 4) := by
          have : a.direction * (Real.pi * Real.cos (Real.pi * s) / 4) =
            Real.pi / 4 * (a.direction * Real.cos (Real.pi * s)) := by ring
          exact this ▸ mul_pos (by positivity) e4
        refine ⟨.inr true, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, _, hx _ h0, ?_⟩
        rw [(hasDerivAt_capCupCurve k i _ _).deriv]
        simp only [capCupCurve, sub_sub_cancel]
        refine Prod.ext hi (Prod.ext (Prod.ext ?_ e2.symm) (Prod.ext ?_ ?_))
        · simp only [bornRadius, e1]
          ring
        · simp only [Prod.smul_fst, smul_eq_mul]
          rw [div_mul_cancel₀ _ (hne _ h0)]
        · simp [e3]

variable {k i} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {R : Type w}
  [CommRing R] {N : ℕ} {A : Theory.{v} R N} {c : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The maps of the cobordism are those of the diagram of its curves. -/
theorem IsCapCupMap.exists_hasShape {f : ∀ d, Module.End R (A.space (cable T c) d)}
    (h : IsCapCupMap A T i f) : ∃ (k : (Fin m → ℕ) × (Fin m → ℕ))
      (D : Diagram (fun _ : Unit => cable T c) (cable T c)), addPair k i = c ∧
      (∀ q, (D.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
      D.surface.HasShape T (ofCurves (capCupComp k i) (capCupCurve k i)) ∧ ActsBy A D f := by
  obtain ⟨E, f, hE, hf⟩ := h
  rename_i k
  obtain ⟨D, hb, hD⟩ := (isProfile_capCup k i).exists_diagram T (by norm_num)
  have hD' : IsCapCup T i D := ⟨fun p _ => hb p, hD.carrier_eq.trans (carrier_capCup T k i),
    hD.normal_eq.trans (normal_capCup T k i)⟩
  exact ⟨k, D, rfl, hb, hD, fun d v => (hD'.of_evaluate_eq A hE d v).trans (hf d v)⟩

/-- **The cobordisms `⌣ ∘ ⌢` of different components commute.** -/
theorem IsCapCupMap.comm {j : Fin m} (hij : i ≠ j)
    {f g : ∀ d, Module.End R (A.space (cable T c) d)} (hf : IsCapCupMap A T i f)
    (hg : IsCapCupMap A T j g) : f * g = g * f := by
  obtain ⟨k, D, hk, hb, hD, hf⟩ := hf.exists_hasShape
  obtain ⟨k', D', hk', hb', hD', hg⟩ := hg.exists_hasShape
  have key := A.totalMap_comm_of_components (hk ▸ isProfile_capCup k i)
    (hk' ▸ isProfile_capCup k' j) {j} (fun l p v h => by
      rw [← hk]
      exact mem_capCup_iff k i (h.imp_left fun h => h.trans_ne hij.symm))
    (fun l p v h => by
      rw [← hk']
      exact mem_capCup_iff k' j h) D D' hb hb' hD hD'
  have e : ∀ {D f}, ActsBy A D f → ∀ d v, A.totalMap D (DirectSum.of (fun p => A.space _ p) d v) =
      DirectSum.of (fun p => A.space (cable T c) p) d (f d v) := fun hf d v =>
    (A.totalMap_of _ d v).trans (hf d v)
  funext d
  refine LinearMap.ext fun v => DirectSum.of_injective (β := fun p => A.space (cable T c) p) d ?_
  have := LinearMap.congr_fun key (DirectSum.of (fun p => A.space (cable T c) p) d v)
  simp only [LinearMap.comp_apply, e hf, e hg] at this
  exact this.symm

end StatementNotions

end
