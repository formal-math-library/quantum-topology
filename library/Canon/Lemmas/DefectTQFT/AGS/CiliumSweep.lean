import Canon.DefectTQFT.AGS.FatGraph
import Canon.Surface.Curve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A curve through the vertex swept off the cilium

The bands of the surface of a gluing pattern lie to the right of the cilium, so a map of the
strip, joined to the identity along straight segments, moves a compact set to the right of
the cilium but for one point, which goes to the vertex.  So each simple closed curve through the
vertex is freely homotopic to a simple loop at the vertex that meets the cilium only there.

## Main result

* `DefectTQFT.AGS.exists_loop_offCilium`
-/

noncomputable section

namespace DefectTQFT.AGS

open Set Function FactorizationHomology
open scoped unitInterval

variable {n : ℕ} {P : Surface.GluingPattern n}

/-- Points above the line `y = 0` lie in the strip, the others to the right of the cilium. -/
theorem point_cases (m : GluingPattern.Carrier.{0} P) :
    (0 < m.down.1.1 1 ∧ m.down.1.1 1 < 1 ∧ m.down.1.2 = 0) ∨
      (m.down.1.1 1 ≤ 0 ∧ 1 / 4 < m.down.1.1 0) := by
  rcases m.down.2 with h | ⟨i, hb, hz⟩
  · exact .inl h
  rcases le_or_gt (m.down.1.1 1) 0 with hy | hy
  · refine .inr ⟨hy, ?_⟩
    have hpos : ∀ k : Fin (2 * n), (1 / 4 : ℝ) ≤ (k : ℕ) + 1 / 4 := fun k => by simp
    rcases hb.2 with ⟨-, h | h⟩ | ⟨-, h⟩ <;> exact (hpos _).trans_lt h.1
  · refine .inl ⟨hy, ?_, by rw [hz, min_eq_right hy.le, mul_zero]⟩
    rcases hb.2 with h | h
    · exact h.1
    · linarith [h.1]

variable (P) in
/-- A plane map that fixes the lower half plane and keeps the strip gives a map of the surface
homotopic to the identity. -/
theorem exists_sweep {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hG : Continuous G)
    (hlow : ∀ q : EuclideanSpace ℝ (Fin 2), q 1 ≤ 0 → 1 / 4 < q 0 → G q = q)
    (hstrip : ∀ q : EuclideanSpace ℝ (Fin 2), 0 < q 1 → q 1 < 1 → 0 < G q 1 ∧ G q 1 < 1) :
    ∃ h : C(GluingPattern.Carrier.{0} P, GluingPattern.Carrier.{0} P),
      (∀ m, (h m).down.1 = (G m.down.1.1, m.down.1.2)) ∧
        (ContinuousMap.id (GluingPattern.Carrier.{0} P)).Homotopic h := by
  have hmem : ∀ (s : I) (m : GluingPattern.Carrier.{0} P),
      ((1 - (s : ℝ)) • m.down.1.1 + (s : ℝ) • G m.down.1.1, m.down.1.2) ∈
        GluingPattern.points P := fun s m => by
    rcases point_cases m with ⟨h0, h1, hz⟩ | ⟨h0, h1⟩
    · obtain ⟨g0, g1⟩ := hstrip _ h0 h1
      refine .inl ⟨?_, ?_, hz⟩ <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        rcases s.2.1.eq_or_lt with e | e <;> nlinarith [s.2.2]
    · rw [hlow _ h0 h1, ← add_smul, sub_add_cancel, one_smul]
      exact m.down.2
  let F : C(I × GluingPattern.Carrier.{0} P, GluingPattern.Carrier.{0} P) :=
    ⟨fun p => ULift.up ⟨_, hmem p.1 p.2⟩, continuous_uliftUp.comp <| Continuous.subtype_mk (by
      have hd : Continuous fun p : I × GluingPattern.Carrier.{0} P => p.2.down.1 :=
        continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)
      fun_prop) _⟩
  refine ⟨F.comp ⟨fun m => ((1 : I), m), by fun_prop⟩, fun m => ?_,
    ⟨⟨F, fun m => ?_, fun m => rfl⟩⟩⟩
  · show ((1 - ((1 : I) : ℝ)) • m.down.1.1 + ((1 : I) : ℝ) • G m.down.1.1, m.down.1.2) = _
    simp
  · refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ rfl))
    show (1 - ((0 : I) : ℝ)) • m.down.1.1 + ((0 : I) : ℝ) • G m.down.1.1 = m.down.1.1
    simp

/-- A squeeze of the line that fixes the part from `1/4` on and makes a given number positive. -/
theorem exists_squeeze (a : ℝ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ x, 1 / 4 ≤ x → φ x = x) ∧ 0 < φ a := by
  obtain ⟨s, hs, hs1, hsa⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < 1 / 4 + s * (a - 1 / 4) := by
    refine ⟨1 / (4 * (|a| + 1) + 1), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith [abs_nonneg a]
    · have hN : 0 < 4 * (|a| + 1) + 1 := by positivity
      rw [show 1 / 4 + 1 / (4 * (|a| + 1) + 1) * (a - 1 / 4) =
        (4 * (|a| + 1) + 1 + 4 * a - 1) / (4 * (4 * (|a| + 1) + 1)) by field_simp; ring]
      exact div_pos (by linarith [neg_abs_le a]) (by positivity)
  refine ⟨fun x => max x (1 / 4 + s * (x - 1 / 4)), by fun_prop, fun x y h => ?_, fun x hx => ?_,
    hsa.trans_le (le_max_right _ _)⟩
  · exact max_lt_max h (by nlinarith)
  · exact max_eq_left (by nlinarith)

/-- An increasing map of the line that fixes what is outside the unit interval and moves a given
point of it to the middle. -/
theorem exists_level {y₀ : ℝ} (h₀ : 0 < y₀) (h₁ : y₀ < 1) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMono ψ ∧ (∀ y ≤ 0, ψ y = y) ∧ ψ 1 = 1 ∧
      ψ y₀ = 1 / 2 := by
  have hL : ∀ s : ℝ, 0 < s → ∀ c d, StrictMono fun y : ℝ => c + (y - d) * s := fun s hs c d x y h =>
    by nlinarith
  have d0 : (0 : ℝ) < 1 / (2 * y₀) := by positivity
  have h1' : (0 : ℝ) < 1 - y₀ := sub_pos.2 h₁
  have d1 : (0 : ℝ) < 1 / (2 * (1 - y₀)) := by positivity
  set A := fun y : ℝ => 0 + (y - 0) * (1 / (2 * y₀)) with hA
  set B := fun y : ℝ => 1 + (y - 1) * (1 / (2 * (1 - y₀))) with hB
  have hA0 : A y₀ = 1 / 2 := by simp only [hA]; field_simp; ring
  have hB0 : B y₀ = 1 / 2 := by simp only [hB]; field_simp; ring
  rcases le_or_gt y₀ (1 / 2) with h | h
  · refine ⟨fun y => max y (min (A y) (B y)), by fun_prop,
      fun x y hxy => max_lt_max hxy (min_lt_min (hL _ d0 0 0 hxy) (hL _ d1 1 1 hxy)),
      fun y hy => max_eq_left ((min_le_left _ _).trans ?_), ?_, ?_⟩
    · have : 1 ≤ 1 / (2 * y₀) := (one_le_div (by linarith)).2 (by linarith)
      simp only [hA]; nlinarith
    · refine max_eq_left ((min_le_right _ _).trans ?_)
      simp [hB]
    · show max y₀ (min (A y₀) (B y₀)) = 1 / 2
      rw [hA0, hB0, min_self, max_eq_right h]
  · refine ⟨fun y => min y (max (A y) (B y)), by fun_prop,
      fun x y hxy => min_lt_min hxy (max_lt_max (hL _ d0 0 0 hxy) (hL _ d1 1 1 hxy)),
      fun y hy => min_eq_left (le_trans ?_ (le_max_left _ _)), ?_, ?_⟩
    · have : 1 / (2 * y₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      simp only [hA]; nlinarith
    · refine min_eq_left (le_trans ?_ (le_max_right _ _))
      simp [hB]
    · show min y₀ (max (A y₀) (B y₀)) = 1 / 2
      rw [hA0, hB0, max_self, min_eq_right h.le]

/-- **A curve through the vertex swept off the cilium.** -/
theorem exists_loop_offCilium (P : Surface.GluingPattern n)
    {c : Set (GluingPattern.Carrier.{0} P)} (hc : Surface.IsSimpleClosedCurve c)
    (hb : basePoint P ∈ c) :
    ∃ (γ : Path (basePoint P) (basePoint P)) (x : GluingPattern.Carrier.{0} P) (δ : Path x x)
      (β : Path (basePoint P) x),
      InjOn γ (Ico 0 1) ∧ (∀ t, γ t ∈ cilium P → t = 0 ∨ t = 1) ∧ InjOn δ (Ico 0 1) ∧
      range δ = c ∧ γ.Homotopic ((β.trans δ).trans β.symm) := by
  obtain ⟨η, hη, rfl⟩ := hc
  let q : GluingPattern.Carrier.{0} P → EuclideanSpace ℝ (Fin 2) := fun m => m.down.1.1
  have hq : Continuous q :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hq0 : Continuous fun m => q m 0 := (PiLp.continuous_apply 2 _ 0).comp hq
  have hq1 : Continuous fun m => q m 1 := (PiLp.continuous_apply 2 _ 1).comp hq
  have hcpt : IsCompact (range η) := isCompact_range hη.continuous
  -- squeeze to the right of the cilium
  obtain ⟨p₀, hp₀, hmin⟩ := hcpt.exists_isMinOn ⟨_, hb⟩ hq0.continuousOn
  obtain ⟨φ, hφ, hφm, hφid, hφ0⟩ := exists_squeeze (q p₀ 0)
  have hpos : ∀ m ∈ range η, 0 < φ (q m 0) := fun m hm =>
    hφ0.trans_le (hφm.monotone (hmin hm))
  -- a point touched first
  set b : ℝ := φ (q (basePoint P) 0) with hbdef
  have hbpos : 0 < b := hpos _ hb
  let k : ℝ → ℝ := fun y => 2 * b * max 0 (1 / 2 - y)
  obtain ⟨z, hz, hzmin⟩ := hcpt.exists_isMinOn ⟨_, hb⟩
    (f := fun m => φ (q m 0) + k (q m 1)) (by fun_prop)
  set m₀ : ℝ := φ (q z 0) + k (q z 1)
  have hm₀ : m₀ ≤ b := by
    have h := hzmin hb
    have hy : q (basePoint P) 1 = 1 / 2 := by simp [q, basePoint, baseVec]
    simpa [m₀, k, hy, hbdef] using h
  have hk : ∀ y ≤ (0 : ℝ), b ≤ k y := fun y hy => by
    simp only [k, max_eq_right (by linarith : (0 : ℝ) ≤ 1 / 2 - y)]
    nlinarith
  have hzy : 0 < q z 1 ∧ q z 1 < 1 := by
    rcases point_cases z with h | ⟨h, -⟩
    · exact ⟨h.1, h.2.1⟩
    · linarith [hk _ h, hpos z hz]
  obtain ⟨ψ, hψ, hψm, hψ0, hψ1, hψy⟩ := exists_level hzy.1 hzy.2
  let T : ℝ → ℝ := fun y => max 0 (m₀ - k y - |y - q z 1|)
  have hT0 : ∀ y ≤ (0 : ℝ), T y = 0 := fun y hy =>
    max_eq_left (by linarith [hk y hy, abs_nonneg (y - q z 1)])
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    !₂[φ (v 0) - T (v 1), ψ (v 1)]
  obtain ⟨h, hh, ⟨F⟩⟩ := exists_sweep P (G := G) (by fun_prop)
    (fun v hv hv' => by
      ext l
      fin_cases l <;> simp [G, hT0 _ hv, hψ0 _ hv, hφid _ hv'.le])
    (fun v hv hv' => by
      refine ⟨?_, ?_⟩ <;> simp only [G]
      · simpa [hψ0 0 le_rfl] using hψm hv
      · simpa [hψ1] using hψm hv')
  have hhx : ∀ m, q (h m) 0 = φ (q m 0) - T (q m 1) ∧ q (h m) 1 = ψ (q m 1) := fun m => by
    simp [q, hh, G]
  have hinj : Injective h := fun m m' e => by
    have e1 := congrArg (fun m => q m 1) e
    simp only [(hhx m).2, (hhx m').2] at e1
    have hy : q m 1 = q m' 1 := hψm.injective e1
    have e0 := congrArg (fun m => q m 0) e
    simp only [(hhx m).1, (hhx m').1, hy, sub_left_inj] at e0
    have ev : q m = q m' := by
      ext l
      fin_cases l
      exacts [hφm.injective e0, hy]
    have e2 : (h m).down.1.2 = (h m').down.1.2 := by rw [e]
    rw [hh, hh] at e2
    exact ULift.ext _ _ (Subtype.ext (Prod.ext ev e2))
  have hTz : T (q z 1) = φ (q z 0) := by
    simp only [T, m₀, sub_self, abs_zero, sub_zero, add_sub_cancel_right]
    exact max_eq_right (hpos z hz).le
  have honly : ∀ m ∈ range η, h m ∈ cilium P → m = z := fun m hm hc => by
    have h0 : φ (q m 0) = T (q m 1) := by linarith [(hhx m).1, show q (h m) 0 = 0 from hc.2]
    have hle : m₀ ≤ φ (q m 0) + k (q m 1) := hzmin hm
    have hT : T (q m 1) = m₀ - k (q m 1) - |q m 1 - q z 1| := by
      refine max_eq_right (le_of_not_gt fun hn => ?_)
      rw [show T (q m 1) = 0 from max_eq_left hn.le] at h0
      exact (hpos m hm).ne' h0
    have hy : q m 1 = q z 1 :=
      sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
    have hx : q m 0 = q z 0 := hφm.injective (by
      rw [hy, hTz] at h0
      exact h0)
    have ev : m.down.1.1 = z.down.1.1 := by
      ext l
      fin_cases l
      exacts [hx, hy]
    have hz2 : ∀ m' : GluingPattern.Carrier.{0} P, 0 < m'.down.1.1 1 → m'.down.1.2 = 0 :=
      fun m' h' => (point_cases m').elim (fun h => h.2.2) fun h => absurd h' (not_lt.2 h.1)
    exact ULift.ext _ _ (Subtype.ext (Prod.ext ev
      ((hz2 m (hy ▸ hzy.1 : 0 < q m 1)).trans (hz2 z hzy.1).symm)))
  have hhz : h z = basePoint P := by
    refine ULift.ext _ _ (Subtype.ext ?_)
    rw [hh]
    refine Prod.ext ?_ ((point_cases z).elim (fun h => h.2.2) fun h =>
      absurd hzy.1 (not_lt.2 h.1))
    show G (q z) = baseVec
    simp [G, hTz, hψy, baseVec]
  -- the parameters
  obtain ⟨w, rfl⟩ := hz
  have hper : η (w * Circle.exp (2 * Real.pi * ((1 : I) : ℝ))) = η w := by
    simp
  let δ : Path (η w) (η w) :=
    ⟨⟨fun t => η (w * Circle.exp (2 * Real.pi * (t : ℝ))), hη.continuous.comp (by fun_prop)⟩,
      by simp, hper⟩
  have hδinj : InjOn δ (Ico 0 1) := fun s hs t ht e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (hη.injective e))
    have hm' : (s : ℝ) = (t : ℝ) + m := by
      have := Real.pi_pos
      apply mul_left_cancel₀ Real.two_pi_pos.ne'
      linarith
    have hm0 : m = 0 := by
      have l1 : (-1 : ℝ) < m := by linarith [s.2.1, show (t : ℝ) < 1 from ht.2]
      have l2 : (m : ℝ) < 1 := by linarith [t.2.1, show (s : ℝ) < 1 from hs.2]
      have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast l1, by exact_mod_cast l2⟩
      omega
    exact Subtype.ext (by simpa [hm0] using hm')
  have hδr : range δ = range η := by
    refine Subset.antisymm (range_subset_iff.2 fun t => mem_range_self _)
      (range_subset_iff.2 fun u => ?_)
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = w⁻¹ * u := ⟨_, Circle.exp_arg _⟩
    refine ⟨⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    show η (w * Circle.exp (2 * Real.pi * Int.fract (θ / (2 * Real.pi)))) = η u
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_sub, hθ,
      show (2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)) = ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) by ring,
      Circle.exp_int_mul_two_pi, div_one, mul_inv_cancel_left]
  let γ : Path (basePoint P) (basePoint P) := (δ.map h.continuous).cast hhz.symm hhz.symm
  let β : Path (basePoint P) (η w) := (F.evalAt (η w)).symm.cast hhz.symm rfl
  refine ⟨γ, η w, δ, β, fun s hs t ht e => hδinj hs ht (hinj e), fun t ht => ?_, hδinj, hδr, ?_⟩
  · have e : δ t = η w := honly _ (mem_range_self _) ht
    by_contra hne
    rw [not_or] at hne
    refine hne.1 (hδinj ⟨t.2.1, lt_of_le_of_ne t.2.2 hne.2⟩ ⟨le_rfl, zero_lt_one⟩ ?_)
    exact e.trans δ.source.symm
  · have key : ∀ {a a' : GluingPattern.Carrier.{0} P} (e : a = a') (E : Path (η w) a)
        (g : Path a a), (δ.trans E).Homotopic (E.trans g) → (g.cast e.symm e.symm).Homotopic
          (((E.symm.cast e.symm rfl).trans δ).trans (E.symm.cast e.symm rfl).symm) := by
      rintro a _ rfl E g hg
      refine Path.Homotopic.Quotient.eq.1 ?_
      have he := Path.Homotopic.Quotient.eq.2 hg
      simp only [Path.cast_rfl_rfl, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm] at he ⊢
      rw [Path.Homotopic.Quotient.trans_assoc, he,
        ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    exact key hhz _ _ (Path.Homotopic.map_trans_evalAt F δ)

end DefectTQFT.AGS
