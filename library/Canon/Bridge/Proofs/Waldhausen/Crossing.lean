/-
Adjacent returns of a boundary circle through disjointly supported circle-valued maps.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Adjacent returns of the boundary of a disc

Circle-valued maps `θ i` with disjoint supports pull back to a disc. On a component of a pulled
back support such a map lifts to a real function which is a constant integer elsewhere, so the
boundary circle crosses the middle value of each component as often upwards as downwards. Two
opposite crossings of one component with fewest crossings between them have none between them,
since another component would have two opposite crossings in the gap.

## Main results

* `WaldhausenSphere.exists_adjacent_return`.
-/

open Set Metric Filter Topology Function Real

noncomputable section

namespace WaldhausenSphere

/-- A function passes through zero upwards. -/
def Rises (f : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ u in 𝓝[>] t, 0 < f u) ∧ ∀ᶠ u in 𝓝[<] t, f u < 0

/-- No function rises and falls at one point. -/
theorem Rises.not_rises_neg {f : ℝ → ℝ} {t : ℝ} (h : Rises f t) : ¬ Rises (fun u => -f u) t :=
  fun h' => by
    obtain ⟨u, hu, hu'⟩ := (h.1.and h'.1).exists
    linarith

/-- A positive continuous function with finitely many zeros, all transverse, which is positive at
both ends, falls at its first zero and rises at its last. -/
theorem exists_falls_rises {f : ℝ → ℝ} {a b : ℝ} {Z : Finset ℝ} (hf : ContinuousOn f (Icc a b))
    (ha : 0 < f a) (hb : 0 < f b) (hZ : ∀ t ∈ Icc a b, f t = 0 ↔ t ∈ Z)
    (hZab : ↑Z ⊆ Ioo a b) (hne : Z.Nonempty)
    (hcross : ∀ t ∈ Z, Rises f t ∨ Rises (fun u => -f u) t) :
    ∃ x ∈ Z, ∃ y ∈ Z, x < y ∧ Rises (fun u => -f u) x ∧ Rises f y := by
  have key : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → (∀ w ∈ Icc u v, w ∉ Z) →
      (0 < f u ↔ 0 < f v) := by
    intro u v hau huv hvb hno
    have hcont := hf.mono (Icc_subset_Icc hau hvb)
    have hnz : ∀ w ∈ Icc u v, f w ≠ 0 := fun w hw h0 =>
      hno w hw ((hZ w ⟨hau.trans hw.1, hw.2.trans hvb⟩).1 h0)
    constructor <;> intro h <;> by_contra! h'
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' huv hcont ⟨h', h.le⟩
      exact hnz w hw hw0
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc huv hcont ⟨h', h.le⟩
      exact hnz w hw hw0
  set x := Z.min' hne
  set y := Z.max' hne
  have hx := Z.min'_mem hne
  have hy := Z.max'_mem hne
  have hxi := hZab hx
  have hyi := hZab hy
  have hlow : Rises (fun u => -f u) x := by
    refine (hcross x hx).resolve_left fun h => ?_
    obtain ⟨u, hu, hua, hux⟩ := (h.2.and (Ioo_mem_nhdsLT hxi.1)).exists
    have := (key a u le_rfl hua.le (hux.le.trans hxi.2.le) fun w hw hwZ =>
      (Z.min'_le w hwZ).not_gt (hw.2.trans_lt hux)).1 ha
    linarith
  have hhigh : Rises f y := by
    refine (hcross y hy).resolve_right fun h => ?_
    obtain ⟨u, hu, huy, hub⟩ := (h.1.and (Ioo_mem_nhdsGT hyi.2)).exists
    have := (key u b (hyi.1.le.trans huy.le) hub.le le_rfl fun w hw hwZ =>
      (Z.le_max' w hwZ).not_gt (huy.trans_le hw.1)).2 hb
    linarith
  refine ⟨x, hx, y, hy, (Z.min'_le y hy).lt_of_ne fun e => hhigh.not_rises_neg ?_, hlow, hhigh⟩
  exact e ▸ hlow

/-- A continuous function with finitely many zeros, all transverse, with equal nonzero values at
both ends, passes through two of them in opposite directions. -/
theorem exists_opposite_crossings {f : ℝ → ℝ} {a b : ℝ} {Z : Finset ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : f a = f b) (ha : f a ≠ 0)
    (hZ : ∀ t ∈ Icc a b, f t = 0 ↔ t ∈ Z) (hZab : ↑Z ⊆ Ioo a b) (hne : Z.Nonempty)
    (hcross : ∀ t ∈ Z, Rises f t ∨ Rises (fun u => -f u) t) :
    ∃ x ∈ Z, ∃ y ∈ Z, x < y ∧
      (Rises (fun u => -f u) x ∧ Rises f y ∨ Rises f x ∧ Rises (fun u => -f u) y) := by
  rcases ha.lt_or_gt with h | h
  · obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := exists_falls_rises (f := fun u => -f u) hf.neg
      (neg_pos.2 h) (neg_pos.2 (hab ▸ h)) (fun t ht => neg_eq_zero.trans (hZ t ht)) hZab hne
      fun t ht => by simpa only [neg_neg] using (hcross t ht).symm
    exact ⟨x, hx, y, hy, hxy, Or.inr ⟨by simpa only [neg_neg] using h1, h2⟩⟩
  · obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ :=
      exists_falls_rises hf h (hab ▸ h) hZ hZab hne hcross
    exact ⟨x, hx, y, hy, hxy, Or.inl ⟨h1, h2⟩⟩

/-- The nearest point of the closed unit disc, radially. -/
def toDisc (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

/-- The radial map onto the disc is continuous, lands in it and fixes it. -/
theorem toDisc_spec : Continuous toDisc ∧ (∀ z, toDisc z ∈ closedBall (0 : ℂ) 1) ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, toDisc z = z := by
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · exact ((continuous_const.max continuous_norm).inv₀ fun z => by positivity).smul continuous_id
  · rw [mem_closedBall_zero_iff, toDisc, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _
  · rw [toDisc, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, one_smul]

/-- A map `θ i` read on a component of its pulled back support lifts to a real function: `n + θ i`
on the component, integers elsewhere. -/
theorem exists_component_lift {Y : Type*} [TopologicalSpace Y] {θ : Y → ℝ}
    (hrange : ∀ y, θ y ∈ Ico (0 : ℝ) 1) (hθ : Continuous fun y => (θ y : AddCircle (1 : ℝ)))
    {G : ℂ → Y} (hG : Continuous G) (z₀ : ℂ) :
    IsOpen {z | θ (G z) ≠ 0} ∧ ∃ (L : ℂ → ℝ) (n : ℤ), Continuous L ∧
      (∀ z ∈ connectedComponentIn {z | θ (G z) ≠ 0} z₀, L z = n + θ (G z)) ∧
      ∀ z ∉ connectedComponentIn {z | θ (G z) ≠ 0} z₀, ∃ m : ℤ, L z = m := by
  classical
  have h1 : (0 : ℝ) < 1 := one_pos
  have : Fact ((0 : ℝ) < 1) := ⟨h1⟩
  set W := {z | θ (G z) ≠ 0}
  have hzero : ∀ y, (θ y : AddCircle (1 : ℝ)) = 0 ↔ θ y = 0 := fun y => by
    simpa using AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (x := θ y) (y := 0) (by simpa using hrange y) (by simp)
  have hW : IsOpen W := by
    have : W = (fun z => (θ (G z) : AddCircle (1 : ℝ))) ⁻¹' {0}ᶜ := by
      ext z; simp [W, hzero]
    rw [this]
    exact isOpen_compl_singleton.preimage (hθ.comp hG)
  refine ⟨hW, ?_⟩
  set K := connectedComponentIn W z₀
  set g : ℂ → AddCircle (1 : ℝ) := fun z => if z ∈ K then (θ (G z) : AddCircle (1 : ℝ)) else 0
  have hg : Continuous g := continuous_iff_continuousAt.2 fun z => by
    by_cases hzK : z ∈ K
    · refine (hθ.comp hG).continuousAt.congr ?_
      filter_upwards [hW.connectedComponentIn.mem_nhds hzK] with w hw
      exact (if_pos hw).symm
    by_cases hzW : z ∈ W
    · refine continuousAt_const.congr (f := fun _ => (0 : AddCircle (1 : ℝ))) ?_
      filter_upwards [hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzW)] with w hw
      refine (if_neg fun hwK => hzK ?_).symm
      rw [show K = connectedComponentIn W w from connectedComponentIn_eq hwK,
        ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hzW
    · have h0 : g z = 0 := if_neg hzK
      rw [ContinuousAt, h0]
      refine Tendsto.if' ?_ tendsto_const_nhds
      have := (hθ.comp hG).tendsto z
      rwa [show ((fun y => (θ y : AddCircle (1 : ℝ))) ∘ G) z = 0 from
        (hzero _).2 (not_not.1 hzW)] at this
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (g z₀)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨g, hg⟩ z₀ a ha
  have hval : ∀ z, (L z : AddCircle (1 : ℝ)) = g z := fun z => congrFun hL z
  have hfract : ∀ z, Int.fract (L z) = if z ∈ K then θ (G z) else 0 := fun z => by
    refine (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (by simp [Int.fract_nonneg, Int.fract_lt_one])
      (by split <;> simp [(hrange _).1, (hrange _).2])).1 ?_
    rw [show Int.fract (L z) = L z - ⌊L z⌋ from rfl, QuotientAddGroup.mk_sub,
      (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := (⌊L z⌋ : ℝ))).2 ⟨⌊L z⌋, by simp⟩, sub_zero, hval]
    simp only [g]
    split <;> simp
  refine ⟨L, ⌊L z₀⌋, L.continuous, fun z hz => ?_, fun z hz => ⟨⌊L z⌋, ?_⟩⟩
  · have hfl : ⌊L z⌋ = ⌊L z₀⌋ := by
      have hz₀ : z₀ ∈ W := by
        by_contra h
        rw [show K = ∅ from connectedComponentIn_eq_empty h] at hz
        exact hz
      have hno : ∀ w ∈ K, ∀ m : ℤ, L w ≠ m := fun w hw m h => by
        have := hfract w
        rw [h, Int.fract_intCast, if_pos hw] at this
        exact connectedComponentIn_subset W z₀ hw this.symm
      have hlt : ∀ u ∈ K, ∀ v ∈ K, ⌊L v⌋ ≤ ⌊L u⌋ := fun u hu v hv => by
        by_contra! h
        obtain ⟨w, hw, hwm⟩ := isPreconnected_connectedComponentIn.intermediate_value hu hv
          L.continuous.continuousOn (show ((⌊L v⌋ : ℤ) : ℝ) ∈ Icc (L u) (L v) from
            ⟨(Int.lt_floor_add_one _).le.trans (by exact_mod_cast h), Int.floor_le _⟩)
        exact hno w hw _ hwm
      exact le_antisymm (hlt _ (mem_connectedComponentIn hz₀) _ hz)
        (hlt _ hz _ (mem_connectedComponentIn hz₀))
    have := hfract z
    rw [if_pos hz, Int.fract, sub_eq_iff_eq_add, hfl] at this
    rw [this, add_comm]
  · have := hfract z
    rw [if_neg hz, Int.fract, sub_eq_zero] at this
    exact this

/-- Circle-valued maps with disjoint supports are pulled back to a disc whose boundary crosses
their middle values finitely often and each time strictly.  Then two crossings with none between
them are of one map and in opposite directions, and a path of the disc from one to the other
stays in the support of that map. -/
theorem exists_adjacent_return {Y ι : Type*} [TopologicalSpace Y] (θ : ι → Y → ℝ)
    (hrange : ∀ i y, θ i y ∈ Ico (0 : ℝ) 1)
    (hθ : ∀ i, Continuous fun y => (θ i y : AddCircle (1 : ℝ)))
    (hdisj : Pairwise (Disjoint on fun i => {y | θ i y ≠ 0})) {F : ℂ → Y}
    (hF : ContinuousOn F (closedBall 0 1)) (s : Finset ℝ) (hs : ↑s ⊆ Ioo (0 : ℝ) 1)
    (hne : s.Nonempty)
    (hmid : ∀ t ∈ Icc (0 : ℝ) 1, (∃ i, θ i (F (Circle.exp (2 * π * t))) = 1 / 2) ↔ t ∈ s)
    (hcross : ∀ t ∈ s, ∀ i, θ i (F (Circle.exp (2 * π * t))) = 1 / 2 →
      ((∀ᶠ u in 𝓝[>] t, 1 / 2 < θ i (F (Circle.exp (2 * π * u)))) ∧
        ∀ᶠ u in 𝓝[<] t, θ i (F (Circle.exp (2 * π * u))) < 1 / 2) ∨
      ((∀ᶠ u in 𝓝[>] t, θ i (F (Circle.exp (2 * π * u))) < 1 / 2) ∧
        ∀ᶠ u in 𝓝[<] t, 1 / 2 < θ i (F (Circle.exp (2 * π * u))))) :
    ∃ i, ∃ x ∈ s, ∃ y ∈ s, x < y ∧ (∀ z ∈ s, z ∉ Ioo x y) ∧
      θ i (F (Circle.exp (2 * π * x))) = 1 / 2 ∧ θ i (F (Circle.exp (2 * π * y))) = 1 / 2 ∧
      (((∀ᶠ u in 𝓝[>] x, 1 / 2 < θ i (F (Circle.exp (2 * π * u)))) ∧
          ∀ᶠ u in 𝓝[<] y, 1 / 2 < θ i (F (Circle.exp (2 * π * u)))) ∨
        ((∀ᶠ u in 𝓝[>] x, θ i (F (Circle.exp (2 * π * u))) < 1 / 2) ∧
          ∀ᶠ u in 𝓝[<] y, θ i (F (Circle.exp (2 * π * u))) < 1 / 2)) ∧
      ∃ κ : ℝ → ℂ, ContinuousOn κ (Icc 0 1) ∧ MapsTo κ (Icc 0 1) (closedBall 0 1) ∧
        κ 0 = Circle.exp (2 * π * x) ∧ κ 1 = Circle.exp (2 * π * y) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, θ i (F (κ u)) ≠ 0 := by
  classical
  obtain ⟨hrc, hrm, hrid⟩ := toDisc_spec
  set G : ℂ → Y := fun z => F (toDisc z)
  have hG : Continuous G := hF.comp_continuous hrc hrm
  set E : ℝ → ℂ := fun t => (Circle.exp (2 * π * t) : ℂ)
  have hE : Continuous E := by fun_prop
  have hEd : ∀ t, E t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  have hGE : ∀ t, G (E t) = F (Circle.exp (2 * π * t)) := fun t => by
    simp only [G]; rw [hrid _ (hEd t)]
  set W : ι → Set ℂ := fun i => {z | θ i (G z) ≠ 0}
  set C : ι → ℝ → Set ℂ := fun i t => connectedComponentIn (W i) (E t)
  set D : ι → ℝ → ℝ := fun i t => θ i (G (E t)) - 1 / 2
  have hD : ∀ t ∈ s, ∀ i, D i t = 0 → Rises (D i) t ∨ Rises (fun u => -D i u) t := by
    intro t ht i h
    refine (hcross t ht i ?_).imp (fun h => ?_) fun h => ?_
    · rw [← hGE]; simp only [D] at h; linarith
    all_goals
      constructor
      · filter_upwards [h.1] with u hu
        simp only [D, hGE]; linarith
      · filter_upwards [h.2] with u hu
        simp only [D, hGE]; linarith
  have hmidW : ∀ i t, D i t = 0 → E t ∈ W i := fun i t h hc => by
    simp only [D] at h; rw [hc] at h; norm_num at h
  have hz0 : ∀ t ∈ s, ∃ i, D i t = 0 := fun t ht => by
    obtain ⟨i, hi⟩ := (hmid t (Ioo_subset_Icc_self (hs ht))).2 ht
    exact ⟨i, by simp only [D, hGE, hi]; norm_num⟩
  -- the crossings of one component between two points where its lift has one value
  have hpair : ∀ i, ∀ z ∈ s, D i z = 0 → ∀ a b : ℝ, z ∈ Ioo a b → Icc a b ⊆ Icc 0 1 →
      (∀ t ∈ Icc a b, (t = a ∨ t = b) → D i t = 0 → E t ∉ C i z) →
      (E a = E b ∨ ∃ S, IsPreconnected S ∧ Disjoint S (C i z) ∧ E a ∈ S ∧ E b ∈ S) →
      ∃ x ∈ s, ∃ y ∈ s, x ∈ Ioo a b ∧ y ∈ Ioo a b ∧ x < y ∧ D i x = 0 ∧ D i y = 0 ∧
        E y ∈ C i x ∧ (Rises (fun u => -D i u) x ∧ Rises (D i) y ∨
          Rises (D i) x ∧ Rises (fun u => -D i u) y) := by
    intro i z hz hzi a b hzab hab hends hsame
    obtain ⟨hWo, L, n, hL, hLin, hLout⟩ :=
      exists_component_lift (hrange i) (hθ i) hG (E z)
    set f : ℝ → ℝ := fun t => L (E t) - (n + 1 / 2)
    have hf0 : ∀ t, f t = 0 ↔ E t ∈ C i z ∧ D i t = 0 := fun t => by
      refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
      · by_cases hC : E t ∈ C i z
        · refine ⟨hC, ?_⟩
          simp only [f, hLin _ hC] at h; simp only [D]; linarith
        · obtain ⟨m, hm⟩ := hLout _ hC
          simp only [f, hm] at h
          have h2 : ((2 * m - 2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_injective h2
          omega
      · simp only [f, hLin _ h]; simp only [D] at h'; linarith
    have hDf : ∀ t, E t ∈ C i z → f =ᶠ[𝓝 t] D i := fun t ht => by
      filter_upwards [hE.continuousAt.preimage_mem_nhds
        (hWo.connectedComponentIn.mem_nhds ht)] with u hu
      simp only [f, D, hLin _ hu]; ring
    have hr : ∀ t, E t ∈ C i z → (Rises f t ↔ Rises (D i) t) ∧
        (Rises (fun u => -f u) t ↔ Rises (fun u => -D i u) t) := fun t ht => by
      constructor <;> refine and_congr (eventually_congr ?_) (eventually_congr ?_) <;>
        filter_upwards [nhdsWithin_le_nhds (hDf t ht)] with u hu <;> rw [hu]
    set Z := s.filter fun t => t ∈ Ioo a b ∧ f t = 0
    have hZs : ∀ t, t ∈ Z → t ∈ s ∧ t ∈ Ioo a b ∧ f t = 0 := fun t ht => by
      simpa [Z] using ht
    have hend : ∀ t ∈ Icc a b, (t = a ∨ t = b) → f t ≠ 0 := fun t ht he h =>
      hends t ht he ((hf0 t).1 h).2 ((hf0 t).1 h).1
    have hZ : ∀ t ∈ Icc a b, f t = 0 ↔ t ∈ Z := fun t ht => by
      refine ⟨fun h => Finset.mem_filter.2 ⟨(hmid t (hab ht)).1 ⟨i, ?_⟩, ?_, h⟩,
        fun h => (hZs t h).2.2⟩
      · have := ((hf0 t).1 h).2; simp only [D, hGE] at this; linarith
      · exact ⟨ht.1.lt_of_ne fun e => hend t ht (Or.inl e.symm) h,
          ht.2.lt_of_ne fun e => hend t ht (Or.inr e) h⟩
    have hab' : f a = f b := by
      rcases hsame with h | ⟨S, hS, hdis, ha, hb⟩
      · simp only [f, h]
      · have hle : ∀ u ∈ S, ∀ v ∈ S, L v ≤ L u := fun u hu v hv => by
          by_contra! hlt
          obtain ⟨m, hm⟩ := hLout u (disjoint_left.1 hdis hu)
          obtain ⟨m', hm'⟩ := hLout v (disjoint_left.1 hdis hv)
          rw [hm, hm', Int.cast_lt] at hlt
          obtain ⟨w, hw, hwv⟩ := hS.intermediate_value hu hv hL.continuousOn
            (show (m : ℝ) + 1 / 2 ∈ Icc (L u) (L v) by
              have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
              rw [hm, hm']; constructor <;> linarith)
          obtain ⟨k, hk⟩ := hLout w (disjoint_left.1 hdis hw)
          rw [hk] at hwv
          have h2 : ((2 * k - 2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_injective h2
          omega
        simp only [f, le_antisymm (hle _ ha _ hb) (hle _ hb _ ha)]
    have hfc : ContinuousOn f (Icc a b) := ((hL.comp hE).sub continuous_const).continuousOn
    obtain ⟨x, hx, y, hy, hxy, hdir⟩ := exists_opposite_crossings (Z := Z) hfc hab'
      (hend a ⟨le_rfl, (hzab.1.trans hzab.2).le⟩ (Or.inl rfl)) hZ
      (fun t ht => (hZs t ht).2.1)
      ⟨z, Finset.mem_filter.2 ⟨hz, hzab, (hf0 z).2 ⟨mem_connectedComponentIn (hmidW i z hzi),
        hzi⟩⟩⟩
      fun t ht => by
        obtain ⟨hts, -, h0⟩ := hZs t ht
        obtain ⟨hC, hDt⟩ := (hf0 t).1 h0
        rw [(hr t hC).1, (hr t hC).2]
        exact hD t hts i hDt
    obtain ⟨hxs, hxab, hx0⟩ := hZs x hx
    obtain ⟨hys, hyab, hy0⟩ := hZs y hy
    obtain ⟨hxC, hxD⟩ := (hf0 x).1 hx0
    obtain ⟨hyC, hyD⟩ := (hf0 y).1 hy0
    refine ⟨x, hxs, y, hys, hxab, hyab, hxy, hxD, hyD, ?_, ?_⟩
    · rw [show C i x = C i z from (connectedComponentIn_eq hxC).symm]
      exact hyC
    · rwa [(hr x hxC).1, (hr x hxC).2, (hr y hyC).1, (hr y hyC).2] at hdir
  -- induction on the number of crossings between
  suffices key : ∀ m, ∀ i, ∀ x ∈ s, ∀ y ∈ s, (s.filter (· ∈ Ioo x y)).card = m → x < y →
      D i x = 0 → D i y = 0 → E y ∈ C i x →
      (Rises (fun u => -D i u) x ∧ Rises (D i) y ∨ Rises (D i) x ∧ Rises (fun u => -D i u) y) →
      ∃ i, ∃ x ∈ s, ∃ y ∈ s, x < y ∧ (∀ z ∈ s, z ∉ Ioo x y) ∧ D i x = 0 ∧ D i y = 0 ∧
        E y ∈ C i x ∧ (Rises (fun u => -D i u) x ∧ Rises (D i) y ∨
          Rises (D i) x ∧ Rises (fun u => -D i u) y) by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨i, hi⟩ := hz0 z hz
    obtain ⟨x, hx, y, hy, -, -, hxy, hx0, hy0, hC, hdir⟩ := hpair i z hz hi 0 1 (hs hz) subset_rfl
      (fun t ht he h0 => by
        have hts : t ∈ s := (hmid t ht).1 ⟨i, by simp only [D, hGE] at h0; linarith⟩
        rcases he with rfl | rfl
        · exact absurd (hs hts).1 (lt_irrefl 0)
        · exact absurd (hs hts).2 (lt_irrefl 1))
      (Or.inl (by simp [E]))
    obtain ⟨j, x, hx, y, hy, hxy, hgap, hx0, hy0, hC, hdir⟩ :=
      key _ i x hx y hy rfl hxy hx0 hy0 hC hdir
    have hpath : IsPathConnected (C j x) :=
      ((exists_component_lift (hrange j) (hθ j) hG (E x)).1.connectedComponentIn
        ).isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 (hmidW j x hx0))
    obtain ⟨p, hp⟩ := hpath.joinedIn _ (mem_connectedComponentIn (hmidW j x hx0)) _ hC
    refine ⟨j, x, hx, y, hy, hxy, hgap, ?_, ?_, ?_, fun u => toDisc (p.extend u),
      (hrc.comp p.continuous_extend).continuousOn, fun u _ => hrm _,
      show toDisc (p.extend 0) = _ by rw [p.extend_zero]; exact hrid _ (hEd x),
      show toDisc (p.extend 1) = _ by rw [p.extend_one]; exact hrid _ (hEd y),
      fun u hu => ?_⟩
    · simp only [D, hGE] at hx0; linarith
    · simp only [D, hGE] at hy0; linarith
    · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr ⟨?_, ?_⟩
        · filter_upwards [h1.1] with u hu; simp only [D, hGE] at hu; linarith
        · filter_upwards [h2.2] with u hu; simp only [D, hGE] at hu; linarith
      · refine Or.inl ⟨?_, ?_⟩
        · filter_upwards [h1.1] with u hu; simp only [D, hGE] at hu; linarith
        · filter_upwards [h2.2] with u hu; simp only [D, hGE] at hu; linarith
    · show θ j (F (toDisc (p.extend u))) ≠ 0
      rw [p.extend_apply hu]
      exact connectedComponentIn_subset (W j) _ (hp ⟨u, hu⟩)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i x hx y hy hm hxy hx0 hy0 hC hdir
  by_cases hgap : ∀ z ∈ s, z ∉ Ioo x y
  · exact ⟨i, x, hx, y, hy, hxy, hgap, hx0, hy0, hC, hdir⟩
  push Not at hgap
  obtain ⟨z, hz, hzxy⟩ := hgap
  obtain ⟨j, hj⟩ := hz0 z hz
  have hless : ∀ a ∈ s, ∀ b : ℝ, x ≤ a → b ≤ y → a ∈ Ioo x y ∨ b ∈ Ioo x y → b ∈ s →
      (s.filter (· ∈ Ioo a b)).card < m := fun a ha b hxa hby h hb => by
    rw [← hm]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.monotone_filter_right s (fun u _ hu => Ioo_subset_Ioo hxa hby hu), fun e => ?_⟩)
    rcases h with h | h
    · exact absurd (Finset.ext_iff.1 e a |>.2 (Finset.mem_filter.2 ⟨ha, h⟩)) (by simp)
    · exact absurd (Finset.ext_iff.1 e b |>.2 (Finset.mem_filter.2 ⟨hb, h⟩)) (by simp)
  by_cases hsame : j = i ∧ E z ∈ C i x
  · obtain ⟨rfl, hzC⟩ := hsame
    have e : C j z = C j x := (connectedComponentIn_eq hzC).symm
    rcases hD z hz j hj, hdir with ⟨hzr | hzr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ih _ (hless x hx z le_rfl hzxy.2.le (Or.inr hzxy) hz) j x hx z hz rfl hzxy.1 hx0 hj
        hzC (Or.inl ⟨h1, hzr⟩)
    · exact ih _ (hless z hz y hzxy.1.le le_rfl (Or.inl hzxy) hy) j z hz y hy rfl hzxy.2 hj hy0
        (e ▸ hC) (Or.inr ⟨hzr, h2⟩)
    · exact ih _ (hless z hz y hzxy.1.le le_rfl (Or.inl hzxy) hy) j z hz y hy rfl hzxy.2 hj hy0
        (e ▸ hC) (Or.inl ⟨hzr, h2⟩)
    · exact ih _ (hless x hx z le_rfl hzxy.2.le (Or.inr hzxy) hz) j x hx z hz rfl hzxy.1 hx0 hj
        hzC (Or.inr ⟨h1, hzr⟩)
  have hdis : Disjoint (C i x) (C j z) := by
    refine disjoint_left.2 fun w hw hw' => hsame ?_
    obtain rfl : j = i := by
      by_contra hne'
      exact disjoint_left.1 (hdisj hne') (show θ j (G w) ≠ 0 from
        connectedComponentIn_subset (W j) _ hw')
        (show θ i (G w) ≠ 0 from connectedComponentIn_subset (W i) _ hw)
    refine ⟨rfl, ?_⟩
    simp only [C]
    rw [connectedComponentIn_eq hw, ← connectedComponentIn_eq hw']
    exact mem_connectedComponentIn (hmidW j z hj)
  have hxC : E x ∈ C i x := mem_connectedComponentIn (hmidW i x hx0)
  obtain ⟨a, ha, b, hb, haxy, hbxy, hab, ha0, hb0, hCab, hdir'⟩ :=
    hpair j z hz hj x y hzxy (Icc_subset_Icc (hs hx).1.le (hs hy).2.le)
      (fun t _ ht _ => disjoint_left.1 hdis (by rcases ht with rfl | rfl <;> assumption))
      (Or.inr ⟨C i x, isPreconnected_connectedComponentIn, hdis, hxC, hC⟩)
  exact ih _ (hless a ha b haxy.1.le hbxy.2.le (Or.inl haxy) hb) j a ha b hb rfl hab ha0 hb0 hCab
    hdir'

end WaldhausenSphere

end
