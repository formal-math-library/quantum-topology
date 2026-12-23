import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# The runs of a marked plane diagram outside a neighbourhood of a crossing

Let the code `P` be placed on the plane diagram `D` (`Diagram.PD.IsMarking`), let `c` be a crossing
of `P` and let `U` be a region of the plane that meets `D` exactly in four half branches of the
crossing `c`: the half branch of the dart `(c, i)` starts at the crossing, leaves it in the
direction of the dart and has the parameter length `len i`; its end is a *port*.

Every arc of the code then gives a run of `D` outside `U`: the arc from a dart `d` to the dart
`P.edge d`, shortened by the half branches at those of its ends that lie at `c`.

## Main definitions

* `Diagram.dirSign`: the sign `±1` of a direction along a parametrized curve.
* `Diagram.PD.runStart`: the parameter point where the outside run of a dart starts.

## Main results

* `Diagram.PD.IsMarking.exists_outside_run`: the outside run of a dart `d` ends at the start of
  the outside run of `P.edge d`, stays outside `U` and meets no crossing on the way.
* `Diagram.PD.IsMarking.notMem_of_fst_ne`: the crossings other than `c` lie outside `U`.
* `Diagram.PD.not_sameParam_port_of_outside`: a port is not an inner point of a run outside `U`.
-/

open Set

namespace Diagram

/-- The sign of a direction: `1` along the parametrization, `-1` against it. -/
def dirSign (b : Bool) : ℝ := if b then 1 else -1

/-- The sign of a direction is `1` or `-1`. -/
theorem dirSign_eq (b : Bool) : dirSign b = 1 ∨ dirSign b = -1 := by
  cases b <;> simp [dirSign]

/-- The opposite direction has the opposite sign. -/
theorem dirSign_not (b : Bool) : dirSign (!b) = -dirSign b := by
  cases b <;> simp [dirSign]

namespace PD

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ}

/-- The parameter point at which the outside run of the dart `d` starts: the crossing of `d`, or,
for a dart at the crossing `c`, the end of its half branch of length `len`. -/
def runStart (o : P.Orientation) (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (c : P.Crossing)
    (len : ZMod 4 → ℝ) (d : P.Dart) : Fin n × ℝ :=
  (comp d, par d + dirSign (o.out d) * (if d.1 = c then len d.2 else 0))

/-- A dart at the parameter point of a dart of the crossing `c` is a dart of `c`. -/
private theorem IsMarking.fst_eq_of_sameParam (hm : P.IsMarking o D comp par) {c : P.Crossing}
    {x : P.Dart} {i : ZMod 4} (hs : SameParam (comp x) (comp (c, i)) (par x) (par (c, i))) :
    x.1 = c := by
  rcases hm.eq_or_eq_opp hs with h | h
  · rw [← h]
  · exact (congrArg Prod.fst h).symm

/-- Two darts at the same parameter point that are directed alike are equal. -/
private theorem IsMarking.eq_of_sameParam_of_out (hm : P.IsMarking o D comp par) {x y : P.Dart}
    (hs : SameParam (comp x) (comp y) (par x) (par y)) (ho : o.out x = o.out y) : x = y := by
  rcases hm.eq_or_eq_opp hs with h | h
  · exact h.symm
  · rw [h, o.out_opp] at ho
    cases hx : o.out x <;> simp [hx] at ho

/-- The half branch of a dart lies in `U`; it is empty for a dart that is not at `c`. -/
private theorem branch_mem {c : P.Crossing} {U : Set (EuclideanSpace ℝ (Fin 2))} {len : ZMod 4 → ℝ}
    (hmem : ∀ i θ, 0 ≤ θ → θ < len i →
      D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∈ U)
    (x : P.Dart) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < if x.1 = c then len x.2 else 0) :
    D (comp x) (par x + dirSign (o.out x) * θ) ∈ U := by
  obtain ⟨c', i⟩ := x
  by_cases h : c' = c
  · subst h
    rw [if_pos rfl] at h1
    exact hmem i θ h0 h1
  · rw [if_neg h] at h1
    exact absurd h1 (not_lt.mpr h0)

/-- The half branch of a dart meets no crossing after its start. -/
private theorem branch_notMem_crossings {c : P.Crossing} {len : ZMod 4 → ℝ}
    (hfree : ∀ i θ, 0 < θ → θ ≤ len i →
      D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∉ D.crossings)
    (x : P.Dart) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ if x.1 = c then len x.2 else 0) :
    D (comp x) (par x + dirSign (o.out x) * θ) ∉ D.crossings := by
  obtain ⟨c', i⟩ := x
  by_cases h : c' = c
  · subst h
    rw [if_pos rfl] at h1
    exact hfree i θ h0 h1
  · rw [if_neg h] at h1
    exact absurd h1 (not_le.mpr h0)

/-- The outside run of a dart `d` along which the curve leaves its crossing: the arc from `d` to
the next crossing, met at the dart `e`, shortened by the half branches at its two ends. -/
private theorem IsMarking.exists_outside_run_aux (hm : P.IsMarking o D comp par) (c : P.Crossing)
    {U : Set (EuclideanSpace ℝ (Fin 2))} {len : ZMod 4 → ℝ} (hlen : ∀ i, 0 < len i)
    (hmem : ∀ i θ, 0 ≤ θ → θ < len i →
      D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∈ U)
    (hport : ∀ i, D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * len i) ∉ U)
    (hfree : ∀ i θ, 0 < θ → θ ≤ len i →
      D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∉ D.crossings)
    (hcover : ∀ k s, D k s ∈ U → ∃ i θ, 0 ≤ θ ∧ θ < len i ∧
      SameParam k (comp (c, i)) s (par (c, i) + dirSign (o.out (c, i)) * θ))
    (hne : ∀ i i', i ≠ i' → ¬ SameParam (comp (c, i)) (comp (c, i'))
      (par (c, i) + dirSign (o.out (c, i)) * len i)
      (par (c, i') + dirSign (o.out (c, i')) * len i'))
    {d e : P.Dart} (hde : e ≠ d) (hd : o.out d = true) (he : o.out e = false) {δ : ℝ}
    (hδ : 0 < δ) (hs : SameParam (comp e) (comp d) (par e) (par d + δ))
    (h6 : ∀ θ ∈ Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings) :
    ∃ L > 0, SameParam (comp e) (comp d) (par e - (if e.1 = c then len e.2 else 0))
        (par d + (if d.1 = c then len d.2 else 0) + L) ∧
      (∀ t ∈ Icc 0 L, D (comp d) (par d + (if d.1 = c then len d.2 else 0) + t) ∉ U) ∧
      ∀ t ∈ Ioo 0 L, D (comp d) (par d + (if d.1 = c then len d.2 else 0) + t) ∉
        D.crossings := by
  obtain ⟨hce, k₀, hk₀⟩ := hs
  have hsd : dirSign (o.out d) = 1 := by simp [dirSign, hd]
  have hse : dirSign (o.out e) = -1 := by simp [dirSign, he]
  -- the half branches of `d` and of `e`
  have hαU : ∀ θ, 0 ≤ θ → θ < (if d.1 = c then len d.2 else 0) → D (comp d) (par d + θ) ∈ U := by
    intro θ h0 h1
    have h := branch_mem hmem d h0 h1
    rwa [hsd, one_mul] at h
  have hαX : ∀ θ, 0 < θ → θ ≤ (if d.1 = c then len d.2 else 0) →
      D (comp d) (par d + θ) ∉ D.crossings := by
    intro θ h0 h1
    have h := branch_notMem_crossings hfree d h0 h1
    rwa [hsd, one_mul] at h
  have hωU : ∀ θ, 0 ≤ θ → θ < (if e.1 = c then len e.2 else 0) → D (comp e) (par e - θ) ∈ U := by
    intro θ h0 h1
    have h := branch_mem hmem e h0 h1
    rwa [hse, neg_one_mul, ← sub_eq_add_neg] at h
  have hωX : ∀ θ, 0 < θ → θ ≤ (if e.1 = c then len e.2 else 0) →
      D (comp e) (par e - θ) ∉ D.crossings := by
    intro θ h0 h1
    have h := branch_notMem_crossings hfree e h0 h1
    rwa [hse, neg_one_mul, ← sub_eq_add_neg] at h
  have hαeq : d.1 = c → (if d.1 = c then len d.2 else 0) = len d.2 := fun h => if_pos h
  have hωeq : e.1 = c → (if e.1 = c then len e.2 else 0) = len e.2 := fun h => if_pos h
  have hα0 : 0 ≤ (if d.1 = c then len d.2 else 0) := by
    split_ifs
    exacts [(hlen _).le, le_rfl]
  have hω0 : 0 ≤ (if e.1 = c then len e.2 else 0) := by
    split_ifs
    exacts [(hlen _).le, le_rfl]
  -- the two ends of the arc are crossings
  have hXd : D (comp d) (par d) ∈ D.crossings := hm.mem_crossings d
  have hXe : D (comp e) (par e) ∈ D.crossings := hm.mem_crossings e
  -- the half branches are shorter than the arc
  have hA : (if d.1 = c then len d.2 else 0) < δ := by
    by_contra h
    refine hαX δ hδ (not_lt.mp h) ?_
    rw [← D.apply_eq_of_sameParam
      (⟨hce, k₀, hk₀⟩ : SameParam (comp e) (comp d) (par e) (par d + δ))]
    exact hXe
  have hB : (if e.1 = c then len e.2 else 0) < δ := by
    by_contra h
    refine hωX δ hδ (not_lt.mp h) ?_
    rw [D.apply_eq_of_sameParam (⟨hce, k₀, by linarith⟩ :
      SameParam (comp e) (comp d) (par e - δ) (par d))]
    exact hXd
  have hC : (if d.1 = c then len d.2 else 0) + (if e.1 = c then len e.2 else 0) < δ := by
    by_contra h
    rw [not_lt] at h
    by_cases h1 : d.1 = c
    · by_cases h2 : e.1 = c
      · obtain ⟨cd, i⟩ := d
        obtain ⟨ce, j⟩ := e
        obtain rfl : c = cd := h1.symm
        obtain rfl : c = ce := h2.symm
        have hij : i ≠ j := fun hij => hde (by rw [hij])
        have e1 : (if (c, i).1 = c then len (c, i).2 else 0) = len i := if_pos rfl
        have e2 : (if (c, j).1 = c then len (c, j).2 else 0) = len j := if_pos rfl
        rw [e1, e2] at h
        rw [e2] at hωU
        have hp := hport i
        rw [hsd, one_mul] at hp
        rcases h.lt_or_eq with hlt | heq
        · refine hp ?_
          rw [← D.apply_eq_of_sameParam (⟨hce, k₀, by linarith⟩ :
            SameParam (comp (c, j)) (comp (c, i)) (par (c, j) - (δ - len i))
              (par (c, i) + len i))]
          exact hωU _ (by linarith) (by linarith)
        · refine hne i j hij ?_
          rw [hsd, hse]
          exact ⟨hce.symm, -k₀, by push_cast; linarith⟩
      · rw [if_neg h2, add_zero] at h
        exact absurd hA (not_lt.mpr h)
    · rw [if_neg h1, zero_add] at h
      exact absurd hB (not_lt.mpr h)
  generalize (if d.1 = c then len d.2 else 0) = α at *
  generalize (if e.1 = c then len e.2 else 0) = ω at *
  refine ⟨δ - α - ω, by linarith, ⟨hce, k₀, by linarith⟩, ?_, ?_⟩
  · -- the run stays outside `U`
    rintro t ⟨ht0, ht1⟩ hU
    obtain ⟨i, θ, hθ0, hθ, hci, m, hm'⟩ := hcover _ _ hU
    cases hio : o.out (c, i)
    · -- the half branch runs against the parametrization
      have hsi : dirSign (o.out (c, i)) = -1 := by simp [dirSign, hio]
      rw [hsi] at hm'
      rcases lt_or_ge (α + t + θ) δ with hlt | hge
      · rcases (add_nonneg (add_nonneg hα0 ht0) hθ0).eq_or_lt with h0 | hpos
        · have hsame : SameParam (comp d) (comp (c, i)) (par d) (par (c, i)) :=
            ⟨hci, m, by linarith⟩
          have h1 := hαeq (hm.fst_eq_of_sameParam hsame)
          have h2 := hlen d.2
          linarith
        · refine h6 (α + t + θ) ⟨hpos, hlt⟩ ?_
          rw [D.apply_eq_of_sameParam (⟨hci, m, by linarith⟩ :
            SameParam (comp d) (comp (c, i)) (par d + (α + t + θ)) (par (c, i)))]
          exact hm.mem_crossings (c, i)
      · have hsame : SameParam (comp e) (comp (c, i)) (par e)
            (par (c, i) + -1 * (α + t + θ - δ)) :=
          ⟨hce.trans hci, k₀ + m, by push_cast; linarith⟩
        rcases hge.eq_or_lt with h0 | hpos
        · rw [← h0, sub_self, mul_zero, add_zero] at hsame
          have hei : e = (c, i) := hm.eq_of_sameParam_of_out hsame (he.trans hio.symm)
          have h1 := hωeq (by rw [hei])
          rw [hei] at h1
          linarith
        · have hX := hfree i (α + t + θ - δ) (by linarith) (by linarith)
          rw [hsi, ← D.apply_eq_of_sameParam hsame] at hX
          exact hX hXe
    · -- the half branch runs along the parametrization
      have hsi : dirSign (o.out (c, i)) = 1 := by simp [dirSign, hio]
      rw [hsi] at hm'
      rcases le_or_gt (α + t) θ with hle | hgt
      · have hsame : SameParam (comp d) (comp (c, i)) (par d) (par (c, i) + 1 * (θ - α - t)) :=
          ⟨hci, m, by linarith⟩
        rcases hle.eq_or_lt with h0 | hpos
        · have hsame' : SameParam (comp d) (comp (c, i)) (par d) (par (c, i)) :=
            ⟨hci, m, by linarith⟩
          have hdi : d = (c, i) := hm.eq_of_sameParam_of_out hsame' (hd.trans hio.symm)
          have h1 := hαeq (by rw [hdi])
          rw [hdi] at h1
          linarith
        · have hX := hfree i (θ - α - t) (by linarith) (by linarith)
          rw [hsi, ← D.apply_eq_of_sameParam hsame] at hX
          exact hX hXd
      · rcases lt_or_ge (α + t - θ) δ with hlt | hge
        · refine h6 (α + t - θ) ⟨by linarith, hlt⟩ ?_
          rw [D.apply_eq_of_sameParam (⟨hci, m, by linarith⟩ :
            SameParam (comp d) (comp (c, i)) (par d + (α + t - θ)) (par (c, i)))]
          exact hm.mem_crossings (c, i)
        · have hsame : SameParam (comp e) (comp (c, i)) (par e) (par (c, i)) :=
            ⟨hce.trans hci, k₀ + m, by push_cast; linarith⟩
          have h1 := hωeq (hm.fst_eq_of_sameParam hsame)
          have h2 := hlen e.2
          linarith
  · -- the run meets no crossing
    rintro t ⟨ht0, ht1⟩
    have h := h6 (α + t) ⟨by linarith, by linarith⟩
    rwa [← add_assoc] at h

/-- **The outside runs.**  Let the region `U` of the plane meet the diagram exactly in the four
half branches of the crossing `c`, of parameter lengths `len i`, whose ends lie outside `U`, are
four different parameter points, and which meet no crossing but `c`.  Then from the start of the
outside run of a dart `d`, in the direction of `d`, the curve reaches the start of the outside run
of the dart `P.edge d` at the other end of the arc, without entering `U` and without meeting a
crossing on the way. -/
theorem IsMarking.exists_outside_run (hm : P.IsMarking o D comp par) (c : P.Crossing)
    {U : Set (EuclideanSpace ℝ (Fin 2))} {len : ZMod 4 → ℝ} (hlen : ∀ i, 0 < len i)
    (hmem : ∀ i θ, 0 ≤ θ → θ < len i →
      D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∈ U)
    (hport : ∀ i, D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * len i) ∉ U)
    (hfree : ∀ i θ, 0 < θ → θ ≤ len i →
      D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∉ D.crossings)
    (hcover : ∀ k s, D k s ∈ U → ∃ i θ, 0 ≤ θ ∧ θ < len i ∧
      SameParam k (comp (c, i)) s (par (c, i) + dirSign (o.out (c, i)) * θ))
    (hne : ∀ i i', i ≠ i' → ¬ SameParam (comp (c, i)) (comp (c, i'))
      (par (c, i) + dirSign (o.out (c, i)) * len i)
      (par (c, i') + dirSign (o.out (c, i')) * len i'))
    (d : P.Dart) :
    ∃ L > 0, SameParam (runStart o comp par c len (P.edge d)).1 (runStart o comp par c len d).1
        (runStart o comp par c len (P.edge d)).2
        ((runStart o comp par c len d).2 + dirSign (o.out d) * L) ∧
      (∀ t ∈ Icc 0 L, D (runStart o comp par c len d).1
        ((runStart o comp par c len d).2 + dirSign (o.out d) * t) ∉ U) ∧
      ∀ t ∈ Ioo 0 L, D (runStart o comp par c len d).1
        ((runStart o comp par c len d).2 + dirSign (o.out d) * t) ∉ D.crossings := by
  have h6 := hm.2.2.2.2.2.1
  cases hd : o.out d
  · -- the curve arrives along `d`: it leaves the other end of the arc
    have he : o.out (P.edge d) = true := by rw [o.out_edge, hd]; rfl
    obtain ⟨δ, hδ, hs, hX⟩ := h6 (P.edge d) he
    rw [P.edge_edge] at hs
    obtain ⟨L, hL, ⟨hc, k, hk⟩, hU, hXL⟩ := hm.exists_outside_run_aux c hlen hmem hport hfree
      hcover hne (P.edge_ne d).symm he hd hδ hs hX
    have h1 : dirSign false = -1 := by simp [dirSign]
    have h2 : dirSign true = 1 := by simp [dirSign]
    simp only [runStart, hd, he, h1, h2, one_mul, neg_one_mul]
    refine ⟨L, hL, ⟨hc.symm, -k, by push_cast; linarith⟩, fun t ht => ?_, fun t ht => ?_⟩
    · rw [D.apply_eq_of_sameParam (⟨hc, k, by linarith⟩ : SameParam (comp d) (comp (P.edge d))
        (par d + -(if d.1 = c then len d.2 else 0) + -t)
        (par (P.edge d) + (if (P.edge d).1 = c then len (P.edge d).2 else 0) + (L - t)))]
      exact hU (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [D.apply_eq_of_sameParam (⟨hc, k, by linarith⟩ : SameParam (comp d) (comp (P.edge d))
        (par d + -(if d.1 = c then len d.2 else 0) + -t)
        (par (P.edge d) + (if (P.edge d).1 = c then len (P.edge d).2 else 0) + (L - t)))]
      exact hXL (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · -- the curve leaves along `d`
    have he : o.out (P.edge d) = false := by rw [o.out_edge, hd]; rfl
    obtain ⟨δ, hδ, hs, hX⟩ := h6 d hd
    obtain ⟨L, hL, hS, hU, hXL⟩ := hm.exists_outside_run_aux c hlen hmem hport hfree hcover hne
      (P.edge_ne d) hd he hδ hs hX
    have h1 : dirSign false = -1 := by simp [dirSign]
    have h2 : dirSign true = 1 := by simp [dirSign]
    simp only [runStart, hd, he, h1, h2, one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact ⟨L, hL, hS, hU, hXL⟩

/-- The crossings other than `c` lie outside a region `U` of the plane that meets the diagram
only in half branches of `c` without further crossings. -/
theorem IsMarking.notMem_of_fst_ne (hm : P.IsMarking o D comp par) (c : P.Crossing)
    {U : Set (EuclideanSpace ℝ (Fin 2))} {len : ZMod 4 → ℝ}
    (hfree : ∀ i θ, 0 < θ → θ ≤ len i →
      D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∉ D.crossings)
    (hcover : ∀ k s, D k s ∈ U → ∃ i θ, 0 ≤ θ ∧ θ < len i ∧
      SameParam k (comp (c, i)) s (par (c, i) + dirSign (o.out (c, i)) * θ))
    {d : P.Dart} (hd : d.1 ≠ c) : D (comp d) (par d) ∉ U := by
  intro hU
  obtain ⟨i, θ, hθ0, hθ, hs⟩ := hcover _ _ hU
  rcases hθ0.eq_or_lt with rfl | hpos
  · rw [mul_zero, add_zero] at hs
    exact hd (hm.fst_eq_of_sameParam hs)
  · refine hfree i θ hpos hθ.le ?_
    rw [← D.apply_eq_of_sameParam hs]
    exact hm.mem_crossings d

/-- An end of a half branch is not an inner point of a run outside `U`: if the curve through
the parameter point `(k, s₀)` stays in `U` for the parameter length `l₀` in the direction `ρ₀`,
the parameter point that it reaches then is no inner point of a run that stays outside `U`. -/
theorem not_sameParam_port_of_outside (D : PlaneDiagram n) {U : Set (EuclideanSpace ℝ (Fin 2))}
    {k : Fin n} {s₀ ρ₀ l₀ : ℝ}
    (hρ₀ : ρ₀ = 1 ∨ ρ₀ = -1) (hl₀ : 0 < l₀)
    (hmem : ∀ θ, 0 ≤ θ → θ < l₀ → D k (s₀ + ρ₀ * θ) ∈ U)
    {x : Fin n × ℝ} {ρ L t : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hout : ∀ t ∈ Icc 0 L, D x.1 (x.2 + ρ * t) ∉ U) (ht : t ∈ Ioo 0 L) :
    ¬ SameParam x.1 k (x.2 + ρ * t) (s₀ + ρ₀ * l₀) := by
  rintro ⟨hk, m, hm⟩
  obtain ⟨ht0, ht1⟩ := ht
  -- go back by `s` from the end into the half branch
  obtain ⟨s, hs0, hst, hsL, hsl⟩ : ∃ s : ℝ, 0 < s ∧ s < t ∧ s < L - t ∧ s < l₀ :=
    ⟨min (min t (L - t)) l₀ / 2, by positivity, by
      have := min_le_left (min t (L - t)) l₀
      have := min_le_left t (L - t)
      have : 0 < min (min t (L - t)) l₀ := lt_min (lt_min ht0 (by linarith)) hl₀
      linarith, by
      have := min_le_left (min t (L - t)) l₀
      have := min_le_right t (L - t)
      have : 0 < min (min t (L - t)) l₀ := lt_min (lt_min ht0 (by linarith)) hl₀
      linarith, by
      have := min_le_right (min t (L - t)) l₀
      have : 0 < min (min t (L - t)) l₀ := lt_min (lt_min ht0 (by linarith)) hl₀
      linarith⟩
  have hρρ : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hmem' : t - ρ * ρ₀ * s ∈ Icc 0 L := by
    rcases hρ with rfl | rfl <;> rcases hρ₀ with rfl | rfl <;> constructor <;> linarith
  refine hout _ hmem' ?_
  have hsame : SameParam x.1 k (x.2 + ρ * (t - ρ * ρ₀ * s)) (s₀ + ρ₀ * (l₀ - s)) := by
    refine ⟨hk, m, ?_⟩
    have h : ρ * (t - ρ * ρ₀ * s) = ρ * t - ρ * ρ * ρ₀ * s := by ring
    rw [h, hρρ]
    linarith
  rw [D.apply_eq_of_sameParam hsame]
  exact hmem _ (by linarith) (by linarith)

end PD

end Diagram
