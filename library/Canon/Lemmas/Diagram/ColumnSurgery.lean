/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.ColumnRuns
import Canon.Lemmas.Diagram.LinkTransport
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Diagram.ResolveOriented

/-!
# Smoothing a crossing of a link diagram by a surgery on the link

Let a code `(P, o)` be read off the vertical projection `D` of a link `K` of `ℝ³`, and let `c` be a
crossing of `P`.  Let `K'` be a second link which has the points of `K` outside the column over a
closed region of the plane, while over a larger region `U`, where `D` is nothing but the two
branches of the crossing, `K'` is two arcs that join the four ends of the branches in pairs, as
one of the two smoothings of `c` joins the darts.  Then the projection of `K'`, whatever its
parametrization, has the smoothed code `P.resolve c β`, with some directions of its darts.

No curve is constructed: the given link `K'` is marked directly.  Outside the column the two
links are the same curves, up to the parameter, so that every run of `D` between two crossings or
ends of branches is carried to a run of the new diagram; the arcs of the smoothed code are chains
of such runs and of arcs over `U`.

## Main definitions and results

* `Diagram.Run`: a run on the circles from one parameter point to another, through points with a
  given property.
* `Diagram.PD.IsColumnSurgery`: the surgery data.
* `Diagram.PD.IsColumnSurgery.resolveEdge_run`: the arcs of the smoothed code on the new diagram.
* `Diagram.PD.IsColumnSurgery.loops_eq`: the count of the components without crossings.
* `Diagram.PD.IsColumnSurgery.exists_presents`: the new diagram has the smoothed code, with the
  directions of the old darts when the new link runs along the old one in its direction.
-/

open scoped Manifold ContDiff

open Set

namespace Diagram

/-- From the parameter point `x`, in the direction `τ`, the circle reaches the parameter point
`y` through points with the property `p`. -/
def Run {n : ℕ} (p : Fin n × ℝ → Prop) (x y : Fin n × ℝ) (τ : ℝ) : Prop :=
  ∃ δ > 0, SameParam y.1 x.1 y.2 (x.2 + τ * δ) ∧ ∀ θ ∈ Ioo 0 δ, p (x.1, x.2 + τ * θ)

/-- A run through points with a property is a run through points with a weaker property. -/
theorem Run.mono {n : ℕ} {p p' : Fin n × ℝ → Prop} {x y : Fin n × ℝ} {τ : ℝ} (h : Run p x y τ)
    (hp : ∀ z, p z → p' z) : Run p' x y τ := by
  obtain ⟨δ, hδ, hs, hθ⟩ := h
  exact ⟨δ, hδ, hs, fun θ hθ' => hp _ (hθ θ hθ')⟩

/-- The two ends of a run lie on the same circle. -/
theorem Run.fst_eq {n : ℕ} {p : Fin n × ℝ → Prop} {x y : Fin n × ℝ} {τ : ℝ} (h : Run p x y τ) :
    y.1 = x.1 := by
  obtain ⟨δ, -, hs, -⟩ := h
  exact hs.1

/-- Runs in the same direction can be joined. -/
theorem Run.trans {n : ℕ} {p : Fin n × ℝ → Prop} (hp : ∀ i j s t, SameParam i j s t → p (i, s) →
    p (j, t)) {x y z : Fin n × ℝ} {τ : ℝ} (h : Run p x y τ) (hy : p y) (h' : Run p y z τ) :
    Run p x z τ := by
  obtain ⟨δ₁, hδ₁, hs₁, h₁⟩ := h
  obtain ⟨δ₂, hδ₂, hs₂, h₂⟩ := h'
  refine ⟨δ₁ + δ₂, by positivity, ?_, fun θ hθ => ?_⟩
  · obtain ⟨e₁, k₁, hk₁⟩ := hs₁
    obtain ⟨e₂, k₂, hk₂⟩ := hs₂
    exact ⟨e₂.trans e₁, k₁ + k₂, by push_cast; linarith⟩
  · rcases lt_trichotomy θ δ₁ with hlt | heq | hgt
    · exact h₁ θ ⟨hθ.1, hlt⟩
    · subst heq
      exact hp _ _ _ _ hs₁ hy
    · refine hp _ _ _ _ ?_ (h₂ (θ - δ₁) ⟨by linarith, by linarith [hθ.2]⟩)
      obtain ⟨e₁, k₁, hk₁⟩ := hs₁
      exact ⟨e₁, k₁, by linarith⟩

/-- A run that comes back to its start passes through every point of its circle. -/
theorem Run.forall_of_closed {n : ℕ} {p : Fin n × ℝ → Prop} (hp : ∀ i j s t, SameParam i j s t →
    p (i, s) → p (j, t)) {x : Fin n × ℝ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (h : Run p x x τ)
    (hx : p x) (θ : ℝ) : p (x.1, θ) := by
  obtain ⟨δ, hδ, ⟨-, k, hk⟩, hθ⟩ := h
  have hpi := Real.two_pi_pos
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  -- the run is at least one period long
  have hδ2 : 2 * Real.pi ≤ δ := by
    rcases hτ with rfl | rfl
    · have h1 : δ = -(k : ℝ) * (2 * Real.pi) := by linarith
      have hk0 : (k : ℝ) < 0 := by
        by_contra hh
        rw [not_lt] at hh
        nlinarith
      have hk1 : k ≤ -1 := by
        have : k < 0 := by exact_mod_cast hk0
        omega
      have hk2 : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      nlinarith
    · have h1 : δ = (k : ℝ) * (2 * Real.pi) := by linarith
      have hk0 : 0 < (k : ℝ) := by
        by_contra hh
        rw [not_lt] at hh
        nlinarith
      have hk1 : 1 ≤ k := by
        have : 0 < k := by exact_mod_cast hk0
        omega
      have hk2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
  -- reduce the parameter to the first period of the run
  set u := τ * (θ - x.2) with hu
  set l := ⌊u / (2 * Real.pi)⌋ with hl
  have h0 : 0 ≤ u - l * (2 * Real.pi) := by
    have h3 : (l : ℝ) * (2 * Real.pi) ≤ u / (2 * Real.pi) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (Int.floor_le _) hpi.le
    rw [div_mul_cancel₀ u hpi.ne'] at h3
    linarith
  have h1 : u - l * (2 * Real.pi) < 2 * Real.pi := by
    have h3 : u / (2 * Real.pi) * (2 * Real.pi) < ((l : ℝ) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hpi
    rw [div_mul_cancel₀ u hpi.ne'] at h3
    linarith
  have hsame : ∃ k' : ℤ, x.2 + τ * (u - l * (2 * Real.pi)) - θ = k' * (2 * Real.pi) := by
    have e : x.2 + τ * (u - l * (2 * Real.pi)) - θ = -(τ * l) * (2 * Real.pi) := by
      have : τ * u = θ - x.2 := by rw [hu, ← mul_assoc, hτ2, one_mul]
      linear_combination this
    rcases hτ with rfl | rfl
    · exact ⟨-l, by rw [e]; push_cast; ring⟩
    · exact ⟨l, by rw [e]; ring⟩
  rcases h0.eq_or_lt with h00 | hpos
  · obtain ⟨k', hk'⟩ := hsame
    rw [← h00, mul_zero, add_zero] at hk'
    exact hp x.1 x.1 x.2 θ ⟨rfl, k', hk'⟩ hx
  · exact hp _ _ _ _ ⟨rfl, hsame⟩ (hθ _ ⟨hpos, lt_of_lt_of_le h1 hδ2⟩)

namespace PD

variable {n n' : ℕ} {P : PD} {o : P.Orientation}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  {D : PlaneDiagram n} {E : PlaneDiagram n'} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  {c : P.Crossing} {β : Bool} {C U : Set (EuclideanSpace ℝ (Fin 2))} {len : ZMod 4 → ℝ}
  {q : ZMod 4 → Fin n' × ℝ} {ν m : ZMod 4 → ℝ}

/-- **A surgery on a link over a region of the plane that smooths a crossing of its diagram.**
The code `(P, o)` is placed by `comp`, `par` on the projection `D` of the link `K`, and `c` is a
crossing of `P`.  The links `K` and `K'` have the same points outside the column over the closed
region `C` of the plane, and `C ⊆ U`.

*Old side.*  Over `U` the diagram `D` is the four half branches of the crossing `c`: the dart
`(c, i)` leaves the crossing in the direction `dirSign (o.out (c, i))` of the parameter, stays in
`U` for the parameter length `len i` and meets no crossing up to its end, which is outside `U`;
the four ends are different points of the circles.

*New side.*  `q i` is a parameter point of `K'` over the end of the half branch of `(c, i)`.
From `q i`, in the direction `ν i` of the parameter, the link `K'` runs over `U` for the
parameter length `m i` and arrives at `q j`, where `(c, j)` is the dart joined to `(c, i)` by the
smoothing `β` of `c`.  Every component of `K'` that passes over `U` contains one of the `q i`, and
the projection of `K'` has no double point in `U`. -/
structure IsColumnSurgery (P : PD) (o : P.Orientation)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
    (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (c : P.Crossing) (β : Bool)
    (C U : Set (EuclideanSpace ℝ (Fin 2))) (len : ZMod 4 → ℝ) (q : ZMod 4 → Fin n' × ℝ)
    (ν m : ZMod 4 → ℝ) : Prop where
  /-- The region outside of which the two links agree is closed. -/
  isClosed : IsClosed C
  /-- The half branches and the arcs are described over a larger region. -/
  subset : C ⊆ U
  /-- Outside the column over `C` the two links have the same points. -/
  carrier_iff : ∀ p, vertProj p ∉ C → (p ∈ K.carrier ↔ p ∈ K'.carrier)
  /-- The half branches have positive length. -/
  len_pos : ∀ i, 0 < len i
  /-- The half branches lie over `U`. -/
  branch_mem : ∀ i θ, 0 ≤ θ → θ < len i →
    D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∈ U
  /-- The ends of the half branches are outside `U`. -/
  port_notMem : ∀ i, D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * len i) ∉ U
  /-- A half branch meets no crossing after the crossing `c`, up to its end. -/
  branch_notMem_crossings : ∀ i θ, 0 < θ → θ ≤ len i →
    D (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * θ) ∉ D.crossings
  /-- A point of the old diagram in `U` lies on a half branch. -/
  cover : ∀ k s, D k s ∈ U → ∃ i θ, 0 ≤ θ ∧ θ < len i ∧
    SameParam k (comp (c, i)) s (par (c, i) + dirSign (o.out (c, i)) * θ)
  /-- The ends of the four half branches are different points of the circles. -/
  port_ne : ∀ i i', i ≠ i' → ¬ SameParam (comp (c, i)) (comp (c, i'))
    (par (c, i) + dirSign (o.out (c, i)) * len i) (par (c, i') + dirSign (o.out (c, i')) * len i')
  /-- The new link passes through the ends of the half branches, at the parameter points `q i`. -/
  port_eq : ∀ i, K' (q i).1 (q i).2 =
    K (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * len i)
  /-- The direction in which an arc leaves its end is a direction of the parameter. -/
  sign : ∀ i, ν i = 1 ∨ ν i = -1
  /-- The arcs have positive length. -/
  arc_pos : ∀ i, 0 < m i
  /-- The arc that leaves the end of the half branch of a dart arrives at the end of the half
  branch of the dart joined to it by the smoothing. -/
  arc_end : ∀ i, SameParam (q (P.smooth (fun _ => β) (c, i)).2).1 (q i).1
    (q (P.smooth (fun _ => β) (c, i)).2).2 ((q i).2 + ν i * m i)
  /-- The arcs lie over `U`. -/
  arc_mem : ∀ i θ, 0 < θ → θ < m i → vertProj (K' (q i).1 ((q i).2 + ν i * θ)) ∈ U
  /-- A component of the new link that passes over `U` contains an end of an arc. -/
  cover' : ∀ j θ, vertProj (K' j θ) ∈ U → ∃ i, (q i).1 = j
  /-- The projection of the new link has no double point in `U`. -/
  inj' : ∀ j θ j' θ', vertProj (K' j θ) ∈ U → vertProj (K' j θ) = vertProj (K' j' θ') →
    SameParam j j' θ θ'

/-- The points of the new diagram outside `U` that are neither crossings nor ends of arcs. -/
def Plain (E : PlaneDiagram n') (U : Set (EuclideanSpace ℝ (Fin 2))) (q : ZMod 4 → Fin n' × ℝ)
    (y : Fin n' × ℝ) : Prop :=
  E y.1 y.2 ∉ U ∧ E y.1 y.2 ∉ E.crossings ∧ ∀ i, ¬ SameParam y.1 (q i).1 y.2 (q i).2

/-- **The outside runs on the new link.**  Let `a' d` be a parameter point of the new link over
the start of the outside run of the dart `d` of the old code.  The new link runs from `a' d` to
`a' (P.edge d)`, in some direction `σ` of its parameter, through points outside `U` that are
neither crossings nor ends of arcs; and at both ends it is tangent to the old link, with the same
direction exactly when `σ` is the direction of the dart `d`. -/
theorem IsColumnSurgery.exists_seg (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hD : D.IsProjectionOf K) (hE : E.IsProjectionOf K') (hm : P.IsMarking o D comp par)
    {a' : P.Dart → Fin n' × ℝ}
    (ha' : ∀ d, K' (a' d).1 (a' d).2 =
      K (runStart o comp par c len d).1 (runStart o comp par c len d).2) (d : P.Dart) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Run (Plain E U q) (a' d) (a' (P.edge d)) σ ∧
      Tan K K' (σ * dirSign (o.out d)) (runStart o comp par c len d) (a' d) ∧
      Tan K K' (σ * dirSign (o.out d)) (runStart o comp par c len (P.edge d)) (a' (P.edge d)) := by
  obtain ⟨L, hL, hend, hout, hfree⟩ := hm.exists_outside_run c h.len_pos h.branch_mem
    h.port_notMem h.branch_notMem_crossings h.cover h.port_ne d
  set x := runStart o comp par c len d with hx
  set ρ := dirSign (o.out d) with hρ
  have hρ1 : ρ = 1 ∨ ρ = -1 := dirSign_eq _
  have houtC : ∀ t ∈ Icc 0 L, vertProj (K x.1 (x.2 + ρ * t)) ∉ C := fun t ht hC =>
    hout t ht (h.subset (by rw [hD.1]; exact hC))
  obtain ⟨σ, δ, hσ, hδ, htan, hKend, htan', hint⟩ :=
    exists_transport_run h.isClosed h.carrier_iff (ha' d) hρ1 hL houtC
  have hsp : SameParam (a' (P.edge d)).1 (a' d).1 (a' (P.edge d)).2 ((a' d).2 + σ * δ) := by
    have e : K' (a' (P.edge d)).1 (a' (P.edge d)).2 = K' (a' d).1 ((a' d).2 + σ * δ) := by
      rw [ha' (P.edge d), hKend]
      exact PlaneDiagram.link_apply_eq_of_sameParam K hend
    exact K'.injective e
  refine ⟨σ, hσ, ⟨δ, hδ, hsp, fun θ hθ => ?_⟩, htan, htan'.congr hend.symm hsp.symm⟩
  obtain ⟨t, ht, hKt⟩ := hint θ hθ
  have hEy : E (a' d).1 ((a' d).2 + σ * θ) = D x.1 (x.2 + ρ * t) := by rw [hE.1, hD.1, hKt]
  have hnU : D x.1 (x.2 + ρ * t) ∉ U := hout t ⟨ht.1.le, ht.2.le⟩
  refine ⟨?_, ?_, fun i hsame => ?_⟩
  · show E (a' d).1 ((a' d).2 + σ * θ) ∉ U
    rw [hEy]
    exact hnU
  · show E (a' d).1 ((a' d).2 + σ * θ) ∉ E.crossings
    rw [mem_crossings_iff_of_carrier hD hE h.carrier_iff (x := (x.1, x.2 + ρ * t))
      (y := ((a' d).1, (a' d).2 + σ * θ)) hKt (fun hC => hnU (h.subset hC))]
    exact hfree t ht
  · have e1 : K x.1 (x.2 + ρ * t) =
        K (comp (c, i)) (par (c, i) + dirSign (o.out (c, i)) * len i) := by
      rw [← hKt, ← h.port_eq i]
      exact PlaneDiagram.link_apply_eq_of_sameParam K' hsame
    exact not_sameParam_port_of_outside D (dirSign_eq _) (h.len_pos i) (h.branch_mem i) hρ1 hout
      ht (K.injective e1)

/-- **The signs of the new places.**  There is a sign `sg d` for every dart `d` of the old code,
the same at the two ends of an arc of the code, such that the new link is tangent to the old one
at the new place of `d`, with the same direction if `sg d = 1` and the opposite one if
`sg d = -1`, and runs from the new place of `d` to the new place of `P.edge d` in the direction
`dirSign (o.out d) * sg d`. -/
theorem IsColumnSurgery.exists_sign (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hD : D.IsProjectionOf K) (hE : E.IsProjectionOf K') (hm : P.IsMarking o D comp par)
    {a' : P.Dart → Fin n' × ℝ}
    (ha' : ∀ d, K' (a' d).1 (a' d).2 =
      K (runStart o comp par c len d).1 (runStart o comp par c len d).2) :
    ∃ sg : P.Dart → ℝ, (∀ d, sg d = 1 ∨ sg d = -1) ∧
      (∀ d, Tan K K' (sg d) (runStart o comp par c len d) (a' d)) ∧
      (∀ d, sg (P.edge d) = sg d) ∧
      ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (dirSign (o.out d) * sg d) := by
  choose σ hσ hrun htan htan' using fun d => h.exists_seg hD hE hm ha' d
  have hs : ∀ d, σ d * dirSign (o.out d) = 1 ∨ σ d * dirSign (o.out d) = -1 := by
    intro d
    rcases hσ d with e | e <;> rcases dirSign_eq (o.out d) with e' | e' <;> rw [e, e'] <;> norm_num
  refine ⟨fun d => σ d * dirSign (o.out d), hs, htan, fun d => ?_, fun d => ?_⟩
  · exact (htan (P.edge d)).unique (htan' d) (hs _) (hs _)
  · have e : dirSign (o.out d) * (σ d * dirSign (o.out d)) = σ d := by
      rcases dirSign_eq (o.out d) with e | e <;> rw [e] <;> ring
    rw [e]
    exact hrun d

/-- The outside run of a dart at the smoothed crossing leaves the end of its half branch in the
direction opposite to the arc of the new link: the run stays outside `U`, the arc lies over
`U`. -/
theorem IsColumnSurgery.nd_port (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hE : E.IsProjectionOf K') {a' : P.Dart → Fin n' × ℝ} (haq : ∀ i, a' (c, i) = q i)
    {nd : P.Dart → ℝ} (hnd : ∀ d, nd d = 1 ∨ nd d = -1)
    (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d)) (i : ZMod 4) :
    nd (c, i) = -ν i := by
  have hr := hrun (c, i)
  rw [haq] at hr
  obtain ⟨δ, hδ, -, hpl⟩ := hr
  have hmi := h.arc_pos i
  have hθ : 0 < min δ (m i) / 2 := by positivity
  have h1 := (hpl (min δ (m i) / 2) ⟨hθ, by linarith [min_le_left δ (m i)]⟩).1
  have h2 := h.arc_mem i (min δ (m i) / 2) hθ (by linarith [min_le_right δ (m i)])
  rw [← hE.1] at h2
  rcases hnd (c, i) with e | e <;> rcases h.sign i with e' | e'
  · rw [e] at h1
    rw [e'] at h2
    exact absurd h2 h1
  · rw [e, e']
    norm_num
  · rw [e, e']
  · rw [e] at h1
    rw [e'] at h2
    exact absurd h2 h1

/-- An arc of the new link leaves its two ends in opposite directions of the parameter. -/
theorem IsColumnSurgery.sign_smooth (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hE : E.IsProjectionOf K') {a' : P.Dart → Fin n' × ℝ} (haq : ∀ i, a' (c, i) = q i)
    {nd : P.Dart → ℝ} (hnd : ∀ d, nd d = 1 ∨ nd d = -1)
    (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d)) (i : ZMod 4) :
    ν (P.smooth (fun _ => β) (c, i)).2 = -ν i := by
  set i' := (P.smooth (fun _ => β) (c, i)).2 with hi'
  have hport : nd (c, i') = -ν i' := h.nd_port hE haq hnd hrun i'
  have hr := hrun (c, i')
  rw [haq] at hr
  obtain ⟨δ, hδ, -, hpl⟩ := hr
  have hmi := h.arc_pos i
  have hθ : 0 < min δ (m i) / 2 := by positivity
  have h1 := (hpl (min δ (m i) / 2) ⟨hθ, by linarith [min_le_left δ (m i)]⟩).1
  have h2 := h.arc_mem i (m i - min δ (m i) / 2) (by linarith [min_le_right δ (m i)])
    (by linarith)
  rw [← hE.1] at h2
  have hsame : SameParam (q i').1 (q i).1 ((q i').2 + -ν i * (min δ (m i) / 2))
      ((q i).2 + ν i * (m i - min δ (m i) / 2)) := by
    obtain ⟨e1, k, hk⟩ := h.arc_end i
    exact ⟨e1, k, by linarith⟩
  rw [← E.apply_eq_of_sameParam hsame] at h2
  rw [hport] at h1
  rcases h.sign i' with e | e <;> rcases h.sign i with e' | e'
  · rw [e] at h1
    rw [e'] at h2
    exact absurd h2 h1
  · rw [e, e']
    norm_num
  · rw [e, e']
  · rw [e] at h1
    rw [e'] at h2
    exact absurd h2 h1

/-- **The arcs of the smoothed code on the new diagram.**  From the new place of a dart `d` away
from the smoothed crossing, the new diagram runs without meeting a crossing to the new place of
the dart joined to `d` by an arc of the smoothed code: along the outside run of `d`, and, each
time this ends at the smoothed crossing, through an arc of the new link and along the next
outside run.  The directions at the two ends are opposite. -/
theorem IsColumnSurgery.resolveEdge_run
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K') {a' : P.Dart → Fin n' × ℝ} (haq : ∀ i, a' (c, i) = q i)
    {nd : P.Dart → ℝ} (hnd : ∀ d, nd d = 1 ∨ nd d = -1) (hedge : ∀ d, nd (P.edge d) = -nd d)
    (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d)) {d : P.Dart} (hd : d.1 ≠ c) :
    Run (fun y => E y.1 y.2 ∉ E.crossings) (a' d) (a' (P.resolveEdge c β d)) (nd d) ∧
      nd (P.resolveEdge c β d) = -nd d := by
  have hp : ∀ (i j : Fin n') (s t : ℝ), SameParam i j s t →
      (fun y : Fin n' × ℝ => E y.1 y.2 ∉ E.crossings) (i, s) →
      (fun y : Fin n' × ℝ => E y.1 y.2 ∉ E.crossings) (j, t) := by
    intro i j s t hs hh
    show E j t ∉ E.crossings
    rw [← E.apply_eq_of_sameParam hs]
    exact hh
  have hout : ∀ d, Run (fun y : Fin n' × ℝ => E y.1 y.2 ∉ E.crossings) (a' d) (a' (P.edge d))
      (nd d) := fun d => (hrun d).mono fun z hz => hz.2.1
  -- the ends of the arcs are not crossings
  have hport : ∀ i, E (q i).1 (q i).2 ∉ E.crossings := by
    intro i
    have hU := h.port_notMem i
    rw [mem_crossings_iff_of_carrier hD hE h.carrier_iff
      (x := (comp (c, i), par (c, i) + dirSign (o.out (c, i)) * len i)) (y := q i) (h.port_eq i)
      (fun hC => hU (h.subset hC))]
    exact h.branch_notMem_crossings i (len i) (h.len_pos i) le_rfl
  -- the arcs
  have hin : ∀ i, Run (fun y : Fin n' × ℝ => E y.1 y.2 ∉ E.crossings) (q i)
      (q (P.smooth (fun _ => β) (c, i)).2) (ν i) := by
    intro i
    refine ⟨m i, h.arc_pos i, h.arc_end i, fun θ hθ => ?_⟩
    rintro ⟨j, j', s, s', h1, h2, hne⟩
    have hU := h.arc_mem i θ hθ.1 hθ.2
    have h1' : vertProj (K' j s) = vertProj (K' (q i).1 ((q i).2 + ν i * θ)) := by
      rw [← hE.1, ← hE.1]
      exact h1
    have h2' : vertProj (K' j' s') = vertProj (K' (q i).1 ((q i).2 + ν i * θ)) := by
      rw [← hE.1, ← hE.1]
      exact h2
    exact hne ((h.inj' _ _ _ _ hU h1'.symm).symm.trans (h.inj' _ _ _ _ hU h2'.symm))
  have hndp : ∀ i, nd (c, i) = -ν i := h.nd_port hE haq hnd hrun
  have hsm : ∀ i, ν (P.smooth (fun _ => β) (c, i)).2 = -ν i := h.sign_smooth hE haq hnd hrun
  -- through an arc and along the next outside run
  have pass : ∀ i, Run (fun y : Fin n' × ℝ => E y.1 y.2 ∉ E.crossings) (q i)
      (a' (P.edge (P.smooth (fun _ => β) (c, i)))) (ν i) ∧
      nd (P.edge (P.smooth (fun _ => β) (c, i))) = -ν i := by
    intro i
    have e1 : P.smooth (fun _ => β) (c, i) = (c, (P.smooth (fun _ => β) (c, i)).2) :=
      Prod.ext (P.smooth_fst _ _) rfl
    have e2 : a' (P.smooth (fun _ => β) (c, i)) = q (P.smooth (fun _ => β) (c, i)).2 := by
      conv_lhs => rw [e1]
      exact haq _
    have e3 : nd (P.smooth (fun _ => β) (c, i)) = ν i := by
      conv_lhs => rw [e1]
      rw [hndp, hsm, neg_neg]
    have h2 := hout (P.smooth (fun _ => β) (c, i))
    rw [e2, e3] at h2
    exact ⟨Run.trans hp (hin i) (hport _) h2, by rw [hedge, e3]⟩
  unfold resolveEdge
  rw [if_neg hd]
  by_cases h1 : (P.edge d).1 ≠ c
  · rw [if_pos h1]
    exact ⟨hout d, hedge d⟩
  · rw [if_neg h1]
    rw [not_not] at h1
    obtain ⟨i, hi⟩ : ∃ i, P.edge d = (c, i) := ⟨(P.edge d).2, Prod.ext h1 rfl⟩
    have hnd_d : nd d = ν i := by
      have := hedge d
      rw [hi, hndp] at this
      linarith
    have r1 : Run (fun y : Fin n' × ℝ => E y.1 y.2 ∉ E.crossings) (a' d) (q i) (ν i) := by
      have := hout d
      rwa [hi, haq, hnd_d] at this
    obtain ⟨r2, n2⟩ := pass i
    rw [hi, hnd_d]
    by_cases h2 : (P.edge (P.smooth (fun _ => β) (c, i))).1 ≠ c
    · rw [if_pos h2]
      exact ⟨Run.trans hp r1 (hport i) r2, n2⟩
    · rw [if_neg h2]
      rw [not_not] at h2
      obtain ⟨i₂, hi₂⟩ : ∃ i₂, P.edge (P.smooth (fun _ => β) (c, i)) = (c, i₂) :=
        ⟨_, Prod.ext h2 rfl⟩
      have hν : ν i₂ = ν i := by
        have := n2
        rw [hi₂, hndp] at this
        linarith
      obtain ⟨r3, n3⟩ := pass i₂
      rw [hi₂] at r2 ⊢
      rw [haq] at r2
      rw [hν] at r3 n3
      exact ⟨Run.trans hp (Run.trans hp r1 (hport i) r2) (hport i₂) r3, n3⟩

/-! ### The components without crossings -/

/-- The end of an arc projects outside `U`. -/
theorem IsColumnSurgery.apply_port_notMem
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K') (i : ZMod 4) : E (q i).1 (q i).2 ∉ U := by
  rw [hE.1, h.port_eq, ← hD.1]
  exact h.port_notMem i

/-- An end of an arc is not a crossing of the new diagram. -/
theorem IsColumnSurgery.apply_port_notMem_crossings
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K') (i : ZMod 4) : E (q i).1 (q i).2 ∉ E.crossings := by
  rw [mem_crossings_iff_of_carrier hD hE h.carrier_iff
    (x := (comp (c, i), par (c, i) + dirSign (o.out (c, i)) * len i)) (y := q i) (h.port_eq i)
    (fun hC => h.port_notMem i (h.subset hC))]
  exact h.branch_notMem_crossings i (len i) (h.len_pos i) le_rfl

/-- The new diagram has no crossing over `U`. -/
theorem IsColumnSurgery.notMem_crossings_of_mem
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hE : E.IsProjectionOf K')
    {y : Fin n' × ℝ} (hy : E y.1 y.2 ∈ U) : E y.1 y.2 ∉ E.crossings := by
  rintro ⟨i, j, s, t, hs, ht, hne⟩
  refine hne (h.inj' i s j t ?_ ?_)
  · rw [← hE.1, hs]
    exact hy
  · rw [← hE.1, ← hE.1, hs, ht]

/-- Different ends of arcs are different parameter points. -/
theorem IsColumnSurgery.not_sameParam_port
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) {i i' : ZMod 4} (hi : i ≠ i') :
    ¬ SameParam (q i).1 (q i').1 (q i).2 (q i').2 := by
  intro hs
  have h1 := PlaneDiagram.link_apply_eq_of_sameParam K' hs
  rw [h.port_eq, h.port_eq] at h1
  exact h.port_ne i i' hi (K.injective h1)

/-- The two ends of an arc lie on the same component. -/
theorem IsColumnSurgery.fst_smooth
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (i : ZMod 4) :
    (q (P.smooth (fun _ => β) (c, i)).2).1 = (q i).1 :=
  (h.arc_end i).1

/-- An arc is a run through points over `U`. -/
theorem IsColumnSurgery.arc_run
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hE : E.IsProjectionOf K')
    {p : Fin n' × ℝ → Prop} (hpU : ∀ z, E z.1 z.2 ∈ U → p z) (i : ZMod 4) :
    Run p (q i) (q (P.smooth (fun _ => β) (c, i)).2) (ν i) :=
  ⟨m i, h.arc_pos i, h.arc_end i, fun θ hθ => hpU _ (by
    rw [hE.1]
    exact h.arc_mem i θ hθ.1 hθ.2)⟩

/-- A component of the old diagram without crossings stays outside `U`. -/
theorem IsColumnSurgery.notMem_of_forall_notMem_crossings
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hm : P.IsMarking o D comp par) {i : Fin n} (hi : ∀ t, D i t ∉ D.crossings) (t : ℝ) :
    D i t ∉ U := by
  intro hU
  obtain ⟨i₀, θ, -, -, hs⟩ := h.cover i t hU
  have h1 := hm.mem_crossings (c, i₀)
  rw [← hs.1] at h1
  exact hi _ h1

/-- A component of the new diagram that contains no end of an arc stays outside `U`. -/
theorem IsColumnSurgery.notMem_of_forall_fst_ne
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hE : E.IsProjectionOf K')
    {j : Fin n'} (hj : ∀ i, (q i).1 ≠ j) (θ : ℝ) : E j θ ∉ U := by
  intro hU
  obtain ⟨i, hi⟩ := h.cover' j θ (by
    rw [← hE.1]
    exact hU)
  exact hj i hi

/-- A component of the old diagram without crossings is, as a set, a component of the new link
whose projection has no crossings and which contains no end of an arc. -/
theorem IsColumnSurgery.exists_range_eq_of_old
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K') (hm : P.IsMarking o D comp par) {i : Fin n}
    (hi : ∀ t, D i t ∉ D.crossings) :
    ∃ j : Fin n', range (K i) = range (K' j) ∧ (∀ θ, E j θ ∉ E.crossings) ∧
      ∀ i₀, (q i₀).1 ≠ j := by
  have hU : ∀ t, D i t ∉ U := h.notMem_of_forall_notMem_crossings hm hi
  have hsub : range (K i) ⊆ K'.carrier := by
    rintro _ ⟨t, rfl⟩
    refine (h.carrier_iff _ fun hC => hU t (h.subset ?_)).1 (K.apply_mem_carrier i t)
    rw [hD.1]
    exact hC
  obtain ⟨j, hj⟩ := K'.exists_subset_range_of_subset_carrier
    (isPreconnected_range (K.contMDiff i).continuous) (range_nonempty _) hsub
  have hj' : range (K i) = range (K' j) := Knot.Link.range_eq_of_range_subset K' K hj
  refine ⟨j, hj', fun θ => ?_, fun i₀ hi₀ => ?_⟩
  · obtain ⟨t, ht⟩ : K' j θ ∈ range (K i) := hj' ▸ mem_range_self θ
    rw [mem_crossings_iff_of_carrier hD hE h.carrier_iff (x := (i, t)) (y := (j, θ)) ht.symm
      (fun hC => hU t (h.subset hC))]
    exact hi t
  · obtain ⟨t, ht⟩ : K' (q i₀).1 (q i₀).2 ∈ range (K i) := by
      rw [hj', hi₀]
      exact mem_range_self _
    rw [h.port_eq] at ht
    have h1 := hm.mem_crossings (c, i₀)
    rw [← (K.injective ht).1] at h1
    exact hi _ h1

/-- A component of the new diagram without crossings that contains no end of an arc is, as a
set, a component of the old link whose projection has no crossings. -/
theorem IsColumnSurgery.exists_range_eq_of_new
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K') {j : Fin n'} (hj : ∀ θ, E j θ ∉ E.crossings)
    (hq : ∀ i₀, (q i₀).1 ≠ j) :
    ∃ i : Fin n, range (K i) = range (K' j) ∧ ∀ t, D i t ∉ D.crossings := by
  have hU : ∀ θ, E j θ ∉ U := h.notMem_of_forall_fst_ne hE hq
  have hsub : range (K' j) ⊆ K.carrier := by
    rintro _ ⟨θ, rfl⟩
    refine (h.carrier_iff _ fun hC => hU θ (h.subset ?_)).2 (K'.apply_mem_carrier j θ)
    rw [hE.1]
    exact hC
  obtain ⟨i, hi⟩ := K.exists_subset_range_of_subset_carrier
    (isPreconnected_range (K'.contMDiff j).continuous) (range_nonempty _) hsub
  have hi' : range (K' j) = range (K i) := Knot.Link.range_eq_of_range_subset K K' hi
  refine ⟨i, hi'.symm, fun t => ?_⟩
  obtain ⟨θ, hθ⟩ : K i t ∈ range (K' j) := hi' ▸ mem_range_self t
  have hDt : D i t ∉ C := fun hC => hU θ (h.subset (by
    rw [hE.1, hθ, ← hD.1]
    exact hC))
  rw [← mem_crossings_iff_of_carrier hD hE h.carrier_iff (x := (i, t)) (y := (j, θ)) hθ hDt]
  exact hj θ

/-- The components without crossings of the old diagram are as many as the
components without crossings of the new diagram that contain no end of an arc. -/
theorem IsColumnSurgery.natCard_old_eq
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K') (hm : P.IsMarking o D comp par) :
    Nat.card {i : Fin n // ∀ t, D i t ∉ D.crossings} =
      Nat.card {j : Fin n' // (∀ θ, E j θ ∉ E.crossings) ∧ ∀ i₀, (q i₀).1 ≠ j} := by
  choose f hf using fun i : {i : Fin n // ∀ t, D i t ∉ D.crossings} =>
    h.exists_range_eq_of_old hD hE hm i.2
  refine Nat.card_eq_of_bijective (fun i => ⟨f i, (hf i).2⟩) ⟨fun i i' hii' => ?_, fun j => ?_⟩
  · have h1 : f i = f i' := congrArg Subtype.val hii'
    have h2 : range (K i) = range (K i') := by rw [(hf i).1, (hf i').1, h1]
    obtain ⟨t, ht⟩ : K i 0 ∈ range (K i') := h2 ▸ mem_range_self 0
    exact Subtype.ext (K.injective ht).1.symm
  · obtain ⟨i, hi, hi'⟩ := h.exists_range_eq_of_new hD hE j.2.1 j.2.2
    refine ⟨⟨i, hi'⟩, Subtype.ext ?_⟩
    have h2 : range (K' (f ⟨i, hi'⟩)) = range (K' j) := by rw [← (hf ⟨i, hi'⟩).1, hi]
    obtain ⟨t, ht⟩ : K' (f ⟨i, hi'⟩) 0 ∈ range (K' j) := h2 ▸ mem_range_self 0
    exact (K'.injective ht).1.symm

/-- The outside run of a dart whose arc does not end at `c` reaches a crossing of the new
diagram. -/
theorem IsColumnSurgery.exists_mem_crossings_of_edge_fst_ne
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K') (hm : P.IsMarking o D comp par) {a' : P.Dart → Fin n' × ℝ}
    (ha' : ∀ d, K' (a' d).1 (a' d).2 =
      K (runStart o comp par c len d).1 (runStart o comp par c len d).2)
    {nd : P.Dart → ℝ} (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d)) {d : P.Dart}
    (hd : (P.edge d).1 ≠ c) : ∃ θ, E (a' d).1 θ ∈ E.crossings := by
  refine ⟨(a' (P.edge d)).2, ?_⟩
  rw [← (hrun d).fst_eq]
  have hx : runStart o comp par c len (P.edge d) = (comp (P.edge d), par (P.edge d)) := by
    unfold runStart
    rw [if_neg hd, mul_zero, add_zero]
  have h1 := ha' (P.edge d)
  rw [hx] at h1
  have hU : D (comp (P.edge d)) (par (P.edge d)) ∉ U :=
    hm.notMem_of_fst_ne c h.branch_notMem_crossings h.cover hd
  rw [mem_crossings_iff_of_carrier hD hE h.carrier_iff (x := (comp (P.edge d), par (P.edge d)))
    (y := a' (P.edge d)) h1 (fun hC => hU (h.subset hC))]
  exact hm.mem_crossings _

/-- If an arc of the old code joins the two ends of an arc of the smoothing, the arc and the
outside run close up: a property of parameter points that holds along both and at the two ends
holds on the whole component. -/
theorem IsColumnSurgery.forall_of_edge_eq_smooth
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hE : E.IsProjectionOf K')
    {a' : P.Dart → Fin n' × ℝ}
    (haq : ∀ i, a' (c, i) = q i)
    {nd : P.Dart → ℝ}
    (hnd : ∀ d, nd d = 1 ∨ nd d = -1)
    (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d))
    {p : Fin n' × ℝ → Prop}
    (hp : ∀ i j s t, SameParam i j s t → p (i, s) → p (j, t))
    (hpP : ∀ z, Plain E U q z → p z) (hpU : ∀ z, E z.1 z.2 ∈ U → p z) {i : ZMod 4}
    (hi : P.edge (c, i) = P.smooth (fun _ => β) (c, i)) (hpi : p (q i))
    (hpi' : p (q (P.smooth (fun _ => β) (c, i)).2)) (θ : ℝ) : p ((q i).1, θ) := by
  obtain ⟨s, hs⟩ : ∃ s, P.smooth (fun _ => β) (c, i) = (c, s) :=
    ⟨(P.smooth (fun _ => β) (c, i)).2, Prod.ext (P.smooth_fst (fun _ => β) (c, i)) rfl⟩
  have hνs : ν s = -ν i := by
    have h1 := h.sign_smooth hE haq hnd hrun i
    rwa [hs] at h1
  rw [hs] at hpi'
  have r1 : Run p (q i) (q s) (ν i) := by
    have h1 := h.arc_run hE hpU i
    rwa [hs] at h1
  have r2 : Run p (q s) (q i) (ν i) := by
    have h1 := (hrun (c, s)).mono hpP
    have he : P.edge (c, s) = (c, i) := by rw [← hs, ← hi, P.edge_edge]
    rwa [he, haq, haq, h.nd_port hE haq hnd hrun s, hνs, neg_neg] at h1
  exact Run.forall_of_closed hp (h.sign i) (Run.trans hp r1 hpi' r2) hpi θ

/-- If two arcs of the old code join the ends of the two arcs of the smoothing crosswise, the two
arcs and the two outside runs close up: a property of parameter points that holds along them and
at the four ends holds on the whole component. -/
theorem IsColumnSurgery.forall_of_edge_cross
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hE : E.IsProjectionOf K')
    {a' : P.Dart → Fin n' × ℝ}
    (haq : ∀ i, a' (c, i) = q i)
    {nd : P.Dart → ℝ}
    (hnd : ∀ d, nd d = 1 ∨ nd d = -1)
    (hedge : ∀ d, nd (P.edge d) = -nd d)
    (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d))
    {p : Fin n' × ℝ → Prop}
    (hp : ∀ i j s t, SameParam i j s t → p (i, s) → p (j, t))
    (hpP : ∀ z, Plain E U q z → p z) (hpU : ∀ z, E z.1 z.2 ∈ U → p z) {i i' : ZMod 4}
    (hi : P.edge (c, i) = (c, i'))
    (hi' : P.edge (P.smooth (fun _ => β) (c, i)) = P.smooth (fun _ => β) (c, i'))
    (hpq : ∀ l, p (q l)) (θ : ℝ) : p ((q i).1, θ) := by
  obtain ⟨s, hs⟩ : ∃ s, P.smooth (fun _ => β) (c, i) = (c, s) :=
    ⟨(P.smooth (fun _ => β) (c, i)).2, Prod.ext (P.smooth_fst (fun _ => β) (c, i)) rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', P.smooth (fun _ => β) (c, i') = (c, s') :=
    ⟨(P.smooth (fun _ => β) (c, i')).2, Prod.ext (P.smooth_fst (fun _ => β) (c, i')) rfl⟩
  have hνs : ν s = -ν i := by
    have h1 := h.sign_smooth hE haq hnd hrun i
    rwa [hs] at h1
  have hνs' : ν s' = -ν i' := by
    have h1 := h.sign_smooth hE haq hnd hrun i'
    rwa [hs'] at h1
  have hνi' : ν i' = -ν i := by
    have h1 := hedge (c, i)
    rw [hi, h.nd_port hE haq hnd hrun i',
      h.nd_port hE haq hnd hrun i, neg_neg] at h1
    rw [← h1, neg_neg]
  have r1 : Run p (q i) (q i') (-ν i) := by
    have h1 := (hrun (c, i)).mono hpP
    rwa [hi, haq, haq, h.nd_port hE haq hnd hrun i] at h1
  have r2 : Run p (q i') (q s') (-ν i) := by
    have h1 := h.arc_run hE hpU i'
    rwa [hs', hνi'] at h1
  have r3 : Run p (q s') (q s) (-ν i) := by
    have h1 := (hrun (c, s')).mono hpP
    have he : P.edge (c, s') = (c, s) := by rw [← hs', ← hi', P.edge_edge, hs]
    rwa [he, haq, haq, h.nd_port hE haq hnd hrun s', hνs', hνi', neg_neg] at h1
  have r4 : Run p (q s) (q i) (-ν i) := by
    have h1 := h.arc_run hE hpU s
    have he : P.smooth (fun _ => β) (c, s) = (c, i) := by rw [← hs, P.smooth_involutive]
    rwa [he, hνs] at h1
  have hτ : -ν i = 1 ∨ -ν i = -1 := by
    rcases h.sign i with h1 | h1
    · exact Or.inr (by rw [h1])
    · exact Or.inl (by rw [h1, neg_neg])
  exact Run.forall_of_closed hp hτ
    (Run.trans hp (Run.trans hp (Run.trans hp r1 (hpq i') r2) (hpq s') r3) (hpq s) r4) (hpq i) θ

/-- The component of the end `i` of an arc has no crossing exactly when an arc of the old code
joins the two ends of the arc of the smoothing at `i`, or two arcs of the old code join the ends
of the two arcs of the smoothing crosswise. -/
theorem IsColumnSurgery.forall_notMem_crossings_iff
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K')
    (hm : P.IsMarking o D comp par)
    {a' : P.Dart → Fin n' × ℝ}
    (ha' : ∀ d, K' (a' d).1 (a' d).2 =
      K (runStart o comp par c len d).1 (runStart o comp par c len d).2)
    (haq : ∀ i, a' (c, i) = q i)
    {nd : P.Dart → ℝ}
    (hnd : ∀ d, nd d = 1 ∨ nd d = -1)
    (hedge : ∀ d, nd (P.edge d) = -nd d)
    (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d))
    {i i' : ZMod 4}
    (hall : ∀ u : P.Dart, u.1 = c → u = (c, i) ∨ u = P.smooth (fun _ => β) (c, i) ∨
      u = (c, i') ∨ u = P.smooth (fun _ => β) (c, i'))
    (hne : P.smooth (fun _ => β) (c, i) ≠ (c, i)) :
    (∀ θ, E (q i).1 θ ∉ E.crossings) ↔ P.edge (c, i) = P.smooth (fun _ => β) (c, i) ∨
      (P.edge (c, i) = (c, i') ∧
        P.edge (P.smooth (fun _ => β) (c, i)) = P.smooth (fun _ => β) (c, i')) ∨
      (P.edge (c, i) = P.smooth (fun _ => β) (c, i') ∧
        P.edge (P.smooth (fun _ => β) (c, i)) = (c, i')) := by
  have hp : ∀ (j j' : Fin n') (s t : ℝ), SameParam j j' s t →
      (fun z : Fin n' × ℝ => E z.1 z.2 ∉ E.crossings) (j, s) →
      (fun z : Fin n' × ℝ => E z.1 z.2 ∉ E.crossings) (j', t) := fun j j' s t hs hz => by
    have h1 : E j s = E j' t := E.apply_eq_of_sameParam hs
    simpa only [h1] using hz
  have hpP : ∀ z, Plain E U q z → E z.1 z.2 ∉ E.crossings := fun z hz => hz.2.1
  have hpU : ∀ z : Fin n' × ℝ, E z.1 z.2 ∈ U → E z.1 z.2 ∉ E.crossings := fun z hz =>
    h.notMem_crossings_of_mem hE hz
  have hpq : ∀ l, E (q l).1 (q l).2 ∉ E.crossings := h.apply_port_notMem_crossings hD hE
  obtain ⟨s, hs⟩ : ∃ s, P.smooth (fun _ => β) (c, i) = (c, s) :=
    ⟨(P.smooth (fun _ => β) (c, i)).2, Prod.ext (P.smooth_fst (fun _ => β) (c, i)) rfl⟩
  have hκs : (q s).1 = (q i).1 := by
    have h1 := h.fst_smooth i
    rwa [hs] at h1
  have inv : ∀ {u v : P.Dart}, P.edge u = v → P.edge v = u := fun k => by rw [← k, P.edge_edge]
  constructor
  · intro hfree
    by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨hc1, hc2, hc3⟩ := hcon
    -- the arcs at the two ends of the arc of the smoothing end at `c`
    have hd1 : (P.edge (c, i)).1 = c := by
      by_contra hd
      obtain ⟨θ, hθ⟩ := h.exists_mem_crossings_of_edge_fst_ne hD hE hm ha' hrun hd
      rw [haq] at hθ
      exact hfree θ hθ
    have hd2 : (P.edge (P.smooth (fun _ => β) (c, i))).1 = c := by
      by_contra hd
      obtain ⟨θ, hθ⟩ := h.exists_mem_crossings_of_edge_fst_ne hD hE hm ha' hrun hd
      rw [hs, haq, hκs] at hθ
      exact hfree θ hθ
    have hT1 : P.edge (P.smooth (fun _ => β) (c, i)) ≠ (c, i) := fun k => hc1 (inv k)
    rcases hall _ hd1 with e | e | e | e
    · exact P.edge_ne _ e
    · exact hc1 e
    · rcases hall _ hd2 with e2 | e2 | e2 | e2
      · exact hT1 e2
      · exact P.edge_ne _ e2
      · exact hne ((inv e2).symm.trans (inv e))
      · exact hc2 ⟨e, e2⟩
    · rcases hall _ hd2 with e2 | e2 | e2 | e2
      · exact hT1 e2
      · exact P.edge_ne _ e2
      · exact hc3 ⟨e, e2⟩
      · exact hne ((inv e2).symm.trans (inv e))
  · rintro (e | ⟨e, e2⟩ | ⟨e, e2⟩)
    · exact h.forall_of_edge_eq_smooth hE haq hnd hrun hp hpP hpU e (hpq _)
        (hpq _)
    · exact h.forall_of_edge_cross hE haq hnd hedge hrun hp hpP hpU e e2 hpq
    · obtain ⟨s', hs'⟩ : ∃ s', P.smooth (fun _ => β) (c, i') = (c, s') :=
        ⟨(P.smooth (fun _ => β) (c, i')).2, Prod.ext (P.smooth_fst (fun _ => β) (c, i')) rfl⟩
      have e3 : P.smooth (fun _ => β) (c, s') = (c, i') := by rw [← hs', P.smooth_involutive]
      rw [hs'] at e
      rw [← e3] at e2
      exact h.forall_of_edge_cross hE haq hnd hedge hrun hp hpP hpU e e2 hpq

/-- If an arc of the old code joins the two ends of an arc of the smoothing, the component of
these ends contains no other end of an arc. -/
theorem IsColumnSurgery.fst_ne_of_edge_eq_smooth
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K')
    {a' : P.Dart → Fin n' × ℝ}
    (haq : ∀ i, a' (c, i) = q i)
    {nd : P.Dart → ℝ}
    (hnd : ∀ d, nd d = 1 ∨ nd d = -1)
    (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d))
    {i i' : ZMod 4}
    (hi : P.edge (c, i) = P.smooth (fun _ => β) (c, i)) (h1 : (c, i') ≠ ((c, i) : P.Dart))
    (h2 : (c, i') ≠ P.smooth (fun _ => β) (c, i)) : (q i).1 ≠ (q i').1 := by
  intro heq
  have hii' : i ≠ i' := fun e => h1 (by rw [e])
  have hsi' : (P.smooth (fun _ => β) (c, i)).2 ≠ i' := fun e =>
    h2 (Prod.ext (P.smooth_fst (fun _ => β) (c, i)).symm e.symm)
  have hp : ∀ (j j' : Fin n') (s t : ℝ), SameParam j j' s t →
      (fun z : Fin n' × ℝ => ¬ SameParam z.1 (q i').1 z.2 (q i').2) (j, s) →
      (fun z : Fin n' × ℝ => ¬ SameParam z.1 (q i').1 z.2 (q i').2) (j', t) :=
    fun j j' s t hs hz hz' => hz (hs.trans hz')
  have hpP : ∀ z, Plain E U q z → ¬ SameParam z.1 (q i').1 z.2 (q i').2 := fun z hz => hz.2.2 i'
  have hpU : ∀ z : Fin n' × ℝ, E z.1 z.2 ∈ U → ¬ SameParam z.1 (q i').1 z.2 (q i').2 :=
    fun z hz hz' => h.apply_port_notMem hD hE i' (E.apply_eq_of_sameParam hz' ▸ hz)
  exact h.forall_of_edge_eq_smooth hE haq hnd hrun hp hpP hpU hi
    (h.not_sameParam_port hii') (h.not_sameParam_port hsi') (q i').2
    ⟨heq, 0, by simp⟩

/-- **The loops of the smoothed code.**  The components without crossings of the new diagram are
as many as the components without crossings of the old diagram and the circles closed up in the
code by the smoothing. -/
theorem IsColumnSurgery.loops_eq (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m)
    (hD : D.IsProjectionOf K) (hE : E.IsProjectionOf K') (hm : P.IsMarking o D comp par)
    {a' : P.Dart → Fin n' × ℝ}
    (ha' : ∀ d, K' (a' d).1 (a' d).2 =
      K (runStart o comp par c len d).1 (runStart o comp par c len d).2)
    (haq : ∀ i, a' (c, i) = q i) {nd : P.Dart → ℝ} (hnd : ∀ d, nd d = 1 ∨ nd d = -1)
    (hedge : ∀ d, nd (P.edge d) = -nd d)
    (hrun : ∀ d, Run (Plain E U q) (a' d) (a' (P.edge d)) (nd d)) :
    P.loops + P.resolveLoops c β = Nat.card {j : Fin n' // ∀ θ, E j θ ∉ E.crossings} := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := P.smooth_zero_two_ne (fun _ => β) c
  have hall : ∀ u : P.Dart, u.1 = c → u = (c, 0) ∨ u = P.smooth (fun _ => β) (c, 0) ∨
      u = (c, 2) ∨ u = P.smooth (fun _ => β) (c, 2) := fun u hu => P.eq_of_fst_eq c _ hu
  have hall' : ∀ u : P.Dart, u.1 = c → u = (c, 2) ∨ u = P.smooth (fun _ => β) (c, 2) ∨
      u = (c, 0) ∨ u = P.smooth (fun _ => β) (c, 0) := fun u hu => by
    rcases hall u hu with e | e | e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have inv : ∀ {u v : P.Dart}, P.edge u = v ↔ P.edge v = u :=
    ⟨fun k => by rw [← k, P.edge_edge], fun k => by rw [← k, P.edge_edge]⟩
  -- the component of every end of an arc is that of the end `0` or that of the end `2`
  have hκ : ∀ i₀, (q i₀).1 = (q 0).1 ∨ (q i₀).1 = (q 2).1 := by
    intro i₀
    rcases hall (c, i₀) rfl with e | e | e | e
    · have e' : i₀ = 0 := congrArg Prod.snd e
      exact Or.inl (by rw [e'])
    · have e' : i₀ = (P.smooth (fun _ => β) (c, 0)).2 := congrArg Prod.snd e
      exact Or.inl (by rw [e', h.fst_smooth 0])
    · have e' : i₀ = 2 := congrArg Prod.snd e
      exact Or.inr (by rw [e'])
    · have e' : i₀ = (P.smooth (fun _ => β) (c, 2)).2 := congrArg Prod.snd e
      exact Or.inr (by rw [e', h.fst_smooth 2])
  -- the components of the new diagram without crossings: those away from the arcs, and the rest
  have key : ∀ Pr : Fin n' → Prop, Nat.card {j // Pr j} = (Finset.univ.filter Pr).card :=
    fun Pr => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfil : (Finset.univ.filter fun j =>
        (∀ θ, E j θ ∉ E.crossings) ∧ ¬ ∀ i₀, (q i₀).1 ≠ j) =
      ({(q 0).1, (q 2).1} : Finset (Fin n')).filter fun j => ∀ θ, E j θ ∉ E.crossings := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_forall, not_not]
    constructor
    · rintro ⟨hj, i₀, hi₀⟩
      refine ⟨?_, hj⟩
      rcases hκ i₀ with e | e
      · exact Or.inl (hi₀.symm.trans e)
      · exact Or.inr (hi₀.symm.trans e)
    · rintro ⟨hj | hj, hj'⟩
      · exact ⟨hj', 0, hj.symm⟩
      · exact ⟨hj', 2, hj.symm⟩
  have e1 : Nat.card {j : Fin n' // ∀ θ, E j θ ∉ E.crossings} =
      Nat.card {j : Fin n' // (∀ θ, E j θ ∉ E.crossings) ∧ ∀ i₀, (q i₀).1 ≠ j} +
        ((({(q 0).1, (q 2).1} : Finset (Fin n')).filter
          fun j => ∀ θ, E j θ ∉ E.crossings).card) := by
    rw [key, key, ← Finset.card_filter_add_card_filter_not (fun j => ∀ i₀, (q i₀).1 ≠ j),
      Finset.filter_filter, Finset.filter_filter, hfil]
    congr
  -- the two components of the ends of the arcs
  have hf0 := h.forall_notMem_crossings_iff hD hE hm ha' haq hnd hedge hrun hall n1.symm
  have hf2 := h.forall_notMem_crossings_iff hD hE hm ha' haq hnd hedge hrun hall' n6.symm
  have hX : (P.edge (c, 2) = (c, 0) ∧
        P.edge (P.smooth (fun _ => β) (c, 2)) = P.smooth (fun _ => β) (c, 0)) ∨
      (P.edge (c, 2) = P.smooth (fun _ => β) (c, 0) ∧
        P.edge (P.smooth (fun _ => β) (c, 2)) = (c, 0)) ↔
      (P.edge (c, 0) = (c, 2) ∧
        P.edge (P.smooth (fun _ => β) (c, 0)) = P.smooth (fun _ => β) (c, 2)) ∨
      (P.edge (c, 0) = P.smooth (fun _ => β) (c, 2) ∧
        P.edge (P.smooth (fun _ => β) (c, 0)) = (c, 2)) := by
    rw [inv (u := (c, 2)) (v := (c, 0)), inv (u := P.smooth (fun _ => β) (c, 2)),
      inv (u := (c, 2)) (v := P.smooth (fun _ => β) (c, 0)),
      inv (u := P.smooth (fun _ => β) (c, 2)) (v := (c, 0))]
    exact or_congr Iff.rfl and_comm
  rw [hX] at hf2
  have hT1 : P.edge (c, 0) = P.smooth (fun _ => β) (c, 0) → (q 0).1 ≠ (q 2).1 := fun e =>
    h.fst_ne_of_edge_eq_smooth hD hE haq hnd hrun e n2.symm n4.symm
  have hT2 : P.edge (c, 2) = P.smooth (fun _ => β) (c, 2) → (q 0).1 ≠ (q 2).1 := fun e =>
    (h.fst_ne_of_edge_eq_smooth hD hE haq hnd hrun e n2 n3).symm
  have hT3 : (P.edge (c, 0) = (c, 2) ∧
        P.edge (P.smooth (fun _ => β) (c, 0)) = P.smooth (fun _ => β) (c, 2)) ∨
      (P.edge (c, 0) = P.smooth (fun _ => β) (c, 2) ∧
        P.edge (P.smooth (fun _ => β) (c, 0)) = (c, 2)) → (q 0).1 = (q 2).1 := by
    have h1 := (hrun (c, 0)).fst_eq
    rw [haq] at h1
    rintro (⟨e, -⟩ | ⟨e, -⟩)
    · rw [e, haq] at h1
      exact h1.symm
    · have e' : P.smooth (fun _ => β) (c, 2) = (c, (P.smooth (fun _ => β) (c, 2)).2) :=
        Prod.ext (P.smooth_fst (fun _ => β) (c, 2)) rfl
      rw [e, e', haq, h.fst_smooth 2] at h1
      exact h1.symm
  rw [hm.loops_eq, h.natCard_old_eq hD hE hm, e1,
    P.resolveLoops_eq c β (c, 0) (c, 2) rfl rfl n2.symm n4.symm, Finset.card_filter]
  congr 1
  by_cases hκ02 : (q 0).1 = (q 2).1
  · rw [← hκ02, Finset.pair_eq_singleton, Finset.sum_singleton, if_congr hf0 rfl rfl,
      if_neg fun e => hT1 e hκ02, if_neg fun e => hT2 e hκ02, zero_add, zero_add]
    refine if_congr ⟨Or.inr, fun k => ?_⟩ rfl rfl
    rcases k with k | k
    · exact absurd hκ02 (hT1 k)
    · exact k
  · rw [Finset.sum_pair hκ02, if_congr hf0 rfl rfl, if_congr hf2 rfl rfl,
      if_neg fun k => hκ02 (hT3 k), add_zero]
    congr 1
    · exact if_congr ⟨Or.inl, fun k => k.resolve_right fun k' => hκ02 (hT3 k')⟩ rfl rfl
    · exact if_congr ⟨Or.inl, fun k => k.resolve_right fun k' => hκ02 (hT3 k')⟩ rfl rfl

/-- **A surgery on a link over a region of the plane that smooths a crossing of its diagram gives
the smoothed code.**  Let the code `(P, o)` be placed on the projection `D` of the link `K`, and
let `K'` be obtained from `K` by a surgery over a region of the plane that replaces the two
branches of the crossing `c` by two arcs joining their ends as the smoothing `β` of `c` joins the
darts.  Then the smoothed code `P.resolve c β`, with some directions, is the code of the
projection of `K'`.  If moreover `K'` runs along `K` in the direction of `K` wherever the two
links meet outside the column over `C`, then the directions of the darts of the smoothed code are
those of the same darts of `(P, o)`. -/
theorem IsColumnSurgery.exists_presents
    (h : P.IsColumnSurgery o K K' D comp par c β C U len q ν m) (hD : D.IsProjectionOf K)
    (hE : E.IsProjectionOf K') (hm : P.IsMarking o D comp par) :
    ∃ o' : (P.resolve c β).Orientation, (P.resolve c β).Presents o' E ∧
      ((∀ (x : Fin n × ℝ) (y : Fin n' × ℝ), K' y.1 y.2 = K x.1 x.2 →
        vertProj (K x.1 x.2) ∉ C → Tan K K' 1 x y) →
        ∀ x, o'.out x = o.out (P.resolveDart c β x)) := by
  classical
  -- the new places of the old parameter points
  have hex : ∀ x : Fin n × ℝ, ∃ y : Fin n' × ℝ,
      vertProj (K x.1 x.2) ∉ C → K' y.1 y.2 = K x.1 x.2 := by
    intro x
    by_cases hx : vertProj (K x.1 x.2) ∈ C
    · exact ⟨q 0, fun hh => absurd hx hh⟩
    · obtain ⟨j, θ, hj⟩ := Knot.Link.mem_carrier.1
        ((h.carrier_iff _ hx).1 (K.apply_mem_carrier x.1 x.2))
      exact ⟨(j, θ), fun _ => hj⟩
  choose newPt hnewPt using hex
  set a' : P.Dart → Fin n' × ℝ := fun d => if d.1 = c then q d.2 else newPt (comp d, par d)
    with ha'def
  have haq : ∀ i, a' (c, i) = q i := fun i => if_pos rfl
  have hane : ∀ d : P.Dart, d.1 ≠ c → a' d = newPt (comp d, par d) := fun d hd => if_neg hd
  have hNU : ∀ d : P.Dart, d.1 ≠ c → D (comp d) (par d) ∉ U := fun d hd =>
    hm.notMem_of_fst_ne c h.branch_notMem_crossings h.cover hd
  have hrs : ∀ d : P.Dart, d.1 ≠ c → runStart o comp par c len d = (comp d, par d) := by
    intro d hd
    unfold runStart
    rw [if_neg hd, mul_zero, add_zero]
  have ha'ne : ∀ d : P.Dart, d.1 ≠ c → K' (a' d).1 (a' d).2 = K (comp d) (par d) := by
    intro d hd
    rw [hane d hd]
    exact hnewPt (comp d, par d) (fun hC => hNU d hd (h.subset (by rw [hD.1]; exact hC)))
  have ha' : ∀ d, K' (a' d).1 (a' d).2 =
      K (runStart o comp par c len d).1 (runStart o comp par c len d).2 := by
    rintro ⟨c', i⟩
    by_cases hd : c' = c
    · subst hd
      rw [haq]
      unfold runStart
      rw [if_pos rfl]
      exact h.port_eq i
    · rw [hrs (c', i) hd]
      exact ha'ne (c', i) hd
  have hval : ∀ d : P.Dart, d.1 ≠ c → E (a' d).1 (a' d).2 = D (comp d) (par d) := by
    intro d hd
    rw [hE.1, ha'ne d hd, hD.1]
  obtain ⟨sg, hsg, htan, hsge, hrun⟩ := h.exists_sign hD hE hm ha'
  set nd : P.Dart → ℝ := fun d => dirSign (o.out d) * sg d with hnddef
  have hnd : ∀ d, nd d = 1 ∨ nd d = -1 := by
    intro d
    show dirSign (o.out d) * sg d = 1 ∨ dirSign (o.out d) * sg d = -1
    rcases hsg d with e | e <;> rcases dirSign_eq (o.out d) with e' | e' <;> rw [e, e'] <;> norm_num
  have hedge : ∀ d, nd (P.edge d) = -nd d := by
    intro d
    show dirSign (o.out (P.edge d)) * sg (P.edge d) = -(dirSign (o.out d) * sg d)
    rw [o.out_edge, dirSign_not, hsge]
    ring
  have hopp : ∀ d : P.Dart, d.1 ≠ c → a' (P.opp d) = a' d ∧ nd (P.opp d) = -nd d := by
    intro d hd
    have hd' : (P.opp d).1 ≠ c := hd
    have e1 : a' (P.opp d) = a' d := by
      rw [hane _ hd', hane _ hd, hm.comp_opp, hm.par_opp]
    have e2 : runStart o comp par c len (P.opp d) = runStart o comp par c len d := by
      rw [hrs _ hd', hrs _ hd, hm.comp_opp, hm.par_opp]
    have e3 : sg (P.opp d) = sg d := by
      have t1 := htan (P.opp d)
      rw [e1, e2] at t1
      exact t1.unique (htan d) (hsg _) (hsg _)
    refine ⟨e1, ?_⟩
    show dirSign (o.out (P.opp d)) * sg (P.opp d) = -(dirSign (o.out d) * sg d)
    rw [o.out_opp, dirSign_not, e3]
    ring
  have hchain := fun {d : P.Dart} (hd : d.1 ≠ c) =>
    h.resolveEdge_run hD hE haq hnd hedge hrun hd
  have hrdne : ∀ x : (P.resolve c β).Dart, (P.resolveDart c β x).1 ≠ c := fun x =>
    P.resolveDart_fst_ne c β x
  have hdec : ∀ d d' : P.Dart, nd d' = -nd d → decide (nd d' = 1) = !decide (nd d = 1) := by
    intro d d' e
    rw [e]
    rcases hnd d with e' | e' <;> rw [e'] <;> norm_num
  -- the crossings of the new diagram
  have hcr : ∀ p, p ∈ E.crossings ↔ p ∈ D.crossings ∧ p ≠ D (comp (c, 0)) (par (c, 0)) := by
    intro p
    constructor
    · rintro ⟨i, j, s, t, h1, h2, hne⟩
      have hpU : p ∉ U := by
        intro hpU
        refine hne (h.inj' i s j t ?_ ?_)
        · rw [← hE.1, h1]
          exact hpU
        · rw [← hE.1, ← hE.1, h1, h2]
      have hC : vertProj (K' i s) ∉ C := fun hC => hpU (h.subset (by rw [← h1, hE.1]; exact hC))
      obtain ⟨k, u, hku⟩ := Knot.Link.mem_carrier.1
        ((h.carrier_iff _ hC).2 (K'.apply_mem_carrier i s))
      have hDp : D k u = p := by rw [hD.1, hku, ← hE.1, h1]
      have hiff := mem_crossings_iff_of_carrier hD hE h.carrier_iff (x := (k, u)) (y := (i, s))
        hku.symm (by rw [hDp]; exact fun hC => hpU (h.subset hC))
      refine ⟨?_, ?_⟩
      · rw [← hDp]
        exact hiff.1 (by rw [h1]; exact ⟨i, j, s, t, h1, h2, hne⟩)
      · rintro rfl
        have := h.branch_mem 0 0 le_rfl (h.len_pos 0)
        rw [mul_zero, add_zero] at this
        exact hpU this
    · rintro ⟨hp, hne⟩
      obtain ⟨c₁, -, rfl⟩ := hm.bijOn.surjOn hp
      have hc₁ : c₁ ≠ c := by
        rintro rfl
        exact hne rfl
      have hd : ((c₁, 0) : P.Dart).1 ≠ c := hc₁
      have hiff := mem_crossings_iff_of_carrier hD hE h.carrier_iff
        (x := (comp (c₁, 0), par (c₁, 0))) (y := a' (c₁, 0)) (ha'ne _ hd)
        (fun hC => hNU _ hd (h.subset hC))
      have := hiff.2 hp
      rwa [hval _ hd] at this
  let o' : (P.resolve c β).Orientation :=
    { out := fun x => decide (nd (P.resolveDart c β x) = 1)
      out_edge := fun x => by
        have e : P.resolveDart c β ((P.resolve c β).edge x) =
            P.resolveEdge c β (P.resolveDart c β x) := P.resolveDart_edge c β x
        rw [e]
        exact hdec _ _ (hchain (hrdne x)).2
      out_opp := fun x => hdec _ _ (hopp _ (hrdne x)).2
      loopDir := fun _ => false }
  refine ⟨o', ⟨fun x => (a' (P.resolveDart c β x)).1, fun x => (a' (P.resolveDart c β x)).2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun hdir x => ?_⟩
  · -- the two darts of a strand
    intro x
    have e := (hopp _ (hrdne x)).1
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · -- the two parameter points of a crossing
    intro c'
    have hd0 : ((PD.skip c c', 0) : P.Dart).1 ≠ c := PD.skip_ne c c'
    have hd1 : ((PD.skip c c', 1) : P.Dart).1 ≠ c := PD.skip_ne c c'
    refine ⟨?_, fun hs => ?_⟩
    · show E (a' (PD.skip c c', 0)).1 (a' (PD.skip c c', 0)).2 =
        E (a' (PD.skip c c', 1)).1 (a' (PD.skip c c', 1)).2
      rw [hval _ hd0, hval _ hd1]
      exact hm.apply_eq (PD.skip c c')
    · have e : K' (a' (PD.skip c c', 0)).1 (a' (PD.skip c c', 0)).2 =
          K' (a' (PD.skip c c', 1)).1 (a' (PD.skip c c', 1)).2 :=
        PlaneDiagram.link_apply_eq_of_sameParam K' hs
      rw [ha'ne _ hd0, ha'ne _ hd1] at e
      exact hm.not_sameParam (PD.skip c c') (K.injective e)
  · -- the overcrossing strand
    intro c'
    have hd0 : ((PD.skip c c', 0) : P.Dart).1 ≠ c := PD.skip_ne c c'
    have hd1 : ((PD.skip c c', 1) : P.Dart).1 ≠ c := PD.skip_ne c c'
    show P.oddOver (PD.skip c c') = true ↔
      E.IsOver (a' (PD.skip c c', 1)).1 (a' (PD.skip c c', 1)).2
    rw [hm.oddOver_iff, hD.2 _ _ _ _ (hm.apply_eq (PD.skip c c')).symm
      (fun hs => hm.not_sameParam (PD.skip c c') hs.symm)]
    have hs' : ¬ SameParam (a' (PD.skip c c', 1)).1 (a' (PD.skip c c', 0)).1
        (a' (PD.skip c c', 1)).2 (a' (PD.skip c c', 0)).2 := by
      intro hs
      have e : K' (a' (PD.skip c c', 1)).1 (a' (PD.skip c c', 1)).2 =
          K' (a' (PD.skip c c', 0)).1 (a' (PD.skip c c', 0)).2 :=
        PlaneDiagram.link_apply_eq_of_sameParam K' hs
      rw [ha'ne _ hd0, ha'ne _ hd1] at e
      exact hm.not_sameParam (PD.skip c c') (SameParam.symm (K.injective e))
    rw [hE.2 _ _ _ _ (by rw [hval _ hd0, hval _ hd1]; exact (hm.apply_eq (PD.skip c c')).symm) hs',
      ha'ne _ hd0, ha'ne _ hd1]
  · -- the counterclockwise order
    intro c'
    have hd0 : ((PD.skip c c', 0) : P.Dart).1 ≠ c := PD.skip_ne c c'
    have hd1 : ((PD.skip c c', 1) : P.Dart).1 ≠ c := PD.skip_ne c c'
    have t0 := htan (PD.skip c c', 0)
    have t1 := htan (PD.skip c c', 1)
    rw [hrs _ hd0] at t0
    rw [hrs _ hd1] at t1
    obtain ⟨a₀, ha₀, e₀⟩ := t0.deriv_eq hD hE
    obtain ⟨a₁, ha₁, e₁⟩ := t1.deriv_eq hD hE
    have hiff := hm.out_eq_iff (PD.skip c c')
    have hne := D.planeDet_deriv_ne_zero (hm.apply_eq (PD.skip c c'))
      (hm.not_sameParam (PD.skip c c'))
    show decide (dirSign (o.out (PD.skip c c', 0)) * sg (PD.skip c c', 0) = 1) =
        decide (dirSign (o.out (PD.skip c c', 1)) * sg (PD.skip c c', 1) = 1) ↔
      0 < planeDet (deriv (E (a' (PD.skip c c', 0)).1) (a' (PD.skip c c', 0)).2)
        (deriv (E (a' (PD.skip c c', 1)).1) (a' (PD.skip c c', 1)).2)
    rw [e₀, e₁]
    have epd : ∀ (u v : EuclideanSpace ℝ (Fin 2)) (x y : ℝ),
        planeDet (x • u) (y • v) = x * y * planeDet u v := by
      intro u v x y
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [epd]
    set pd := planeDet (deriv (D (comp (PD.skip c c', 0))) (par (PD.skip c c', 0)))
      (deriv (D (comp (PD.skip c c', 1))) (par (PD.skip c c', 1))) with hpd
    have hA : (decide (dirSign (o.out (PD.skip c c', 0)) * sg (PD.skip c c', 0) = 1) =
        decide (dirSign (o.out (PD.skip c c', 1)) * sg (PD.skip c c', 1) = 1)) ↔
        ((o.out (PD.skip c c', 0) = o.out (PD.skip c c', 1)) ↔
          sg (PD.skip c c', 0) = sg (PD.skip c c', 1)) := by
      rcases hsg (PD.skip c c', 0) with e | e <;> rcases hsg (PD.skip c c', 1) with e' | e' <;>
        cases o.out (PD.skip c c', 0) <;> cases o.out (PD.skip c c', 1) <;>
        rw [e, e'] <;> norm_num [dirSign]
    have hB : 0 < sg (PD.skip c c', 0) * a₀ * (sg (PD.skip c c', 1) * a₁) * pd ↔
        (0 < pd ↔ sg (PD.skip c c', 0) = sg (PD.skip c c', 1)) := by
      have hpos : 0 < a₀ * a₁ := mul_pos ha₀ ha₁
      rcases hsg (PD.skip c c', 0) with e | e <;> rcases hsg (PD.skip c c', 1) with e' | e' <;>
        rw [e, e']
      · rw [show (1 : ℝ) * a₀ * (1 * a₁) * pd = a₀ * a₁ * pd by ring, mul_pos_iff_of_pos_left hpos]
        simp
      · rw [show (1 : ℝ) * a₀ * (-1 * a₁) * pd = a₀ * a₁ * (-pd) by ring,
          mul_pos_iff_of_pos_left hpos]
        have : ¬ ((1 : ℝ) = -1) := by norm_num
        simp only [this, iff_false, not_lt, neg_pos]
        exact ⟨le_of_lt, fun hh => lt_of_le_of_ne hh hne⟩
      · rw [show (-1 : ℝ) * a₀ * (1 * a₁) * pd = a₀ * a₁ * (-pd) by ring,
          mul_pos_iff_of_pos_left hpos]
        have : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp only [this, iff_false, not_lt, neg_pos]
        exact ⟨le_of_lt, fun hh => lt_of_le_of_ne hh hne⟩
      · rw [show (-1 : ℝ) * a₀ * (-1 * a₁) * pd = a₀ * a₁ * pd by ring,
          mul_pos_iff_of_pos_left hpos]
        simp
    rw [hA, hB, hiff]
  · -- the crossings
    have hb5 := hm.bijOn
    have hfun : (fun c' : (P.resolve c β).Crossing =>
        E (a' (P.resolveDart c β (c', 0))).1 (a' (P.resolveDart c β (c', 0))).2) =
        fun c' => D (comp (PD.skip c c', 0)) (par (PD.skip c c', 0)) :=
      funext fun c' => hval (PD.skip c c', 0) (PD.skip_ne c c')
    show Set.BijOn (fun c' : (P.resolve c β).Crossing =>
      E (a' (P.resolveDart c β (c', 0))).1 (a' (P.resolveDart c β (c', 0))).2) Set.univ E.crossings
    rw [hfun]
    refine ⟨?_, ?_, ?_⟩
    · intro c' _
      exact (hcr _).2 ⟨hb5.mapsTo (Set.mem_univ _), fun heq =>
        PD.skip_ne c c' (hb5.injOn (Set.mem_univ _) (Set.mem_univ _) heq)⟩
    · intro c₁ _ c₂ _ heq
      exact PD.skip_injective c (hb5.injOn (Set.mem_univ _) (Set.mem_univ _) heq)
    · intro p hp
      obtain ⟨hp', hne⟩ := (hcr p).1 hp
      obtain ⟨c₁, -, rfl⟩ := hb5.surjOn hp'
      have hc₁ : c₁ ≠ c := by
        rintro rfl
        exact hne rfl
      exact ⟨PD.unskip c c₁ hc₁, Set.mem_univ _, by simp only [PD.skip_unskip]⟩
  · -- the next crossing
    intro x hx
    have hx1 : nd (P.resolveDart c β x) = 1 := of_decide_eq_true hx
    obtain ⟨δ, hδ, hs, hfree⟩ := (hchain (hrdne x)).1
    rw [hx1] at hs hfree
    have e : P.resolveDart c β ((P.resolve c β).edge x) =
        P.resolveEdge c β (P.resolveDart c β x) := P.resolveDart_edge c β x
    refine ⟨δ, hδ, ?_, fun θ hθ => ?_⟩
    · show SameParam (a' (P.resolveDart c β ((P.resolve c β).edge x))).1 _
        (a' (P.resolveDart c β ((P.resolve c β).edge x))).2 _
      rw [e]
      rwa [one_mul] at hs
    · have := hfree θ hθ
      rwa [one_mul] at this
  · -- the loops
    exact h.loops_eq hD hE hm ha' haq hnd hedge hrun
  · -- the directions of the darts
    have hdc : (P.resolveDart c β x).1 ≠ c := hrdne x
    have t := htan (P.resolveDart c β x)
    rw [hrs _ hdc] at t
    have t1 : Tan K K' 1 (comp (P.resolveDart c β x), par (P.resolveDart c β x))
        (a' (P.resolveDart c β x)) :=
      hdir _ _ (ha'ne _ hdc) (fun hC => hNU _ hdc (h.subset (by rw [hD.1]; exact hC)))
    have e : sg (P.resolveDart c β x) = 1 := t.unique t1 (hsg _) (Or.inl rfl)
    show decide (dirSign (o.out (P.resolveDart c β x)) * sg (P.resolveDart c β x) = 1) =
      o.out (P.resolveDart c β x)
    rw [e, mul_one]
    cases o.out (P.resolveDart c β x) <;> norm_num [dirSign]

end PD

end Diagram


