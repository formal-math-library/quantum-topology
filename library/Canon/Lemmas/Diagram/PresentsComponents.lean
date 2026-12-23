import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# The code of a plane diagram has as many components as the diagram

If an oriented code `(P, o)` is read off a plane diagram `D` with `k` components
(`Diagram.PD.Presents`), then `P.numComponentsB = k`; hence a code that is a diagram of a link with
`k` components has `k` components.

The proof follows the curves: the marking of the darts on `D` is constant along arcs and across
crossings; two darts at the same parameter point are equal or opposite; and walking forward from a
dart, from each crossing to the next one, reaches every crossing on the same curve.
-/

open Set

open scoped Manifold

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The four darts at a crossing sit at two parameter points: the darts `0`, `2` at one of them and
the darts `1`, `3` at the other. -/
theorem IsMarking.dart_cases (h : P.IsMarking o D comp par) (c : P.Crossing) (i : ZMod 4) :
    (comp (c, i) = comp (c, 0) ∧ par (c, i) = par (c, 0) ∧ (i = 0 ∨ i = 2)) ∨
      (comp (c, i) = comp (c, 1) ∧ par (c, i) = par (c, 1) ∧ (i = 1 ∨ i = 3)) := by
  have h0 := h.1 (c, 0)
  have h1 := h.1 (c, 1)
  fin_cases i
  · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  · exact Or.inr ⟨rfl, rfl, Or.inl rfl⟩
  · exact Or.inl ⟨h0.1, h0.2, Or.inr rfl⟩
  · exact Or.inr ⟨h1.1, h1.2, Or.inr rfl⟩

/-- Every dart sits over the crossing point of its crossing. -/
theorem IsMarking.apply_dart_eq (h : P.IsMarking o D comp par) (d : P.Dart) :
    D (comp d) (par d) = D (comp (d.1, 0)) (par (d.1, 0)) := by
  obtain ⟨c, i⟩ := d
  rcases h.dart_cases c i with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact (h.2.1 c).1.symm

/-- Every dart sits at a crossing of the plane diagram. -/
theorem IsMarking.mem_crossings (h : P.IsMarking o D comp par) (d : P.Dart) :
    D (comp d) (par d) ∈ D.crossings := by
  rw [h.apply_dart_eq d]
  exact h.2.2.2.2.1.mapsTo (mem_univ d.1)

/-- The two ends of an arc lie on the same component of the plane diagram. -/
theorem IsMarking.comp_edge (h : P.IsMarking o D comp par) (d : P.Dart) :
    comp (P.edge d) = comp d := by
  have h6 := h.2.2.2.2.2.1
  cases hd : o.out d
  · have hd' : o.out (P.edge d) = true := by rw [o.out_edge, hd]; rfl
    obtain ⟨δ, _, hs, _⟩ := h6 (P.edge d) hd'
    rw [P.edge_edge] at hs
    exact hs.1.symm
  · obtain ⟨δ, _, hs, _⟩ := h6 d hd
    exact hs.1

/-- Darts on the same component of the code lie on the same component of the plane diagram. -/
theorem IsMarking.comp_eq_of_rel (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hr : StateCircles.circleSetoid P.edge P.opp d d') : comp d = comp d' := by
  have hle : StateCircles.circleSetoid P.edge P.opp ≤ Setoid.ker comp :=
    StateCircles.circleSetoid_le (fun x => (h.comp_edge x).symm) (fun x => (h.1 x).1.symm)
  exact hle hr

/-- Two darts at the same parameter point are equal or opposite. -/
theorem IsMarking.eq_or_eq_opp (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hs : SameParam (comp d) (comp d') (par d) (par d')) : d' = d ∨ d' = P.opp d := by
  have himg : D (comp (d.1, 0)) (par (d.1, 0)) = D (comp (d'.1, 0)) (par (d'.1, 0)) := by
    rw [← h.apply_dart_eq d, ← h.apply_dart_eq d']
    exact D.apply_eq_of_sameParam hs
  have hc : d.1 = d'.1 := h.2.2.2.2.1.injOn (mem_univ _) (mem_univ _) himg
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  obtain rfl : c = c' := hc
  have hne := (h.2.1 c).2
  have key : ∀ i j : ZMod 4, (i = 0 ∨ i = 2) → (j = 0 ∨ j = 2) → j = i ∨ j = i + 2 := by decide
  have key' : ∀ i j : ZMod 4, (i = 1 ∨ i = 3) → (j = 1 ∨ j = 3) → j = i ∨ j = i + 2 := by decide
  rcases h.dart_cases c i with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases h.dart_cases c j with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
  · rcases key i j a3 b3 with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e]; rfl)
  · rw [a1, a2, b1, b2] at hs
    exact absurd hs hne
  · rw [a1, a2, b1, b2] at hs
    exact absurd hs.symm hne
  · rcases key' i j a3 b3 with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e]; rfl)

/-- The steps from a crossing to the next one along the curves have a common positive lower
bound, since a code has finitely many darts. -/
theorem IsMarking.exists_step (h : P.IsMarking o D comp par) :
    ∃ ε > 0, ∀ d, o.out d = true → ∃ δ, ε ≤ δ ∧
      SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
        ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings := by
  classical
  have h6 := h.2.2.2.2.2.1
  choose! δ hδ using h6
  let S : Finset ℝ := insert 1 ((Finset.univ.filter fun d => o.out d = true).image δ)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, ?_, fun d hd => ⟨δ d, ?_, (hδ d hd).2⟩⟩
  · have hmem := S.min'_mem hS
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · rw [h1]; exact one_pos
    · obtain ⟨d, hd, hd'⟩ := Finset.mem_image.mp h1
      rw [← hd']
      exact (hδ d (Finset.mem_filter.mp hd).2).1
  · apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (by simp [hd]))

/-- **Walking forward reaches every crossing on the curve.** From a dart `d` along which the
curve runs out of its crossing, every later crossing parameter `u` of the same curve is the
parameter point of a dart on the same component of the code. -/
theorem IsMarking.exists_rel_of_le (h : P.IsMarking o D comp par) {d : P.Dart}
    (hd : o.out d = true) {u : ℝ} (hu : par d ≤ u) (hcr : D (comp d) u ∈ D.crossings) :
    ∃ e, StateCircles.circleSetoid P.edge P.opp d e ∧ SameParam (comp e) (comp d) (par e) u := by
  obtain ⟨ε, hε, hstep⟩ := h.exists_step
  have key : ∀ n : ℕ, ∀ d : P.Dart, o.out d = true → ∀ u : ℝ, par d ≤ u → u - par d ≤ n * ε →
      D (comp d) u ∈ D.crossings →
      ∃ e, StateCircles.circleSetoid P.edge P.opp d e ∧ SameParam (comp e) (comp d) (par e) u := by
    intro n
    induction n with
    | zero =>
      intro d _ u hu hn _
      have : u = par d := by
        have : u - par d ≤ 0 := by simpa using hn
        linarith
      subst this
      exact ⟨d, Setoid.refl' _ d, SameParam.refl _ _⟩
    | succ n ih =>
      intro d hd u hu hn hcr
      obtain ⟨δ, hδ, hs, hfree⟩ := hstep d hd
      rcases eq_or_lt_of_le hu with heq | hlt
      · subst heq
        exact ⟨d, Setoid.refl' _ d, SameParam.refl _ _⟩
      · -- `u` is not in the crossing-free interval after `d`
        have hu' : par d + δ ≤ u := by
          by_contra hlt'
          rw [not_le] at hlt'
          apply hfree (u - par d) ⟨by linarith, by linarith⟩
          have : par d + (u - par d) = u := by ring
          rw [this]
          exact hcr
        -- the next dart on the curve
        set d' := P.opp (P.edge d) with hd'
        have hout : o.out d' = true := by rw [hd', o.out_opp, o.out_edge, hd]; rfl
        have hcomp : comp d' = comp d := by rw [hd', (h.1 _).1]; exact h.comp_edge d
        have hpar : par d' = par (P.edge d) := (h.1 _).2
        obtain ⟨_, m, hm⟩ := hs
        -- shift `u` by the same multiple of the period
        have hu1 : par d' ≤ u + m * (2 * Real.pi) := by rw [hpar]; linarith
        have hn1 : u + m * (2 * Real.pi) - par d' ≤ n * ε := by
          rw [hpar]
          have : ((n + 1 : ℕ) : ℝ) * ε = n * ε + ε := by push_cast; ring
          rw [this] at hn
          linarith
        have hcr1 : D (comp d') (u + m * (2 * Real.pi)) ∈ D.crossings := by
          rw [hcomp, (D.periodic (comp d)).int_mul m u]
          exact hcr
        obtain ⟨e, he, hse⟩ := ih d' hout _ hu1 hn1 hcr1
        refine ⟨e, ?_, ?_⟩
        · refine Setoid.trans' _ ?_ he
          exact Setoid.trans' _ (StateCircles.circleSetoid_left P.edge P.opp d)
            (StateCircles.circleSetoid_right P.edge P.opp (P.edge d))
        · refine hse.trans ⟨hcomp, m, by ring⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((u - par d) / ε)
  exact key n d hd u hu (by rwa [div_le_iff₀ hε] at hn) hcr

/-- Darts that sit on the same curve of the plane diagram lie on the same component of the
code. -/
theorem IsMarking.rel_of_comp_eq (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hc : comp d = comp d') : StateCircles.circleSetoid P.edge P.opp d d' := by
  -- it is enough to treat a dart `d` along which the curve runs out
  have main : ∀ d d' : P.Dart, o.out d = true → comp d = comp d' →
      StateCircles.circleSetoid P.edge P.opp d d' := by
    intro d d' hd hc
    obtain ⟨m, hm⟩ := exists_int_ge ((par d - par d') / (2 * Real.pi))
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hu : par d ≤ par d' + m * (2 * Real.pi) := by
      rw [div_le_iff₀ hpi] at hm
      linarith
    have hcr : D (comp d) (par d' + m * (2 * Real.pi)) ∈ D.crossings := by
      rw [hc, (D.periodic (comp d')).int_mul m (par d')]
      exact h.mem_crossings d'
    obtain ⟨e, he, hse⟩ := h.exists_rel_of_le hd hu hcr
    have hs' : SameParam (comp e) (comp d') (par e) (par d') :=
      hse.trans ⟨hc, m, by ring⟩
    rcases h.eq_or_eq_opp hs' with rfl | rfl
    · exact he
    · exact Setoid.trans' _ he (StateCircles.circleSetoid_right P.edge P.opp e)
  cases hd : o.out d
  · have hd' : o.out (P.opp d) = true := by rw [o.out_opp, hd]; rfl
    have := main (P.opp d) d' hd' (by rw [(h.1 d).1]; exact hc)
    exact Setoid.trans' _ (StateCircles.circleSetoid_right P.edge P.opp d) this
  · exact main d d' hd hc

/-- Two darts lie on one component of the code exactly when they sit on one curve of the plane
diagram. -/
theorem IsMarking.rel_iff_comp_eq (h : P.IsMarking o D comp par) (d d' : P.Dart) :
    StateCircles.circleSetoid P.edge P.opp d d' ↔ comp d = comp d' :=
  ⟨h.comp_eq_of_rel, h.rel_of_comp_eq⟩

/-- The two strands through a crossing of the code lie on different components of the code
exactly when the two branches through the crossing belong to different curves of the plane
diagram. -/
theorem IsMarking.not_rel_iff_comp_ne (h : P.IsMarking o D comp par) (c : P.Crossing) :
    ¬ StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1) ↔ comp (c, 0) ≠ comp (c, 1) :=
  not_congr (h.rel_iff_comp_eq (c, 0) (c, 1))

/-- A component of the plane diagram with a crossing carries a dart. -/
theorem IsMarking.exists_comp_eq (h : P.IsMarking o D comp par) {i : Fin k} {t : ℝ}
    (ht : D i t ∈ D.crossings) : ∃ d, comp d = i := by
  obtain ⟨c, -, hc⟩ := h.2.2.2.2.1.surjOn ht
  have hc' : D i t = D (comp (c, 0)) (par (c, 0)) := hc.symm
  rcases D.sameParam_or_sameParam (h.2.1 c).1 hc' (h.2.1 c).2 with h1 | h1
  · exact ⟨(c, 0), h1.1.symm⟩
  · exact ⟨(c, 1), h1.1.symm⟩

/-- The components of the code that contain a crossing correspond to the components of the plane
diagram that pass through a crossing. -/
theorem IsMarking.numCircles_eq (h : P.IsMarking o D comp par) :
    StateCircles.numCircles P.edge P.opp = Nat.card {i : Fin k // ∃ t, D i t ∈ D.crossings} := by
  let f : Quotient (StateCircles.circleSetoid P.edge P.opp) →
      {i : Fin k // ∃ t, D i t ∈ D.crossings} :=
    Quotient.lift (fun d => ⟨comp d, par d, h.mem_crossings d⟩)
      (fun d d' hr => Subtype.ext (h.comp_eq_of_rel hr))
  have hf : Function.Bijective f := by
    constructor
    · intro q q' hq
      induction q using Quotient.inductionOn with
      | h d =>
        induction q' using Quotient.inductionOn with
        | h d' =>
          exact Quotient.sound (h.rel_of_comp_eq (congrArg Subtype.val hq))
    · rintro ⟨i, t, ht⟩
      obtain ⟨d, hd⟩ := h.exists_comp_eq ht
      exact ⟨Quotient.mk _ d, Subtype.ext hd⟩
  exact Nat.card_eq_of_bijective f hf

/-- **The code of a plane diagram with `k` components has `k` components.** -/
theorem Presents.numComponents_eq (h : P.Presents o D) : P.numComponentsB = k := by
  classical
  obtain ⟨comp, par, hm⟩ := h
  rw [P.numComponents_eq, hm.numCircles_eq, hm.2.2.2.2.2.2]
  have e : {i : Fin k // ∀ t, D i t ∉ D.crossings} = {i : Fin k // ¬ ∃ t, D i t ∈ D.crossings} := by
    congr 1
    funext i
    exact propext not_exists.symm
  rw [e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le fun i : Fin k => ∃ t, D i t ∈ D.crossings
  rw [Fintype.card_fin] at this ⊢
  omega

/-- A code that is a diagram of a link in `ℝ³` with `k` components has `k` components. -/
theorem IsDiagramOf.numComponents_eq
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) : P.numComponentsB = k := by
  obtain ⟨D, hD, -⟩ := h
  exact hD.numComponents_eq

/-- A code that is a diagram of a link in the 3-sphere with `k` components has `k` components. -/
theorem IsDiagramOfSphere.numComponents_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) : P.numComponentsB = k := by
  obtain ⟨L, -, hL⟩ := h
  exact hL.numComponents_eq

end PD

end Diagram
