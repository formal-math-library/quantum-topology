/-
The code of a plane diagram: uniqueness up to relabelling, existence.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.Raw.Existence

/-!
# The code of a plane diagram: uniqueness, existence

A marking places the darts of a code on a plane diagram: every dart gets a parameter point of the
diagram, subject to the conditions of `Diagram.PD.IsMarking`.  The conditions on a marking are
written out as hypotheses, so that the file does not depend on the file in which
`Diagram.PD.IsMarking` is defined.  The file has two parts.

* Uniqueness: two codes marked on the same plane diagram differ by a relabelling, a bijection of
  the crossings and a rotation of the four darts at each crossing, which respects the arcs, the
  overcrossings and the directions.
* Existence: every plane diagram carries a marked code.

## Main results

* `Diagram.PD.exists_relabelling_of_marking`: two oriented codes marked on the same plane diagram
  differ by a relabelling that carries the first orientation to the second.
* `Diagram.PD.exists_relabelling_of_marking_point`: the same, with the statement that it keeps
  the points of the plane under the crossings.
* `Diagram.PD.iso_of_marking`: in particular the two codes are related by `Diagram.PD.Iso`.
* `Diagram.PD.exists_marking`: every plane diagram carries a marked code, the diagram code of
  the planar raw code of `Diagram.RawPD.exists_isPlanar_marking`.
-/

section

/-! ### Uniqueness of the code of a plane diagram -/

namespace Diagram

namespace PD

variable {k : ℕ} {D : PlaneDiagram k}

/-- The residues modulo `4`. -/
theorem zmod_four_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  revert a
  decide

section OneMarking

variable {P : PD} {o : P.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- All four darts at a crossing of a marked code sit over the same point of the plane. -/
theorem marking_point
    (h1 : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d)
    (h2 : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)))
    (c : P.Crossing) (a : ZMod 4) :
    D (comp (c, a)) (par (c, a)) = D (comp (c, 0)) (par (c, 0)) := by
  have e2 : P.opp (c, 0) = (c, 2) := rfl
  have e3 : P.opp (c, 1) = (c, 3) := rfl
  rcases zmod_four_cases a with rfl | rfl | rfl | rfl
  · rfl
  · exact (h2 c).1.symm
  · rw [← e2, (h1 (c, 0)).1, (h1 (c, 0)).2]
  · rw [← e3, (h1 (c, 1)).1, (h1 (c, 1)).2]
    exact (h2 c).1.symm

/-- Consecutive darts at a crossing of a marked code sit at different parameter points. -/
theorem marking_not_sameParam
    (h1 : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d)
    (h2 : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)))
    (c : P.Crossing) (a : ZMod 4) :
    ¬ SameParam (comp (c, a)) (comp (c, a + 1)) (par (c, a)) (par (c, a + 1)) := by
  have e2 : P.opp (c, 0) = (c, 2) := rfl
  have e3 : P.opp (c, 1) = (c, 3) := rfl
  have h := (h2 c).2
  rcases zmod_four_cases a with rfl | rfl | rfl | rfl
  · exact h
  · have : ((1 : ZMod 4) + 1) = 2 := by decide
    rw [this, ← e2, (h1 (c, 0)).1, (h1 (c, 0)).2]
    exact fun h' => h h'.symm
  · have : ((2 : ZMod 4) + 1) = 3 := by decide
    rw [this, ← e2, ← e3, (h1 (c, 0)).1, (h1 (c, 0)).2, (h1 (c, 1)).1, (h1 (c, 1)).2]
    exact h
  · have : ((3 : ZMod 4) + 1) = 0 := by decide
    rw [this, ← e3, (h1 (c, 1)).1, (h1 (c, 1)).2]
    exact fun h' => h h'.symm

/-- In a marked code the directions of two consecutive darts at a crossing agree exactly when the
tangent vectors of their branches form a positive pair: the four darts leave the crossing
counterclockwise. -/
theorem marking_out_eq_iff
    (h1 : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d)
    (h2 : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)))
    (h4 : ∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0))) (deriv (D (comp (c, 1))) (par (c, 1))))
    (c : P.Crossing) (a : ZMod 4) :
    o.out (c, a) = o.out (c, a + 1) ↔
      0 < planeDet (deriv (D (comp (c, a))) (par (c, a)))
        (deriv (D (comp (c, a + 1))) (par (c, a + 1))) := by
  have e2 : P.opp (c, 0) = (c, 2) := rfl
  have e3 : P.opp (c, 1) = (c, 3) := rfl
  have hne := D.planeDet_deriv_ne_zero (h2 c).1 (h2 c).2
  have hsw := planeDet_swap (deriv (D (comp (c, 0))) (par (c, 0)))
    (deriv (D (comp (c, 1))) (par (c, 1)))
  have hb : ∀ x y : Bool, (y = !x) ↔ ¬ (x = y) := by decide
  have hb' : ∀ x y : Bool, ((!x) = !y) ↔ (x = y) := by decide
  have hb'' : ∀ x y : Bool, ((!y) = x) ↔ ¬ (x = y) := by decide
  have o2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have o3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  rcases zmod_four_cases a with rfl | rfl | rfl | rfl
  · exact h4 c
  · have : ((1 : ZMod 4) + 1) = 2 := by decide
    rw [this, o2, hb, h4 c]
    rw [← e2, (h1 (c, 0)).1, (h1 (c, 0)).2, hsw]
    constructor
    · intro h
      have := lt_of_le_of_ne (not_lt.1 h) hne
      linarith
    · intro h h'
      linarith
  · have : ((2 : ZMod 4) + 1) = 3 := by decide
    rw [this, o2, o3, hb', h4 c]
    rw [← e2, ← e3, (h1 (c, 0)).1, (h1 (c, 0)).2, (h1 (c, 1)).1, (h1 (c, 1)).2]
  · have : ((3 : ZMod 4) + 1) = 0 := by decide
    rw [this, o3, hb'', h4 c]
    rw [← e3, (h1 (c, 1)).1, (h1 (c, 1)).2, hsw]
    constructor
    · intro h
      have := lt_of_le_of_ne (not_lt.1 h) hne
      linarith
    · intro h h'
      linarith

/-- In a marked code a dart lies on the overcrossing strand exactly when the branch at its
parameter point is the chosen one. -/
theorem marking_isOver_iff
    (h1 : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d)
    (h2 : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)))
    (h3 : ∀ c, P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1)))
    (d : P.Dart) : P.isOver d = true ↔ D.IsOver (comp d) (par d) := by
  obtain ⟨c, a⟩ := d
  have e2 : P.opp (c, 0) = (c, 2) := rfl
  have e3 : P.opp (c, 1) = (c, 3) := rfl
  have hx := D.isOver_xor (h2 c).1 (h2 c).2
  have i0 : P.isOver (c, 0) = !P.oddOver c := by
    rw [P.isOver_eq]
    generalize P.oddOver c = b
    revert b
    decide
  have i1 : P.isOver (c, 1) = P.oddOver c := rfl
  have i2 : P.isOver (c, 2) = !P.oddOver c := by
    rw [P.isOver_eq]
    generalize P.oddOver c = b
    revert b
    decide
  have i3 : P.isOver (c, 3) = P.oddOver c := by
    rw [P.isOver_eq]
    generalize P.oddOver c = b
    revert b
    decide
  have hodd : (!P.oddOver c) = true ↔ ¬ (P.oddOver c = true) := by
    cases P.oddOver c <;> simp
  rcases zmod_four_cases a with rfl | rfl | rfl | rfl
  · rw [i0, hodd, h3 c, hx]
  · rw [i1, h3 c]
  · rw [i2, hodd, h3 c, ← e2, (h1 (c, 0)).1, (h1 (c, 0)).2, hx]
  · rw [i3, h3 c, ← e3, (h1 (c, 1)).1, (h1 (c, 1)).2]

/-- In a marked code different darts are different ends of branches: two darts at the same
parameter point with the same direction are equal. -/
theorem marking_injective
    (h1 : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d)
    (h2 : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)))
    (h5 : Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings)
    {d₁ d₂ : P.Dart} (hs : SameParam (comp d₁) (comp d₂) (par d₁) (par d₂))
    (ho : o.out d₁ = o.out d₂) : d₁ = d₂ := by
  obtain ⟨c₁, a₁⟩ := d₁
  obtain ⟨c₂, a₂⟩ := d₂
  have hp := D.apply_eq_of_sameParam hs
  rw [marking_point h1 h2, marking_point h1 h2 c₂] at hp
  have hc : c₁ = c₂ := h5.injOn (Set.mem_univ _) (Set.mem_univ _) hp
  subst hc
  have ha : a₂ = a₁ + (a₂ - a₁) := by ring
  rcases zmod_four_cases (a₂ - a₁) with h | h | h | h
  · rw [h, add_zero] at ha
    rw [ha]
  · rw [h] at ha
    subst ha
    exact absurd hs (marking_not_sameParam h1 h2 c₁ a₁)
  · rw [h] at ha
    subst ha
    have : o.out (c₁, a₁ + 2) = !o.out (c₁, a₁) := o.out_opp (c₁, a₁)
    rw [this] at ho
    cases h' : o.out (c₁, a₁) <;> simp [h'] at ho
  · have ha' : a₁ = a₂ + 1 := by
      rw [ha, h]
      have : (3 : ZMod 4) + 1 = 0 := by decide
      rw [add_assoc, this, add_zero]
    subst ha'
    exact absurd hs.symm (marking_not_sameParam h1 h2 c₁ a₂)

end OneMarking

section TwoMarkings

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k} {par' : P'.Dart → ℝ}

/-- If two codes are marked on the same plane diagram, every dart of the first has a partner in
the second: a dart at the same parameter point with the same direction. -/
theorem marking_exists_partner
    (h2 : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)))
    (h1 : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d)
    (h5 : Set.MapsTo (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings)
    (h1' : ∀ d, comp' (P'.opp d) = comp' d ∧ par' (P'.opp d) = par' d)
    (h2' : ∀ c, D (comp' (c, 0)) (par' (c, 0)) = D (comp' (c, 1)) (par' (c, 1)) ∧
      ¬ SameParam (comp' (c, 0)) (comp' (c, 1)) (par' (c, 0)) (par' (c, 1)))
    (h5' : Set.BijOn (fun c => D (comp' (c, 0)) (par' (c, 0))) Set.univ D.crossings)
    (d : P.Dart) :
    ∃ d' : P'.Dart, SameParam (comp d) (comp' d') (par d) (par' d') ∧ o.out d = o'.out d' := by
  obtain ⟨c, a⟩ := d
  have hp : D (comp (c, a)) (par (c, a)) ∈ D.crossings := by
    rw [marking_point h1 h2]
    exact h5 (Set.mem_univ c)
  obtain ⟨c', -, hc'⟩ := h5'.surjOn hp
  have hc'' : D (comp (c, a)) (par (c, a)) = D (comp' (c', 0)) (par' (c', 0)) := hc'.symm
  have e2 : P'.opp (c', 0) = (c', 2) := rfl
  have e3 : P'.opp (c', 1) = (c', 3) := rfl
  have hb : ∀ x y : Bool, x ≠ y → x = !y := by decide
  rcases D.sameParam_or_sameParam (h2' c').1 hc'' (h2' c').2 with hs | hs
  · by_cases ho : o.out (c, a) = o'.out (c', 0)
    · exact ⟨(c', 0), hs, ho⟩
    · refine ⟨(c', 2), ?_, ?_⟩
      · rw [← e2, (h1' (c', 0)).1, (h1' (c', 0)).2]
        exact hs
      · rw [← e2, o'.out_opp]
        exact hb _ _ ho
  · by_cases ho : o.out (c, a) = o'.out (c', 1)
    · exact ⟨(c', 1), hs, ho⟩
    · refine ⟨(c', 3), ?_, ?_⟩
      · rw [← e3, (h1' (c', 1)).1, (h1' (c', 1)).2]
        exact hs
      · rw [← e3, o'.out_opp]
        exact hb _ _ ho

/-- If two darts of two codes marked on the same plane diagram are partners, so are the darts
that follow them counterclockwise at their crossings. -/
theorem marking_partner_rot
    (h1 : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d)
    (h2 : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)))
    (h4 : ∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0))) (deriv (D (comp (c, 1))) (par (c, 1))))
    (h1' : ∀ d, comp' (P'.opp d) = comp' d ∧ par' (P'.opp d) = par' d)
    (h2' : ∀ c, D (comp' (c, 0)) (par' (c, 0)) = D (comp' (c, 1)) (par' (c, 1)) ∧
      ¬ SameParam (comp' (c, 0)) (comp' (c, 1)) (par' (c, 0)) (par' (c, 1)))
    (h4' : ∀ c, o'.out (c, 0) = o'.out (c, 1) ↔
      0 < planeDet (deriv (D (comp' (c, 0))) (par' (c, 0)))
        (deriv (D (comp' (c, 1))) (par' (c, 1))))
    {c : P.Crossing} {a : ZMod 4} {c' : P'.Crossing} {a' : ZMod 4}
    (hs : SameParam (comp (c, a)) (comp' (c', a')) (par (c, a)) (par' (c', a')))
    (ho : o.out (c, a) = o'.out (c', a')) :
    SameParam (comp (c, a + 1)) (comp' (c', a' + 1)) (par (c, a + 1)) (par' (c', a' + 1)) ∧
      o.out (c, a + 1) = o'.out (c', a' + 1) := by
  -- the next darts sit at the other parameter point of the same crossing
  have hp : D (comp (c, a)) (par (c, a)) = D (comp (c, a + 1)) (par (c, a + 1)) := by
    rw [marking_point h1 h2, marking_point h1 h2 c (a + 1)]
  have hp' : D (comp' (c', a')) (par' (c', a')) = D (comp' (c', a' + 1)) (par' (c', a' + 1)) := by
    rw [marking_point h1' h2', marking_point h1' h2' c' (a' + 1)]
  have hne := marking_not_sameParam h1 h2 c a
  have hne' := marking_not_sameParam h1' h2' c' a'
  have hk : D (comp' (c', a' + 1)) (par' (c', a' + 1)) = D (comp (c, a)) (par (c, a)) := by
    rw [← hp', D.apply_eq_of_sameParam hs]
  have hs1 : SameParam (comp (c, a + 1)) (comp' (c', a' + 1)) (par (c, a + 1))
      (par' (c', a' + 1)) := by
    rcases D.sameParam_or_sameParam hp hk hne with h | h
    · exact absurd (hs.symm.trans h.symm) hne'
    · exact h.symm
  refine ⟨hs1, ?_⟩
  have hd := marking_out_eq_iff (o := o) h1 h2 h4 c a
  have hd' := marking_out_eq_iff (o := o') h1' h2' h4' c' a'
  rw [D.deriv_eq_of_sameParam hs, D.deriv_eq_of_sameParam hs1] at hd
  have hiff : o.out (c, a) = o.out (c, a + 1) ↔ o'.out (c', a') = o'.out (c', a' + 1) :=
    hd.trans hd'.symm
  have hb : ∀ x y x' y' : Bool, x = x' → ((x = y) ↔ (x' = y')) → y = y' := by decide
  exact hb _ _ _ _ ho hiff

/-- If two darts of two codes marked on the same plane diagram are partners and the curve runs
out of the crossing along them, then the darts joined to them by an arc are partners. -/
theorem marking_partner_edge
    (h1 : ∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d)
    (h2 : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)))
    (h5 : Set.MapsTo (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings)
    (h6 : ∀ d, o.out d = true → ∃ δ > 0,
      SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
        ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings)
    (h1' : ∀ d, comp' (P'.opp d) = comp' d ∧ par' (P'.opp d) = par' d)
    (h2' : ∀ c, D (comp' (c, 0)) (par' (c, 0)) = D (comp' (c, 1)) (par' (c, 1)) ∧
      ¬ SameParam (comp' (c, 0)) (comp' (c, 1)) (par' (c, 0)) (par' (c, 1)))
    (h5' : Set.MapsTo (fun c => D (comp' (c, 0)) (par' (c, 0))) Set.univ D.crossings)
    (h6' : ∀ d, o'.out d = true → ∃ δ > 0,
      SameParam (comp' (P'.edge d)) (comp' d) (par' (P'.edge d)) (par' d + δ) ∧
        ∀ θ ∈ Set.Ioo 0 δ, D (comp' d) (par' d + θ) ∉ D.crossings)
    {d : P.Dart} {d' : P'.Dart} (hs : SameParam (comp d) (comp' d') (par d) (par' d'))
    (ho : o.out d = o'.out d') (hout : o.out d = true) :
    SameParam (comp (P.edge d)) (comp' (P'.edge d')) (par (P.edge d)) (par' (P'.edge d')) ∧
      o.out (P.edge d) = o'.out (P'.edge d') := by
  have hout' : o'.out d' = true := ho ▸ hout
  obtain ⟨δ, hδ, hsδ, hfree⟩ := h6 d hout
  obtain ⟨δ', hδ', hsδ', hfree'⟩ := h6' d' hout'
  -- the ends of the two arcs are crossings
  have hmem : D (comp d) (par d + δ) ∈ D.crossings := by
    rw [← D.apply_eq_of_sameParam hsδ, marking_point h1 h2]
    exact h5 (Set.mem_univ _)
  have hmem' : D (comp' d') (par' d' + δ') ∈ D.crossings := by
    rw [← D.apply_eq_of_sameParam hsδ', marking_point h1' h2']
    exact h5' (Set.mem_univ _)
  -- shifting both parameters keeps the parameter point
  have hshift : ∀ θ : ℝ, SameParam (comp d) (comp' d') (par d + θ) (par' d' + θ) := by
    intro θ
    obtain ⟨hc, m, hm⟩ := hs
    exact ⟨hc, m, by linarith⟩
  have hδδ' : δ = δ' := by
    rcases lt_trichotomy δ δ' with h | h | h
    · exact absurd (D.apply_eq_of_sameParam (hshift δ) ▸ hmem) (hfree' δ ⟨hδ, h⟩)
    · exact h
    · exact absurd ((D.apply_eq_of_sameParam (hshift δ')).symm ▸ hmem') (hfree δ' ⟨hδ', h⟩)
  subst hδδ'
  refine ⟨(hsδ.trans (hshift δ)).trans hsδ'.symm, ?_⟩
  rw [o.out_edge, o'.out_edge, ho]

/-- **The code of a plane diagram is unique up to relabelling.**  If two oriented codes are marked
on the same plane diagram, then they have the same number of loops, and there are a bijection `e`
of their crossings and a rotation `r c` of the darts at each crossing which carry the arcs, the
overcrossings and the directions of the first code to those of the second, and the crossing `e c`
lies over the point of the plane of the crossing `c`. -/
theorem exists_relabelling_of_marking_point
    (h : (∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d) ∧
      (∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
        ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1))) ∧
      (∀ c, P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1))) ∧
      (∀ c, o.out (c, 0) = o.out (c, 1) ↔
        0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
          (deriv (D (comp (c, 1))) (par (c, 1)))) ∧
      Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings ∧
      (∀ d, o.out d = true → ∃ δ > 0,
        SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
          ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings) ∧
      P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings})
    (h' : (∀ d, comp' (P'.opp d) = comp' d ∧ par' (P'.opp d) = par' d) ∧
      (∀ c, D (comp' (c, 0)) (par' (c, 0)) = D (comp' (c, 1)) (par' (c, 1)) ∧
        ¬ SameParam (comp' (c, 0)) (comp' (c, 1)) (par' (c, 0)) (par' (c, 1))) ∧
      (∀ c, P'.oddOver c = true ↔ D.IsOver (comp' (c, 1)) (par' (c, 1))) ∧
      (∀ c, o'.out (c, 0) = o'.out (c, 1) ↔
        0 < planeDet (deriv (D (comp' (c, 0))) (par' (c, 0)))
          (deriv (D (comp' (c, 1))) (par' (c, 1)))) ∧
      Set.BijOn (fun c => D (comp' (c, 0)) (par' (c, 0))) Set.univ D.crossings ∧
      (∀ d, o'.out d = true → ∃ δ > 0,
        SameParam (comp' (P'.edge d)) (comp' d) (par' (P'.edge d)) (par' d + δ) ∧
          ∀ θ ∈ Set.Ioo 0 δ, D (comp' d) (par' d + θ) ∉ D.crossings) ∧
      P'.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings}) :
    P.loops = P'.loops ∧ ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4),
      (∀ c i, P'.edge (e c, i + r c) =
        (e (P.edge (c, i)).1, (P.edge (c, i)).2 + r (P.edge (c, i)).1)) ∧
      (∀ c i, P'.isOver (e c, i + r c) = P.isOver (c, i)) ∧
      (∀ c i, o'.out (e c, i + r c) = o.out (c, i)) ∧
      ∀ c, D (comp' (e c, 0)) (par' (e c, 0)) = D (comp (c, 0)) (par (c, 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := h'
  refine ⟨h7.trans h7'.symm, ?_⟩
  choose φ hφs hφo using
    fun d => marking_exists_partner (o := o) (o' := o') h2 h1 h5.mapsTo h1' h2' h5' d
  -- the partner of the dart `(c, a)` is the partner of `(c, 0)` rotated by `a`
  have key : ∀ (c : P.Crossing) (m : ℕ),
      SameParam (comp (c, (m : ZMod 4))) (comp' ((φ (c, 0)).1, (m : ZMod 4) + (φ (c, 0)).2))
          (par (c, (m : ZMod 4))) (par' ((φ (c, 0)).1, (m : ZMod 4) + (φ (c, 0)).2)) ∧
        o.out (c, (m : ZMod 4)) = o'.out ((φ (c, 0)).1, (m : ZMod 4) + (φ (c, 0)).2) := by
    intro c m
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact ⟨hφs (c, 0), hφo (c, 0)⟩
    | succ m ih =>
      have := marking_partner_rot h1 h2 h4 h1' h2' h4' ih.1 ih.2
      rw [Nat.cast_succ, add_right_comm]
      exact this
  have hpart : ∀ (c : P.Crossing) (a : ZMod 4),
      SameParam (comp (c, a)) (comp' ((φ (c, 0)).1, a + (φ (c, 0)).2))
          (par (c, a)) (par' ((φ (c, 0)).1, a + (φ (c, 0)).2)) ∧
        o.out (c, a) = o'.out ((φ (c, 0)).1, a + (φ (c, 0)).2) := by
    intro c a
    have := key c a.val
    rwa [ZMod.natCast_zmod_val] at this
  -- the bijection of the crossings
  have hx : ∀ c, D (comp (c, 0)) (par (c, 0)) =
      D (comp' ((φ (c, 0)).1, 0)) (par' ((φ (c, 0)).1, 0)) := fun c =>
    (D.apply_eq_of_sameParam (hφs (c, 0))).trans
      (marking_point h1' h2' (φ (c, 0)).1 (φ (c, 0)).2)
  have hinj : Function.Injective fun c : P.Crossing => (φ (c, 0)).1 := by
    intro c₁ c₂ hc
    have hc' : (φ (c₁, 0)).1 = (φ (c₂, 0)).1 := hc
    refine h5.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    show D (comp (c₁, 0)) (par (c₁, 0)) = D (comp (c₂, 0)) (par (c₂, 0))
    rw [hx c₁, hx c₂, hc']
  have hsurj : Function.Surjective fun c : P.Crossing => (φ (c, 0)).1 := by
    intro c'
    obtain ⟨c, -, hc⟩ := h5.surjOn (h5'.mapsTo (Set.mem_univ c'))
    refine ⟨c, h5'.injOn (Set.mem_univ _) (Set.mem_univ _) ?_⟩
    show D (comp' ((φ (c, 0)).1, 0)) (par' ((φ (c, 0)).1, 0)) = D (comp' (c', 0)) (par' (c', 0))
    rw [← hx c]
    exact hc
  obtain ⟨e, he⟩ : ∃ e : P.Crossing ≃ P'.Crossing, ∀ c, e c = (φ (c, 0)).1 :=
    ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun c => rfl⟩
  refine ⟨e, fun c => (φ (c, 0)).2, ?_, ?_, ?_, fun c => by rw [he, ← hx c]⟩
  · intro c i
    rw [he, he]
    have hd := hpart c i
    have hed := hpart (P.edge (c, i)).1 (P.edge (c, i)).2
    by_cases hout : o.out (c, i) = true
    · have hp := marking_partner_edge h1 h2 h5.mapsTo h6 h1' h2' h5'.mapsTo h6' hd.1 hd.2 hout
      exact marking_injective (o := o') h1' h2' h5' (hp.1.symm.trans hed.1)
        (hp.2.symm.trans hed.2)
    · have hout' : o.out (P.edge (c, i)) = true := by
        rw [o.out_edge]
        simpa using hout
      have hp := marking_partner_edge h1 h2 h5.mapsTo h6 h1' h2' h5'.mapsTo h6' hed.1 hed.2 hout'
      rw [P.edge_edge] at hp
      have heq := marking_injective (o := o') h1' h2' h5' (hp.1.symm.trans hd.1)
        (hp.2.symm.trans hd.2)
      rw [← heq, P'.edge_edge]
  · intro c i
    rw [he, Bool.eq_iff_iff, marking_isOver_iff h1' h2' h3', marking_isOver_iff h1 h2 h3]
    exact (D.over_iff_of_sameParam (hpart c i).1).symm
  · intro c i
    rw [he]
    exact (hpart c i).2.symm

/-- The relabelling between two codes marked on the same plane diagram, without the points. -/
theorem exists_relabelling_of_marking
    (h : (∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d) ∧
      (∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
        ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1))) ∧
      (∀ c, P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1))) ∧
      (∀ c, o.out (c, 0) = o.out (c, 1) ↔
        0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
          (deriv (D (comp (c, 1))) (par (c, 1)))) ∧
      Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings ∧
      (∀ d, o.out d = true → ∃ δ > 0,
        SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
          ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings) ∧
      P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings})
    (h' : (∀ d, comp' (P'.opp d) = comp' d ∧ par' (P'.opp d) = par' d) ∧
      (∀ c, D (comp' (c, 0)) (par' (c, 0)) = D (comp' (c, 1)) (par' (c, 1)) ∧
        ¬ SameParam (comp' (c, 0)) (comp' (c, 1)) (par' (c, 0)) (par' (c, 1))) ∧
      (∀ c, P'.oddOver c = true ↔ D.IsOver (comp' (c, 1)) (par' (c, 1))) ∧
      (∀ c, o'.out (c, 0) = o'.out (c, 1) ↔
        0 < planeDet (deriv (D (comp' (c, 0))) (par' (c, 0)))
          (deriv (D (comp' (c, 1))) (par' (c, 1)))) ∧
      Set.BijOn (fun c => D (comp' (c, 0)) (par' (c, 0))) Set.univ D.crossings ∧
      (∀ d, o'.out d = true → ∃ δ > 0,
        SameParam (comp' (P'.edge d)) (comp' d) (par' (P'.edge d)) (par' d + δ) ∧
          ∀ θ ∈ Set.Ioo 0 δ, D (comp' d) (par' d + θ) ∉ D.crossings) ∧
      P'.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings}) :
    P.loops = P'.loops ∧ ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4),
      (∀ c i, P'.edge (e c, i + r c) =
        (e (P.edge (c, i)).1, (P.edge (c, i)).2 + r (P.edge (c, i)).1)) ∧
      (∀ c i, P'.isOver (e c, i + r c) = P.isOver (c, i)) ∧
      ∀ c i, o'.out (e c, i + r c) = o.out (c, i) := by
  obtain ⟨hl, e, r, he, hov, ho, -⟩ := exists_relabelling_of_marking_point h h'
  exact ⟨hl, e, r, he, hov, ho⟩

/-- Two codes marked on the same plane diagram differ by a relabelling. -/
theorem iso_of_marking
    (h : (∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d) ∧
      (∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
        ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1))) ∧
      (∀ c, P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1))) ∧
      (∀ c, o.out (c, 0) = o.out (c, 1) ↔
        0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
          (deriv (D (comp (c, 1))) (par (c, 1)))) ∧
      Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings ∧
      (∀ d, o.out d = true → ∃ δ > 0,
        SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
          ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings) ∧
      P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings})
    (h' : (∀ d, comp' (P'.opp d) = comp' d ∧ par' (P'.opp d) = par' d) ∧
      (∀ c, D (comp' (c, 0)) (par' (c, 0)) = D (comp' (c, 1)) (par' (c, 1)) ∧
        ¬ SameParam (comp' (c, 0)) (comp' (c, 1)) (par' (c, 0)) (par' (c, 1))) ∧
      (∀ c, P'.oddOver c = true ↔ D.IsOver (comp' (c, 1)) (par' (c, 1))) ∧
      (∀ c, o'.out (c, 0) = o'.out (c, 1) ↔
        0 < planeDet (deriv (D (comp' (c, 0))) (par' (c, 0)))
          (deriv (D (comp' (c, 1))) (par' (c, 1)))) ∧
      Set.BijOn (fun c => D (comp' (c, 0)) (par' (c, 0))) Set.univ D.crossings ∧
      (∀ d, o'.out d = true → ∃ δ > 0,
        SameParam (comp' (P'.edge d)) (comp' d) (par' (P'.edge d)) (par' d + δ) ∧
          ∀ θ ∈ Set.Ioo 0 δ, D (comp' d) (par' d + θ) ∉ D.crossings) ∧
      P'.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings}) :
    P.Iso P' := by
  obtain ⟨hl, e, r, he, hov, -⟩ := exists_relabelling_of_marking h h'
  exact ⟨hl, e, r, he, hov⟩

end TwoMarkings

end PD

end Diagram

end

section

/-!
### Existence of the code of a plane diagram

Every plane diagram carries a marked raw code, built from the permutation of the passages through
its crossings that sends each passage to the next one along its curve, and that raw code is
planar (`Diagram.RawPD.exists_isPlanar_marking`).  Its diagram code is the code wanted here.
-/

namespace Diagram

namespace PD

variable {k : ℕ}

/-- **Every plane diagram has a code.**  For every plane diagram `D` there are a code `P`, an
orientation `o` of `P` and a marking of the darts of `P` on `D`: functions `comp` and `par`
satisfying the conditions of `Diagram.PD.IsMarking`. -/
theorem exists_marking (D : PlaneDiagram k) :
    ∃ (P : PD) (o : P.Orientation) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      (∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d) ∧
      (∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
        ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1))) ∧
      (∀ c, P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1))) ∧
      (∀ c, o.out (c, 0) = o.out (c, 1) ↔
        0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
          (deriv (D (comp (c, 1))) (par (c, 1)))) ∧
      Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings ∧
      (∀ d, o.out d = true → ∃ δ > 0,
        SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
          ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings) ∧
      P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} := by
  obtain ⟨R, o, comp, par, hR, h⟩ := RawPD.exists_isPlanar_marking D
  exact ⟨R.toPD hR, ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩, comp, par, h⟩

end PD

end Diagram

end
