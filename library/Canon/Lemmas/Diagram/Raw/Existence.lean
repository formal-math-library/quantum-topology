/-
Every plane diagram carries a marked raw code, and that code is planar.
-/
import Canon.Lemmas.Diagram.Raw.Marking
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The raw code of a plane diagram

The crossings of a plane diagram are finitely many.  Each of them is passed twice by the curves:
these are its two passages.  Running along a curve from one passage to the next one is a
permutation of the passages, and a raw code is built from this permutation: the darts `0` and `1`
at a crossing are the ends at which the curves leave the crossing along the two passages, the
darts `2` and `3` those at which they arrive.  The raw code so obtained is marked on the plane
diagram, hence planar.

## Main definitions and results

* `Diagram.RawPD.exists_next_perm`: the permutation of finitely many marked points on a family of
  circles that sends each one to the next one on its circle.
* `Diagram.RawPD.ofNext`: the raw code built from a permutation of the passages, and
  `Diagram.RawPD.ofNextOrientation`, its orientation.
* `Diagram.RawPD.exists_marking`: every plane diagram carries a marked raw code.
* `Diagram.RawPD.exists_isPlanar_marking`: and this raw code is planar.
-/

namespace Diagram

namespace RawPD

/-- **The next marked point.**  Given finitely many distinct marked points on circles of length
`p`, there is a permutation `σ` of the marked points such that `σ q` lies on the circle of `q`,
at a distance `δ > 0` after `q`, and no marked point of this circle lies at a distance `θ` after
`q` with `0 < θ < δ`. -/
theorem exists_next_perm {Q ι : Type*} [Finite Q] {p : ℝ} (hp : 0 < p) (comp : Q → ι)
    (par : Q → ℝ)
    (hinj : ∀ q q', comp q = comp q' → (∃ m : ℤ, par q - par q' = m * p) → q = q') :
    ∃ σ : Equiv.Perm Q, ∀ q, comp (σ q) = comp q ∧ ∃ δ > 0,
      (∃ m : ℤ, par (σ q) - (par q + δ) = m * p) ∧
        ∀ θ ∈ Set.Ioo 0 δ, ∀ q', comp q' = comp q → ¬ ∃ m : ℤ, par q' - (par q + θ) = m * p := by
  classical
  cases nonempty_fintype Q
  -- the distance from `q` forward to `q'`, a number in `(0, p]`
  obtain ⟨g, hg⟩ : ∃ g : Q → Q → ℝ, ∀ q q', g q q' = toIocMod hp (par q) (par q') - par q :=
    ⟨_, fun _ _ => rfl⟩
  have hgmem : ∀ q q', 0 < g q q' ∧ g q q' ≤ p := by
    intro q q'
    have := toIocMod_mem_Ioc hp (par q) (par q')
    rw [hg]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hgcong : ∀ q q', ∃ m : ℤ, par q' - (par q + g q q') = m * p := by
    intro q q'
    have := toIocMod_add_toIocDiv_zsmul hp (par q) (par q')
    rw [zsmul_eq_mul] at this
    exact ⟨toIocDiv hp (par q) (par q'), by rw [hg]; linarith⟩
  have hguniq : ∀ q q' θ, 0 < θ → θ ≤ p → (∃ m : ℤ, par q' - (par q + θ) = m * p) →
      g q q' = θ := by
    rintro q q' θ h0 h1 ⟨m, hm⟩
    have : toIocMod hp (par q) (par q') = par q + θ := by
      rw [toIocMod_eq_iff]
      exact ⟨⟨by linarith, by linarith⟩, m, by rw [zsmul_eq_mul]; linarith⟩
    rw [hg, this]
    ring
  -- the nearest marked point forward
  have hex : ∀ q, ∃ q', comp q' = comp q ∧ ∀ q'', comp q'' = comp q → g q q' ≤ g q q'' := by
    intro q
    obtain ⟨q', hq', hmin⟩ := (Finset.univ.filter fun q' => comp q' = comp q).exists_min_image
      (g q) ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    exact ⟨q', (Finset.mem_filter.1 hq').2,
      fun q'' h => hmin q'' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  choose σ hσc hσmin using hex
  have hbetween : ∀ q, ∀ θ ∈ Set.Ioo 0 (g q (σ q)), ∀ q', comp q' = comp q →
      ¬ ∃ m : ℤ, par q' - (par q + θ) = m * p := by
    intro q θ hθ q' hc hm
    have h1 := hguniq q q' θ hθ.1 (hθ.2.le.trans (hgmem q (σ q)).2) hm
    have h2 := hσmin q q' hc
    linarith [hθ.2]
  have hinjσ : Function.Injective σ := by
    intro q₁ q₂ h
    by_contra hne
    have hc : comp q₁ = comp q₂ := by rw [← hσc q₁, ← hσc q₂, h]
    obtain ⟨m₁, hm₁⟩ := hgcong q₁ (σ q₁)
    obtain ⟨m₂, hm₂⟩ := hgcong q₂ (σ q₂)
    have hpar : par (σ q₁) = par (σ q₂) := congrArg par h
    rcases lt_trichotomy (g q₁ (σ q₁)) (g q₂ (σ q₂)) with hlt | heq | hgt
    · refine hbetween q₂ (g q₂ (σ q₂) - g q₁ (σ q₁))
        ⟨by linarith, by linarith [(hgmem q₁ (σ q₁)).1]⟩ q₁ hc ⟨m₂ - m₁, ?_⟩
      push_cast
      linarith
    · refine hne (hinj q₁ q₂ hc ⟨m₂ - m₁, ?_⟩)
      push_cast
      linarith
    · refine hbetween q₁ (g q₁ (σ q₁) - g q₂ (σ q₂))
        ⟨by linarith, by linarith [(hgmem q₂ (σ q₂)).1]⟩ q₂ hc.symm ⟨m₁ - m₂, ?_⟩
      push_cast
      linarith
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinjσ), fun q =>
    ⟨hσc q, g q (σ q), (hgmem q (σ q)).1, hgcong q (σ q), hbetween q⟩⟩

/-- The strand of a crossing on which a dart lies: true for the darts `1` and `3`. -/
def dartStrand (a : ZMod 4) : Bool := decide (a = 1 ∨ a = 3)

/-- Whether a dart is one of the darts `0`, `1`. -/
def dartLeaves (a : ZMod 4) : Bool := decide (a = 0 ∨ a = 1)

/-- The dart of the passage `q = (c, b)`, that is of the strand `b` of the crossing `c`, at which
the curve leaves the crossing (`out` true: dart `0` or `1`) or arrives (dart `2` or `3`). -/
def passageDart {n : ℕ} (q : Fin n × Bool) (out : Bool) : Fin n × ZMod 4 :=
  (q.1, (if q.2 then 1 else 0) + (if out then 0 else 2))

theorem dartStrand_passageDart {n : ℕ} (q : Fin n × Bool) (out : Bool) :
    dartStrand (passageDart q out).2 = q.2 := by
  have key : ∀ b out : Bool,
      dartStrand ((if b then (1 : ZMod 4) else 0) + (if out then 0 else 2)) = b := by decide
  exact key q.2 out

theorem dartLeaves_passageDart {n : ℕ} (q : Fin n × Bool) (out : Bool) :
    dartLeaves (passageDart q out).2 = out := by
  have key : ∀ b out : Bool,
      dartLeaves ((if b then (1 : ZMod 4) else 0) + (if out then 0 else 2)) = out := by decide
  exact key q.2 out

theorem passage_passageDart {n : ℕ} (q : Fin n × Bool) (out : Bool) :
    ((passageDart q out).1, dartStrand (passageDart q out).2) = q :=
  Prod.ext rfl (dartStrand_passageDart q out)

theorem passageDart_passage {n : ℕ} (d : Fin n × ZMod 4) :
    passageDart (d.1, dartStrand d.2) (dartLeaves d.2) = d := by
  have key : ∀ a : ZMod 4,
      (if dartStrand a then (1 : ZMod 4) else 0) + (if dartLeaves a then 0 else 2) = a := by
    decide
  exact Prod.ext rfl (key d.2)

theorem dartStrand_add_two (a : ZMod 4) : dartStrand (a + 2) = dartStrand a := by
  revert a
  decide

theorem dartLeaves_add_two (a : ZMod 4) : dartLeaves (a + 2) = !dartLeaves a := by
  revert a
  decide

/-- The raw code with `n` crossings built from a permutation `σ` of the `2 n` passages `(c, b)`: the
curve leaves the crossing `c` along the strand `b` at the dart `0` or `1` and arrives at the
dart `2` or `3`, and an arc leads from the leaving dart of a passage `q` to the arriving dart of
the passage `σ q`.  The strand through the darts `1`, `3` of `c` is the overcrossing when
`ovr c` is true. -/
def ofNext {n : ℕ} (σ : Equiv.Perm (Fin n × Bool)) (ovr : Fin n → Bool) (loops : ℕ) : RawPD where
  numCrossings := n
  edge d :=
    if dartLeaves d.2 then passageDart (σ (d.1, dartStrand d.2)) false
    else passageDart (σ.symm (d.1, dartStrand d.2)) true
  edge_edge d := by
    by_cases h : dartLeaves d.2 = true
    · rw [if_pos h, dartLeaves_passageDart, if_neg Bool.false_ne_true, passage_passageDart,
        Equiv.symm_apply_apply, ← h]
      exact passageDart_passage d
    · rw [if_neg h, dartLeaves_passageDart, if_pos rfl, passage_passageDart,
        Equiv.apply_symm_apply]
      rw [Bool.not_eq_true] at h
      rw [← h]
      exact passageDart_passage d
  edge_ne d := by
    intro heq
    have h2 := congrArg (fun x : Fin n × ZMod 4 => dartLeaves x.2) heq
    by_cases h : dartLeaves d.2 = true
    · rw [if_pos h] at h2
      simp only [dartLeaves_passageDart] at h2
      rw [h] at h2
      exact Bool.false_ne_true h2
    · rw [if_neg h] at h2
      simp only [dartLeaves_passageDart] at h2
      exact h h2.symm
  isOver := PD.overOfOdd ovr
  isOver_rot := PD.overOfOdd_rot ovr
  loops := loops

/-- The orientation of the raw code `Diagram.RawPD.ofNext σ ovr loops` in which the curves leave
each crossing at the darts `0` and `1`. -/
def ofNextOrientation {n : ℕ} (σ : Equiv.Perm (Fin n × Bool)) (ovr : Fin n → Bool) (loops : ℕ) :
    (ofNext σ ovr loops).Orientation where
  out d := dartLeaves d.2
  out_edge d := by
    show dartLeaves ((ofNext σ ovr loops).edge d).2 = !dartLeaves d.2
    by_cases h : dartLeaves d.2 = true
    · have : (ofNext σ ovr loops).edge d = passageDart (σ (d.1, dartStrand d.2)) false :=
        if_pos h
      rw [this, dartLeaves_passageDart, h]
      rfl
    · have : (ofNext σ ovr loops).edge d = passageDart (σ.symm (d.1, dartStrand d.2)) true :=
        if_neg h
      rw [Bool.not_eq_true] at h
      rw [this, dartLeaves_passageDart, h]
      rfl
  out_opp d := dartLeaves_add_two d.2
  loopDir _ := false

theorem oddOver_ofNext {n : ℕ} (σ : Equiv.Perm (Fin n × Bool)) (ovr : Fin n → Bool) (loops : ℕ)
    (c : Fin n) : (ofNext σ ovr loops).oddOver c = ovr c := by
  show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == ovr c) = ovr c
  cases ovr c <;> decide

variable {k : ℕ}

/-- Through every crossing of a plane diagram pass two branches whose tangent vectors, in this
order, form a positive pair. -/
theorem exists_positive_branches (D : PlaneDiagram k) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) :
    ∃ (i j : Fin k) (s t : ℝ), D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t ∧
      0 < planeDet (deriv (D i) s) (deriv (D j) t) := by
  obtain ⟨i, j, s, t, h1, h2, hne⟩ := hp
  have hdet := D.planeDet_deriv_ne_zero (h1.trans h2.symm) hne
  rcases lt_or_gt_of_ne hdet with h | h
  · refine ⟨j, i, t, s, h2, h1, fun h' => hne h'.symm, ?_⟩
    rw [planeDet_swap]
    exact neg_pos.2 h
  · exact ⟨i, j, s, t, h1, h2, hne, h⟩

/-- **Every plane diagram has a raw code.**  For every plane diagram `D` there are a raw code `P`,
an orientation `o` of `P` and a marking of the darts of `P` on `D`. -/
theorem exists_marking (D : PlaneDiagram k) :
    ∃ (P : RawPD) (o : P.Orientation) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      P.IsMarking o D comp par := by
  classical
  have : Finite D.crossings := D.finite_crossings.to_subtype
  -- number the crossings and choose the two branches through each of them
  obtain ⟨n, ⟨x⟩⟩ : ∃ n, Nonempty (Fin n ≃ D.crossings) :=
    ⟨Nat.card D.crossings, ⟨(Finite.equivFin _).symm⟩⟩
  choose ia ib sa sb hA hB hne hdet using
    fun c : Fin n => exists_positive_branches D (x c).2
  -- the passages: `(c, false)` is the first branch through `c`, `(c, true)` the second
  obtain ⟨compQ, hcA, hcB⟩ : ∃ f : Fin n × Bool → Fin k,
      (∀ c, f (c, false) = ia c) ∧ ∀ c, f (c, true) = ib c :=
    ⟨fun q => if q.2 then ib q.1 else ia q.1, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨parQ, hpA, hpB⟩ : ∃ f : Fin n × Bool → ℝ,
      (∀ c, f (c, false) = sa c) ∧ ∀ c, f (c, true) = sb c :=
    ⟨fun q => if q.2 then sb q.1 else sa q.1, fun _ => rfl, fun _ => rfl⟩
  have hval : ∀ q, D (compQ q) (parQ q) = x q.1 := by
    rintro ⟨c, b⟩
    cases b
    · rw [hcA, hpA]
      exact hA c
    · rw [hcB, hpB]
      exact hB c
  have hneQ : ∀ c, ¬ SameParam (compQ (c, false)) (compQ (c, true)) (parQ (c, false))
      (parQ (c, true)) := by
    intro c
    rw [hcA, hcB, hpA, hpB]
    exact hne c
  have hinj : ∀ q q', compQ q = compQ q' →
      (∃ m : ℤ, parQ q - parQ q' = m * (2 * Real.pi)) → q = q' := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ hc hm
    have hs : SameParam (compQ (c, b)) (compQ (c', b')) (parQ (c, b)) (parQ (c', b')) :=
      ⟨hc, hm⟩
    have hv := D.apply_eq_of_sameParam hs
    rw [hval, hval] at hv
    have hcc : c = c' := x.injective (Subtype.ext hv)
    subst hcc
    cases b <;> cases b'
    · rfl
    · exact absurd hs (hneQ c)
    · exact absurd hs.symm (hneQ c)
    · rfl
  have hsurj : ∀ i t, D i t ∈ D.crossings → ∃ q, SameParam i (compQ q) t (parQ q) := by
    intro i t h
    obtain ⟨c, hc⟩ := x.surjective ⟨D i t, h⟩
    have h1 : D (compQ (c, false)) (parQ (c, false)) = D (compQ (c, true)) (parQ (c, true)) := by
      rw [hval, hval]
    have h2 : D i t = D (compQ (c, false)) (parQ (c, false)) := by
      rw [hval, hc]
    rcases D.sameParam_or_sameParam h1 h2 (hneQ c) with hs | hs
    · exact ⟨(c, false), hs⟩
    · exact ⟨(c, true), hs⟩
  -- the next passage along the curves
  obtain ⟨σ, hσ⟩ := exists_next_perm Real.two_pi_pos compQ parQ hinj
  have e0 : dartStrand 0 = false := by decide
  have e1 : dartStrand 1 = true := by decide
  refine ⟨ofNext σ (fun c => decide (D.IsOver (ib c) (sb c)))
      (Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings}),
    ofNextOrientation σ _ _, fun d => compQ (d.1, dartStrand d.2),
    fun d => parQ (d.1, dartStrand d.2), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro (d : Fin n × ZMod 4)
    show compQ (d.1, dartStrand (d.2 + 2)) = compQ (d.1, dartStrand d.2) ∧
      parQ (d.1, dartStrand (d.2 + 2)) = parQ (d.1, dartStrand d.2)
    rw [dartStrand_add_two]
    exact ⟨rfl, rfl⟩
  · intro (c : Fin n)
    show D (compQ (c, dartStrand 0)) (parQ (c, dartStrand 0)) =
        D (compQ (c, dartStrand 1)) (parQ (c, dartStrand 1)) ∧
      ¬ SameParam (compQ (c, dartStrand 0)) (compQ (c, dartStrand 1)) (parQ (c, dartStrand 0))
        (parQ (c, dartStrand 1))
    rw [e0, e1]
    exact ⟨by rw [hval, hval], hneQ c⟩
  · intro (c : Fin n)
    rw [oddOver_ofNext]
    show decide (D.IsOver (ib c) (sb c)) = true ↔
      D.IsOver (compQ (c, dartStrand 1)) (parQ (c, dartStrand 1))
    rw [e1, hcB, hpB, decide_eq_true_iff]
  · intro (c : Fin n)
    show dartLeaves 0 = dartLeaves 1 ↔
      0 < planeDet (deriv (D (compQ (c, dartStrand 0))) (parQ (c, dartStrand 0)))
        (deriv (D (compQ (c, dartStrand 1))) (parQ (c, dartStrand 1)))
    rw [e0, e1, hcA, hcB, hpA, hpB]
    exact ⟨fun _ => hdet c, fun _ => by decide⟩
  · show Set.BijOn (fun c => D (compQ (c, dartStrand 0)) (parQ (c, dartStrand 0))) Set.univ
      D.crossings
    rw [e0]
    refine ⟨fun (c : Fin n) _ => ?_, fun (c : Fin n) _ (c' : Fin n) _ h => ?_, fun p hp => ?_⟩
    · show D (compQ (c, false)) (parQ (c, false)) ∈ D.crossings
      rw [hval]
      exact (x c).2
    · have h' : D (compQ (c, false)) (parQ (c, false)) = D (compQ (c', false)) (parQ (c', false)) :=
        h
      rw [hval, hval] at h'
      exact x.injective (Subtype.ext h')
    · obtain ⟨c, hc⟩ := x.surjective ⟨p, hp⟩
      refine ⟨c, Set.mem_univ _, ?_⟩
      show D (compQ (c, false)) (parQ (c, false)) = p
      rw [hval, hc]
  · intro (d : Fin n × ZMod 4) hd
    have hd' : dartLeaves d.2 = true := hd
    have hedge : (ofNext σ (fun c => decide (D.IsOver (ib c) (sb c)))
        (Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings})).edge d =
        passageDart (σ (d.1, dartStrand d.2)) false := if_pos hd'
    obtain ⟨hc, δ, hδ, ⟨m, hm⟩, hfree⟩ := hσ (d.1, dartStrand d.2)
    refine ⟨δ, hδ, ?_, fun θ hθ hcross => ?_⟩
    · rw [hedge]
      show SameParam (compQ ((passageDart (σ (d.1, dartStrand d.2)) false).1,
          dartStrand (passageDart (σ (d.1, dartStrand d.2)) false).2))
        (compQ (d.1, dartStrand d.2))
        (parQ ((passageDart (σ (d.1, dartStrand d.2)) false).1,
          dartStrand (passageDart (σ (d.1, dartStrand d.2)) false).2))
        (parQ (d.1, dartStrand d.2) + δ)
      rw [passage_passageDart]
      exact ⟨hc, m, hm⟩
    · obtain ⟨q', hq', m', hm'⟩ := hsurj _ _ hcross
      refine hfree θ hθ q' hq'.symm ⟨-m', ?_⟩
      push_cast
      linarith

/-- **Every plane diagram has a planar raw code.**  For every plane diagram `D` there are a raw
code `P` that satisfies Euler's formula for the sphere, an orientation `o` of `P` and a marking of
the darts of `P` on `D`. -/
theorem exists_isPlanar_marking (D : PlaneDiagram k) :
    ∃ (P : RawPD) (o : P.Orientation) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      P.IsPlanar ∧ P.IsMarking o D comp par := by
  obtain ⟨P, o, comp, par, h⟩ := exists_marking D
  exact ⟨P, o, comp, par, h.isPlanar, h⟩

end RawPD

end Diagram
