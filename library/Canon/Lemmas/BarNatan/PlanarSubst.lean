import Canon.Lemmas.BarNatan.PlanarEuler

/-!
# Placing planar diagrams into the holes of a planar diagram

A flow on an arc diagram is a function on its marked points that changes sign along every arc and
has sum zero over every circle; a potential of a flow is a function on the marked points that is
constant along the boundary of every region and whose difference along every arc is the flow.
An arc diagram is planar exactly when every flow has a potential
(`BarNatan.ArcDiagram.IsDrawable.exists_potential`,
`BarNatan.ArcDiagram.isDrawable_of_forall_exists_potential`).  This file uses the criterion to show
that placing planar diagrams into the holes of a planar diagram gives a planar diagram.

## Main results

* `BarNatan.apply_through_eq`, `BarNatan.exists_flow_extension`: functions along the curves made
  of arcs and seam crossings.
* `BarNatan.ArcDiagram.exists_potential_subst`: if the flows of a diagram and of the diagrams
  placed into its holes have potentials, then so have the flows of the resulting diagram.
* `BarNatan.ArcDiagram.IsDrawable.subst`: planar arc diagrams placed into the holes of a planar arc
  diagram give a planar arc diagram.
-/

namespace BarNatan

section Flow

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {a b : Z → Z}

/-- A function that is unchanged by crossing the seam and following the next arc takes the same
value at the far end of a curve and at the end of its first arc. -/
theorem apply_through_eq {β : Type*} (G : Z → β) (hG : ∀ w, b w ≠ w → G (a (b w)) = G w)
    (e : Z) : G (through a b e) = G (a e) := by
  have hstep : ∀ y, G (throughStep a b y) = G y := by
    intro y
    unfold throughStep
    split_ifs with h
    · rfl
    · exact hG y h
  have hiter : ∀ (n : ℕ) (y : Z), G ((throughStep a b)^[n] y) = G y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply', hstep, ih]
  exact hiter _ _

omit [Fintype Z] in
/-- Two free ends reached from one point by steps along its curve are equal. -/
theorem iterate_throughStep_unique {w : Z} {m n : ℕ}
    (hm : b ((throughStep a b)^[m] w) = (throughStep a b)^[m] w)
    (hn : b ((throughStep a b)^[n] w) = (throughStep a b)^[n] w) :
    (throughStep a b)^[m] w = (throughStep a b)^[n] w := by
  have key : ∀ {m n : ℕ}, m ≤ n → b ((throughStep a b)^[m] w) = (throughStep a b)^[m] w →
      (throughStep a b)^[m] w = (throughStep a b)^[n] w := by
    intro m n hmn h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Nat.add_comm, Function.iterate_add_apply, iterate_throughStep_fixed h]
  rcases le_total m n with h | h
  · exact key h hm
  · exact (key h hn).symm

/-- If steps along the curve from `w` reach a free end, then steps from the other end of the arc
at `w` reach the other free end of the curve. -/
theorem exists_iterate_throughStep_arc (ha : Function.Involutive a) (hb : Function.Involutive b)
    (n : ℕ) (w : Z) (h : b ((throughStep a b)^[n] w) = (throughStep a b)^[n] w) :
    ∃ m, (throughStep a b)^[m] (a w) = through a b ((throughStep a b)^[n] w) := by
  induction n generalizing w with
  | zero => exact ⟨Fintype.card Z, rfl⟩
  | succ n ih =>
    by_cases hw : b w = w
    · have h1 : (throughStep a b)^[n + 1] w = (throughStep a b)^[n] w := by
        rw [iterate_throughStep_fixed hw, iterate_throughStep_fixed hw]
      rw [h1] at h ⊢
      exact ih w h
    · have h1 : (throughStep a b)^[n + 1] w = (throughStep a b)^[n] (a (b w)) := by
        rw [Function.iterate_succ_apply, throughStep, if_neg hw]
      rw [h1] at h ⊢
      obtain ⟨m, hm⟩ := ih (a (b w)) h
      rw [ha (b w)] at hm
      have hbw : b (b w) ≠ b w := fun h' => hw (by rw [hb w] at h'; exact h'.symm)
      have h2 : throughStep a b (b w) = a w := by rw [throughStep, if_neg hbw, hb w]
      refine ⟨m, ?_⟩
      have hfree := b_through ha hb h
      rw [← h2, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hm, throughStep,
        if_pos hfree]

/-- A function on the free ends that changes sign from one end of each curve to the other extends
to a function on all points that changes sign along every arc and across every seam crossing. -/
theorem exists_flow_extension (ha : Function.Involutive a) (hb : Function.Involutive b)
    (z' : Z → ℤ) (hz' : ∀ e, b e = e → z' (through a b e) = -z' e) :
    ∃ z : Z → ℤ, (∀ w, z (a w) = -z w) ∧ (∀ w, b w ≠ w → z (b w) = -z w) ∧
      ∀ e, b e = e → z e = z' e := by
  classical
  -- the free end reached from `w`, if there is one
  let R : Z → ℕ → Prop := fun w n => b ((throughStep a b)^[n] w) = (throughStep a b)^[n] w
  let z : Z → ℤ := fun w => if h : ∃ n, R w n then z' ((throughStep a b)^[h.choose] w) else 0
  have hz : ∀ w n, R w n → z w = z' ((throughStep a b)^[n] w) := by
    intro w n hn
    have h : ∃ n, R w n := ⟨n, hn⟩
    simp only [z, dif_pos h]
    rw [iterate_throughStep_unique h.choose_spec hn]
  have hz0 : ∀ w, (¬ ∃ n, R w n) → z w = 0 := fun w h => by simp only [z, dif_neg h]
  have hza' : ∀ w, (∃ n, R w n) → z (a w) = -z w := by
    rintro w ⟨n, hn⟩
    obtain ⟨m, hm⟩ := exists_iterate_throughStep_arc ha hb n w hn
    have hfree := b_through ha hb hn
    have hR : R (a w) m := by
      show b ((throughStep a b)^[m] (a w)) = (throughStep a b)^[m] (a w)
      rw [hm]
      exact hfree
    rw [hz (a w) m hR, hm, hz' _ hn, hz w n hn]
  have hza : ∀ w, z (a w) = -z w := by
    intro w
    by_cases h : ∃ n, R w n
    · exact hza' w h
    · by_cases h' : ∃ n, R (a w) n
      · have := hza' (a w) h'
        rw [ha w] at this
        rw [this, neg_neg]
      · rw [hz0 w h, hz0 (a w) h', neg_zero]
  have hstep : ∀ w, z (throughStep a b w) = z w := by
    intro w
    by_cases h : ∃ n, R w n
    · obtain ⟨n, hn⟩ := h
      have hn' : R (throughStep a b w) n := by
        show b ((throughStep a b)^[n] (throughStep a b w)) = _
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', throughStep, if_pos hn]
        exact hn
      rw [hz _ n hn', hz w n hn, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        throughStep, if_pos hn]
    · have h' : ¬ ∃ n, R (throughStep a b w) n := by
        rintro ⟨n, hn⟩
        exact h ⟨n + 1, by
          show b ((throughStep a b)^[n + 1] w) = (throughStep a b)^[n + 1] w
          rw [Function.iterate_succ_apply]
          exact hn⟩
      rw [hz0 w h, hz0 _ h']
  refine ⟨z, hza, fun w hw => ?_, fun e he => ?_⟩
  · have h1 := hstep w
    rw [throughStep, if_neg hw, hza] at h1
    rw [← h1, neg_neg]
  · exact hz e 0 he

end Flow

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- A function on a circle of marked points that is unchanged by the rotation is constant. -/
theorem apply_eq_of_apply_finRotate {n : ℕ} {β : Type*} (f : Fin n → β)
    (hf : ∀ p, f (finRotate n p) = f p) (p q : Fin n) : f p = f q :=
  CombinatorialMapB.eq_of_sameCycle hf (sameCycle_finRotate n p q)

/-- A function that changes sign under a map exchanging the points in pairs has sum zero. -/
theorem sum_eq_zero_of_apply_eq_neg {α : Type*} [Fintype α] {p : α → α}
    (hp : Function.Involutive p) (f : α → ℤ) (hf : ∀ y, f (p y) = -f y) : ∑ y, f y = 0 := by
  have h1 : ∑ y, f (p y) = ∑ y, f y := Equiv.sum_comp hp.toPerm f
  have h2 : ∑ y, f (p y) = -∑ y, f y := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => hf y
  omega

section Subst

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- A free point of the seam is a marked point of the substituted diagram. -/
theorem exists_substIncl_eq {e : SubstEnd ι ks k κ ls} (he : substSeam e = e) :
    ∃ x, substIncl x = e := by
  rcases e with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
  · exact ⟨Sum.inl q, rfl⟩
  · exact absurd he Sum.inr_ne_inl
  · exact absurd he Sum.inl_ne_inr
  · exact ⟨Sum.inr ⟨⟨i, j⟩, p⟩, rfl⟩

/-- A function on the marked points of a substituted diagram that changes sign along its arcs
extends to the marked points of all the pieces, changing sign along every arc of a piece and
across the seams. -/
theorem exists_flow_subst (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (z' : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k → ℤ)
    (hz' : ∀ x, z' ((D.subst E).pair x) = -z' x) :
    ∃ z : SubstEnd ι ks k κ ls → ℤ, (∀ w, z (substArc D E w) = -z w) ∧
      (∀ w, substSeam w ≠ w → z (substSeam w) = -z w) ∧ ∀ x, z (substIncl x) = z' x := by
  let z'' : SubstEnd ι ks k κ ls → ℤ :=
    Sum.elim (Sum.elim (fun q => z' (Sum.inl q)) fun _ => 0)
      fun y => Sum.elim (fun _ => 0) (fun x => z' (Sum.inr ⟨⟨y.1, x.1⟩, x.2⟩)) y.2
  have h0 : ∀ x, z'' (substIncl x) = z' x := by
    rintro (q | ⟨⟨i, j⟩, p⟩) <;> rfl
  obtain ⟨z, h1, h2, h3⟩ := exists_flow_extension (substArc_involutive D E)
    substSeam_involutive z'' (by
      intro e he
      obtain ⟨x, rfl⟩ := exists_substIncl_eq he
      rw [← substIncl_subst_pair, h0, h0, hz'])
  exact ⟨z, h1, h2, fun x => by rw [h3 _ (substSeam_substIncl x), h0]⟩

/-- If every flow of a diagram and of each of the diagrams placed into its holes has a potential,
then so has every integer flow of the resulting diagram.  Here a flow is a function on the marked
points that changes sign along every arc and has sum zero over every circle, and a potential of
it is a function that is unchanged by following an arc and passing to the next marked point of
the circle, and whose difference along every arc is the flow. -/
theorem exists_potential_subst {D : ArcDiagram ι ks k}
    {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
    (hD : ∀ z : ArcEnd ι ks k → ℚ, (∀ x, z (D.pair x) = -z x) →
      ∑ q : Fin k, z (Sum.inl q) = 0 → (∀ i, ∑ p : Fin (ks i), z (Sum.inr ⟨i, p⟩) = 0) →
      ∃ g : ArcEnd ι ks k → ℚ, (∀ x, g (rotPerm ι ks k (D.pair x)) = g x) ∧
        ∀ x, z x = g x - g (D.pair x))
    (hE : ∀ i, ∀ z : ArcEnd (κ i) (ls i) (ks i) → ℚ, (∀ x, z ((E i).pair x) = -z x) →
      ∑ q : Fin (ks i), z (Sum.inl q) = 0 →
      (∀ j, ∑ p : Fin (ls i j), z (Sum.inr ⟨j, p⟩) = 0) →
      ∃ g : ArcEnd (κ i) (ls i) (ks i) → ℚ,
        (∀ x, g (rotPerm (κ i) (ls i) (ks i) ((E i).pair x)) = g x) ∧
        ∀ x, z x = g x - g ((E i).pair x))
    (z' : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k → ℤ)
    (hz' : ∀ x, z' ((D.subst E).pair x) = -z' x) (hout : ∑ q : Fin k, z' (Sum.inl q) = 0)
    (hin : ∀ x : Σ i, κ i, ∑ p : Fin (ls x.1 x.2), z' (Sum.inr ⟨x, p⟩) = 0) :
    ∃ g : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k → ℚ,
      (∀ x, g (rotPerm (Σ i, κ i) (fun x => ls x.1 x.2) k ((D.subst E).pair x)) = g x) ∧
      ∀ x, (z' x : ℚ) = g x - g ((D.subst E).pair x) := by
  obtain ⟨z, hza, hzb, hzi⟩ := exists_flow_subst D E z' hz'
  -- the flow changes sign across the seam
  have hseam : ∀ i (p : Fin (ks i)),
      z (Sum.inr ⟨i, Sum.inl p⟩) = -z (Sum.inl (Sum.inr ⟨i, p⟩)) :=
    fun i p => hzb (Sum.inl (Sum.inr ⟨i, p⟩)) Sum.inr_ne_inl
  -- the sums of the flow over the circles of the pieces vanish
  have hSout : ∑ q : Fin k, z (Sum.inl (Sum.inl q)) = 0 := by
    rw [← hout]
    exact Finset.sum_congr rfl fun q _ => hzi (Sum.inl q)
  have hSEhole : ∀ i j, ∑ p : Fin (ls i j), z (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩) = 0 := by
    intro i j
    rw [← hin ⟨i, j⟩]
    exact Finset.sum_congr rfl fun p _ => hzi (Sum.inr ⟨⟨i, j⟩, p⟩)
  have hSEout : ∀ i, ∑ p : Fin (ks i), z (Sum.inr ⟨i, Sum.inl p⟩) = 0 := by
    intro i
    have htot := sum_eq_zero_of_apply_eq_neg (fun y => (E i).pair_pair y)
      (fun y => z (Sum.inr ⟨i, y⟩)) (fun y => hza (Sum.inr ⟨i, y⟩))
    rw [Fintype.sum_sum_type, Fintype.sum_sigma] at htot
    rw [Finset.sum_eq_zero fun j _ => hSEhole i j, add_zero] at htot
    exact htot
  have hSDhole : ∀ i, ∑ p : Fin (ks i), z (Sum.inl (Sum.inr ⟨i, p⟩)) = 0 := by
    intro i
    have h1 : ∑ p : Fin (ks i), z (Sum.inr ⟨i, Sum.inl p⟩) =
        -∑ p : Fin (ks i), z (Sum.inl (Sum.inr ⟨i, p⟩)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => hseam i p
    have h2 := hSEout i
    omega
  -- potentials of the pieces
  obtain ⟨gD, hgD1, hgD2⟩ := hD (fun x => (z (Sum.inl x) : ℚ))
    (fun x => by
      have h := hza (Sum.inl x)
      change z (Sum.inl (D.pair x)) = -z (Sum.inl x) at h
      simp only [h, Int.cast_neg])
    (by exact_mod_cast hSout) (fun i => by exact_mod_cast hSDhole i)
  have hEpot : ∀ i, ∃ g : ArcEnd (κ i) (ls i) (ks i) → ℚ,
      (∀ y, g (rotPerm (κ i) (ls i) (ks i) ((E i).pair y)) = g y) ∧
      ∀ y, (z (Sum.inr ⟨i, y⟩) : ℚ) = g y - g ((E i).pair y) := fun i =>
    hE i (fun y => (z (Sum.inr ⟨i, y⟩) : ℚ))
      (fun y => by
        have h := hza (Sum.inr ⟨i, y⟩)
        change z (Sum.inr ⟨i, (E i).pair y⟩) = -z (Sum.inr ⟨i, y⟩) at h
        simp only [h, Int.cast_neg])
      (by exact_mod_cast hSEout i) (fun j => by exact_mod_cast hSEhole i j)
  choose gE hgE1 hgE2 using hEpot
  have hD' : ∀ y, gD (rotPerm ι ks k y) = gD (D.pair y) := fun y => by
    have h := hgD1 (D.pair y)
    rwa [D.pair_pair] at h
  have hE' : ∀ i y, gE i (rotPerm (κ i) (ls i) (ks i) y) = gE i ((E i).pair y) := fun i y => by
    have h := hgE1 i ((E i).pair y)
    rwa [(E i).pair_pair] at h
  -- the constants by which the potentials of the inner pieces are shifted
  let h : ∀ i, Fin (ks i) → ℚ := fun i p =>
    gD (Sum.inr ⟨i, p⟩) - z (Sum.inl (Sum.inr ⟨i, p⟩)) - gE i (Sum.inl p)
  have hrot : ∀ i p, h i (finRotate (ks i) p) = h i p := by
    intro i p
    have h1 := hD' (Sum.inr ⟨i, p⟩)
    change gD (Sum.inr ⟨i, finRotate (ks i) p⟩) = _ at h1
    have h2 := hE' i (Sum.inl (finRotate (ks i) p))
    change gE i (Sum.inl ((finRotate (ks i)).symm (finRotate (ks i) p))) = _ at h2
    rw [Equiv.symm_apply_apply] at h2
    have h3 := hgD2 (Sum.inr ⟨i, p⟩)
    have h4 := hgE2 i (Sum.inl (finRotate (ks i) p))
    have h5 : (z (Sum.inr ⟨i, Sum.inl (finRotate (ks i) p)⟩) : ℚ) =
        -z (Sum.inl (Sum.inr ⟨i, finRotate (ks i) p⟩)) := by
      exact_mod_cast hseam i (finRotate (ks i) p)
    simp only [h]
    linarith
  let c : ι → ℚ := fun i => if hk : 0 < ks i then h i ⟨0, hk⟩ else 0
  have hc : ∀ i p, c i = h i p := by
    intro i p
    have hk : 0 < ks i := p.pos
    simp only [c, dif_pos hk]
    exact apply_eq_of_apply_finRotate (h i) (hrot i) _ _
  -- the potential on all marked points of the pieces
  let G : SubstEnd ι ks k κ ls → ℚ := Sum.elim gD fun y => gE y.1 y.2 + c y.1
  have hGa : ∀ w, G (substArc D E w) = G w - z w := by
    rintro (x | ⟨i, y⟩)
    · show gD (D.pair x) = gD x - z (Sum.inl x)
      linarith [hgD2 x]
    · show gE i ((E i).pair y) + c i = gE i y + c i - z (Sum.inr ⟨i, y⟩)
      linarith [hgE2 i y]
  have hGb : ∀ w, substSeam w ≠ w → G (substSeam w) = G w - z w := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) hw
    · exact absurd rfl hw
    · show gE i (Sum.inl p) + c i = gD (Sum.inr ⟨i, p⟩) - z (Sum.inl (Sum.inr ⟨i, p⟩))
      rw [hc i p]
      ring
    · show gD (Sum.inr ⟨i, p⟩) = gE i (Sum.inl p) + c i - z (Sum.inr ⟨i, Sum.inl p⟩)
      rw [hc i p, hseam i p]
      push_cast
      ring
    · exact absurd rfl hw
  have hGab : ∀ w, substSeam w ≠ w → G (substArc D E (substSeam w)) = G w := by
    intro w hw
    rw [hGa, hGb w hw, hzb w hw]
    push_cast
    ring
  have hGthrough : ∀ e, G (through (substArc D E) substSeam e) = G e - z e := fun e => by
    rw [apply_through_eq G hGab e, hGa]
  have key : ∀ y, G (substIncl (rotPerm (Σ i, κ i) (fun x => ls x.1 x.2) k y)) =
      G (substArc D E (substIncl y)) := by
    rintro (q | ⟨⟨i, j⟩, p⟩)
    · exact hD' (Sum.inl q)
    · show gE i (rotPerm (κ i) (ls i) (ks i) (Sum.inr ⟨j, p⟩)) + c i =
        gE i ((E i).pair (Sum.inr ⟨j, p⟩)) + c i
      rw [hE' i]
  refine ⟨fun x => G (substIncl x), fun x => ?_, fun x => ?_⟩
  · show G (substIncl (rotPerm _ _ k ((D.subst E).pair x))) = G (substIncl x)
    rw [key, ← apply_through_eq G hGab, ← substIncl_subst_pair, (D.subst E).pair_pair]
  · show (z' x : ℚ) = G (substIncl x) - G (substIncl ((D.subst E).pair x))
    rw [substIncl_subst_pair, hGthrough, hzi]
    ring

/-- Placing planar arc diagrams into the holes of a planar arc diagram gives a planar arc
diagram. -/
theorem IsDrawable.subst {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
    (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable) : (D.subst E).IsDrawable :=
  isDrawable_of_forall_exists_potential fun z' hz' hout hin =>
    exists_potential_subst (fun z => hD.exists_potential z)
      (fun i z => (hE i).exists_potential z) z' hz' hout hin

end Subst

end ArcDiagram

end BarNatan
