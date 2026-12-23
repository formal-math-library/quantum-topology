import Canon.BarNatan.PlanarSmoothing

/-!
# Closed curves found by walking along arcs

The closed curves of two involutions `a` and `b` form a quotient type, whose enumeration decides
for every pair of points whether they lie on one cycle of a permutation.  That a point lies on a
curve with a free end, or on the curve through a given point, is decided faster by walking
`y ↦ a (b y)` from it.  From such walks this file bounds the points of the closed curves and
counts the closed curves, for explicit arc diagrams.

## Main results

* `BarNatan.ClosedCurve.eq_true_of_walk`: the points of closed curves lie in a table if every
  point off the table walks to a free end.
* `BarNatan.ClosedCurve.card_eq_zero_of_walk`, `BarNatan.ClosedCurve.card_eq_one_of_walk`: there
  is no closed curve, or exactly one.
* `BarNatan.ArcDiagram.card_smoothing_loop`: the number of loops of a smoothing.
-/

namespace BarNatan

variable {Z : Type*} {a b : Z → Z}

namespace ClosedCurve

/-- A walk along `y ↦ a (b y)` stays on its curve. -/
theorem rel_iterate (ha : Function.Involutive a) (hb : Function.Involutive b) (x : Z) (n : ℕ) :
    (curveSetoid ha hb).r x ((fun y => a (b y))^[n] x) := by
  refine Or.inl ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  rfl

/-- A point whose walk reaches a free end within `N` steps is on no closed curve. -/
theorem mk_ne_of_walk (ha : Function.Involutive a) (hb : Function.Involutive b) {N : ℕ} {z : Z}
    (h : ∃ n : Fin N, b ((fun y => a (b y))^[n] z) = (fun y => a (b y))^[n] z)
    (γ : ClosedCurve ha hb) : Quotient.mk _ z ≠ γ.1 := by
  obtain ⟨n, hn⟩ := h
  intro hz
  exact γ.2 _ ((Quotient.sound ((curveSetoid ha hb).symm (rel_iterate ha hb z n))).trans hz) hn

/-- If every point off a table walks to a free end, the points of closed curves are in the
table. -/
theorem eq_true_of_walk (ha : Function.Involutive a) (hb : Function.Involutive b) (N : ℕ)
    {T : Z → Bool}
    (h : ∀ z, T z = false →
      ∃ n : Fin N, b ((fun y => a (b y))^[n] z) = (fun y => a (b y))^[n] z) :
    ∀ (γ : ClosedCurve ha hb) z, Quotient.mk _ z = γ.1 → T z = true := fun γ z hz => by
  cases hT : T z
  · exact absurd hz (mk_ne_of_walk ha hb (h z hT) γ)
  · rfl

variable [Fintype Z] [DecidableEq Z]

/-- If every point walks to a free end, there is no closed curve. -/
theorem card_eq_zero_of_walk (ha : Function.Involutive a) (hb : Function.Involutive b) (N : ℕ)
    (h : ∀ z, ∃ n : Fin N, b ((fun y => a (b y))^[n] z) = (fun y => a (b y))^[n] z) :
    Fintype.card (ClosedCurve ha hb) = 0 := by
  have : IsEmpty (ClosedCurve ha hb) := ⟨fun γ => by
    obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    exact mk_ne_of_walk ha hb (h z) γ hz⟩
  exact Fintype.card_eq_zero

/-- If a point meets no free end and every other point walks to a free end or is reached from it
or from its mate across the seam, there is exactly one closed curve. -/
theorem card_eq_one_of_walk (ha : Function.Involutive a) (hb : Function.Involutive b) (N : ℕ)
    (z₀ : Z) (S : Finset Z) (h₀ : z₀ ∈ S) (hS : ∀ z ∈ S, b z ≠ z ∧ a z ∈ S ∧ b z ∈ S)
    (h : ∀ z, (∃ n : Fin N, b ((fun y => a (b y))^[n] z) = (fun y => a (b y))^[n] z) ∨
      ∃ n : Fin N, (fun y => a (b y))^[n] z₀ = z ∨ (fun y => a (b y))^[n] (b z₀) = z) :
    Fintype.card (ClosedCurve ha hb) = 1 := by
  have hmem : ∀ (n : ℕ) {x : Z}, x ∈ S → ∀ {y}, (fun y => a (b y))^[n] x = y → y ∈ S := by
    intro n x hx y hy
    subst hy
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hS _ (hS _ ih).2.2).2.1
  have hclosed : ∀ x, Quotient.mk (curveSetoid ha hb) x = Quotient.mk _ z₀ → b x ≠ x := by
    intro x hx
    refine (hS x ?_).1
    rcases Quotient.exact hx.symm with h' | h'
    all_goals
      obtain ⟨n, hn⟩ := h'.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
    · exact hmem n h₀ hn
    · exact hmem n (hS z₀ h₀).2.2 hn
  refine Fintype.card_eq_one_iff.2 ⟨⟨Quotient.mk _ z₀, hclosed⟩, fun γ => Subtype.ext ?_⟩
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  rcases h z with hz' | ⟨n, hn | hn⟩
  · exact absurd hz (mk_ne_of_walk ha hb hz' γ)
  · subst hn
    exact hz.symm.trans (Quotient.sound ((curveSetoid ha hb).symm (rel_iterate ha hb z₀ n)))
  · subst hn
    exact hz.symm.trans (Quotient.sound ((curveSetoid ha hb).symm
      ((curveSetoid ha hb).trans (Or.inr (Equiv.Perm.SameCycle.refl _ _))
        (rel_iterate ha hb (b z₀) n))))

end ClosedCurve

/-- When the diagram has no closed arc and the smoothings in its holes have no loop, the loops of
its smoothing are the closed curves along the seams. -/
theorem ArcDiagram.card_smoothing_loop {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k n : ℕ}
    (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (h₁ : D.loops = 0)
    (h₂ : Fintype.card (Σ i, (O i).Loop) = 0)
    (h : Fintype.card (D.SubstLoop fun i => (O i).toArcDiagram) = n) :
    Fintype.card (D.smoothing O).Loop = Fintype.card (Fin n) := by
  show Fintype.card (D.SmoothingLoop O) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, h₁, h₂, h,
    Nat.zero_add, Nat.zero_add]

end BarNatan
