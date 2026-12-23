import Canon.Algebra.CircuitAlgebra.Basic
import Canon.BarNatan.ArcDiagram

/-!
# The wiring diagrams of circuit algebras

`BarNatan.ArcDiagram` and `CircuitAlgebra.WiringDiagram` both record a wiring diagram by a pairing
of its legs and the number of its closed circles.  `Checks.WiringDiagram.equiv` identifies the two,
and it carries the identity diagrams, the renaming of inputs and the composition of the one to those
of the other.  The compositions are described differently: `BarNatan.ArcDiagram.subst` follows a
curve until it meets a free end, while `CircuitAlgebra.WiringDiagram.comp` reads the free end off
the period of the alternating walk along the curve.
-/

namespace Checks.WiringDiagram

open BarNatan BarNatan.ArcDiagram Function

section Curves

variable {Z : Type} {a b : Z → Z}

/-- From a free end `z` the powers of `y ↦ b (a y)` and of `y ↦ a (b y)` lead to the two sides of
one seam point. -/
theorem b_iterate_comp (ha : Involutive a) (hb : Involutive b) {z : Z} (hz : b z = z) (n : ℕ) :
    b ((b ∘ a)^[n] z) = (throughPerm ha hb ^ n) z := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ← ih, throughPerm_apply, hb,
      comp_apply, hb]

/-- The other free end of the curve that starts at a free end `z` is reached after half of the
steps that the alternating walk along the curve needs to come back to `z`. -/
theorem through_eq_iterate [Fintype Z] [DecidableEq Z] (ha : Involutive a) (hb : Involutive b)
    (hne : ∀ y, a y ≠ y) {z : Z} (hz : b z = z) :
    through a b z = (b ∘ a)^[minimalPeriod (b ∘ a) z / 2] z := by
  obtain ⟨hfix, hz', -⟩ := CircuitAlgebra.WiringDiagram.legFollow_spec ha hb hne hz
  obtain ⟨t, ht, h, hR, hmin⟩ := through_eq_pow ha hb hz
  have hpow : (b ∘ a)^[minimalPeriod (b ∘ a) z / 2] z =
      (throughPerm ha hb ^ (minimalPeriod (b ∘ a) z / 2)) z :=
    hfix.symm.trans (b_iterate_comp ha hb hz _)
  have hm : 0 < minimalPeriod (b ∘ a) z / 2 := Nat.pos_of_ne_zero fun h0 => hz' (by rw [h0]; rfl)
  have hle : t ≤ minimalPeriod (b ∘ a) z / 2 := not_lt.1 fun hlt =>
    hmin _ hm hlt (by rw [← hpow]; exact hfix)
  have hper : IsPeriodicPt (b ∘ a) (t + t) z := by
    have h1 : (throughPerm ha hb ^ (t + t)) z = z := by
      rw [pow_add, Equiv.Perm.mul_apply, throughPerm_pow_return ha hb hR le_rfl, Nat.sub_self,
        pow_zero, Equiv.Perm.one_apply, hz]
    have h2 := b_iterate_comp ha hb hz (t + t)
    rw [h1] at h2
    have h3 := congrArg b h2
    rwa [hb, hz] at h3
  have hdvd := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd
  rw [h, hpow]
  congr 2
  omega

/-- The curves made of arcs `a` and seam crossings `b` are the classes of points under the two
steps `x ↦ a x` and `x ↦ b x`. -/
theorem curveSetoid_iff_eqvGen [Finite Z] (ha : Involutive a) (hb : Involutive b) (x y : Z) :
    (curveSetoid ha hb).r x y ↔ Relation.EqvGen (fun x y => y = a x ∨ y = b x) x y := by
  have hstep (x y : Z) (h : (throughPerm ha hb).SameCycle x y) :
      Relation.EqvGen (fun x y => y = a x ∨ y = b x) x y := by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, throughPerm_apply]
      exact (ih ⟨n, by simp⟩).trans _ _ _ ((Relation.EqvGen.rel _ _ (.inr rfl)).trans _ _ _
        (.rel _ _ (.inl rfl)))
  constructor
  · rintro (h | h)
    · exact hstep x y h
    · exact (Relation.EqvGen.rel _ _ (.inr rfl)).trans _ _ _ (hstep _ y h)
  · intro h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact .inr ⟨1, by rw [zpow_one, throughPerm_apply, hb]⟩
      · exact .inr (.refl _ _)
    | refl x => exact (curveSetoid ha hb).iseqv.refl x
    | symm x y _ ih => exact (curveSetoid ha hb).iseqv.symm ih
    | trans x y z _ _ ih ih' => exact (curveSetoid ha hb).iseqv.trans ih ih'

/-- The number of closed curves does not depend on how the points are named, nor on which of the
two descriptions of the curves is used. -/
theorem card_closedCurve [Finite Z] (ha : Involutive a) (hb : Involutive b) {Z' : Type}
    {α β : Z' → Z'} (e : Z ≃ Z') (hα : ∀ x, α (e x) = e (a x)) (hβ : ∀ x, β (e x) = e (b x)) :
    Nat.card (ClosedCurve ha hb) =
      Nat.card {c : Quot (fun x y => y = α x ∨ y = β x) // ∀ x, Quot.mk _ x = c → β x ≠ x} := by
  let f : Quotient (curveSetoid ha hb) ≃ Quot (fun x y => y = a x ∨ y = b x) :=
    { toFun := Quotient.lift (Quot.mk _) fun x y h =>
        Quot.eqvGen_sound ((curveSetoid_iff_eqvGen ha hb x y).1 h)
      invFun := Quot.lift (Quotient.mk _) fun x y h =>
        Quotient.sound ((curveSetoid_iff_eqvGen ha hb x y).2 (.rel _ _ h))
      left_inv := by rintro ⟨x⟩; rfl
      right_inv := by rintro ⟨x⟩; rfl }
  let g : Quot (fun x y => y = a x ∨ y = b x) ≃ Quot (fun x y => y = α x ∨ y = β x) :=
    Quot.congr e fun x y => by rw [hα, hβ, e.apply_eq_iff_eq, e.apply_eq_iff_eq]
  refine Nat.card_congr ((f.trans g).subtypeEquiv fun c => e.forall_congr fun x => ?_)
  rw [hβ, Ne, Ne, e.apply_eq_iff_eq, ← (f.trans g).apply_eq_iff_eq]
  rfl

end Curves

variable {ι : Type} [Fintype ι] {ks : ι → ℕ} {k : ℕ}

/-- The two forms in which the library has wiring diagrams are the same data: a pairing of the
legs and a number of closed circles. -/
def equiv : ArcDiagram ι ks k ≃ CircuitAlgebra.WiringDiagram ks k where
  toFun D := ⟨D.pair, D.pair_pair, D.pair_ne, D.loops⟩
  invFun W := ⟨W.pair, W.pair_involutive, W.pair_ne, W.circles⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The diagram with one hole and radial arcs is the identity wiring diagram. -/
theorem equiv_radial (k : ℕ) : equiv (radial k) = CircuitAlgebra.WiringDiagram.id k := rfl

/-- The renaming of the inputs is the same in both forms. -/
theorem equiv_reindex {ι' : Type} [Fintype ι'] (e : ι ≃ ι') (D : ArcDiagram ι ks k) :
    equiv (D.reindex e) = (equiv D).reindex e := rfl

variable {κ : ι → Type} {ls : ∀ i, κ i → ℕ}

/-- The marked points of a diagram and of the diagrams placed into its holes, sorted into those
that remain after the composition and the two sides of the seams. -/
def legs : SubstEnd ι ks k κ ls ≃
    (Fin k ⊕ Σ p : Σ j, κ j, Fin (ls p.1 p.2)) ⊕ ((Σ j, Fin (ks j)) ⊕ Σ j, Fin (ks j)) where
  toFun
    | .inl (.inl q) => .inl (.inl q)
    | .inl (.inr g) => .inr (.inl g)
    | .inr ⟨i, .inl p⟩ => .inr (.inr ⟨i, p⟩)
    | .inr ⟨i, .inr ⟨j, p⟩⟩ => .inl (.inr ⟨⟨i, j⟩, p⟩)
  invFun
    | .inl (.inl q) => .inl (.inl q)
    | .inr (.inl g) => .inl (.inr g)
    | .inr (.inr ⟨i, p⟩) => .inr ⟨i, .inl p⟩
    | .inl (.inr ⟨⟨i, j⟩, p⟩) => .inr ⟨i, .inr ⟨j, p⟩⟩
  left_inv := by rintro ((q | g) | ⟨i, (p | ⟨j, p⟩)⟩) <;> rfl
  right_inv := by rintro ((q | ⟨⟨i, j⟩, p⟩) | (g | ⟨i, p⟩)) <;> rfl

variable [∀ i, Fintype (κ i)]

/-- The composite of wiring diagrams in the second form, by the arcs and the seams of the first. -/
theorem comp_spec (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    ∃ α β, (∀ x, α (legs x) = legs (substArc D E x)) ∧ (∀ x, β (legs x) = legs (substSeam x)) ∧
      (∀ o, Sum.inl (((equiv D).comp fun i => equiv (E i)).pair o) =
        (β ∘ α)^[minimalPeriod (β ∘ α) (.inl o) / 2] (.inl o)) ∧
      ((equiv D).comp fun i => equiv (E i)).circles = D.loops + ∑ i, (E i).loops +
        Nat.card {c : Quot (fun x y => y = α x ∨ y = β x) // ∀ x, Quot.mk _ x = c → β x ≠ x} := by
  unfold CircuitAlgebra.WiringDiagram.comp
  refine ⟨_, _, ?_, ?_, fun o => CircuitAlgebra.WiringDiagram.inl_getLeft_eq _ _, rfl⟩
  · rintro ((q | g) | ⟨i, (p | ⟨j, p⟩)⟩)
    · change Sum.elim _ _ (D.pair (.inl q)) = legs (.inl (D.pair (.inl q)))
      rcases D.pair (.inl q) with q | g <;> rfl
    · change Sum.elim _ _ (D.pair (.inr g)) = legs (.inl (D.pair (.inr g)))
      rcases D.pair (.inr g) with q | g <;> rfl
    · change Sum.elim _ _ ((E i).pair (.inl p)) = legs (.inr ⟨i, (E i).pair (.inl p)⟩)
      rcases (E i).pair (.inl p) with q | g <;> rfl
    · change Sum.elim _ _ ((E i).pair (.inr ⟨j, p⟩)) = legs (.inr ⟨i, (E i).pair (.inr ⟨j, p⟩)⟩)
      rcases (E i).pair (.inr ⟨j, p⟩) with q | g <;> rfl
  · rintro ((q | g) | ⟨i, (p | ⟨j, p⟩)⟩) <;> rfl

variable [DecidableEq ι] [∀ i, DecidableEq (κ i)]

/-- The composition of wiring diagrams is the same in both forms. -/
theorem equiv_subst (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) :
    equiv (D.subst E) = (equiv D).comp fun i => equiv (E i) := by
  have hext : ∀ {W W' : CircuitAlgebra.WiringDiagram (fun p : Σ i, κ i => ls p.1 p.2) k},
      W.pair = W'.pair → W.circles = W'.circles → W = W' := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl
    rfl
  obtain ⟨α, β, hα, hβ, hpair, hcirc⟩ := comp_spec D E
  have hstep : Semiconj legs (substSeam ∘ substArc D E) (β ∘ α) := fun x => by
    rw [comp_apply, comp_apply, hα, hβ]
  refine hext (funext fun o => Sum.inl_injective (β := (Σ i, Fin (ks i)) ⊕ Σ i, Fin (ks i)) ?_) ?_
  · have hincl (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
        legs (substIncl (ks := ks) x) = .inl x := by
      rcases x with q | ⟨⟨i, j⟩, p⟩ <;> rfl
    have hper : minimalPeriod (β ∘ α) (.inl o) =
        minimalPeriod (substSeam ∘ substArc D E) (substIncl o) := by
      refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
      rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, ← hincl, ← hstep.iterate_right n,
        legs.apply_eq_iff_eq]
    rw [hpair, hper, ← hincl o, ← hstep.iterate_right,
      ← through_eq_iterate (substArc_involutive D E) substSeam_involutive (substArc_ne D E)
        (substSeam_substIncl o), ← substIncl_subst_pair, hincl]
    rfl
  · rw [hcirc]
    change D.loops + ∑ i, (E i).loops + Fintype.card (SubstLoop D E) = _
    rw [← Nat.card_eq_fintype_card]
    exact congrArg _ (card_closedCurve (substArc_involutive D E) substSeam_involutive legs hα hβ)

end Checks.WiringDiagram
