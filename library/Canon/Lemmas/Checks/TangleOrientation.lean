/-
The orientations of a tangle diagram are the choices of a direction for each component.
-/
import Canon.Tangle.PlanarDiagram

/-!
# Orientations of tangle diagrams and of their components

An oriented tangle carries an orientation of each of its components.  So the orientations of a
tangle diagram should correspond to the independent choices of a direction for each component of
the diagram.  This is proved here for the codes `TangleB.PD` and their orientations
`TangleB.PD.Orientation`: every component can be oriented, an orientation is given by the directions
at one point of each component, and these directions are arbitrary.

## Main results

* `Checks.TangleOrientation.orientation_bijective`: orientations and directions of the components.
* `Checks.TangleOrientation.card_orientation`: a diagram with `k` components has `2 ^ k`
  orientations.
-/

namespace Checks.TangleOrientation

open TangleB

/-- Two involutions without fixed points have a function with values in `Bool` that both negate. -/
theorem exists_alternating {X : Type*} (σ τ : Equiv.Perm X) (hσ : ∀ x, σ (σ x) = x)
    (hτ : ∀ x, τ (τ x) = x) (hσ' : ∀ x, σ x ≠ x) (hτ' : ∀ x, τ x ≠ x) :
    ∃ c : X → Bool, ∀ x, c (σ x) = !c x ∧ c (τ x) = !c x := by
  classical
  let φ : Equiv.Perm X := τ * σ
  have hσi : σ⁻¹ = σ := Equiv.ext fun x => σ.symm_apply_eq.2 (hσ x).symm
  have hτi : τ⁻¹ = τ := Equiv.ext fun x => τ.symm_apply_eq.2 (hτ x).symm
  have hconj : ∀ (k : ℤ) x, σ ((φ ^ k) x) = (φ ^ (-k)) (σ x) := fun k x => by
    have h : σ * φ * σ⁻¹ = φ⁻¹ := by
      rw [mul_inv_rev, hσi, hτi]
      exact Equiv.ext fun x => by simp [φ, hσ]
    have h2 : σ * φ ^ k * σ⁻¹ = φ ^ (-k) := by rw [← conj_zpow, h, zpow_neg, inv_zpow]
    rw [← h2]
    simp
  have hne : ∀ x, ¬ φ.SameCycle x (σ x) := by
    rintro x ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · refine hσ' ((φ ^ m) x) ?_
      rw [hconj, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine hτ' (σ ((φ ^ m) x)) (Eq.symm ?_)
      change _ = φ _
      rw [hconj, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2
      ring
  have hmap : ∀ {x y}, φ.SameCycle x y → φ.SameCycle (σ x) (σ y) := by
    rintro x _ ⟨k, rfl⟩
    exact ⟨-k, (hconj k x).symm⟩
  let S : Setoid X :=
    { r := fun x y => φ.SameCycle x y ∨ φ.SameCycle x (σ y)
      iseqv :=
        { refl := fun x => .inl (.refl _ _)
          symm := fun {x y} h => h.imp (·.symm) fun h => by simpa [hσ] using (hmap h).symm
          trans := fun {x y z} h h' => by
            rcases h with h | h <;> rcases h' with h' | h'
            · exact .inl (h.trans h')
            · exact .inr (h.trans h')
            · exact .inr (h.trans (hmap h'))
            · exact .inl (h.trans (by simpa [hσ] using hmap h')) } }
  let r : X → X := fun x => (Quotient.mk S x).out
  have hr : ∀ x, φ.SameCycle (r x) x ∨ φ.SameCycle (r x) (σ x) := fun x =>
    Quotient.mk_out (s := S) x
  have hrσ : ∀ x, r (σ x) = r x := fun x =>
    congrArg Quotient.out (Quotient.sound (s := S) (.inr (.refl _ _)))
  have hrφ : ∀ x, r (φ x) = r x := fun x => congrArg Quotient.out
    (Quotient.sound (s := S) (.inl (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))))
  have h1 : ∀ x, φ.SameCycle (r x) (σ x) ↔ ¬ φ.SameCycle (r x) x := fun x =>
    ⟨fun h h' => hne x (h'.symm.trans h), (hr x).resolve_left⟩
  refine ⟨fun x => decide (φ.SameCycle (r x) x), fun x => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [hrσ, decide_eq_decide.2 (h1 x), decide_not]
  · have hx : τ x = φ (σ x) := by simp [φ, hσ]
    beta_reduce
    rw [hx, hrφ, hrσ, decide_eq_decide.2 (Equiv.Perm.sameCycle_apply_right.trans (h1 x)),
      decide_not]

variable {a b : ℕ} (D : PD a b)

/-- Two ends of strands are next to each other on a component: they are joined by an arc or lie
opposite each other at a crossing. -/
def Next (d e : D.Dart) : Prop :=
  e = D.edge d ∨ ∃ x, d = Sum.inl x ∧ e = Sum.inl (D.opp x)

variable {D}

/-- Every tangle diagram can be oriented. -/
theorem nonempty_orientation : Nonempty D.Orientation := by
  have h4 : (2 : ZMod 4) + 2 = 0 := by decide
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  let f : D.Dart × Bool → D.Dart × Bool := fun p =>
    p.1.elim (fun x => (Sum.inl (D.opp x), p.2)) fun e => (Sum.inr e, !p.2)
  have hf : Function.Involutive f := by
    rintro ⟨x | e, u⟩
    · simp [f, PD.opp, add_assoc, h4]
    · simp [f]
  obtain ⟨c, hc⟩ := exists_alternating (D.edgePerm.prodCongr (Equiv.refl Bool)) hf.toPerm
    (fun x => Prod.ext (D.edge_edge _) rfl) hf (fun x h => D.edge_ne _ (congrArg Prod.fst h)) (by
      rintro ⟨x | e, u⟩ h
      · exact h2 (by simpa [f, PD.opp, Prod.ext_iff] using h)
      · simp [f] at h)
  exact ⟨fun d => c (d, true), fun d => (hc (d, true)).1, fun x => (hc (Sum.inl x, true)).2,
    fun _ => true⟩

/-- An orientation of a tangle diagram is the same as a direction for each component: take an end
of a strand on each component that meets a crossing or an end point. -/
theorem orientation_bijective (r : Quot (Next D) → D.Dart) (hr : ∀ c, Quot.mk (Next D) (r c) = c) :
    Function.Bijective fun o : D.Orientation => (fun c => o.out (r c), o.loopDir) := by
  constructor
  · intro o o' h
    have hout : o.out = o'.out := funext fun d => by
      have h1 : (o.out d = o'.out d) = (o.out (r (Quot.mk _ d)) = o'.out (r (Quot.mk _ d))) :=
        congrArg (Quot.lift (fun d => o.out d = o'.out d) (by
          rintro d _ (rfl | ⟨x, rfl, rfl⟩)
          · simp [PD.Orientation.out_edge]
          · simp [PD.Orientation.out_opp])) (hr (Quot.mk _ d)).symm
      exact h1 ▸ congrFun (congrArg Prod.fst h) _
    have hl : o.loopDir = o'.loopDir := congrArg Prod.snd h
    cases o
    cases o'
    subst hout hl
    rfl
  · rintro ⟨f, l⟩
    obtain ⟨o⟩ := nonempty_orientation (D := D)
    have hq : ∀ d e, Next D d e → Quot.mk (Next D) e = Quot.mk (Next D) d := fun d e h =>
      (Quot.sound h).symm
    refine ⟨⟨fun d => o.out d ^^ (o.out (r (Quot.mk _ d)) ^^ f (Quot.mk _ d)), fun d => ?_,
      fun x => ?_, l⟩, Prod.ext (funext fun c => ?_) rfl⟩
    · rw [hq d _ (.inl rfl), o.out_edge, Bool.not_xor]
    · rw [hq (Sum.inl x) _ (.inr ⟨x, rfl, rfl⟩), o.out_opp, Bool.not_xor]
    · change (o.out (r c) ^^ (o.out (r (Quot.mk _ (r c))) ^^ f (Quot.mk _ (r c)))) = f c
      rw [hr, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- A tangle diagram with `k` components has `2 ^ k` orientations. -/
theorem card_orientation :
    Nat.card D.Orientation = 2 ^ (Nat.card (Quot (Next D)) + D.loops) := by
  rw [Nat.card_eq_of_bijective _ (orientation_bijective Quot.out Quot.out_eq), Nat.card_prod,
    Nat.card_fun, Nat.card_fun, pow_add]
  simp

end Checks.TangleOrientation
