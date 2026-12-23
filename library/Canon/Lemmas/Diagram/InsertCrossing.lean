/-
A crossing put between two arcs of a diagram that run along one face.
-/
import Canon.Lemmas.Diagram.Raw.SaddleFlows
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Diagram.ResolveCommute

/-!
# Putting a crossing between two arcs of a face

Let `x` and `y` be darts of a diagram `D` such that the arc leaving `x` and the arc arriving at
`y` run along one face, each with the face on the same side.  Pinching the two arcs together
inside the face and replacing the pinch by a crossing gives a diagram with one more crossing,
`Diagram.PD.insertCrossing D x y ov`, of which `D` is a smoothing.  The new crossing is the last
one; its darts `0` and `1` are joined to `x` and `y`, its darts `3` and `2` to their former
partners.

## Main definitions

* `Diagram.rewire`: a pairing carried along by two exchanges of points.
* `Diagram.liftDart`, `Diagram.liftMap`: the darts of a code among the darts of a code with one
  more crossing, and the extension of a map of darts.
* `Diagram.insEdge`: the arcs of a code with a crossing put between two arcs.
* `Diagram.PD.insertCrossing`: the diagram with the new crossing.

## Main results

* `Diagram.isPlanarPairing_insEdge`: the new arcs are planar when the two arcs run along one
  face.
* `Diagram.PD.insertCrossing_edge_last_zero`, …, `Diagram.PD.insertCrossing_edge_liftDart`: the
  arcs of the new diagram.
* `Diagram.PD.insertCrossing_resolve_last`: smoothing the new crossing gives back the diagram.
-/

open Equiv

namespace Diagram

/-! ### A pairing carried along by two exchanges -/

section Rewire

variable {α : Type*} [DecidableEq α]

/-- The pairing `B` carried along by the exchange of `x` with `q₃` and of `y` with `q₂`.  When
`q₃` and `q₂` are the partners of two further points `q₀` and `q₁`, this cuts the arcs at `x` and
at `y`, joins `x` to `q₀` and `y` to `q₁`, and joins the former partners of `x` and `y` to `q₃`
and `q₂`. -/
def rewire (B : α → α) (x y q₂ q₃ : α) (d : α) : α :=
  swap x q₃ (swap y q₂ (B (swap y q₂ (swap x q₃ d))))

/-- A rewired pairing is an involution. -/
theorem rewire_rewire {B : α → α} (hB : ∀ d, B (B d) = d) (x y q₂ q₃ d : α) :
    rewire B x y q₂ q₃ (rewire B x y q₂ q₃ d) = d := by
  unfold rewire
  rw [swap_apply_self, swap_apply_self, hB, swap_apply_self, swap_apply_self]

/-- A rewired pairing has no fixed point. -/
theorem rewire_ne {B : α → α} (hB : ∀ d, B d ≠ d) (x y q₂ q₃ d : α) :
    rewire B x y q₂ q₃ d ≠ d := by
  unfold rewire
  intro h
  apply hB (swap y q₂ (swap x q₃ d))
  have h' := congrArg (fun z => swap y q₂ (swap x q₃ z)) h
  simp only [swap_apply_self] at h'
  exact h'

variable {B : α → α} {x y q₀ q₁ q₂ q₃ : α}

/-- The values of a rewired pairing: `x` and `y` are joined to `q₀` and `q₁`, their former
partners to `q₃` and `q₂`, and the other points keep their partners. -/
theorem rewire_values (hB : ∀ d, B (B d) = d) (hne : ∀ d, B d ≠ d) (h03 : B q₀ = q₃)
    (h12 : B q₁ = q₂) (hxy : x ≠ y) (hx0 : x ≠ q₀) (hx1 : x ≠ q₁) (hx2 : x ≠ q₂) (hx3 : x ≠ q₃)
    (hy0 : y ≠ q₀) (hy1 : y ≠ q₁) (hy2 : y ≠ q₂) (hy3 : y ≠ q₃) (h01 : q₀ ≠ q₁)
    (h02 : q₀ ≠ q₂) :
    rewire B x y q₂ q₃ q₀ = x ∧ rewire B x y q₂ q₃ q₁ = y ∧
    rewire B x y q₂ q₃ x = q₀ ∧ rewire B x y q₂ q₃ y = q₁ ∧
    rewire B x y q₂ q₃ q₃ = (if B x = y then q₂ else B x) ∧
    rewire B x y q₂ q₃ q₂ = (if B y = x then q₃ else B y) ∧
    ∀ d, d ≠ x → d ≠ y → d ≠ q₀ → d ≠ q₁ → d ≠ q₂ → d ≠ q₃ →
      rewire B x y q₂ q₃ d = if B d = x then q₃ else if B d = y then q₂ else B d := by
  have inv : ∀ p q, B p = q → B q = p := fun p q h => by rw [← h, hB]
  have h30 := inv _ _ h03
  have h21 := inv _ _ h12
  have n03 : q₀ ≠ q₃ := fun h => hne q₀ (h03.trans h.symm)
  have n12 : q₁ ≠ q₂ := fun h => hne q₁ (h12.trans h.symm)
  have n13 : q₁ ≠ q₃ := fun h => h02 (by rw [← h30, ← h, h12])
  have n23 : q₂ ≠ q₃ := fun h => h01 (by rw [← h30, ← h, h21])
  unfold rewire
  simp only [Equiv.swap_apply_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals grind

/-- Cutting the pairs `q₀`, `q₃` and `q₂`, `q₁` out of the rewired pairing gives back the
pairing. -/
theorem detach_detach_rewire (hB : ∀ d, B (B d) = d) (hne : ∀ d, B d ≠ d) (h03 : B q₀ = q₃)
    (h12 : B q₁ = q₂) (hxy : x ≠ y) (hx0 : x ≠ q₀) (hx1 : x ≠ q₁) (hx2 : x ≠ q₂) (hx3 : x ≠ q₃)
    (hy0 : y ≠ q₀) (hy1 : y ≠ q₁) (hy2 : y ≠ q₂) (hy3 : y ≠ q₃) (h01 : q₀ ≠ q₁)
    (h02 : q₀ ≠ q₂) :
    detach (detach (rewire B x y q₂ q₃) q₀ q₃) q₂ q₁ = B := by
  have inv : ∀ p q, B p = q → B q = p := fun p q h => by rw [← h, hB]
  have h30 := inv _ _ h03
  have h21 := inv _ _ h12
  have n03 : q₀ ≠ q₃ := fun h => hne q₀ (h03.trans h.symm)
  have n12 : q₁ ≠ q₂ := fun h => hne q₁ (h12.trans h.symm)
  have n13 : q₁ ≠ q₃ := fun h => h02 (by rw [← h30, ← h, h12])
  have n23 : q₂ ≠ q₃ := fun h => h01 (by rw [← h30, ← h, h21])
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ :=
    rewire_values hB hne h03 h12 hxy hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 h01 h02
  have iE : Function.Involutive (rewire B x y q₂ q₃) := rewire_rewire hB x y q₂ q₃
  have nE : ∀ d, rewire B x y q₂ q₃ d ≠ d := rewire_ne hne x y q₂ q₃
  funext d
  rw [detach_apply_eq_ite (detach_involutive iE q₀ q₃) (detach_ne nE q₀ q₃) n12.symm]
  simp only [detach_apply_eq_ite iE nE n03]
  have iE' : ∀ d, rewire B x y q₂ q₃ (rewire B x y q₂ q₃ d) = d := iE
  have invE : ∀ p q, rewire B x y q₂ q₃ p = q → rewire B x y q₂ q₃ q = p := fun p q h => by
    rw [← h, iE']
  generalize rewire B x y q₂ q₃ = E at *
  clear iE
  grind

end Rewire

/-! ### The darts of a code with one more crossing -/

section Lift

variable {n : ℕ}

/-- The dart of a code with one more crossing that comes from a dart of the code; the new
crossing is the last one. -/
def liftDart (d : Fin n × ZMod 4) : Fin (n + 1) × ZMod 4 := (d.1.castSucc, d.2)

/-- Different darts of a code stay different in the code with one more crossing. -/
theorem liftDart_injective : Function.Injective (liftDart (n := n)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have h1 : x.castSucc = y.castSucc := congrArg Prod.fst h
  have h2 : i = j := congrArg Prod.snd h
  rw [Fin.castSucc_inj.1 h1, h2]

/-- Two darts of a code coincide in the code with one more crossing exactly if they coincide. -/
theorem liftDart_inj {d d' : Fin n × ZMod 4} : liftDart d = liftDart d' ↔ d = d' :=
  liftDart_injective.eq_iff

/-- A dart that comes from the code does not lie at the new crossing. -/
theorem liftDart_fst_ne_last (d : Fin n × ZMod 4) : (liftDart d).1 ≠ Fin.last n :=
  Fin.castSucc_ne_last d.1

/-- A dart that comes from the code is not a dart of the new crossing. -/
theorem liftDart_ne_last (d : Fin n × ZMod 4) (i : ZMod 4) : liftDart d ≠ (Fin.last n, i) :=
  fun h => liftDart_fst_ne_last d (congrArg Prod.fst h)

/-- A dart of the new crossing does not come from the code. -/
theorem last_ne_liftDart (d : Fin n × ZMod 4) (i : ZMod 4) : (Fin.last n, i) ≠ liftDart d :=
  fun h => liftDart_ne_last d i h.symm

/-- A dart of a code with one more crossing comes from the code or lies at the new crossing. -/
theorem exists_liftDart_or_last (d : Fin (n + 1) × ZMod 4) :
    (∃ d', d = liftDart d') ∨ ∃ i, d = (Fin.last n, i) := by
  obtain ⟨c, i⟩ := d
  induction c using Fin.lastCases with
  | last => exact Or.inr ⟨i, rfl⟩
  | cast c => exact Or.inl ⟨(c, i), rfl⟩

/-- The extension of a map `f` of the darts of a code to the darts of a code with one more
crossing, whose four darts are carried along by `k`. -/
def liftMap (f : Fin n × ZMod 4 → Fin n × ZMod 4) (k : ZMod 4 → ZMod 4)
    (d : Fin (n + 1) × ZMod 4) : Fin (n + 1) × ZMod 4 :=
  Fin.lastCases (motive := fun _ => Fin (n + 1) × ZMod 4) (Fin.last n, k d.2)
    (fun c => liftDart (f (c, d.2))) d.1

/-- The extension of a map of darts acts on the darts of the code as the map. -/
theorem liftMap_liftDart (f : Fin n × ZMod 4 → Fin n × ZMod 4) (k : ZMod 4 → ZMod 4)
    (d : Fin n × ZMod 4) : liftMap f k (liftDart d) = liftDart (f d) := by
  unfold liftMap liftDart
  simp only [Fin.lastCases_castSucc]

/-- The extension of a map of darts acts on the darts of the new crossing through their labels. -/
theorem liftMap_last (f : Fin n × ZMod 4 → Fin n × ZMod 4) (k : ZMod 4 → ZMod 4) (i : ZMod 4) :
    liftMap f k (Fin.last n, i) = (Fin.last n, k i) := by
  unfold liftMap
  simp only [Fin.lastCases_last]

/-- The arcs of a code together with the arcs of a smoothing of one more crossing, which join
its darts `0` and `3`, and its darts `1` and `2`. -/
def insBase (e : Fin n × ZMod 4 → Fin n × ZMod 4) : Fin (n + 1) × ZMod 4 → Fin (n + 1) × ZMod 4 :=
  liftMap e fun i => 3 - i

/-- The arcs of the code are kept. -/
theorem insBase_liftDart (e : Fin n × ZMod 4 → Fin n × ZMod 4) (d : Fin n × ZMod 4) :
    insBase e (liftDart d) = liftDart (e d) :=
  liftMap_liftDart e _ d

/-- The arcs of the smoothing of the new crossing join its darts `0` and `3`, `1` and `2`. -/
theorem insBase_last (e : Fin n × ZMod 4 → Fin n × ZMod 4) (i : ZMod 4) :
    insBase e (Fin.last n, i) = (Fin.last n, 3 - i) :=
  liftMap_last e _ i

/-- The arcs of a code together with the two arcs of a smoothing pair the darts. -/
theorem insBase_insBase {e : Fin n × ZMod 4 → Fin n × ZMod 4} (he : ∀ d, e (e d) = d)
    (d : Fin (n + 1) × ZMod 4) : insBase e (insBase e d) = d := by
  have h : ∀ i : ZMod 4, 3 - (3 - i) = i := by decide
  rcases exists_liftDart_or_last d with ⟨d', rfl⟩ | ⟨i, rfl⟩
  · rw [insBase_liftDart, insBase_liftDart, he]
  · rw [insBase_last, insBase_last, h]

/-- The arcs of a code together with the two arcs of a smoothing join no dart to itself. -/
theorem insBase_ne {e : Fin n × ZMod 4 → Fin n × ZMod 4} (hne : ∀ d, e d ≠ d)
    (d : Fin (n + 1) × ZMod 4) : insBase e d ≠ d := by
  have h : ∀ i : ZMod 4, 3 - i ≠ i := by decide
  rcases exists_liftDart_or_last d with ⟨d', rfl⟩ | ⟨i, rfl⟩
  · rw [insBase_liftDart]
    exact fun h' => hne d' (liftDart_injective h')
  · rw [insBase_last]
    exact fun h' => h i (congrArg Prod.snd h')

/-- Two darts at the new crossing with different labels are different. -/
theorem last_ne_last {i j : ZMod 4} (h : i ≠ j) :
    ((Fin.last n, i) : Fin (n + 1) × ZMod 4) ≠ (Fin.last n, j) :=
  fun h' => h (congrArg Prod.snd h')

/-- The arcs of a code with a crossing put between the arc leaving the dart `x` and the arc
arriving at the dart `y`: the new crossing is the last one, its darts `0` and `1` are joined to
`x` and `y`, and its darts `3` and `2` to the former partners of `x` and `y`. -/
def insEdge (e : Fin n × ZMod 4 → Fin n × ZMod 4) (x y : Fin n × ZMod 4) :
    Fin (n + 1) × ZMod 4 → Fin (n + 1) × ZMod 4 :=
  rewire (insBase e) (liftDart x) (liftDart y) (Fin.last n, 2) (Fin.last n, 3)

variable {e : Fin n × ZMod 4 → Fin n × ZMod 4} {x y : Fin n × ZMod 4}

/-- The arcs of a code with a crossing put between two arcs pair the darts. -/
theorem insEdge_insEdge (he : ∀ d, e (e d) = d) (x y : Fin n × ZMod 4)
    (d : Fin (n + 1) × ZMod 4) : insEdge e x y (insEdge e x y d) = d :=
  rewire_rewire (insBase_insBase he) _ _ _ _ d

/-- The arcs of a code with a crossing put between two arcs join no dart to itself. -/
theorem insEdge_ne (hne : ∀ d, e d ≠ d) (x y : Fin n × ZMod 4) (d : Fin (n + 1) × ZMod 4) :
    insEdge e x y d ≠ d :=
  rewire_ne (insBase_ne hne) _ _ _ _ d

/-- The arcs of a code with a crossing put between two arcs: the values at the new crossing, at
the two darts joined to it, and at the other darts. -/
theorem insEdge_values (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hxy : x ≠ y) :
    insEdge e x y (Fin.last n, 0) = liftDart x ∧ insEdge e x y (Fin.last n, 1) = liftDart y ∧
    insEdge e x y (liftDart x) = (Fin.last n, 0) ∧ insEdge e x y (liftDart y) = (Fin.last n, 1) ∧
    insEdge e x y (Fin.last n, 3) = (if e x = y then (Fin.last n, 2) else liftDart (e x)) ∧
    insEdge e x y (Fin.last n, 2) = (if e y = x then (Fin.last n, 3) else liftDart (e y)) ∧
    ∀ d, d ≠ x → d ≠ y → insEdge e x y (liftDart d) =
      if e d = x then (Fin.last n, 3) else if e d = y then (Fin.last n, 2)
        else liftDart (e d) := by
  have n01 : ((Fin.last n, 0) : Fin (n + 1) × ZMod 4) ≠ (Fin.last n, 1) :=
    last_ne_last (by decide)
  have n02 : ((Fin.last n, 0) : Fin (n + 1) × ZMod 4) ≠ (Fin.last n, 2) :=
    last_ne_last (by decide)
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ := rewire_values (B := insBase e) (x := liftDart x)
    (y := liftDart y) (q₀ := (Fin.last n, 0)) (q₁ := (Fin.last n, 1)) (q₂ := (Fin.last n, 2))
    (q₃ := (Fin.last n, 3)) (insBase_insBase he) (insBase_ne hne) (insBase_last _ _)
    (insBase_last _ _) (fun h => hxy (liftDart_injective h)) (liftDart_ne_last _ _)
    (liftDart_ne_last _ _) (liftDart_ne_last _ _) (liftDart_ne_last _ _) (liftDart_ne_last _ _)
    (liftDart_ne_last _ _) (liftDart_ne_last _ _) (liftDart_ne_last _ _) n01 n02
  refine ⟨v0, v1, vx, vy, ?_, ?_, fun d hdx hdy => ?_⟩
  · simp only [insBase_liftDart, liftDart_inj] at v3
    exact v3
  · simp only [insBase_liftDart, liftDart_inj] at v2
    exact v2
  · have h := vd (liftDart d) (fun h => hdx (liftDart_injective h))
      (fun h => hdy (liftDart_injective h)) (liftDart_ne_last _ _) (liftDart_ne_last _ _)
      (liftDart_ne_last _ _) (liftDart_ne_last _ _)
    simp only [insBase_liftDart, liftDart_inj] at h
    exact h

/-- Cutting the two arcs of the smoothing of the new crossing out of the arcs with the crossing
gives the arcs of the code and these two arcs. -/
theorem detach_detach_insEdge (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hxy : x ≠ y) :
    detach (detach (insEdge e x y) (Fin.last n, 0) (Fin.last n, 3)) (Fin.last n, 2)
      (Fin.last n, 1) = insBase e := by
  have n01 : ((Fin.last n, 0) : Fin (n + 1) × ZMod 4) ≠ (Fin.last n, 1) :=
    last_ne_last (by decide)
  have n02 : ((Fin.last n, 0) : Fin (n + 1) × ZMod 4) ≠ (Fin.last n, 2) :=
    last_ne_last (by decide)
  exact detach_detach_rewire (B := insBase e) (x := liftDart x)
    (y := liftDart y) (q₀ := (Fin.last n, 0)) (q₁ := (Fin.last n, 1)) (q₂ := (Fin.last n, 2))
    (q₃ := (Fin.last n, 3)) (insBase_insBase he) (insBase_ne hne) (insBase_last _ _)
    (insBase_last _ _) (fun h => hxy (liftDart_injective h)) (liftDart_ne_last _ _)
    (liftDart_ne_last _ _) (liftDart_ne_last _ _) (liftDart_ne_last _ _) (liftDart_ne_last _ _)
    (liftDart_ne_last _ _) (liftDart_ne_last _ _) (liftDart_ne_last _ _) n01 n02

/-- **Planarity of the arcs with a new crossing.**  Let `e` pair the darts of a code, and let
every flow of `e` have a face potential that takes the same value at the dart `x` and at the
partner of the dart `y`, so that the arc leaving `x` and the arc arriving at `y` run along one
face.  Then the arcs with a crossing put between these two arcs satisfy Euler's formula for the
sphere. -/
theorem isPlanarPairing_insEdge (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hxy : x ≠ y)
    (hpot : ∀ z₀ : Fin n × ZMod 4 → ℤ, (∀ d, z₀ (e d) = -z₀ d) →
      (∀ c, ∑ i : ZMod 4, z₀ (c, i) = 0) →
      ∃ g₀ : Fin n × ZMod 4 → ℚ, (∀ d, g₀ ((e d).1, (e d).2 + 1) = g₀ d) ∧
        (∀ d, (z₀ d : ℚ) = g₀ d - g₀ (e d)) ∧ g₀ x = g₀ (e y)) :
    IsPlanarPairing (insEdge e x y) := by
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ := insEdge_values he hne hxy
  refine ⟨insEdge_insEdge he x y, faceCount_eq_of_smoothed_saddle (insEdge e x y) _
    (insEdge_ne hne x y) (Fin.last n) ?_ e Fin.castSucc (Fin.castSucc_injective n)
    Fin.castSucc_ne_last (fun c' hc' => Fin.exists_castSucc_eq.2 hc') (fun d => ?_)
    fun z₀ hz hc => ?_⟩
  · rw [v0]
    exact liftDart_ne_last x 2
  · rw [detach_detach_insEdge he hne hxy]
    exact (insBase_liftDart e d).symm
  · obtain ⟨g₀, h1, h2, h3⟩ := hpot z₀ hz hc
    refine ⟨g₀, h1, h2, fun xA xB hA hB => ?_⟩
    have hA' : xA = x := liftDart_injective (hA.trans v0)
    have hB' : xB = e y := by
      rw [v2] at hB
      by_cases hyx : e y = x
      · rw [if_pos hyx] at hB
        exact absurd hB (liftDart_ne_last xB 3)
      · rw [if_neg hyx] at hB
        exact liftDart_injective hB
    rw [hA', hB', h3]

end Lift

namespace PD

/-- The diagram `D` with a crossing put between the arc leaving the dart `x` and the arc arriving
at the dart `y`, two different darts such that these two arcs run along one face: every function
on the darts that is constant around the faces takes the same value at `x` and at the partner of
`y`.  The new crossing is the last one; its darts `0` and `1` are joined to `x` and `y`, its
darts `3` and `2` to the former partners of `x` and `y`, and the strand through its darts `1` and
`3` is the over strand exactly if `ov` is true.  The diagram `D` is the smoothing of the new
diagram at the new crossing which joins the darts `0` and `3`
(`Diagram.PD.insertCrossing_resolve_last`). -/
abbrev insertCrossing (D : PD) (x y : D.Dart) (ov : Bool) (hxy : x ≠ y)
    (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y)) : PD where
  numCrossings := D.numCrossings + 1
  edge := insEdge D.edge x y
  edge_edge := insEdge_insEdge D.edge_edge x y
  edge_ne := insEdge_ne D.edge_ne x y
  isOver d := Fin.lastCases (motive := fun _ => Bool) (decide (d.2 = 1 ∨ d.2 = 3) == ov)
    (fun c => D.isOver (c, d.2)) d.1
  isOver_rot c i := by
    have key : ∀ (t : Bool) (j : ZMod 4),
        (decide (j + 1 = 1 ∨ j + 1 = 3) == t) = !(decide (j = 1 ∨ j = 3) == t) := by decide
    induction c using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact key ov i
    | cast c =>
      simp only [Fin.lastCases_castSucc]
      exact D.isOver_rot c i
  loops := D.loops
  planar := ⟨isPlanarPairing_insEdge D.edge_edge D.edge_ne hxy fun z₀ hz hc => by
    obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential z₀ hz hc
    exact ⟨g, h1, h2, hface g h1⟩⟩

variable (D : PD) (x y : D.Dart) (ov : Bool) (hxy : x ≠ y)
  (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y))

/-- The dart `0` of the new crossing is joined to `x`. -/
theorem insertCrossing_edge_last_zero :
    (D.insertCrossing x y ov hxy hface).edge (Fin.last D.numCrossings, 0) = liftDart x :=
  (insEdge_values D.edge_edge D.edge_ne hxy).1

/-- The dart `1` of the new crossing is joined to `y`. -/
theorem insertCrossing_edge_last_one :
    (D.insertCrossing x y ov hxy hface).edge (Fin.last D.numCrossings, 1) = liftDart y :=
  (insEdge_values D.edge_edge D.edge_ne hxy).2.1

/-- The dart `x` is joined to the dart `0` of the new crossing. -/
theorem insertCrossing_edge_left :
    (D.insertCrossing x y ov hxy hface).edge (liftDart x) = (Fin.last D.numCrossings, 0) :=
  (insEdge_values D.edge_edge D.edge_ne hxy).2.2.1

/-- The dart `y` is joined to the dart `1` of the new crossing. -/
theorem insertCrossing_edge_right :
    (D.insertCrossing x y ov hxy hface).edge (liftDart y) = (Fin.last D.numCrossings, 1) :=
  (insEdge_values D.edge_edge D.edge_ne hxy).2.2.2.1

/-- The dart `3` of the new crossing is joined to the former partner of `x`, or to the dart `2`
of the new crossing if `x` and `y` were partners. -/
theorem insertCrossing_edge_last_three :
    (D.insertCrossing x y ov hxy hface).edge (Fin.last D.numCrossings, 3) =
      if D.edge x = y then (Fin.last D.numCrossings, 2) else liftDart (D.edge x) :=
  (insEdge_values D.edge_edge D.edge_ne hxy).2.2.2.2.1

/-- The dart `2` of the new crossing is joined to the former partner of `y`, or to the dart `3`
of the new crossing if `x` and `y` were partners. -/
theorem insertCrossing_edge_last_two :
    (D.insertCrossing x y ov hxy hface).edge (Fin.last D.numCrossings, 2) =
      if D.edge y = x then (Fin.last D.numCrossings, 3) else liftDart (D.edge y) :=
  (insEdge_values D.edge_edge D.edge_ne hxy).2.2.2.2.2.1

/-- The arc of the new diagram at a dart of `D` other than `x` and `y`: it ends where it ended in
`D`, or at the dart `3` or `2` of the new crossing if it ended at `x` or at `y`. -/
theorem insertCrossing_edge_liftDart {d : D.Dart} (hdx : d ≠ x) (hdy : d ≠ y) :
    (D.insertCrossing x y ov hxy hface).edge (liftDart d) =
      if D.edge d = x then (Fin.last D.numCrossings, 3)
        else if D.edge d = y then (Fin.last D.numCrossings, 2) else liftDart (D.edge d) :=
  (insEdge_values D.edge_edge D.edge_ne hxy).2.2.2.2.2.2 d hdx hdy

/-- The darts of `D` keep their labels. -/
theorem insertCrossing_isOver_liftDart (d : D.Dart) :
    (D.insertCrossing x y ov hxy hface).isOver (liftDart d) = D.isOver d := by
  show Fin.lastCases (motive := fun _ => Bool) _ _ d.1.castSucc = _
  rw [Fin.lastCases_castSucc]
  rfl

/-- At the new crossing the strand through the darts `1` and `3` passes over exactly if `ov` is
true. -/
theorem insertCrossing_isOver_last (i : ZMod 4) :
    (D.insertCrossing x y ov hxy hface).isOver (Fin.last D.numCrossings, i) =
      (decide (i = 1 ∨ i = 3) == ov) := by
  show Fin.lastCases (motive := fun _ => Bool) _ _ (Fin.last D.numCrossings) = _
  rw [Fin.lastCases_last]

/-- The smoothing of the new crossing that is given by `ov` joins its darts `0` and `3`, and its
darts `2` and `1`. -/
theorem insertCrossing_smooth_last :
    (D.insertCrossing x y ov hxy hface).smooth (fun _ => ov) (Fin.last D.numCrossings, 0) =
        (Fin.last D.numCrossings, 3) ∧
      (D.insertCrossing x y ov hxy hface).smooth (fun _ => ov) (Fin.last D.numCrossings, 2) =
        (Fin.last D.numCrossings, 1) := by
  have h0 : (D.insertCrossing x y ov hxy hface).isOver (Fin.last D.numCrossings, 0) ≠ ov := by
    rw [insertCrossing_isOver_last]
    cases ov <;> decide
  have h2 : (D.insertCrossing x y ov hxy hface).isOver (Fin.last D.numCrossings, 2) ≠ ov := by
    rw [insertCrossing_isOver_last]
    cases ov <;> decide
  exact ⟨(if_neg h0).trans (Prod.ext rfl (show (0 : ZMod 4) - 1 = 3 by decide)),
    (if_neg h2).trans (Prod.ext rfl (show (2 : ZMod 4) - 1 = 1 by decide))⟩

/-- The smoothing of the new crossing has as many crossings as the diagram. -/
theorem insertCrossing_resolve_numCrossings :
    ((D.insertCrossing x y ov hxy hface).resolve (Fin.last D.numCrossings) ov).numCrossings =
      D.numCrossings :=
  Nat.add_sub_cancel D.numCrossings 1

/-- The dart of the new diagram from which a dart of the smoothing of the new crossing comes. -/
theorem insertCrossing_resolveDart_last
    (z : ((D.insertCrossing x y ov hxy hface).resolve (Fin.last D.numCrossings) ov).Dart) :
    (D.insertCrossing x y ov hxy hface).resolveDart (Fin.last D.numCrossings) ov z =
      liftDart (finCongr (D.insertCrossing_resolve_numCrossings x y ov hxy hface) z.1, z.2) :=
  Prod.ext (Fin.ext ((skip_val _ _).trans (if_pos z.1.2))) rfl

/-- **Smoothing the new crossing.**  The smoothing of the new crossing which joins its darts `0`
and `3`, and its darts `2` and `1`, gives back the diagram. -/
theorem insertCrossing_resolve_last :
    ((D.insertCrossing x y ov hxy hface).resolve (Fin.last D.numCrossings) ov).IsIsoVia D
      (finCongr (D.insertCrossing_resolve_numCrossings x y ov hxy hface)) fun _ => 0 := by
  obtain ⟨s0, s2⟩ := D.insertCrossing_smooth_last x y ov hxy hface
  have hR : (D.insertCrossing x y ov hxy hface).resolveEdge (Fin.last D.numCrossings) ov =
      insBase D.edge := by
    rw [resolveEdge_eq_detach, s0, s2]
    exact detach_detach_insEdge D.edge_edge D.edge_ne hxy
  refine ⟨?_, fun c i => ?_, fun c i => ?_⟩
  · show D.loops + (D.insertCrossing x y ov hxy hface).resolveLoops (Fin.last D.numCrossings) ov =
      D.loops
    have h1 : ¬ (D.insertCrossing x y ov hxy hface).edge (Fin.last D.numCrossings, 0) =
        (D.insertCrossing x y ov hxy hface).smooth (fun _ => ov) (Fin.last D.numCrossings, 0) := by
      rw [s0, insertCrossing_edge_last_zero]
      exact liftDart_ne_last x 3
    have h2 : ¬ (D.insertCrossing x y ov hxy hface).edge (Fin.last D.numCrossings, 2) =
        (D.insertCrossing x y ov hxy hface).smooth (fun _ => ov) (Fin.last D.numCrossings, 2) := by
      rw [s2]
      intro h
      have h' := congrArg (D.insertCrossing x y ov hxy hface).edge h
      rw [PD.edge_edge, insertCrossing_edge_last_one] at h'
      exact liftDart_ne_last y 2 h'.symm
    have h3 : ¬ (((D.insertCrossing x y ov hxy hface).edge (Fin.last D.numCrossings, 0)).1 =
        Fin.last D.numCrossings ∧
        ((D.insertCrossing x y ov hxy hface).edge ((D.insertCrossing x y ov hxy hface).smooth
          (fun _ => ov) (Fin.last D.numCrossings, 0))).1 = Fin.last D.numCrossings ∧
        (D.insertCrossing x y ov hxy hface).edge (Fin.last D.numCrossings, 0) ≠
          (D.insertCrossing x y ov hxy hface).smooth (fun _ => ov)
            (Fin.last D.numCrossings, 0)) := by
      rw [insertCrossing_edge_last_zero]
      exact fun h => liftDart_fst_ne_last x h.1
    unfold resolveLoops
    rw [if_neg h1, if_neg h2, if_neg h3]
    rfl
  · apply liftDart_injective
    have e1 := D.insertCrossing_resolveDart_last x y ov hxy hface
      (((D.insertCrossing x y ov hxy hface).resolve (Fin.last D.numCrossings) ov).edge (c, i))
    have e2 := D.insertCrossing_resolveDart_last x y ov hxy hface (c, i)
    rw [resolveDart_edge, hR, e2, insBase_liftDart] at e1
    rw [add_zero, add_zero]
    exact e1
  · have e2 := D.insertCrossing_resolveDart_last x y ov hxy hface (c, i)
    rw [add_zero]
    show D.isOver _ = (D.insertCrossing x y ov hxy hface).isOver
      ((D.insertCrossing x y ov hxy hface).resolveDart (Fin.last D.numCrossings) ov (c, i))
    rw [e2, insertCrossing_isOver_liftDart]

end PD

end Diagram
