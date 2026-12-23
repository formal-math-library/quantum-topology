/-
Crossings whose merging depends on other crossings.
-/
import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# Dependence of crossings

At a state of a diagram a crossing meets one circle or two, and the smoothing of another crossing
may decide which.  Two crossings so related are parallel merges or interleaved splits on a square
of the cube of smoothings.  Through the Tait graph of a checkerboard colouring, whether a crossing
meets one circle is monotone in the crossings at which a state differs from the checkerboard
state, so that the states in which it merges are connected by changes at other crossings.

## Main definitions

* `Diagram.PD.IsSelfMeet D s c`: the crossing `c` meets one circle of the state `s`.
* `Diagram.PD.toggle s c`: the state `s` with the smoothing at `c` changed.
* `Diagram.PD.Varies D c`: the crossing is neither always a merge nor always a split.
* `Diagram.PD.Dependent D c g`: changing `g` changes whether `c` meets one circle.

## Main results

* `Diagram.PD.isSelfMeet_toggle_self`: a change at a crossing exchanges one circle and two.
* `Diagram.PD.Dependent.symm`: dependence is symmetric.
* `Diagram.PD.Dependent.exists_square`: parallel merges or interleaved splits.
* `Diagram.PD.isSelfMeet_mono`: monotonicity from the checkerboard state.
* `Diagram.PD.eqvGen_toggle`: states in which a crossing behaves alike are connected.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The crossing `c` meets one circle of the state. -/
def IsSelfMeet (D : PD) (s : D.State) (c : D.Crossing) : Prop :=
  D.dartCircle s (c, 0) = D.dartCircle s (c, 2)

/-- A state with the smoothing at one crossing changed. -/
def toggle (s : D.State) (c : D.Crossing) : D.State :=
  Function.update s c (!s c)

/-- The changed crossing. -/
theorem toggle_self (s : D.State) (c : D.Crossing) : toggle s c c = !s c :=
  Function.update_self ..

/-- The other crossings. -/
theorem toggle_of_ne (s : D.State) {c k : D.Crossing} (h : k ≠ c) : toggle s c k = s k :=
  Function.update_of_ne h ..

/-- Changing twice changes nothing. -/
theorem toggle_toggle (s : D.State) (c : D.Crossing) : toggle (toggle s c) c = s := by
  unfold toggle
  rw [Function.update_self, Function.update_idem, Bool.not_not, Function.update_eq_self]

/-- Changes at two crossings commute. -/
theorem toggle_comm (s : D.State) (c g : D.Crossing) :
    toggle (toggle s c) g = toggle (toggle s g) c := by
  rcases eq_or_ne c g with rfl | h
  · rfl
  · show Function.update (toggle s c) g (!toggle s c g) =
      Function.update (toggle s g) c (!toggle s g c)
    rw [toggle_of_ne s h.symm, toggle_of_ne s h]
    exact Function.update_comm h _ _ _

/-- A change at a crossing from the `0`-smoothing. -/
theorem toggle_of_false {s : D.State} {c : D.Crossing} (h : s c = false) :
    toggle s c = Function.update s c true := by
  rw [toggle, h, Bool.not_false]

/-- The two sides of a change, the lower one first. -/
theorem exists_toggle_lower (s : D.State) (c : D.Crossing) :
    (s c = false ∧ toggle s c = Function.update s c true) ∨
      toggle s c c = false ∧ s = Function.update (toggle s c) c true := by
  rcases hs : s c with _ | _
  · exact Or.inl ⟨rfl, toggle_of_false hs⟩
  · have h : toggle s c c = false := by rw [toggle_self, hs, Bool.not_true]
    refine Or.inr ⟨h, ?_⟩
    rw [← toggle_of_false h, toggle_toggle]

/-- **A change at a crossing exchanges one circle and two.** -/
theorem isSelfMeet_toggle_self (s : D.State) (c : D.Crossing) :
    D.IsSelfMeet (toggle s c) c ↔ ¬ D.IsSelfMeet s c := by
  have key : ∀ a : D.State, a c = false →
      (D.IsSelfMeet (Function.update a c true) c ↔ ¬ D.IsSelfMeet a c) := fun a ha => by
    rcases D.isPlanar.circleOf_merge_or_split a c ha with ⟨h, h', -⟩ | ⟨h, h', -⟩
    · exact iff_of_true h' h
    · exact iff_of_false h' (not_not.2 h)
  rcases exists_toggle_lower s c with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e]
    exact key s h
  · conv_rhs => rw [e]
    rw [key _ h, not_not]

/-- **A change merges the two circles at a crossing.** -/
theorem dartCircle_toggle_eq_iff {s : D.State} {c : D.Crossing} (h : ¬ D.IsSelfMeet s c)
    (u v : D.Dart) :
    D.dartCircle (toggle s c) u = D.dartCircle (toggle s c) v ↔
      D.dartCircle s u = D.dartCircle s v ∨
        ((D.dartCircle s u = D.dartCircle s (c, 0) ∨ D.dartCircle s u = D.dartCircle s (c, 2)) ∧
          (D.dartCircle s v = D.dartCircle s (c, 0) ∨
            D.dartCircle s v = D.dartCircle s (c, 2))) := by
  have key : ∀ a b : D.State, a c = false → b = Function.update a c true →
      (¬ D.IsSelfMeet a c → (D.dartCircle b u = D.dartCircle b v ↔
        D.dartCircle a u = D.dartCircle a v ∨
          ((D.dartCircle a u = D.dartCircle a (c, 0) ∨
              D.dartCircle a u = D.dartCircle a (c, 2)) ∧
            (D.dartCircle a v = D.dartCircle a (c, 0) ∨
              D.dartCircle a v = D.dartCircle a (c, 2))))) ∧
      (¬ D.IsSelfMeet b c → (D.dartCircle a u = D.dartCircle a v ↔
        D.dartCircle b u = D.dartCircle b v ∨
          ((D.dartCircle b u = D.dartCircle b (c, 0) ∨
              D.dartCircle b u = D.dartCircle b (c, 2)) ∧
            (D.dartCircle b v = D.dartCircle b (c, 0) ∨
              D.dartCircle b v = D.dartCircle b (c, 2))))) := by
    rintro a b ha rfl
    rcases D.isPlanar.circleOf_merge_or_split a c ha with ⟨-, h', h''⟩ | ⟨h', -, h''⟩
    · exact ⟨fun _ => h'' (D.edgeOf u) (D.edgeOf v), fun hb => absurd h' hb⟩
    · exact ⟨fun hb => absurd h' hb, fun _ => h'' (D.edgeOf u) (D.edgeOf v)⟩
  rcases exists_toggle_lower s c with ⟨h0, e⟩ | ⟨h0, e⟩
  exacts [(key _ _ h0 e).1 h, (key _ _ h0 e).2 h]

/-- A change at a crossing changes the number of circles by one. -/
theorem card_circle_toggle (s : D.State) (c : D.Crossing) :
    (D.IsSelfMeet s c ∧
        Fintype.card (D.Circle (toggle s c)) = Fintype.card (D.Circle s) + 1) ∨
      (¬ D.IsSelfMeet s c ∧
        Fintype.card (D.Circle (toggle s c)) + 1 = Fintype.card (D.Circle s)) := by
  rcases exists_toggle_lower s c with ⟨h0, e⟩ | ⟨h0, e⟩
  · rw [e]
    rcases KhovanovB.PlanarCube.card_circle_update D.isPlanar s c h0 with ⟨h, hc⟩ | ⟨h, hc⟩
    exacts [Or.inr ⟨h, hc⟩, Or.inl ⟨h, hc⟩]
  · have h1 := isSelfMeet_toggle_self s c
    rcases KhovanovB.PlanarCube.card_circle_update D.isPlanar _ c h0 with ⟨h, hc⟩ | ⟨h, hc⟩
    · rw [← e] at hc
      exact Or.inl ⟨by_contra fun hn => h (h1.2 hn), hc.symm⟩
    · rw [← e] at hc
      exact Or.inr ⟨h1.1 h, hc.symm⟩

/-! ### Dependence -/

/-- The crossing is neither always a merge nor always a split. -/
def Varies (D : PD) (c : D.Crossing) : Prop :=
  ∃ s t : D.State, s c = t c ∧ D.IsSelfMeet s c ∧ ¬ D.IsSelfMeet t c

/-- Changing `g` changes in some state whether `c` meets one circle. -/
def Dependent (D : PD) (c g : D.Crossing) : Prop :=
  c ≠ g ∧ ∃ s : D.State, ¬ (D.IsSelfMeet (toggle s g) c ↔ D.IsSelfMeet s c)

/-- Around a square, one crossing changes the behaviour of the other exactly when the other
changes the behaviour of the one: count the circles. -/
theorem isSelfMeet_square (s : D.State) (c g : D.Crossing) :
    (D.IsSelfMeet (toggle s g) c ↔ D.IsSelfMeet s c) ↔
      (D.IsSelfMeet (toggle s c) g ↔ D.IsSelfMeet s g) := by
  have a := card_circle_toggle s c
  have b := card_circle_toggle s g
  have p := card_circle_toggle (toggle s g) c
  have q := card_circle_toggle (toggle s c) g
  rw [toggle_comm s c g] at q
  rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    first
      | omega
      | simp [a, b, p, q]

/-- **Dependence is symmetric.** -/
theorem Dependent.symm {c g : D.Crossing} (h : D.Dependent c g) : D.Dependent g c := by
  obtain ⟨hne, s, hs⟩ := h
  exact ⟨hne.symm, s, mt (isSelfMeet_square s c g).2 hs⟩

/-- A dependent crossing varies. -/
theorem Dependent.varies {c g : D.Crossing} (h : D.Dependent c g) : D.Varies c := by
  obtain ⟨hne, s, hs⟩ := h
  by_cases h0 : D.IsSelfMeet s c
  · exact ⟨s, toggle s g, (toggle_of_ne s hne).symm, h0, fun h1 => hs (iff_of_true h1 h0)⟩
  · exact ⟨toggle s g, s, toggle_of_ne s hne, by_contra fun h1 => hs (iff_of_false h1 h0), h0⟩

/-- **Dependent crossings are parallel merges or interleaved splits**: at some state with both
`0`-smoothings either both merge and after each the other splits, or both split and after each
the other merges. -/
theorem Dependent.exists_square {c g : D.Crossing} (h : D.Dependent c g) :
    ∃ s : D.State, s c = false ∧ s g = false ∧
      (D.IsSelfMeet s c ↔ D.IsSelfMeet s g) ∧
      (D.IsSelfMeet (toggle s g) c ↔ ¬ D.IsSelfMeet s c) ∧
      (D.IsSelfMeet (toggle s c) g ↔ ¬ D.IsSelfMeet s g) := by
  obtain ⟨hne, s, hs⟩ := h
  -- move the state to the corner with both `0`-smoothings
  obtain ⟨s, hsc, hsg, hs⟩ : ∃ s : D.State, s c = false ∧ s g = false ∧
      ¬ (D.IsSelfMeet (toggle s g) c ↔ D.IsSelfMeet s c) := by
    obtain ⟨s, hsc, hs⟩ : ∃ s : D.State, s c = false ∧
        ¬ (D.IsSelfMeet (toggle s g) c ↔ D.IsSelfMeet s c) := by
      rcases hc : s c with _ | _
      · exact ⟨s, hc, hs⟩
      · refine ⟨toggle s c, by rw [toggle_self, hc, Bool.not_true], ?_⟩
        rw [toggle_comm, isSelfMeet_toggle_self, isSelfMeet_toggle_self, not_iff_not]
        exact hs
    rcases hg : s g with _ | _
    · exact ⟨s, hsc, hg, hs⟩
    · refine ⟨toggle s g, by rw [toggle_of_ne s hne, hsc],
        by rw [toggle_self, hg, Bool.not_true],
        ?_⟩
      rw [toggle_toggle]
      exact fun h => hs h.symm
  refine ⟨s, hsc, hsg, ?_, ?_, ?_⟩
  · have a := card_circle_toggle s c
    have b := card_circle_toggle s g
    have p := card_circle_toggle (toggle s g) c
    have q := card_circle_toggle (toggle s c) g
    rw [toggle_comm s c g] at q
    rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases q with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
      first
        | exact iff_of_true a b
        | exact iff_of_false a b
        | exact absurd (iff_of_true p a) hs
        | exact absurd (iff_of_false p a) hs
        | omega
  · tauto
  · have hh := mt (isSelfMeet_square s c g).2 hs
    tauto

/-! ### Monotonicity on the Tait graph -/

section Checker

open StateCircles

variable {χ : D.Dart → Bool}

/-- The checkerboard smoothing after the complementary one passes to the opposite dart. -/
theorem smooth_smooth_compState (σ : D.State) (d : D.Dart) :
    D.smooth σ (D.smooth (D.compState σ) d) = D.opp d := by
  have hA : ∀ (s : D.State) (v : Bool) (x : D.Dart), s x.1 = v →
      D.smooth s x = D.smooth (fun _ => v) x := fun s v x hx => by
    unfold smooth
    rw [hx]
  rcases hv : σ d.1 with _ | _
  · rw [hA (D.compState σ) true d (by simp [compState, hv]),
      hA σ false _ (by rw [D.smooth_fst]; exact hv), smooth_false_smooth_true]
  · rw [hA (D.compState σ) false d (by simp [compState, hv]),
      hA σ true _ (by rw [D.smooth_fst]; exact hv)]
    refine (D.smooth_involutive fun _ => false).injective (?_ : _ = _)
    rw [smooth_false_smooth_true]
    obtain ⟨c, i⟩ := d
    have key : ∀ (b : Bool) (i : ZMod 4),
        (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1) + 2 =
          if (decide (i + 2 = 1 ∨ i + 2 = 3) == b) = false then i + 2 + 1 else i + 2 - 1 := by
      decide
    show D.opp (D.smooth (fun _ => false) (c, i)) = D.smooth (fun _ => false) (D.opp (c, i))
    rw [show D.opp (c, i) = (c, i + 2) from rfl, smooth_apply, smooth_apply]
    exact Prod.ext rfl (key _ i)

/-- **One circle on the Tait graph.**  For a crossing outside `T`, the state that differs from the
checkerboard state at `T` meets it in one circle exactly when the ends of its edge are connected
by `T`. -/
theorem isSelfMeet_checkerFlip_iff (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {T : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ T) :
    D.IsSelfMeet (D.checkerFlip χ T) c ↔
      graphSetoid D.edge (D.smooth (D.compState (D.checkerState χ))) (D.smooth (D.checkerState χ))
        (Prod.fst : D.Dart → D.Crossing) T (Quotient.mk'' (c, 0))
        (Quotient.mk'' (D.smooth (D.compState (D.checkerState χ)) (c, 0))) := by
  set σ := D.checkerState χ
  have hP := D.isSmoothingPair_not σ
  have hσ : D.checkerFlip χ T c = σ c := by simp [checkerFlip, σ, hc]
  have hone : D.IsSelfMeet (D.checkerFlip χ T) c ↔
      StateCircles.circleSetoid D.edge (statePairing (D.smooth (D.compState σ)) (D.smooth σ)
        (Prod.fst : D.Dart → D.Crossing) T) (c, 0) (D.smooth (D.compState σ) (c, 0)) := by
    rw [← D.smooth_checkerFlip χ T]
    have he : D.dartCircle (D.checkerFlip χ T) (D.smooth (D.compState σ) (c, 0)) =
        D.dartCircle (D.checkerFlip χ T) (c, 2) := by
      rw [← D.dartCircle_smooth _ (D.smooth (D.compState σ) (c, 0))]
      have : D.smooth (D.checkerFlip χ T) (D.smooth (D.compState σ) (c, 0)) =
          D.smooth σ (D.smooth (D.compState σ) (c, 0)) := by
        show (if _ = _ then _ else _) = (if _ = _ then _ else _)
        rw [show (D.smooth (D.compState σ) (c, 0)).1 = c from D.smooth_fst _ _, hσ]
      rw [this, smooth_smooth_compState]
      rfl
    unfold IsSelfMeet
    rw [← he]
    exact D.dartCircle_eq_iff_circleSetoid _ _ _
  rw [hone]
  refine ⟨graphSetoid_mk_of_circleSetoid T, fun hG => by_contra fun hn => ?_⟩
  have hsw := (hP.switch hc (d := (c, 0)) rfl).2.2 hn
  rw [← D.smooth_checkerFlip χ T, ← D.smooth_checkerFlip χ (insert c T)] at hsw
  have e1 := numCircles_checkerFlip h1 h2 T
  have e2 := numCircles_checkerFlip h1 h2 (insert c T)
  have e3 : StateCircles.numComponentsB D.edge (D.smooth (D.compState σ)) (D.smooth σ)
      (Prod.fst : D.Dart → D.Crossing) (insert c T) =
      StateCircles.numComponentsB D.edge (D.smooth (D.compState σ)) (D.smooth σ)
        (Prod.fst : D.Dart → D.Crossing) T := by
    unfold StateCircles.numComponentsB
    rw [hP.graphSetoid_insert T (d := (c, 0)) rfl]
    exact Setoid.card_quotient_sup_ofPair_of_rel _ hG
  change _ = _ + 2 * (StateCircles.numComponentsB D.edge (D.smooth (D.compState σ)) (D.smooth σ)
    (Prod.fst : D.Dart → D.Crossing) (insert c T) + D.loops) at e2
  change _ = _ + 2 * (StateCircles.numComponentsB D.edge (D.smooth (D.compState σ)) (D.smooth σ)
    (Prod.fst : D.Dart → D.Crossing) T + D.loops) at e1
  rw [D.numCircles_eq, D.numCircles_eq] at e1 e2
  rw [e3, Finset.card_insert_of_notMem hc] at e2
  omega

/-- **Monotonicity.**  Between states with the checkerboard smoothing at `c`, one circle at `c`
persists when more crossings differ from the checkerboard state. -/
theorem isSelfMeet_mono (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {s t : D.State} {c : D.Crossing}
    (hs : s c = D.checkerState χ c) (ht : t c = D.checkerState χ c)
    (hst : ∀ k, s k ≠ D.checkerState χ k → t k ≠ D.checkerState χ k)
    (h : D.IsSelfMeet s c) : D.IsSelfMeet t c := by
  obtain ⟨T, rfl⟩ := (D.checkerEquiv χ).symm.surjective s
  obtain ⟨U, rfl⟩ := (D.checkerEquiv χ).symm.surjective t
  have hv : ∀ (V : Finset D.Crossing) k,
      (D.checkerEquiv χ).symm V k ≠ D.checkerState χ k ↔ k ∈ V := fun V k => by
    show D.checkerFlip χ V k ≠ _ ↔ _
    by_cases hk : k ∈ V <;> simp [checkerFlip, hk]
  have hT : c ∉ T := fun hc => (hv T c).2 hc hs
  have hU : c ∉ U := fun hc => (hv U c).2 hc ht
  refine (isSelfMeet_checkerFlip_iff h1 h2 hU).2 ?_
  refine Setoid.eqvGen_mono ?_ ((isSelfMeet_checkerFlip_iff h1 h2 hT).1 h)
  rintro p q ⟨d, hd, hp, hq⟩
  exact ⟨d, (hv U _).1 (hst _ ((hv T _).2 hd)), hp, hq⟩

/-- A crossing that varies meets two circles of the checkerboard state. -/
theorem Varies.not_isSelfMeet_checkerState (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {c : D.Crossing} (h : D.Varies c) :
    ¬ D.IsSelfMeet (D.checkerState χ) c := fun h0 => by
  obtain ⟨s, t, hst, hs, ht⟩ := h
  have all : ∀ u : D.State, u c = D.checkerState χ c → D.IsSelfMeet u c := fun u hu =>
    isSelfMeet_mono h1 h2 rfl hu (fun k hk => absurd rfl hk) h0
  by_cases hv : t c = D.checkerState χ c
  · exact ht (all t hv)
  · refine (isSelfMeet_toggle_self s c).1 (all _ ?_) hs
    rw [toggle_self, hst]
    revert hv
    cases t c <;> cases D.checkerState χ c <;> simp

end Checker

/-! ### Paths of states -/

/-- A step between states changes one crossing other than `c` and keeps the behaviour of `c`. -/
def ToggleStep (D : PD) (c : D.Crossing) (a b : D.State) : Prop :=
  ∃ g, g ≠ c ∧ b = toggle a g ∧ (D.IsSelfMeet a c ↔ D.IsSelfMeet b c)

/-- States are joined by steps when every state between them behaves alike at `c`. -/
theorem eqvGen_toggleStep_of_between {c : D.Crossing} {s w : D.State} (hw : w c = s c)
    (h : ∀ a : D.State, (∀ k, a k = s k ∨ a k = w k) →
      (D.IsSelfMeet a c ↔ D.IsSelfMeet s c)) :
    Relation.EqvGen (D.ToggleStep c) s w := by
  suffices key : ∀ (n : ℕ) (a : D.State), (∀ k, a k = s k ∨ a k = w k) →
      (Finset.univ.filter fun k => a k ≠ w k).card = n →
        Relation.EqvGen (D.ToggleStep c) a w from
    key _ s (fun k => Or.inl rfl) rfl
  intro n
  induction n with
  | zero =>
    intro a _ h0
    have : a = w := funext fun k => by_contra fun hk =>
      Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h0) k
        (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
    rw [this]
    exact Relation.EqvGen.refl _
  | succ n ih =>
    intro a ha hn
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (by rw [hn]; exact Nat.succ_pos n)
    have hgw : a g ≠ w g := (Finset.mem_filter.1 hg).2
    have hgw' : toggle a g g = w g := by
      rw [toggle_self]
      revert hgw
      cases a g <;> cases w g <;> simp
    have hb : ∀ k, toggle a g k = s k ∨ toggle a g k = w k := fun k => by
      rcases eq_or_ne k g with rfl | hk
      · exact Or.inr hgw'
      · rw [toggle_of_ne a hk]
        exact ha k
    have hgc : g ≠ c := fun e => by
      subst e
      rcases ha g with e | e
      · exact hgw (e.trans hw.symm)
      · exact hgw e
    refine (Relation.EqvGen.rel a (toggle a g) ⟨g, hgc, rfl,
      (h a ha).trans (h _ hb).symm⟩).trans
      _ _ _ (ih _ hb ?_)
    have hset : (Finset.univ.filter fun k => toggle a g k ≠ w k) =
        (Finset.univ.filter fun k => a k ≠ w k).erase g := by
      ext k
      rcases eq_or_ne k g with rfl | hk
      · simp [hgw']
      · simp [toggle_of_ne a hk, hk]
    rw [hset, Finset.card_erase_of_mem hg, hn, Nat.add_sub_cancel]

/-- **States in which a crossing behaves alike are connected** by changes at other crossings
that keep this behaviour: along the checkerboard state or its complement. -/
theorem eqvGen_toggle {c : D.Crossing} {s t : D.State} (hst : s c = t c)
    (h : D.IsSelfMeet s c ↔ D.IsSelfMeet t c) : Relation.EqvGen (D.ToggleStep c) s t := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  have core : ∀ u v : D.State, u c = D.checkerState χ c → v c = D.checkerState χ c →
      (D.IsSelfMeet u c ↔ D.IsSelfMeet v c) → Relation.EqvGen (D.ToggleStep c) u v := by
    intro u v hu hv huv
    by_cases hs : D.IsSelfMeet u c
    · let w : D.State := Function.update (D.compState (D.checkerState χ)) c (D.checkerState χ c)
      have hwc : w c = D.checkerState χ c := Function.update_self ..
      have hbetween : ∀ x : D.State, x c = D.checkerState χ c → D.IsSelfMeet x c →
          Relation.EqvGen (D.ToggleStep c) x w := fun x hx hxc => by
        refine eqvGen_toggleStep_of_between (hwc.trans hx.symm) fun a ha => iff_of_true ?_ hxc
        refine isSelfMeet_mono h1 h2 hx ?_ (fun k hk => ?_) hxc
        · rcases ha c with e | e <;> rw [e]
          exacts [hx, hwc]
        · have hkc : k ≠ c := fun e => hk (e ▸ hx)
          rcases ha k with e | e <;> rw [e]
          · exact hk
          · simp [w, Function.update_of_ne hkc, compState]
      exact (hbetween u hu hs).trans _ _ _ (Relation.EqvGen.symm _ _ (hbetween v hv (huv.1 hs)))
    · have hbetween : ∀ x : D.State, x c = D.checkerState χ c → ¬ D.IsSelfMeet x c →
          Relation.EqvGen (D.ToggleStep c) x (D.checkerState χ) := fun x hx hxc => by
        refine eqvGen_toggleStep_of_between hx.symm fun a ha => iff_of_false (fun hac => hxc ?_) hxc
        refine isSelfMeet_mono h1 h2 ?_ hx (fun k hk => ?_) hac
        · rcases ha c with e | e <;> rw [e]
          exact hx
        · rcases ha k with e | e
          · rwa [← e]
          · exact absurd e hk
      exact (hbetween u hu hs).trans _ _ _
        (Relation.EqvGen.symm _ _ (hbetween v hv fun hv' => hs (huv.2 hv')))
  by_cases hv : s c = D.checkerState χ c
  · exact core s t hv (hst ▸ hv) h
  have hv' : ∀ u : D.State, u c = s c → toggle u c c = D.checkerState χ c := fun u hu => by
    rw [toggle_self, hu]
    revert hv
    cases s c <;> cases D.checkerState χ c <;> simp
  have hmap : ∀ {a b : D.State}, Relation.EqvGen (D.ToggleStep c) a b →
      Relation.EqvGen (D.ToggleStep c) (toggle a c) (toggle b c) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨g, hg, rfl, hiff⟩ := hab
      refine Relation.EqvGen.rel _ _ ⟨g, hg, toggle_comm a g c, ?_⟩
      rw [isSelfMeet_toggle_self, isSelfMeet_toggle_self, hiff]
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b e _ _ ih ih' => exact ih.trans _ _ _ ih'
  have := hmap (core (toggle s c) (toggle t c) (hv' s rfl) (hv' t hst.symm)
    (by rw [isSelfMeet_toggle_self, isSelfMeet_toggle_self, h]))
  rwa [toggle_toggle, toggle_toggle] at this

end PD

end Diagram
