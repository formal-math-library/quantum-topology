/-
The components of a code, counted on a course.
-/
import Canon.Lemmas.Checks.CodeMoves.Courses
import Canon.Lemmas.Checks.CodeMoves.RingCode

/-!
# Components and courses

The components of a code with crossings are the circles of a course that carry a dart.  In a code
with a ring around a face the ring is one component, and the others are those of the code without
the ring.

## Main results

* `Checks.CodeMoves.numComponents_eq_card`: the number of components, counted on a course.
* `Checks.CodeMoves.loops_eq_card`: the free circles of a course with as many circles as there are
  components.
* `Checks.CodeMoves.IsRing.exists_comp_iff`: the ring is a component.
* `Checks.CodeMoves.IsRing.isCourse`: the course without the ring.
* `Checks.CodeMoves.IsRing.numComponents_eq`: a ring adds one component.
-/

open Set Diagram Diagram.PD

noncomputable section

namespace Checks.CodeMoves

section Course

variable {k : ℕ} {P : PD} {o : P.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- The two ends of an arc are on one circle. -/
theorem comp_edge (h : IsCourse o comp par) (d : P.Dart) : comp (P.edge d) = comp d := by
  cases hd : o.out d
  · obtain ⟨δ, -, hs, -⟩ := h.step (P.edge d) (by rw [o.out_edge, hd]; rfl)
    rw [P.edge_edge] at hs
    exact hs.1.symm
  · obtain ⟨δ, -, hs, -⟩ := h.step d hd
    exact hs.1

/-- Two darts are on one component of the code exactly if they are on one circle. -/
theorem rel_iff_comp_eq (h : IsCourse o comp par) (d e : P.Dart) :
    StateCircles.circleSetoid P.edge P.opp d e ↔ comp d = comp e := by
  refine ⟨fun hr => ?_, fun hde => ?_⟩
  · have hle : StateCircles.circleSetoid P.edge P.opp ≤ Setoid.ker comp :=
      StateCircles.circleSetoid_le (fun x => (comp_edge h x).symm) fun x => (h.opp x).1.symm
    exact hle hr
  · have hstrand : ∀ x y : P.Dart, y = x ∨ y = P.opp x →
        StateCircles.circleSetoid P.edge P.opp x y := by
      rintro x y (rfl | rfl)
      · exact Setoid.refl' _ _
      · exact StateCircles.circleSetoid_right _ _ _
    obtain ⟨d₁, hd, hd'⟩ := IsCourse.exists_out o d
    obtain ⟨e₁, he, he'⟩ := IsCourse.exists_out o e
    obtain ⟨-, -, -, -, -, hcov⟩ := h.exists_lift hd
    obtain ⟨n, -, hn⟩ := hcov e₁ he (by rw [(h.place_eq he').1, (h.place_eq hd').1, hde])
    have key : ∀ n : ℕ, StateCircles.circleSetoid P.edge P.opp d₁
        ((P.oppPerm * P.edgePerm)^[n] d₁) := fun n => by
      induction n with
      | zero => exact Setoid.refl' _ _
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact Setoid.trans' _ ih (Setoid.trans' _ (StateCircles.circleSetoid_left _ _ _)
          (StateCircles.circleSetoid_right _ _ _))
    have h1 := key n
    rw [hn] at h1
    exact Setoid.trans' _ (hstrand d d₁ hd')
      (Setoid.trans' _ h1 (Setoid.symm' _ (hstrand e e₁ he')))

/-- **The components of a code** are the circles of a course that carry a dart, and the components
without crossings. -/
theorem numComponents_eq_card (h : IsCourse o comp par) :
    P.numComponentsB = Nat.card {i : Fin k // ∃ d, comp d = i} + P.loops := by
  rw [P.numComponents_eq]
  congr 1
  let f : Quotient (StateCircles.circleSetoid P.edge P.opp) → {i : Fin k // ∃ d, comp d = i} :=
    Quotient.lift (fun d => ⟨comp d, d, rfl⟩) fun d e hr =>
      Subtype.ext ((rel_iff_comp_eq h d e).1 hr)
  refine Nat.card_eq_of_bijective f ⟨fun x y hxy => ?_, ?_⟩
  · induction x using Quotient.inductionOn with
    | h d =>
      induction y using Quotient.inductionOn with
      | h e => exact Quotient.sound ((rel_iff_comp_eq h d e).2 (congrArg Subtype.val hxy))
  · rintro ⟨_, d, rfl⟩
    exact ⟨Quotient.mk _ d, rfl⟩

/-- On a course with as many circles as the code has components, the free circles are as many as
the components without crossings. -/
theorem loops_eq_card (h : IsCourse o comp par) (hk : P.numComponentsB = k) :
    P.loops = Nat.card {i : Fin k // ∀ d, comp d ≠ i} := by
  classical
  have h1 := numComponents_eq_card h
  have e : {i : Fin k // ∀ d, comp d ≠ i} = {i : Fin k // ¬ ∃ d, comp d = i} := by
    congr 1
    funext i
    exact propext not_exists.symm
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card] at h1
  omega

end Course

namespace IsRing

variable {n k : ℕ} [NeZero n] {Y Z : PD} {a : ZMod n → Y.Dart} {u : Y.Crossing → Z.Crossing}
  {w : ZMod n × Bool → Z.Crossing} {o : Z.Orientation} {comp : Z.Dart → Fin k} {par : Z.Dart → ℝ}

/-- **The ring is a component**: one circle of a course carries exactly the darts `1` and `3` of
the crossings of the ring. -/
theorem exists_comp_iff (hr : IsRing a u w) (h : IsCourse o comp par) :
    ∃ i₀, ∀ d, comp d = i₀ ↔ ∃ l, d = (w l, 1) ∨ d = (w l, 3) := by
  have h13 : ∀ l, comp (w l, 3) = comp (w l, 1) := fun l => (h.opp (w l, 1)).1
  have hnext : ∀ l, comp (w (next l), 1) = comp (w l, 1) := fun l => by
    rw [← hr.edge_ring l, comp_edge h, h13]
  have hfalse : ∀ j : ZMod n, comp (w (j, false), 1) = comp (w (j, true), 1) := fun j =>
    (hnext (j, false)).symm
  have htrue : ∀ j : ZMod n, comp (w (j + 1, true), 1) = comp (w (j, true), 1) := fun j => by
    have := hnext (j + 1, true)
    rw [← this, ← hfalse]
    simp [next]
  have hnat : ∀ m : ℕ, comp (w ((m : ZMod n), true), 1) = comp (w (0, true), 1) := fun m => by
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih => rw [Nat.cast_succ, htrue, ih]
  have hall : ∀ l, comp (w l, 1) = comp (w (0, true), 1) := by
    have ht : ∀ j : ZMod n, comp (w (j, true), 1) = comp (w (0, true), 1) := fun j => by
      rw [← ZMod.natCast_zmod_val j]
      exact hnat _
    rintro ⟨j, _ | _⟩
    · rw [hfalse, ht]
    · exact ht j
  refine ⟨comp (w (0, true), 1), fun d => ⟨fun hd => ?_, ?_⟩⟩
  · have hle : StateCircles.circleSetoid Z.edge Z.opp ≤
        Setoid.ker fun d : Z.Dart => ∃ l, d = (w l, 1) ∨ d = (w l, 3) := by
      have he : ∀ d : Z.Dart, (∃ l, d = (w l, 1) ∨ d = (w l, 3)) →
          ∃ l, Z.edge d = (w l, 1) ∨ Z.edge d = (w l, 3) := by
        rintro _ ⟨l, rfl | rfl⟩
        · refine ⟨next.symm l, Or.inr ?_⟩
          have := hr.edge_ring (next.symm l)
          rw [Equiv.apply_symm_apply] at this
          rw [← this, Z.edge_edge]
        · exact ⟨next l, Or.inl (hr.edge_ring l)⟩
      have ho : ∀ d : Z.Dart, (∃ l, d = (w l, 1) ∨ d = (w l, 3)) →
          ∃ l, Z.opp d = (w l, 1) ∨ Z.opp d = (w l, 3) := by
        rintro _ ⟨l, rfl | rfl⟩
        · exact ⟨l, Or.inr rfl⟩
        · exact ⟨l, Or.inl rfl⟩
      exact StateCircles.circleSetoid_le
        (fun d => propext ⟨he d, fun hd => by have := he _ hd; rwa [Z.edge_edge] at this⟩)
        (fun d => propext ⟨ho d, fun hd => by have := ho _ hd; rwa [Z.opp_opp] at this⟩)
    have := hle ((rel_iff_comp_eq h _ _).2 hd.symm)
    exact this.mp ⟨_, Or.inl rfl⟩
  · rintro ⟨l, rfl | rfl⟩
    · exact hall l
    · rw [h13, hall]

omit [NeZero n] in
/-- A dart of the code with the ring is one of the first code, or at the ring. -/
theorem dart_cases (hr : IsRing a u w) (d : Z.Dart) :
    (∃ e : Y.Dart, (u e.1, e.2) = d) ∨ ∃ l i, d = (w l, i) := by
  obtain ⟨c | l, hc⟩ := hr.bijective.2 d.1
  · exact Or.inl ⟨(c, d.2), Prod.ext hc rfl⟩
  · exact Or.inr ⟨l, d.2, Prod.ext hc.symm rfl⟩

/-- A course of the code with the ring restricts to one of the first code. -/
theorem isCourse (hr : IsRing a u w) (h : IsCourse o comp par) {oY : Y.Orientation}
    (hout : ∀ d : Y.Dart, o.out (u d.1, d.2) = oY.out d) :
    IsCourse oY (fun d => comp (u d.1, d.2)) fun d => par (u d.1, d.2) := by
  classical
  have hcs : ∀ c, c ∈ (Set.toFinite (range w)).toFinset.toList ↔ ∃ l, w l = c := by simp
  refine isCourse_of_exits (g := fun d => (u d.1, d.2)) h (fun d e hde => ?_) (fun _ => rfl) hout
    (fun d hd => ?_) fun d _ => hr.exits _ hcs d
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hde
    exact Prod.ext (Sum.inl.inj (hr.bijective.1 (show Sum.elim u w (.inl d.1) =
      Sum.elim u w (.inl e.1) from h1))) h2
  · obtain ⟨l, hl⟩ := (hcs _).1 hd
    have := hr.bijective.1 (show Sum.elim u w (.inr l) = Sum.elim u w (.inl d.1) from hl)
    simp at this

/-- **A ring adds one component.** -/
theorem numComponents_eq (hr : IsRing a u w) (h : IsCourse o comp par) {oY : Y.Orientation}
    (hout : ∀ d : Y.Dart, o.out (u d.1, d.2) = oY.out d) :
    Z.numComponentsB = Y.numComponentsB + 1 := by
  obtain ⟨i₀, hi₀⟩ := hr.exists_comp_iff h
  have hold : ∀ d : Y.Dart, comp (u d.1, d.2) ≠ i₀ := fun d hd => by
    obtain ⟨l, hl⟩ := (hi₀ _).1 hd
    have : u d.1 = w l := by rcases hl with hl | hl <;> exact congrArg Prod.fst hl
    have := hr.bijective.1 (show Sum.elim u w (.inl d.1) = Sum.elim u w (.inr l) from this)
    simp at this
  have hset : {i | ∃ d, comp d = i} = insert i₀ {i | ∃ d : Y.Dart, comp (u d.1, d.2) = i} := by
    ext i
    refine ⟨?_, ?_⟩
    · rintro ⟨d, rfl⟩
      rcases hr.dart_cases d with ⟨e, rfl⟩ | ⟨l, i, rfl⟩
      · exact Or.inr ⟨e, rfl⟩
      · have h0 : comp (w l, 0) = comp (u (leg a l).1, (leg a l).2) := by
          rw [← hr.edge_leg, comp_edge h]
        have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
        rcases key i with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨_, h0.symm⟩
        · exact Or.inl ((hi₀ _).2 ⟨l, Or.inl rfl⟩)
        · exact Or.inr ⟨leg a l, h0.symm.trans (h.opp (w l, 0)).1.symm⟩
        · exact Or.inl ((hi₀ _).2 ⟨l, Or.inr rfl⟩)
    · rintro (rfl | ⟨d, rfl⟩)
      · exact ⟨(w (0, true), 1), (hi₀ _).2 ⟨_, Or.inl rfl⟩⟩
      · exact ⟨_, rfl⟩
  rw [numComponents_eq_card h, numComponents_eq_card (hr.isCourse h hout), hr.loops]
  have h1 : Nat.card {i // ∃ d, comp d = i} = ({i | ∃ d, comp d = i} : Set (Fin k)).ncard := rfl
  have h2 : Nat.card {i // ∃ d : Y.Dart, comp (u d.1, d.2) = i} =
    ({i | ∃ d : Y.Dart, comp (u d.1, d.2) = i} : Set (Fin k)).ncard := rfl
  have h3 : i₀ ∉ ({i | ∃ d : Y.Dart, comp (u d.1, d.2) = i} : Set (Fin k)) :=
    fun ⟨d, hd⟩ => hold d hd
  rw [h1, h2, hset, Set.ncard_insert_of_notMem h3]
  omega

end IsRing

end Checks.CodeMoves
