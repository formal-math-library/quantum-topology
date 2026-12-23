/-
Lines on which a surface only begins.
-/
import Canon.DefectTQFT.Gray.Diagram
import Canon.DefectTQFT.Gray.Reading
import Canon.Lemmas.DefectTQFT.Gray.OnePhase
import Canon.Lemmas.FurtherTheory.GrayReadingRealise

/-!
# Lines on which a surface only begins

In defect data with one phase, one surface and one kind of line, on which the surface begins, a line
that points down adds a surface and one that points up removes one.

## Main results

* `DefectTQFT.OneWayLines.nonempty_down_iff`, `nonempty_up_iff`: which orientations are needed to
  come from the empty word to the surface and back.
-/

namespace DefectTQFT.OneWayLines

/-- Defect data of one phase and one surface, with one kind of line, on which the surface begins. -/
abbrev edge : DefectData.{0} 3 := OnePhase.data fun _ : Unit => [((), (1 : ℤˣ))]

variable (A : AdjacencyReading edge) {a b c : A.data.D3}

/-- The surfaces of a word, counted with their orientations. -/
def degree (w : SurfaceWord A.data a b) : ℤ := (w.letters.map fun x => (x.2 : ℤ)).sum

theorem degree_of_letters {w : SurfaceWord A.data a b} {l : List (Unit × ℤˣ)} (h : w.letters = l) :
    degree A w = (l.map fun x => (x.2 : ℤ)).sum :=
  by subst h; rfl

theorem degree_comp (v : SurfaceWord A.data a b) (w : SurfaceWord A.data b c) :
    degree A (v.comp w) = degree A v + degree A w := by
  simp [degree, SurfaceWord.comp]

theorem degree_reverse (w : SurfaceWord A.data a b) : degree A w.reverse = -degree A w := by
  simp [degree, SurfaceWord.reverse, Function.comp_def, List.sum_neg]

theorem fold_eq (x : edge.Label 1) : A.data.fold x = .inr (Cycle.ofList [((), (1 : ℤˣ))]) := by
  obtain ⟨B, hB⟩ := OnePhase.exists_reading (fun _ : Unit => [((), (1 : ℤˣ))])
    fun _ => List.cons_ne_nil _ _
  exact (A.fold_eq B x).trans (hB x)

/-- A line adds one surface if it points down and removes one if it points up. -/
theorem degree_line {v w : SurfaceWord A.data a b} (l : LineLabel v w) :
    degree A w = degree A v - l.sign := by
  have key : ∀ {a} (u : SurfaceWord A.data a a),
      .inr (Cycle.ofList [((), (1 : ℤˣ))]) = u.around → degree A u = 1 := by
    intro a u hu
    unfold SurfaceWord.around at hu
    split_ifs at hu
    have := Cycle.coe_eq_coe.1 (Sum.inr.inj hu)
    rw [List.isRotated_comm, List.isRotated_singleton_iff] at this
    simp [degree, this]
  have h := (fold_eq A l.label).symm.trans l.fold_eq
  rcases Int.units_eq_one_or l.sign with hs | hs <;> rw [hs] at h ⊢
  · have := key _ (h.trans (if_pos rfl))
    rw [degree_comp, degree_reverse] at this
    push_cast
    linarith
  · have := key _ (h.trans (if_neg (by decide)))
    rw [degree_comp, degree_reverse] at this
    push_cast
    linarith

/-- The lines with an orientation in `O`. -/
abbrev Line (O : Set ℤˣ) {c d : A.data.D3} (src tgt : SurfaceWord A.data c d) : Type :=
  {l : LineLabel src tgt // l.sign ∈ O}

/-- Lines of one orientation all add a surface or all remove one. -/
theorem degree_eq {O : Set ℤˣ} {ε : ℤˣ} (hO : ∀ σ ∈ O, σ = ε) {v : SurfaceWord A.data a b} :
    ∀ {w : SurfaceWord A.data a b} (X : StepSequence (Line A O) v w),
      degree A w = degree A v - ε * X.gens.length
  | _, .nil => by simp [StepSequence.gens]
  | _, .cons p s => by
    have h := degree_line A s.gen.1
    rw [hO _ s.gen.2] at h
    have hp := degree_eq hO p
    have e₁ := congrArg (degree A) s.src_eq
    have e₂ := congrArg (degree A) s.tgt_eq
    simp only [degree_comp] at e₁ e₂
    simp only [StepSequence.gens, List.length_append, List.length_singleton]
    push_cast
    linarith

variable {e s : SurfaceWord A.data () ()} (he : e.letters = []) (hs : s.letters = [((), 1)])
  (O : Set ℤˣ)

include he hs

/-- The surface comes into being only on a line that points down. -/
theorem nonempty_down_iff : Nonempty (StepSequence (Line A O) e s) ↔ -1 ∈ O := by
  constructor
  · rintro ⟨X⟩
    by_contra hO
    have h := degree_eq A (fun σ hσ => (Int.units_eq_one_or σ).resolve_right fun h => hO (h ▸ hσ)) X
    rw [(degree_of_letters A he).trans List.sum_nil,
      (degree_of_letters A hs).trans List.sum_singleton] at h
    simp at h
    omega
  · intro hO
    obtain rfl : s = ⟨[((), 1)], rfl, rfl⟩ := SurfaceWord.ext' hs
    obtain rfl : e = .id (D := A.data) () := SurfaceWord.ext' he
    let w := SurfaceWord.id (D := A.data) ()
    let u : SurfaceWord A.data () () := ⟨[((), 1)], rfl, rfl⟩
    exact ⟨.single ⟨(), (), w, w, u, w,
      ⟨⟨(), -1, (fold_eq A _).trans (if_neg (by decide)).symm⟩, hO⟩, rfl, rfl⟩⟩

/-- The surface ends only on a line that points up. -/
theorem nonempty_up_iff : Nonempty (StepSequence (Line A O) s e) ↔ 1 ∈ O := by
  constructor
  · rintro ⟨X⟩
    by_contra hO
    have h := degree_eq A (fun σ hσ => (Int.units_eq_one_or σ).resolve_left fun h => hO (h ▸ hσ)) X
    rw [(degree_of_letters A he).trans List.sum_nil,
      (degree_of_letters A hs).trans List.sum_singleton] at h
    simp at h
    omega
  · intro hO
    obtain rfl : s = ⟨[((), 1)], rfl, rfl⟩ := SurfaceWord.ext' hs
    obtain rfl : e = .id (D := A.data) () := SurfaceWord.ext' he
    let w := SurfaceWord.id (D := A.data) ()
    let u : SurfaceWord A.data () () := ⟨[((), 1)], rfl, rfl⟩
    exact ⟨.single ⟨(), (), w, u, w, w, ⟨⟨(), 1, (fold_eq A _).trans (if_pos rfl).symm⟩, hO⟩,
      rfl, rfl⟩⟩

end DefectTQFT.OneWayLines
