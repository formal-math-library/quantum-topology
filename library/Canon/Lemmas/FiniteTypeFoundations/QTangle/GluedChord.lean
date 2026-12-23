import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.GlueLinear
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# One chord on strands glued end to end
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord StrandChord.Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A chord between two short strands goes to the chord between the components through them,
with a sign for each of the two strands that is turned over. -/
theorem glue_chord_between {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) {a b : ι}
    (h : a ≠ b) (hab : (p a).1 ≠ (p b).1) :
    ChordAlgebra.glue R p r (ChordAlgebra.of R ι (chord a b)) =
      ((if r a then -1 else 1) * (if r b then -1 else 1) : ℤ) •
        ChordAlgebra.of R κ (chord (p a).1 (p b).1) := by
  rw [ChordAlgebra.glue_of R hp]
  congr 1
  · unfold glueSign
    rw [chords_chord h, Raw.points_singleton]
    have hne : ((a, 0) : ι × ℕ) ≠ (b, 0) := fun e => h (Prod.mk.inj e).1
    cases ha : r a <;> cases hb : r b <;>
      simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hne]
  · congr 1
    unfold Diagram.glue
    rw [chords_chord h, Finset.image_singleton, Sym2.map_mk, chord_eq_ofRaw hab]
    have hv : Raw.IsValid ({s(((p a).1, 0), ((p b).1, 0))} : Finset (Sym2 (κ × ℕ))) :=
      Raw.isValid_singleton (fun e => hab (Prod.mk.inj e).1)
    have key := ofRaw_image hv
      (φ := fun z : κ × ℕ => if z.1 = (p a).1 then gluePt p r (2 * (chord a b).degree) (a, 0)
        else gluePt p r (2 * (chord a b).degree) (b, 0))
      (by
        intro z hz
        rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [if_pos rfl]; rfl
        · rw [if_neg (fun e => hab e.symm)]; rfl)
      (by
        intro z hz z' hz' hs hlt
        rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hz hz'
        rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> simp at hlt)
    rw [Finset.image_singleton, Sym2.map_mk, if_pos rfl, if_neg (fun e => hab e.symm)] at key
    exact key

/-- An element on the strands `ι`, cabled onto strands that are glued without turning, each at
one place, is that element. -/
theorem glue_pull_eq_self [Fintype κ] [Fintype ι] {p : κ → ι × ℕ} (hp : Function.Injective p)
    (r : κ → Bool) {f : κ → Option ι} {e : ι → κ} (hf : ∀ k i, f k = some i ↔ e i = k)
    (hr : ∀ i, r (e i) = false) (he : ∀ i, (p (e i)).1 = i)
    (x : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.glue R p r (CompletedChordAlgebra.pull R f x) = x := by
  rw [CompletedChordAlgebra.glue_pull_of_injective hf hp]
  have h1 : (fun s => p (e s)) = fun s => (s, (p (e s)).2) := funext fun s => Prod.ext (he s) rfl
  rw [h1, funext hr, CompletedChordAlgebra.glue_self R (fun s => (p (e s)).2) x]

end FiniteTypeFoundations

end
