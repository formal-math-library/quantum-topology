/-
Every movie placed into a larger diagram has the induced entries.
-/
import Canon.Lemmas.BarNatan.Assembly.PlacedMovie
import Canon.Lemmas.BarNatan.Assembly.Unique.Moves
import Canon.Lemmas.BarNatan.Assembly.Unique.Step

/-!
# The entries of placed movies

A movie of tangle diagrams is placed into a hole of a larger diagram in several ways, which differ
in the numberings of the crossings and curves.  All of them have the entries that the larger diagram
induces from those of the given movie.

## Main results

* `BarNatan.TangleContext.IsPlaced.entry_eq`: the entries of placed movies.
-/

open CategoryTheory

namespace BarNatan

variable {s s' : List Bool} {X Y A B A' B' : OrientedTangleDiagram s}

/-- Three relabellings in succession are a relabelling. -/
theorem TangleStep.exists_comp_comp {ρ : TangleStep X A} {τ : TangleStep A B} {σ : TangleStep B Y}
    (hρ : ρ.interaction = none) (hτ : τ.interaction = none) (hσ : σ.interaction = none) :
    ∃ κ : TangleStep X Y, κ.interaction = none ∧
      (∀ u v, κ.Common u v ↔ ∃ b b', ρ.Common u b ∧ τ.Common b b' ∧ σ.Common b' v) ∧
      ∀ a a', κ.entry a a' = ∑ b, ∑ b', ρ.entry a b ≫ τ.entry b b' ≫ σ.entry b' a' := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_comp hτ hσ
  obtain ⟨κ, h4, h5, h6⟩ := exists_comp hρ h1
  refine ⟨κ, h4, fun u v => (h5 u v).trans (exists_congr fun b => ?_), fun a a' => (h6 a a').trans
    (Finset.sum_congr rfl fun b _ => ?_)⟩
  · rw [h2, ← exists_and_left]
  · rw [h3, Preadditive.comp_sum]

/-- **A step of a movie between two relabellings** is determined by its string interaction and by
the curves that are kept. -/
theorem TangleStep.sum_entry_eq {ρ : TangleStep X A} {τ : TangleStep A B} {σ : TangleStep B Y}
    {ρ' : TangleStep X A'} {τ' : TangleStep A' B'} {σ' : TangleStep B' Y}
    (hρ : ρ.interaction = none) (hσ : σ.interaction = none) (hρ' : ρ'.interaction = none)
    (hσ' : σ'.interaction = none) (hτ : τ.interaction = τ'.interaction)
    (hK : ∀ u v, (∃ b b', ρ.Common u b ∧ τ.Common b b' ∧ σ.Common b' v) ↔
      ∃ b b', ρ'.Common u b ∧ τ'.Common b b' ∧ σ'.Common b' v) (a : X.State) (a' : Y.State) :
    ∑ b, ∑ b', ρ.entry a b ≫ τ.entry b b' ≫ σ.entry b' a' =
      ∑ b, ∑ b', ρ'.entry a b ≫ τ'.entry b b' ≫ σ'.entry b' a' := by
  cases h : τ.interaction with
  | none =>
    obtain ⟨κ, h1, h2, h3⟩ := exists_comp_comp hρ h hσ
    obtain ⟨κ', h1', h2', h3'⟩ := exists_comp_comp hρ' (hτ.symm.trans h) hσ'
    rw [← h3, ← h3', entry_eq_of_common_eq h1 h1' (funext fun u => funext fun v =>
      propext ((h2 u v).trans ((hK u v).trans (h2' u v).symm)))]
  | some I =>
    obtain ⟨s₀, L, L', κ⟩ := I
    obtain ⟨E, h1, h2⟩ := Exchange.exists_of_step hρ h hσ
    obtain ⟨F, h1', h2'⟩ := Exchange.exists_of_step hρ' (hτ.symm.trans h) hσ'
    rw [h2, h2', κ.entries_eq fun u v => (h1 u v).trans ((hK u v).trans (h1' u v).symm)]

namespace TangleContext

variable {X Y : OrientedTangleDiagram s} {E : TangleContext s s'}

/-- **Every movie placed into a larger diagram** has the entries that the larger diagram induces
from those of the given movie. -/
theorem IsPlaced.entry_eq {m : TangleMovie X Y} {M : TangleMovie (E.fill X) (E.fill Y)}
    (h : E.IsPlaced m M) : M.entry = E.fillEntry m.entry := by
  induction h with
  | nil =>
    exact (funext fun a => funext fun a' => E.arcs.tangleActEntry_cubeDelta E.piece
      (E.region X) (E.seam X) (E.isRegionGluing X) a a').symm
  | @snoc Y Z m M _ t A B ρ τ ρ' hρ hτ hρ' hK ih =>
    obtain ⟨A₀, B₀, ρ₀, τ₀, ρ₀', h1, h2, h3, hK₀, h₀⟩ :=
      E.arcs.isStepEntries_tangleActEntry E.piece t (E.region Y) (E.seam Y) (E.isRegionGluing Y)
        (E.region Z) (E.seam Z) (E.isRegionGluing Z)
    have key : ∀ u v, (∃ b b', ρ.Common u b ∧ τ.Common b b' ∧ ρ'.Common b' v) ↔
        ∃ b b', ρ₀.Common u b ∧ τ₀.Common b b' ∧ ρ₀'.Common b' v := fun u v => by
      obtain ⟨u, rfl⟩ := (E.fill Y).curve_surjective u
      obtain ⟨v, rfl⟩ := (E.fill Z).curve_surjective v
      refine Iff.trans ?_ (((hK u v).trans (E.arcs.share_iff (E.region Y) (E.seam Y)
        (E.isRegionGluing Y) (E.region Z) (E.seam Z) (E.isRegionGluing Z) (fun i => ?_) u v)).trans
          (hK₀ _ _).symm)
      · constructor
        · rintro ⟨b, b', h1, h2, h3⟩
          obtain ⟨b, rfl⟩ := A.curve_surjective b
          obtain ⟨b', rfl⟩ := B.curve_surjective b'
          exact ⟨b, b', (ρ.keeps_iff u b).2 h1, (τ.keeps_iff b b').2 h2, (ρ'.keeps_iff b' v).2 h3⟩
        · rintro ⟨b, b', h1, h2, h3⟩
          exact ⟨_, _, (ρ.keeps_iff u b).1 h1, (τ.keeps_iff b b').1 h2, (ρ'.keeps_iff b' v).1 h3⟩
      · exact Fin.cases (fun _ _ => Iff.rfl) (fun j => (E.piece j).eq_iff_marks) i
    refine funext fun a => funext fun c => ?_
    refine Eq.trans ?_ (E.arcs.sum_tangleActEntry_comp_tangleActEntry (TangleMovie.entry m)
      t.entry E.piece (E.region X) (E.seam X) (E.isRegionGluing X) (E.region Y) (E.seam Y)
      (E.isRegionGluing Y) (E.region Z) (E.seam Z) (E.isRegionGluing Z) a c)
    refine (sum_sum_sum_comp M.entry ρ.entry τ.entry ρ'.entry a c).trans ?_
    exact Finset.sum_congr rfl fun b _ => congrArg₂ (· ≫ ·) (congrFun (congrFun ih a) b)
      ((TangleStep.sum_entry_eq hρ hρ' h1 h3 (hτ.1.trans h2.1.symm) key b c).trans (h₀ b c))

end TangleContext

end BarNatan
