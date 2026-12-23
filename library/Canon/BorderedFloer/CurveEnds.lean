/-
The four kinds of ends of one-dimensional moduli spaces of curves of a bordered diagram.
-/
import Canon.BorderedFloer.HolomorphicCurves

/-!
# Ends of one-dimensional moduli spaces

A one-dimensional space of embedded curves with chords `ρs` can end in two stories, or lose at
east infinity a join component, an odd shuffle component, or the height between two neighbouring
levels.  On the chords the last three are a weak splitting of one set, a weak shuffle of one set,
and the join of two neighbouring sets.

## Main definitions

* `BorderedFloer.joinChordSets`, `BorderedFloer.IsWeakSplitting`, `BorderedFloer.IsWeakShuffle`:
  the operations on sets of chords.
* `BorderedFloer.AnalyticBorderedDiagram.twoStoryEnds`,
  `BorderedFloer.AnalyticBorderedDiagram.joinCurveEnds`,
  `BorderedFloer.AnalyticBorderedDiagram.oddShuffleEnds`,
  `BorderedFloer.AnalyticBorderedDiagram.collisionEnds`: the ends.
-/

namespace BorderedFloer

/-- The composable pairs of a chord of `ρ` and a chord of `σ`: the first ends where the second
starts. -/
def composablePairs {n : ℕ} (ρ σ : Finset (Fin n × Fin n)) :
    Finset ((Fin n × Fin n) × Fin n × Fin n) :=
  (ρ ×ˢ σ).filter fun q => q.1.2 = q.2.1

/-- The join `ρ ⊎ σ` of two sets of chords: their union with each composable pair replaced by
the concatenated chord.

See more: lot-bordered-heegaard-floer p.29 -/
def joinChordSets {n : ℕ} (ρ σ : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  (ρ \ (composablePairs ρ σ).image Prod.fst) ∪ (σ \ (composablePairs ρ σ).image Prod.snd) ∪
    (composablePairs ρ σ).image fun q => (q.1.1, q.2.2)

/-- The set `ρ'` is a *weak splitting* of `ρ`: one chord `[a, c]` of `ρ` is replaced by two chords
`[a, b]` and `[b, c]`.

This is narrower than the source where two chords of `ρ` share an end: there a new chord may be in
`ρ` already, which is left out here.  It says the same for consistent sets of chords, in which no
two share an initial or a final point, such as the levels of a strongly boundary monotone sequence.

See more: lot-bordered-heegaard-floer p.29
Convention: the two new chords are not already in `ρ`, so that `ρ'` has one chord more, as the multiset of the punctures of a curve has. -/
def IsWeakSplitting {n : ℕ} (ρ ρ' : Finset (Fin n × Fin n)) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ (a, c) ∈ ρ ∧ (a, b) ∉ ρ ∧ (b, c) ∉ ρ ∧
    ρ' = insert (a, b) (insert (b, c) (ρ.erase (a, c)))

/-- The set `ρ'` is a *weak shuffle* of `ρ`: a nested pair `[a, d]`, `[b, c]` of `ρ` is replaced by
the interleaved pair `[a, c]`, `[b, d]`.

This too is narrower than the source where two chords of `ρ` share an end and a new chord is in `ρ`
already, and says the same for consistent sets of chords.

See more: lot-bordered-heegaard-floer p.30
Convention: the two new chords are not already in `ρ`, so that `ρ'` has as many chords, as the multiset of the punctures of a curve has. -/
def IsWeakShuffle {n : ℕ} (ρ ρ' : Finset (Fin n × Fin n)) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ (a, d) ∈ ρ ∧ (b, c) ∈ ρ ∧ (a, c) ∉ ρ ∧ (b, d) ∉ ρ ∧
    ρ' = insert (a, c) (insert (b, d) ((ρ.erase (a, d)).erase (b, c)))

namespace AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
  (J : H.StructureFamily) (x y : H.Generator) (n : H.Surface → ℤ)
  (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))

/-- The *two-story ends* of the space of curves in the class `B` with multiplicities `n`: a
generator `w`, a cut of `ρs` after `l` sets, and a curve of index one from `x` to `w` with the
first `l` sets followed by one from `w` to `y` with the others, their classes adding up to `B`.

The source's definition asks nothing of the indices.  In a space of index two they add up to two,
and for a generic structure only constant curves have an index below one, so that both are one.

See more: lot-bordered-heegaard-floer p.69 ; lot-bordered-heegaard-floer p.77
Convention: for embedded moduli spaces, where both stories are embedded of index one; the classes of the stories are not recorded, as the curves determine them. -/
def twoStoryEnds : Set ({w : Set H.Surface // H.IsGenerator w} × ℕ × H.MapClass × H.MapClass) :=
  {e | e.2.1 ≤ ρs.length ∧ ∃ n₁ n₂ : H.Surface → ℤ,
    (∀ a ∉ H.alphaSet ∪ H.betaSet, n₁ a + n₂ a = n a) ∧
      H.embeddedIndex x e.1 n₁ (ρs.take e.2.1) = 1 ∧
      H.embeddedIndex e.1 y n₂ (ρs.drop e.2.1) = 1 ∧
      e.2.2.1 ∈ H.moduliSpace J x e.1 n₁ (ρs.take e.2.1) ∧
      e.2.2.2 ∈ H.moduliSpace J e.1 y n₂ (ρs.drop e.2.1)}

/-- The *join curve ends* of the space of curves in the class `B` with multiplicities `n`: a
level, a weak splitting of its set of chords, and a curve of index one with the chords so changed.

See more: lot-bordered-heegaard-floer p.69 ; lot-bordered-heegaard-floer p.77
Convention: for embedded moduli spaces, the union over their sources; in place of the index the source asks that pregluing a join component to the source of the curve give a source of the space, which in a space of index two says the same; the end is given by the split chords of its curve, which determine the join component. -/
def joinCurveEnds : Set (ℕ × Finset (Fin (4 * k) × Fin (4 * k)) × H.MapClass) :=
  {e | ∃ h : e.1 < ρs.length, IsWeakSplitting ρs[e.1] e.2.1 ∧
    H.embeddedIndex x y n (ρs.set e.1 e.2.1) = 1 ∧
      e.2.2 ∈ H.moduliSpace J x y n (ρs.set e.1 e.2.1)}

/-- The *odd shuffle curve ends* of the space of curves in the class `B` with multiplicities `n`:
a level, a weak shuffle of its set of chords, and a curve of index one with the chords so changed.

See more: lot-bordered-heegaard-floer p.70 ; lot-bordered-heegaard-floer p.77
Convention: for embedded moduli spaces, the union over their sources; in place of the index the source asks that pregluing an odd shuffle component to the source of the curve give a source of the space, which in a space of index two says the same; the end is given by the interleaved chords of its curve, which determine the shuffle component. -/
def oddShuffleEnds : Set (ℕ × Finset (Fin (4 * k) × Fin (4 * k)) × H.MapClass) :=
  {e | ∃ h : e.1 < ρs.length, IsWeakShuffle ρs[e.1] e.2.1 ∧
    H.embeddedIndex x y n (ρs.set e.1 e.2.1) = 1 ∧
      e.2.2 ∈ H.moduliSpace J x y n (ρs.set e.1 e.2.1)}

/-- The *collisions of neighbouring levels* `i`, `i + 1` in the space of curves in the class `B`
with multiplicities `n`: the curves of index one with the two sets replaced by their join.

See more: lot-bordered-heegaard-floer p.70 ; lot-bordered-heegaard-floer p.77
Convention: for embedded moduli spaces, the union over their sources; in place of the index the source asks that the source of the curve come from one of the space by contracting arcs, which in a space of index two says the same; levels count from zero; no chord is lost in the join, as the punctures of a curve keep their multiplicity. -/
def collisionEnds : Set (ℕ × H.MapClass) :=
  {e | ∃ h : e.1 + 1 < ρs.length,
    let ρ := ρs[e.1]
    let σ := ρs[e.1 + 1]
    let ρs' := ρs.take e.1 ++ joinChordSets ρ σ :: ρs.drop (e.1 + 2)
    (joinChordSets ρ σ).card + (composablePairs ρ σ).card = ρ.card + σ.card ∧
      H.embeddedIndex x y n ρs' = 1 ∧ e.2 ∈ H.moduliSpace J x y n ρs'}

end AnalyticBorderedDiagram

end BorderedFloer
