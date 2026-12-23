import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Corners
import Canon.CobordismSingularities.Proofs.Structured.Assembly.SlideStratum
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.CobordismSingularities.Stratum

/-!
# Bordisms with singularities without singular points

With one interval in a direction and no more directions left than the codimension allows, the
strata of positive codimension are empty. A bordism with these strata empty is the same as a
tuple of labelled bordisms whose radial coordinates are bounded below by a positive function of
the times: the collar says that nothing is near the vertices.

## Main results

* `CobordismSingularities.Constancy.eq_empty_of_pos`: singular strata of objects are empty.
* `CobordismSingularities.Constancy.exists_radial_bound`: the bound below.
* `CobordismSingularities.Constancy.exists_regularTuple`: the labelled tuple.
* `CobordismSingularities.Constancy.isTuple_of_bound`: such a tuple gives a bordism.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Constancy

/-- Tuples of framed bordisms with labels of codimension `0`. -/
abbrev RegularTuple {n k : ℕ} (X : SingularityShape n k) (m : ℕ) (K : Fin n → ℕ) (l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin (n - ((0 : Fin (k + 1)) : ℕ))))
    (Bundle.Trivial (WithDiscreteTopology (X.Label 0))
      (EuclideanSpace ℝ (Fin (n - ((0 : Fin (k + 1)) : ℕ)))))
    (n - ((0 : Fin (k + 1)) : ℕ)) n m K l

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}

/-- With one interval in the first direction the strata of positive codimension are empty. -/
theorem eq_empty_of_pos (p : X.Tuple m K l) (hn : 0 < n) (hK : K ⟨0, hn⟩ = 0)
    (j : Fin (k + 1)) (hj : 0 < (j : ℕ)) (β : Fin m) : p.1.2 j β = ∅ :=
  eq_empty_of_isBundleStratum (isBundleStratum_iff.2 (p.2.1 j)) hn hK hj β

/-- When the strata of positive codimension are empty the radial coordinates of the others are
bounded below by a positive continuous function of the times. -/
theorem exists_radial_bound (p : X.Tuple m K l) (β : Fin m)
    (h : ∀ i : Fin k, p.1.2 i.succ β = ∅) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.1.1) ∧
      (∀ q ∈ boxFamily p.1.1, 0 < ε q) ∧
      ∀ z ∈ p.1.2 0 β, ∀ a < k, ε z.1.1.2 ≤ z.1.1.1 a := by
  refine exists_radial_bound_of_widths fun i => ?_
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i 0 β
  refine ⟨ε, hc, hpos, fun z hz => not_lt.1 fun hlt => ?_⟩
  obtain ⟨zS, hS, -⟩ := (hε z hlt).1 hz
  exact Set.notMem_empty zS (h i ▸ hS)

/-- A bordism whose strata of positive codimension are empty is a tuple of labelled bordisms. -/
theorem exists_regularTuple (p : X.Tuple m K l) (h : ∀ (i : Fin k) β, p.1.2 i.succ β = ∅) :
    ∃ q : RegularTuple X m K l, q.1 = (p.1.1, p.1.2 0) :=
  exists_tuple_of_isBundleStratum (p.2.1 0) fun β z hz a ha => by
    obtain ⟨ε, -, hpos, hε⟩ := exists_radial_bound p β fun i => h i β
    exact ((hpos _ (p.subset_box 0 β hz)).trans_le (hε z hz a (by simpa using ha))).ne'

/-- The graphs of a tuple of structured bordisms lie over the box of its intervals. -/
theorem subset_box_tuple {Y : Type} [TopologicalSpace Y] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : Y → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] {d : ℕ} {κ : Fin n → ℕ} (q : StableStrTuple F E d n m κ l) (β : Fin m)
    {z : GraphInf F E n l} (hz : z ∈ q.1.2 β) : z.1.1.2 ∈ boxFamily q.1.1 := by
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  obtain ⟨σ, hI, hG⟩ := hr β
  obtain ⟨v, rfl⟩ := (hG ▸ hz : z ∈ σ.graphInf)
  exact hI ▸ σ.subset_box v.1.1 v.2.1

/-- A tuple of labelled bordisms with radial coordinates bounded below is a bordism without
singular points. -/
theorem isTuple_of_bound (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (q : RegularTuple X m K l)
    (hq : ∀ β, ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily q.1.1) ∧
      (∀ t ∈ boxFamily q.1.1, 0 < ε t) ∧
      ∀ z ∈ q.1.2 β, ∀ a < k, ε z.1.1.2 ≤ z.1.1.1 a) :
    X.IsTuple q.1.1
      (Fin.cases (motive := fun j => Fin m → Set (X.Graph j l)) q.1.2 fun _ _ => ∅) := by
  refine ⟨fun j => ?_, ⟨fun j β z hz a ha => ?_, fun i j β => ?_⟩, hX, hk⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · refine isBundleStratum_of_pos q fun β z hz a ha => ?_
      obtain ⟨ε, -, hpos, hε⟩ := hq β
      exact (hpos _ (subset_box_tuple q β hz)).trans_le (hε z hz a (by simpa using ha))
    · exact isStratum_empty _
  · induction j using Fin.cases with
    | zero =>
      refine absurd ?_ ha
      rcases lt_or_ge a k with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, one_dvd _⟩
    | succ i => exact hz.elim
  · obtain ⟨ε, hc, hpos, hε⟩ := hq β
    refine ⟨ε, hc, hpos, fun z hz => iff_of_false ?_ ?_⟩
    · obtain ⟨_ | a, ha⟩ := j
      · exact fun h => not_lt.2 (hε z h _ (by have := i.isLt; simp only [radialCoord]; omega)) hz
      · exact id
    · rintro ⟨zS, hS, -⟩
      exact hS.elim

/-- The bordism without singular points given by a tuple of labelled bordisms. -/
def ofRegular (hk : k ≤ n) (hX : ∀ i x, X.IsLink i x) (q : RegularTuple X m K l)
    (hq : ∀ β, ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily q.1.1) ∧
      (∀ t ∈ boxFamily q.1.1, 0 < ε t) ∧
      ∀ z ∈ q.1.2 β, ∀ a < k, ε z.1.1.2 ≤ z.1.1.1 a) : X.Tuple m K l :=
  ⟨(q.1.1, Fin.cases (motive := fun j => Fin m → Set (X.Graph j l)) q.1.2 fun _ _ => ∅),
    isTuple_of_bound hk hX q hq⟩

end CobordismSingularities.Constancy
