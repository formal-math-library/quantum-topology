/-
Tests of embeddings of chord diagrams.
-/
import Canon.Knot.ChordEmbedding
import Canon.Lemmas.Knot.ChordEmbedding
import Canon.Lemmas.Knot.TouchingCurve
import Canon.Lemmas.Knot.BasicSingularKnots
import Canon.Lemmas.Vassiliev.SingularExamples
import Canon.Lemmas.Knot.SingularKnotOfDoublePoints
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Vassiliev.Rose

/-!
# Tests of embeddings of chord diagrams

Embeddings of a chord diagram are the singular knots with that many double points whose preimages
are the ends of the chords; every chord diagram has one; a map embeds one diagram at most; with no
chord they are the knots.  The two diagrams with two chords are told apart by two explicit curves.
A curve that touches itself, and a circle run through twice, embed no diagram.
-/

namespace Knot.ChordEmbeddingSanity

open scoped Manifold ContDiff Classical
open Manifold (circleDescent)
open BasicSingular

/-- A map of the circle is an embedding of the chord diagram `D` exactly when it is smooth and
its periodic curve is a singular knot with as many double points as `D` has chords, the chords
being the pairs of preimages of the double points. -/
theorem iff_singularKnot (D : Finset (Sym2 Circle)) (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    IsEmbeddingOfChords D f ↔ ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 D.card,
        (∀ t, K 0 t = f (Circle.exp t)) ∧ ∀ c, c ∈ D ↔
          ∃ j, c = s(Circle.exp (K.branch j true).2, Circle.exp (K.branch j false).2) := by
  rw [isEmbeddingOfChords_iff]
  refine and_congr Iff.rfl (exists_congr fun K => and_congr Iff.rfl ?_)
  constructor
  · intro h c
    exact (iff_of_eq (congrArg (c ∈ ·) h.symm)).trans K.mem_chordSet
  · intro h
    ext c
    rw [h c]
    exact K.mem_chordSet

/-- Every singular knot is an embedding of some chord diagram with as many chords as it has
double points. -/
theorem exists_of_singularKnot {k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ D, D.card = k ∧ IsEmbeddingOfChords D (circleDescent (K 0)) :=
  ⟨K.chordSet, K.card_chordSet, K.isEmbeddingOfChords_chordSet⟩

/-- A map of the circle is an embedding of at most one chord diagram. -/
theorem unique {D D' : Finset (Sym2 Circle)} {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (h : IsEmbeddingOfChords D f) (h' : IsEmbeddingOfChords D' f) : D = D' :=
  h.ext h'

/-- The embeddings of the chord diagram without chords are the maps of the circle whose periodic
curves are knots. -/
theorem empty_iff {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) :
    IsEmbeddingOfChords ∅ f ↔
      ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        ∀ t, K 0 t = f (Circle.exp t) := by
  rw [isEmbeddingOfChords_iff]
  constructor
  · rintro ⟨-, h⟩
    rw [Finset.card_empty] at h
    obtain ⟨K, hK, -⟩ := h
    exact ⟨K.toLink, hK⟩
  · rintro ⟨L, hL⟩
    refine ⟨hf, ?_⟩
    rw [Finset.card_empty]
    exact ⟨MarkedSingularLink.ofLink L, hL,
      Finset.card_eq_zero.1 (MarkedSingularLink.ofLink L).card_chordSet⟩

/-- Every chord diagram has an embedding. -/
theorem exists_embedding (D : Finset (Sym2 Circle)) (hne : ∀ c ∈ D, ¬ c.IsDiag)
    (hdisj : ∀ c ∈ D, ∀ c' ∈ D, ∀ z, z ∈ c → z ∈ c' → c = c') :
    ∃ f, IsEmbeddingOfChords D f := by
  let e := D.equivFin.symm
  have hrep : ∀ j, ∃ a b : ℝ, (e j : Sym2 Circle) = s(Circle.exp a, Circle.exp b) := fun j => by
    induction (e j : Sym2 Circle) using Sym2.ind with
    | h z w => exact ⟨Complex.arg z, Complex.arg w, by rw [Circle.exp_arg, Circle.exp_arg]⟩
  choose a b hab using hrep
  have hmem : ∀ j, (e j : Sym2 Circle) ∈ D := fun j => (e j).2
  have key : ∀ j j' z, z ∈ (e j : Sym2 Circle) → z ∈ (e j' : Sym2 Circle) → j = j' :=
    fun j j' z h h' => e.injective (Subtype.ext (hdisj _ (hmem j) _ (hmem j') z h h'))
  have hA : ∀ j, Circle.exp (a j) ∈ (e j : Sym2 Circle) := fun j => by simp [hab j]
  have hB : ∀ j, Circle.exp (b j) ∈ (e j : Sym2 Circle) := fun j => by simp [hab j]
  obtain ⟨κ, hκ⟩ := Vassiliev.exists_isSingCurve (a := a) (b := b)
    ⟨fun j j' h => key j j' _ (hA j) (((Manifold.circleExp_eq_iff_sub _ _).2 h) ▸ hA j'),
     fun j j' h => key j j' _ (hB j) (((Manifold.circleExp_eq_iff_sub _ _).2 h) ▸ hB j'),
     fun j j' h => by
      have h' := (Manifold.circleExp_eq_iff_sub _ _).2 h
      obtain rfl := key j j' _ (hA j) (h' ▸ hB j')
      exact hne _ (hmem j) (by rw [hab j, h']; exact Sym2.mk_isDiag_iff.2 rfl)⟩
  let K := hκ.singularLink ⟨fun j j' h => key j j' _ (hA j)
      (((Manifold.circleExp_eq_iff_sub _ _).2 h) ▸ hA j'),
    fun j j' h => key j j' _ (hB j) (((Manifold.circleExp_eq_iff_sub _ _).2 h) ▸ hB j'),
    fun j j' h => by
      have h' := (Manifold.circleExp_eq_iff_sub _ _).2 h
      obtain rfl := key j j' _ (hA j) (h' ▸ hB j')
      exact hne _ (hmem j) (by rw [hab j, h']; exact Sym2.mk_isDiag_iff.2 rfl)⟩
  refine ⟨circleDescent (K 0), ?_⟩
  have hD : K.chordSet = D := by
    ext c
    rw [K.mem_chordSet]
    constructor
    · rintro ⟨j, rfl⟩
      have := hmem j
      rwa [hab j] at this
    · intro hc
      refine ⟨e.symm ⟨c, hc⟩, ?_⟩
      have := hab (e.symm ⟨c, hc⟩)
      rwa [Equiv.apply_symm_apply] at this
  exact (iff_of_eq (congrArg (IsEmbeddingOfChords · _) hD)).1 K.isEmbeddingOfChords_chordSet

/-- The curve `t ↦ (sin t, cos 3t, 0)` is an embedding of the diagram with two chords that do
not cross, from `π/6` to `5π/6` and from `7π/6` to `11π/6`. -/
theorem parallel :
    IsEmbeddingOfChords
      {s(Circle.exp (Real.pi / 6), Circle.exp (5 * Real.pi / 6)),
        s(Circle.exp (7 * Real.pi / 6), Circle.exp (11 * Real.pi / 6))}
      (circleDescent parallelCurve) := by
  have h := parallelKnot.isEmbeddingOfChords_chordSet
  have hf : parallelKnot.toFun 0 = parallelCurve := rfl
  rw [hf] at h
  convert h using 1
  ext c
  rw [parallelKnot.mem_chordSet, Fin.exists_fin_two]
  simp [MarkedSingularLink.circleChord, parallelKnot, parallelBranch]

/-- The curve `t ↦ (sin 2t (cos t + 1), sin 2t (sin t + 1), cos 2t)` is an embedding of the
diagram with two crossing chords, from `0` to `π` and from `π/2` to `3π/2`. -/
theorem crossed :
    IsEmbeddingOfChords
      {s(Circle.exp 0, Circle.exp Real.pi),
        s(Circle.exp (Real.pi / 2), Circle.exp (3 * Real.pi / 2))}
      (circleDescent crossedCurve) := by
  have h := crossedKnot.isEmbeddingOfChords_chordSet
  have hf : crossedKnot.toFun 0 = crossedCurve := rfl
  rw [hf] at h
  convert h using 1
  ext c
  rw [crossedKnot.mem_chordSet, Fin.exists_fin_two]
  simp [MarkedSingularLink.circleChord, crossedKnot, crossedBranch]

/-- A singular knot is no embedding of the diagram without chords: all coincidences of the map
have to be chords. -/
theorem not_empty_parallel : ¬ IsEmbeddingOfChords ∅ (circleDescent parallelCurve) := fun h => by
  have := h.ext parallel
  exact (Finset.insert_ne_empty _ _) this.symm

/-- The round circle is an embedding of the diagram without chords only: a chord with equal ends
is not allowed. -/
theorem not_loop : ¬ IsEmbeddingOfChords {s(Circle.exp 0, Circle.exp 0)}
    (circleDescent unknotCurve) := fun h =>
  h.1 _ (Finset.mem_singleton_self _) (Sym2.mk_isDiag_iff.2 rfl)

/-- The curve `t ↦ (sin t, sin² t cos t, 0)`, whose only coincidence is between `0` and `π`, is
no embedding of the diagram with that chord: its two branches touch there. -/
theorem not_touching :
    ¬ IsEmbeddingOfChords {s(Circle.exp 0, Circle.exp Real.pi)} (circleDescent touchingCurve) := by
  intro h
  obtain ⟨hli, -⟩ := ((hasOnlyDoublePoints_circleDescent_iff contDiff_touchingCurve
    periodic_touchingCurve).1 h.2.2.2.1).2 0 Real.pi touchingCurve_zero_eq_pi
      not_exists_zero_sub_pi
  rw [(hasDerivAt_touchingCurve 0).deriv, (hasDerivAt_touchingCurve Real.pi).deriv,
    LinearIndependent.pair_iff] at hli
  refine one_ne_zero (hli 1 1 ?_).1
  ext i
  fin_cases i <;> simp

/-- The circle run through twice is no embedding of any chord diagram. -/
theorem not_doubledCircle (D : Finset (Sym2 Circle)) :
    ¬ IsEmbeddingOfChords D (circleDescent doubledCircleCurve) := fun h => by
  obtain ⟨hli, -⟩ := ((hasOnlyDoublePoints_circleDescent_iff contDiff_doubledCircleCurve
    periodic_doubledCircleCurve).1 h.2.2.2.1).2 0 Real.pi doubledCircleCurve_zero_eq_pi
      not_exists_zero_sub_pi
  rw [deriv_doubledCircleCurve_zero_eq_pi, LinearIndependent.pair_iff] at hli
  exact one_ne_zero (hli 1 (-1) (by simp)).1

end Knot.ChordEmbeddingSanity
