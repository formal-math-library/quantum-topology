/-
Closed braids about an axis and the conjugacy classes of braids.
-/
import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.Braid.ConfLoop.AngularClosure
import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Canon.Lemmas.Knot.Transverse.MarkovConverse

/-!
# Closed braids about an axis and conjugacy classes

The closed braids of degree `n` about an axis, up to isotopies through closed braids, correspond to
the conjugacy classes of the braid group on `n` strands: a closed braid corresponds to the class of
the braids that it represents.

## Main results

* `Checks.GeometricBraid.representsBraid_iff_isConj`: the braids that a closed braid represents form
  one conjugacy class.
* `Checks.GeometricBraid.exists_correspondence`: the correspondence.
-/

open Set
open scoped Manifold Real

namespace Checks.GeometricBraid

open Knot Knot.Link Braid

variable {m m' n : ℕ}

/-- If closed braids of two words are isotopic through closed braids, the words represent conjugate
braids. -/
theorem isConj_of_braidIsotopic {w w' : List (Fin (n - 1) × Bool)}
    {C C' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hC : IsClosedBraid w C)
    (hC' : IsClosedBraid w' C') (h : BraidIsotopic C C') :
    IsConj (BraidGroup.mk n (FreeGroup.mk w)) (BraidGroup.mk n (FreeGroup.mk w')) := by
  obtain _ | n := n
  · have : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [Subsingleton.elim (BraidGroup.mk 0 (FreeGroup.mk w)) (BraidGroup.mk 0 (FreeGroup.mk w'))]
  obtain ⟨σ, F, hF, h0, h1, hb⟩ := h
  refine IsHolonomyOf.isConj_of_family (Γ := fun u i => F u i) (fun i => (hF i).continuous)
    (fun u _ => ?_) ?_ ?_
  · obtain ⟨M, hM⟩ := IsBraided.exists_isWinding_interp (hb u)
    simpa using hM M le_rfl 0 0 ⟨le_rfl, zero_le_one⟩
  · simp only [h0]
    exact (hC.reindex σ).isHolonomyOf
  · simp only [h1]
    exact hC'.isHolonomyOf

/-- Braid isotopic links turn equally often around the axis. -/
theorem totalTurn_eq_of_braidIsotopic {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : BraidIsotopic L L') : totalTurn L = totalTurn L' := by
  obtain ⟨σ, h⟩ := h
  rw [← totalTurn_eq_of_joinedThrough h]
  exact (Equiv.sum_comp σ fun i => ∫ t in (0 : ℝ)..2 * π,
    (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) / (L i t 0 ^ 2 + L i t 1 ^ 2)).symm

/-- A link that represents a braid on `n` strands is a closed braid of degree `n`: it turns `n`
times around the axis. -/
theorem isClosedBraidAboutAxis_and_totalTurn {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β : BraidGroup n} (h : L.RepresentsBraid β) :
    L.IsClosedBraidAboutAxis ∧ totalTurn L = n * (2 * π) := by
  obtain ⟨w, C, -, hC, hLC⟩ := h.exists_braidIsotopic
  obtain ⟨σ, hσ⟩ := hLC.symm
  exact ⟨hσ.symm.left, (totalTurn_eq_of_braidIsotopic hLC).trans hC.totalTurn_eq⟩

/-- A closed braid of degree `n` represents a braid on `n` strands. -/
theorem exists_representsBraid {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L.IsClosedBraidAboutAxis) (hn : totalTurn L = n * (2 * π)) :
    ∃ β : BraidGroup n, L.RepresentsBraid β := by
  obtain ⟨N, w, C, hC, hLC⟩ := IsBraided.exists_isClosedBraid_joinedThrough h
  have e := hn.symm.trans ((totalTurn_eq_of_joinedThrough hLC).trans hC.totalTurn_eq)
  obtain rfl : n = N := by exact_mod_cast mul_right_cancel₀ (by positivity) e
  obtain ⟨F, hF, h0, h1, hb⟩ := hLC
  exact ⟨_, w, C, 1, F, rfl, hC, hF, h0, h1, hb⟩

/-- **Isotopic closed braids.** Two closed braids about the axis are isotopic through such closed
braids, up to the numbering of their components, if and only if the braids that they represent are
conjugate. -/
theorem exists_braidIsotopic_iff_isConj {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {β β' : BraidGroup n}
    (h : L.RepresentsBraid β) (h' : L'.RepresentsBraid β') :
    (∃ e : m = m', BraidIsotopic (e ▸ L) L') ↔ IsConj β β' := by
  obtain ⟨w, C, rfl, hC, hLC⟩ := h.exists_braidIsotopic
  obtain ⟨w', C', rfl, hC', hLC'⟩ := h'.exists_braidIsotopic
  constructor
  · rintro ⟨rfl, e⟩
    exact isConj_of_braidIsotopic hC hC' ((hLC.symm.trans e).trans hLC')
  · intro e
    obtain ⟨γ, hγ⟩ := isConj_iff.1 e
    obtain ⟨rfl, e⟩ := hC.exists_braidIsotopic_conj γ hγ.symm hC'
    exact ⟨rfl, (hLC.trans e).trans hLC'.symm⟩

/-- **The braids that a closed braid represents** form one conjugacy class. -/
theorem representsBraid_iff_isConj {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β β' : BraidGroup n} (h : L.RepresentsBraid β) : L.RepresentsBraid β' ↔ IsConj β β' := by
  refine ⟨fun h' => (exists_braidIsotopic_iff_isConj h h').1
    ⟨rfl, IsBraided.braidIsotopic_refl (isClosedBraidAboutAxis_and_totalTurn h).1⟩, fun e => ?_⟩
  obtain ⟨m', L', -, h'⟩ := exists_isTransverse_representsBraid β'
  obtain ⟨rfl, e⟩ := (exists_braidIsotopic_iff_isConj h h').2 e
  obtain ⟨w, C, hw, hC, hLC⟩ := h'.exists_braidIsotopic
  obtain ⟨σ, F, hF, h0, h1, hb⟩ := e.trans hLC
  exact ⟨w, C, σ, F, hw, hC, hF, h0, h1, hb⟩

/-- **Closed braids and conjugacy classes.** The closed braids of degree `n` about the axis, up to
isotopy through closed braids and the numbering of the components, correspond to the conjugacy
classes of the braid group on `n` strands, a closed braid to the class of the braids that it
represents. -/
theorem exists_correspondence (n : ℕ) :
    ∃ Φ : {p : Σ m, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m //
        p.2.IsClosedBraidAboutAxis ∧ totalTurn p.2 = n * (2 * π)} → ConjClasses (BraidGroup n),
      Function.Surjective Φ ∧ (∀ p β, Φ p = ConjClasses.mk β ↔ p.1.2.RepresentsBraid β) ∧
        ∀ p q, Φ p = Φ q ↔ ∃ e : p.1.1 = q.1.1, BraidIsotopic (e ▸ p.1.2) q.1.2 := by
  choose β hβ using fun p : {p : Σ m, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m //
    p.2.IsClosedBraidAboutAxis ∧ totalTurn p.2 = n * (2 * π)} =>
      exists_representsBraid p.2.1 p.2.2
  have key : ∀ p b, ConjClasses.mk (β p) = ConjClasses.mk b ↔ p.1.2.RepresentsBraid b := fun p b =>
    ConjClasses.mk_eq_mk_iff_isConj.trans (representsBraid_iff_isConj (hβ p)).symm
  refine ⟨fun p => ConjClasses.mk (β p), fun c => ?_, key, fun p q =>
    ConjClasses.mk_eq_mk_iff_isConj.trans (exists_braidIsotopic_iff_isConj (hβ p) (hβ q)).symm⟩
  obtain ⟨b, rfl⟩ := ConjClasses.exists_rep c
  obtain ⟨m, L, -, h⟩ := exists_isTransverse_representsBraid b
  exact ⟨⟨⟨m, L⟩, isClosedBraidAboutAxis_and_totalTurn h⟩, (key _ b).2 h⟩

end Checks.GeometricBraid
