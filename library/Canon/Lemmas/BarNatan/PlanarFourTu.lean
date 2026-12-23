/-
The planar operation on cobordisms carries the `4Tu` relation of a hole to zero.
-/
import Canon.Lemmas.BarNatan.PlanarTubeMap
import Canon.Lemmas.BarNatan.ReidemeisterOne

/-!
# The planar operation and the `4Tu` relation

Placing cobordisms into the holes of an arc diagram is compatible with the relation `4Tu`: when
the cobordism of one hole runs through the four terms of a `4Tu` relation, the signed sum of the
results vanishes in `Cob3l k` (`BarNatan.ArcDiagram.sum_fourTu_map`).

The four terms are the composites of a cobordism with the four tubes between the new loops of the
hole.  By the interchange law the tubes may be placed into the diagram first; a tube in one hole,
next to product cobordisms in the other holes, is a tube of the result followed by a renaming of
the loops (`BarNatan.ArcDiagram.map_tubeN`), so that the four results are the four terms of a
`4Tu` relation of the result.
-/

namespace BarNatan

variable {k : ℕ}

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {O O' : ∀ i, Smoothing (ks i)}

/-- A cobordism placed into a hole after a tube between two of `n i` new loops, where only one
hole has new loops, and four of them: the result is a tube of the result, followed by one
cobordism that does not depend on the tube. -/
theorem map_tubeN_comp (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (ht : D.IsCheckerboard t)
    (hD : ∀ (P : ∀ i, Smoothing (ks i)) (q : Fin k), (D.smoothing P).pair q = D.smoothingPair P q)
    (n : ι → ℕ) (i₀ : ι) (hn₀ : n i₀ = 4) (hn : ∀ i, i ≠ i₀ → n i = 0)
    (F : ∀ i, Cobordism ((O i).addLoops (n i)) (O' i)) (a b : Fin 4) (hab : a ≠ b) :
    D.map (fun i => (Cobordism.tubeN (O i) (n i) a b).comp (F i)) =
      (Cobordism.tube (D.smoothing O) a b).comp ((D.tubeRelabel O n).comp (D.map F)) := by
  rw [D.map_comp t ht (hD O) (hD _) (hD O') (fun i => Cobordism.tubeN (O i) (n i) a b) F,
    D.map_tubeN (hD O) n i₀ hn₀ hn a b hab, Cobordism.comp_assoc]

omit [Fintype ι] in
/-- The cobordisms that a term of a `4Tu` relation of the hole `i₀` places into the holes, a
tube followed by `E` in the hole `i₀` and `c i` in the other holes, all begin with the tube
`Cobordism.tubeN` of their hole, followed by a cobordism that does not depend on the tube, when
the hole `i₀` has four new loops and the other holes have none. -/
theorem exists_comp_tubeN_eq (c : ∀ i, Cobordism (O i) (O' i)) (i₀ : ι)
    (E : Cobordism ((O i₀).addLoops 4) (O' i₀)) (n : ι → ℕ) (hn₀ : n i₀ = 4)
    (hn : ∀ i, i ≠ i₀ → n i = 0) (i : ι) :
    ∃ F : Cobordism ((O i).addLoops (n i)) (O' i), ∀ a b : Fin 4,
      (Cobordism.tubeN (O i) (n i) a b).comp F =
        Function.update c i₀ ((Cobordism.tube (O i₀) a b).comp E) i := by
  by_cases h : i = i₀
  · subst h
    have key : ∀ (m : ℕ), m = 4 → ∃ F : Cobordism ((O i).addLoops m) (O' i), ∀ a b : Fin 4,
        (Cobordism.tubeN (O i) m a b).comp F = (Cobordism.tube (O i) a b).comp E := by
      intro m hm
      subst hm
      exact ⟨E, fun a b => by rw [Cobordism.tubeN_four]⟩
    obtain ⟨F, hF⟩ := key (n i) hn₀
    exact ⟨F, fun a b => by rw [Function.update_self, hF]⟩
  · have key : ∀ (m : ℕ), m = 0 → ∃ F : Cobordism ((O i).addLoops m) (O' i), ∀ a b : ℕ,
        (Cobordism.tubeN (O i) m a b).comp F = c i := by
      intro m hm
      subst hm
      exact ⟨(Cobordism.dropLoops (O i)).comp (c i), fun a b => by
        rw [← Cobordism.comp_assoc, Cobordism.tubeN_zero_comp_dropLoops, Cobordism.id_comp]⟩
    obtain ⟨F, hF⟩ := key (n i) (hn i h)
    exact ⟨F, fun a b => by rw [Function.update_of_ne h, hF]⟩

/-- **The planar operation respects the relation `4Tu`.**  In an arc diagram with a checkerboard
typing whose results are crossingless, placing the four terms of a `4Tu` relation into the hole
`i₀`, next to fixed cobordisms `c i` in the other holes, gives four cobordisms whose signed sum
vanishes in `Cob3l k`. -/
theorem sum_fourTu_map (D : ArcDiagram ι ks k) (t : ArcEnd ι ks k → Bool)
    (ht : D.IsCheckerboard t)
    (hD : ∀ (P : ∀ i, Smoothing (ks i)) (q : Fin k), (D.smoothing P).pair q = D.smoothingPair P q)
    (i₀ : ι) (c : ∀ i, Cobordism (O i) (O' i)) (E : Cobordism ((O i₀).addLoops 4) (O' i₀)) :
    (fourTuTerms.map fun s => s.1 • Cob3l.homMk (D.map
      (Function.update c i₀ ((Cobordism.tube (O i₀) s.2.1 s.2.2).comp E)))).sum = 0 := by
  have hn₀ : (fun i => if i = i₀ then 4 else 0 : ι → ℕ) i₀ = 4 := if_pos rfl
  have hn : ∀ i, i ≠ i₀ → (fun i => if i = i₀ then 4 else 0 : ι → ℕ) i = 0 := fun i hi =>
    if_neg hi
  choose F hF using exists_comp_tubeN_eq c i₀ E _ hn₀ hn
  have key : ∀ a b : Fin 4, a ≠ b →
      D.map (Function.update c i₀ ((Cobordism.tube (O i₀) a b).comp E)) =
        (Cobordism.tube (D.smoothing O) a b).comp
          ((D.tubeRelabel O fun i => if i = i₀ then 4 else 0).comp (D.map F)) := by
    intro a b hab
    rw [← D.map_tubeN_comp t ht hD _ i₀ hn₀ hn F a b hab]
    exact congrArg D.map (funext fun i => (hF i a b).symm)
  have h4 := Cob3l.homMk_fourTu
    ((D.tubeRelabel O fun i => if i = i₀ then 4 else 0).comp (D.map F))
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul]
  rw [key 0 1 (by decide), key 2 3 (by decide), key 0 2 (by decide), key 1 3 (by decide)]
  rw [← add_assoc, h4]
  abel

end ArcDiagram

end BarNatan
