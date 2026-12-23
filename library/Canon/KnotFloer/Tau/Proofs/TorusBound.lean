/-
The bound of the grid invariant of torus knots by inserted letters.
-/
import Canon.Knot.Torus.Witnesses.Mirror
import Canon.KnotFloer.Tau.Proofs.LetterBound
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.HatTauUnknot
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.Knot.TorusKnotDiagram

/-!
# The genus bound for torus knots

The word of `T(p, q)` is the word of the unknot with `(p - 1) (q - 1)` letters inserted, and
likewise for the mirror images, so the levels of classes differ by at most `(p - 1) (q - 1) / 2`.

## Main results

* `Grid.Diagram.Presents.drawsWord`: a presentation draws every closed braid of its knot.
* `Grid.Diagram.hasHatCycle_torusKnot`, `Grid.Diagram.hasHatCycle_torusKnot_bounds`: the bound.
-/

open scoped Manifold

namespace Grid

variable {s : ℕ}

namespace Diagram

variable {n : ℕ}

/-- A presentation of a knot draws the word of every closed braid of it. -/
theorem Presents.drawsWord {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : G.Presents K)
    {u : List (Fin (s - 1) × Bool)}
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hC : Braid.IsClosedBraid u C) (hCK : C.toSphere.IsotopicB K) :
    IsCycleLabelling (Braid.strandPerm u) (fun _ => (0 : Fin 1)) ∧
      G.DrawsWord (fun _ => (0 : Fin 1)) u (fun _ => 0) := by
  obtain ⟨f, hf⟩ := hC
  obtain ⟨start, hs⟩ := presents_iff_exists_presentsAt.1 h
  obtain ⟨e, -⟩ := hs.exists_labelling
  refine ⟨⟨fun t => ⟨f 0, Subsingleton.elim _ t⟩, fun a b => ⟨fun _ => ?_, fun _ => rfl⟩⟩,
    ⟨e, fun _ => Subsingleton.elim _ _⟩, hs.lMarkovEquiv_closedBraid (fun _ => rfl)
      (fun _ => Subsingleton.elim _ _) hf hCK (fun _ => rfl) fun _ => Subsingleton.elim _ _⟩
  have key : ∀ k, (Braid.strandPerm u).SameCycle (f 0) k := fun k => by
    obtain ⟨c, hc, -⟩ := hf.1 k
    rwa [Subsingleton.elim c 0] at hc
  exact (key a).symm.trans (key b)

/-- The closed braid of the word of the torus knot. -/
theorem exists_isClosedBraid_torusKnot {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) q = 1) :
    ∃ C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid
        (List.replicate p ((List.finRange (q - 1)).map fun i => (i, true))).flatten C ∧
      C.toSphere.IsotopicB (Knot.torusKnot p q h) := by
  obtain ⟨K₀, ⟨w₀, L, hw₀, hL, hiso⟩, hK₀⟩ := Braid.exists_isClosure_torusBraid q p hq hp h
  obtain ⟨C, hC, hiso'⟩ := hL.exists_isotopic_of_mk_eq
    (w' := (List.replicate p ((List.finRange (q - 1)).map fun i => (i, true))).flatten)
    (hw₀.trans (by rw [Braid.ClosedBraid.mk_flatten_replicate, Braid.mk_map_true_eq_prod,
      Braid.torusBraid_natCast]))
  exact ⟨C, hC, hK₀ ▸ (hiso'.symm.trans hiso).toSphere⟩

/-- **The genus bound for torus knots.**  A diagram of `T(p, q)` or of `T(p, -q)` and a diagram of
the unknot have classes at levels at most `(p - 1) (q - 1) / 2` apart. -/
theorem hasHatCycle_torusKnot {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (b : Bool)
    (h : Int.gcd (p : ℤ) q = 1) (h' : Int.gcd (p : ℤ) (if b then (q : ℤ) else -(q : ℤ)) = 1)
    {m m' : ℕ} {U : Diagram (m + 2)} {G : Diagram (m' + 2)}
    (hU : U.Presents Knot.unknot.toSphere)
    (hG : G.Presents (Knot.torusKnot p (if b then (q : ℤ) else -(q : ℤ)) h')) {g : ℤ}
    (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) (j : Fin (m + 2)) (i : Fin (m' + 2)) (a : ℤ) :
    (U.HasHatCycle j a → G.HasHatCycle i (a + g)) ∧
      (G.HasHatCycle i a → U.HasHatCycle j (a + g)) := by
  set row : List (Fin (q - 1) × Bool) := (List.finRange (q - 1)).map fun i => (i, b) with hrow
  obtain ⟨C, hC, hCU⟩ : ∃ C, Braid.IsClosedBraid row C ∧
      C.toSphere.IsotopicB Knot.unknot.toSphere := by
    have h1 : Int.gcd ((1 : ℕ) : ℤ) q = 1 := by simp
    obtain ⟨C, hC, hCT⟩ := exists_isClosedBraid_torusKnot le_rfl hq h1
    simp only [List.replicate_one, List.flatten_singleton] at hC
    cases b
    · refine ⟨C.mirror, by simpa [hrow, List.map_map, Function.comp_def] using hC.mirror,
        (Knot.mirror_toSphere_isotopic_torusKnot_neg _ _ h1 (by simp) C hCT).trans
          (Knot.torusKnot_isotopic_unknot_of_dvd _ _ _ (Or.inl (one_dvd _)))⟩
    · exact ⟨C, hC, hCT.trans (Knot.torusKnot_isotopic_unknot_of_dvd _ _ _ (Or.inl (one_dvd _)))⟩
  obtain ⟨D, hD, hDG⟩ : ∃ D, Braid.IsClosedBraid (List.replicate p row).flatten D ∧
      D.toSphere.IsotopicB (Knot.torusKnot p (if b then (q : ℤ) else -(q : ℤ)) h') := by
    obtain ⟨D, hD, hDT⟩ := exists_isClosedBraid_torusKnot hp hq h
    cases b
    · exact ⟨D.mirror,
        by simpa [hrow, List.map_flatten, List.map_replicate, List.map_map, Function.comp_def]
          using hD.mirror,
        Knot.mirror_toSphere_isotopic_torusKnot_neg _ _ h h' D hDT⟩
    · exact ⟨D, hD, hDT⟩
  obtain ⟨hw, hUw⟩ := hU.drawsWord hC hCU
  obtain ⟨hv, hGv⟩ := hG.drawsWord hD hDG
  refine hasHatCycle_of_sublist hU.comp_eq hG.comp_eq ?_ ?_ hw hv hUw hGv j i a
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [List.replicate_succ, List.flatten_cons]
    exact List.sublist_append_left _ _
  · simp [hrow, Nat.cast_sub (by omega : 1 ≤ q), hg]
    ring

/-- **The levels of `T(p, q)` and `T(p, -q)`**: some class has a level at most
`(p - 1) (q - 1) / 2`, and none a level below `-(p - 1) (q - 1) / 2`. -/
theorem hasHatCycle_torusKnot_bounds {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (b : Bool)
    (h : Int.gcd (p : ℤ) q = 1) (h' : Int.gcd (p : ℤ) (if b then (q : ℤ) else -(q : ℤ)) = 1)
    {m : ℕ} {G : Diagram (m + 2)}
    (hG : G.Presents (Knot.torusKnot p (if b then (q : ℤ) else -(q : ℤ)) h')) {g : ℤ}
    (hg : 2 * g = ((p : ℤ) - 1) * ((q : ℤ) - 1)) (i : Fin (m + 2)) :
    G.HasHatCycle i g ∧ ∀ a, G.HasHatCycle i a → -g ≤ a := by
  have hU : unknotTwo.Presents Knot.unknot.toSphere :=
    ((presentsAt_toSphere unknotTwo_bijective
      (isGridCurve_gridLink _ _ unknotTwo_injective)).of_isotopic
      isotopic_gridLink_unknotTwo.toSphere).presents
  refine ⟨?_, fun a ha => ?_⟩
  · simpa using (hasHatCycle_torusKnot hp hq b h h' hU hG hg 0 i 0).1
      (unknotTwo_hasHatCycle_zero 0)
  · have := (hasHatCycle_unknotTwo_iff 0 (a + g)).1
      ((hasHatCycle_torusKnot hp hq b h h' hU hG hg 0 i a).2 ha)
    omega

end Diagram

end Grid
