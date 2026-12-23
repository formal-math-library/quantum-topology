/-
Linking numbers of a link that closes a given braid, read from any word of the braid.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking
import Canon.Lemmas.ReshetikhinTuraev.LabelledLinking

/-!
# Linking numbers from any word of a braid

The linking matrix at the components through two given slots depends on a word only through its
braid, and it gives the linking numbers of every link isotopic to a closed braid of that braid.

## Main results

* `Export.linkingMatrix_mk_congr`: two words of one braid.
* `Export.sphereLinkingNumber_of_closedBraidFrom`: linking numbers in the 3-sphere.
-/

open scoped Manifold

namespace Export

open ReshetikhinTuraev

variable {n : ℕ}

/-- The signed number of crossings of the strands from two slots depends only on the braid. -/
theorem crossing_congr {w u : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk u))
    (a b : Fin n) : crossing w a b = crossing u a b := by
  classical
  have key : ∀ s : Finset (Fin n),
      (∑ x ∈ s, ∑ y ∈ s, crossing w x y) = ∑ x ∈ s, ∑ y ∈ s, crossing u x y := by
    intro s
    have hsum : ∀ v : List (Fin (n - 1) × Bool), 2 * Braid.weightedExponent
        (fun x y => if x = true ∧ y = true then 1 else 0) v (fun k => decide (k ∈ s)) =
        ∑ x ∈ s, ∑ y ∈ s, crossing v x y := by
      intro v
      have h2 := two_mul_weightedExponent_diag true (fun k => decide (k ∈ s)) v 1
      refine h2.trans ?_
      simp [crossing, Finset.sum_ite_mem, ite_mul]
    rw [← hsum w, ← hsum u, Braid.weightedExponent_congr _ h]
  have h1 := key {a}
  have h2 := key {b}
  simp only [Finset.sum_singleton] at h1 h2
  rcases eq_or_ne a b with rfl | hab
  · exact h1
  · have h3 := key {a, b}
    simp only [Finset.sum_pair hab] at h3
    have hw := crossing_comm w a b
    have hu := crossing_comm u a b
    omega

/-- The linking matrix at the components through two given slots depends only on the braid. -/
theorem linkingMatrix_mk_congr {w u : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk u))
    (a b : Fin n) : linkingMatrix w (Component.mk w a) (Component.mk w b) =
      linkingMatrix u (Component.mk u a) (Component.mk u b) := by
  have hp : Braid.strandPerm w = Braid.strandPerm u := by
    rw [Braid.strandPerm_eq_toPerm_inv, Braid.strandPerm_eq_toPerm_inv, h]
  have hiff : ∀ x c,
      Component.mk w x = Component.mk w c ↔ Component.mk u x = Component.mk u c :=
    fun x c => by rw [Component.mk_eq_mk_iff, Component.mk_eq_mk_iff, hp]
  simp only [linkingMatrix, hiff, crossing_congr h]

/-- A link of the 3-sphere that is isotopic to a closed braid has, at two different components,
the linking number that any word of the same braid gives at their slots. -/
theorem sphereLinkingNumber_of_closedBraidFrom {w u : List (Fin (n - 1) × Bool)} {m : ℕ}
    {f : Fin m → Fin n}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk u))
    (hL₀ : Braid.IsClosedBraidFrom w f L₀) (hiso : L.IsotopicB L₀.toSphere) {a b : Fin m}
    (hab : a ≠ b) :
    L.sphereLinkingNumber a b = linkingMatrix u (Component.mk u (f a)) (Component.mk u (f b)) := by
  rw [hiso.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_toSphere,
    linkingNumber_eq_linkingMatrix hL₀ hab, linkingMatrix_mk_congr h]

/-- When the permutation of a word is trivial, a bijective numbering of the slots meets every cycle
once. -/
theorem existsUnique_sameCycle_of_eq_one {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {f : Fin m → Fin n}
    (hp : Braid.strandPerm w = 1) (hf : Function.Bijective f) (k : Fin n) :
    ∃! c, (Braid.strandPerm w).SameCycle (f c) k := by
  simpa [hp] using hf.existsUnique k

end Export
