/-
Tests for the number of components of a link.
-/
import Canon.Knot.NumComponents
import Canon.Knot.Standard
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.BorromeanRings

namespace Knot

namespace Link

open scoped Manifold
open Metric

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The number of components is the number of circles that make up the link: a link with `n`
circles in a Hausdorff manifold has `n` components. -/
theorem numComponents_eq [T2Space M] (L : Link I M n) : L.numComponents = n :=
  L.card_connectedComponents_carrier

/-- The number of components depends only on the image of the link: two links with the same
image, whatever their parametrizations, orientations and numbers of circles, have the same
number of components. -/
theorem numComponents_congr {n' : ℕ} (L : Link I M n) (L' : Link I M n')
    (h : L.carrier = L'.carrier) : L.numComponents = L'.numComponents := by
  unfold numComponents
  rw [h]

/-- The image determines the number of circles: two links of a Hausdorff manifold with the same
image are made of the same number of circles. -/
theorem eq_of_carrier_eq [T2Space M] {n' : ℕ} (L : Link I M n) (L' : Link I M n')
    (h : L.carrier = L'.carrier) : n = n' := by
  rw [← numComponents_eq L, ← numComponents_eq L', numComponents_congr L L' h]

/-- A knot is a link with one component: in a Hausdorff manifold the number of components is `1`
exactly for the links made of one circle. -/
theorem numComponents_eq_one_iff [T2Space M] (L : Link I M n) : L.numComponents = 1 ↔ n = 1 := by
  rw [numComponents_eq]

/-- The number of components vanishes exactly for the empty link. -/
theorem numComponents_eq_zero_iff [T2Space M] (L : Link I M n) :
    L.numComponents = 0 ↔ L.carrier = ∅ := by
  rw [numComponents_eq]
  constructor
  · rintro rfl
    simp [carrier]
  · intro h
    by_contra hn
    have hi : (L.carrier).Infinite := L.infinite_carrier ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [h] at hi
    exact hi Set.finite_empty

/-- A link without circles has no components, in any manifold: its image is empty. -/
theorem numComponents_of_isEmpty (L : Link I M 0) : L.numComponents = 0 := by
  have h : L.carrier = ∅ := by simp [carrier]
  have he : IsEmpty ↥L.carrier := by
    rw [h]
    infer_instance
  have he' : IsEmpty (ConnectedComponents ↥L.carrier) :=
    ⟨fun c => Quotient.inductionOn c fun x => he.false x⟩
  exact Nat.card_of_isEmpty

/-- A sublink made of `m` of the circles of a link has `m` components. -/
theorem numComponents_sublink [T2Space M] {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) :
    (L.sublink f).numComponents = m :=
  numComponents_eq _

/-- A sublink has at most as many components as the link. -/
theorem numComponents_sublink_le [T2Space M] {m : ℕ} (L : Link I M n) (f : Fin m ↪ Fin n) :
    (L.sublink f).numComponents ≤ L.numComponents := by
  rw [numComponents_eq, numComponents_eq]
  simpa using Fintype.card_le_of_embedding f

end General

/-! ### Links of 3-space -/

/-- The unknot has one component. -/
theorem numComponents_unknot : unknot.numComponents = 1 :=
  numComponents_eq _

/-- The left-handed trefoil has one component. -/
theorem numComponents_leftTrefoil : leftTrefoil.numComponents = 1 :=
  numComponents_eq _

/-- The Hopf link has two components. -/
theorem numComponents_hopfLink : hopfLink.numComponents = 2 :=
  numComponents_eq _

/-- The trivial link made of `n` circles has `n` components. -/
theorem numComponents_trivialLink (n : ℕ) : (trivialLink n).numComponents = n :=
  numComponents_eq _

/-- The number of components does not see how the circles are linked: the Hopf link and the
trivial link of two circles have the same number. -/
theorem numComponents_hopfLink_eq_trivialLink :
    hopfLink.numComponents = (trivialLink 2).numComponents := by
  rw [numComponents_hopfLink, numComponents_trivialLink]

/-- A link of 3-space without circles has no components. -/
theorem numComponents_of_zero
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    L.numComponents = 0 :=
  numComponents_eq _

/-- The mirror image of a link has as many components as the link. -/
theorem numComponents_mirror {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.mirror.numComponents = L.numComponents := by
  rw [numComponents_eq, numComponents_eq]

/-! ### Links of the 3-sphere -/

/-- A link of 3-space has as many components as the same link seen in the 3-sphere. -/
theorem numComponents_toSphere {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.numComponents = L.numComponents := by
  rw [numComponents_eq, numComponents_eq]

/-- The Hopf link of the 3-sphere has two components. -/
theorem numComponents_toSphere_hopfLink : hopfLink.toSphere.numComponents = 2 :=
  numComponents_eq _

/-- The Borromean rings, a link of the 3-sphere, have three components. -/
theorem numComponents_borromeanRings : borromeanRings.numComponents = 3 :=
  numComponents_eq _

end Link

end Knot
