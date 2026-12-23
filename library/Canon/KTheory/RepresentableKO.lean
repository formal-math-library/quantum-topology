/-
Representable real K-theory of a space.
-/
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Real K-theory by Fredholm operators

By Atiyah and Jänich the Fredholm operators of a separable infinite-dimensional real Hilbert space
classify `KO⁰`, and by Kuiper its invertible operators form a contractible space.  So `KO^{-q}(X)`
is the set of homotopy classes of families of Fredholm operators over `X × B^q` that are
invertible over `X × S^{q-1}`, and Bott periodicity gives the remaining degrees.

## Main definitions

* `KTheory.FredholmFamily q X`: families of Fredholm operators over `X × B^q`.
* `KTheory.KOClasses n X`: the underlying set of the group `KO^n(X)`, with its pullback.
-/

open unitInterval

noncomputable section

universe u

namespace KTheory

/-- The separable infinite-dimensional real Hilbert space `ℓ²`. -/
abbrev RealHilbert : Type := lp (fun _ : ℕ => ℝ) 2

/-- A continuous family, in the norm topology, of Fredholm operators of a real Hilbert space over
`X × B^q`, invertible over `X × S^{q-1}`; for `q = 0` the sphere is empty.

See more: standard textbooks -/
@[ext]
structure FredholmFamily (q : ℕ) (X : Type u) [TopologicalSpace X] where
  /-- The operators. -/
  toMap : C(X × Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
    RealHilbert →L[ℝ] RealHilbert)
  isFredholm : ∀ z, (toMap z).IsFredholm
  isUnit_of_norm_eq_one : ∀ z, ‖(z.2 : EuclideanSpace ℝ (Fin q))‖ = 1 → IsUnit (toMap z)

namespace FredholmFamily

variable {q : ℕ} {X : Type u} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]

/-- The family over `Y` pulled back from `X` along a map. -/
def pullback (g : C(Y, X)) (F : FredholmFamily q X) : FredholmFamily q Y where
  toMap := F.toMap.comp (g.prodMap (ContinuousMap.id _))
  isFredholm z := F.isFredholm _
  isUnit_of_norm_eq_one z h := F.isUnit_of_norm_eq_one _ h

/-- Two families are homotopic if a family over `X × [0, 1]` restricts to them at the ends. -/
def Homotopic (F₀ F₁ : FredholmFamily q X) : Prop :=
  ∃ F : FredholmFamily q (X × I),
    F.pullback (Y := X) ⟨fun x => (x, 0), by fun_prop⟩ = F₀ ∧
      F.pullback (Y := X) ⟨fun x => (x, 1), by fun_prop⟩ = F₁

/-- Pullback respects homotopy. -/
theorem Homotopic.pullback (g : C(Y, X)) {F₀ F₁ : FredholmFamily q X} (h : F₀.Homotopic F₁) :
    (F₀.pullback g).Homotopic (F₁.pullback g) := by
  obtain ⟨F, rfl, rfl⟩ := h
  exact ⟨F.pullback (g.prodMap (ContinuousMap.id I)), rfl, rfl⟩

end FredholmFamily

/-- The number `q` in `{0, …, 7}` congruent to `-n` modulo eight. -/
def koShift (n : ℤ) : ℕ :=
  (-n % 8).toNat

/-- The underlying set of the real K-group `KO^n(X)`: homotopy classes of families of Fredholm
operators over `X × B^q`, invertible over `X × S^{q-1}`, for `0 ≤ q ≤ 7` congruent to `-n`
modulo eight.

See more: standard textbooks
Convention: representable real K-theory, through the Atiyah–Jänich classifying space and Bott periodicity; only the set and its pullbacks are recorded, not the sum. -/
def KOClasses (n : ℤ) (X : Type u) [TopologicalSpace X] : Type u :=
  Quot (FredholmFamily.Homotopic (q := koShift n) (X := X))

/-- The map `KO^n(X) → KO^n(Y)` of a continuous map `Y → X`.

See more: standard textbooks -/
def KOClasses.pullback {n : ℤ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(Y, X)) : KOClasses n X → KOClasses n Y :=
  Quot.map (FredholmFamily.pullback g) fun _ _ h => h.pullback g

end KTheory

end
