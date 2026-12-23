/-
Homotopies of paths read off a map of the square.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Paths in the image of a square

Two paths in the square with the same ends are homotopic, so their images under a continuous map
are.  The paths are compared point by point, so that no change of their ends is needed.

* `FactorizationHomology.homotopic_of_square`: two paths that are images of paths of the square
  with the same ends are homotopic.
* `FactorizationHomology.homotopic_sides`: one side of a square is homotopic to the other three.
-/

open unitInterval

namespace FactorizationHomology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A path composed of images of paths is the image of their composite. -/
theorem trans_apply_eq {x y z : X} {a b c : Y} {γ : Path x y} {γ' : Path y z} {p : Path a b}
    {p' : Path b c} {K : Y → X} (h : ∀ t, γ t = K (p t)) (h' : ∀ t, γ' t = K (p' t)) (t : I) :
    (γ.trans γ') t = K ((p.trans p') t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

/-- Two paths that are the images of paths of the square with the same ends are homotopic. -/
theorem homotopic_of_square {x y : X} {γ δ : Path x y} {a b : I × I} (p q : Path a b)
    {K : I × I → X} (hK : Continuous K) (hγ : ∀ t, γ t = K (p t)) (hδ : ∀ t, δ t = K (q t)) :
    γ.Homotopic δ := by
  obtain rfl : x = K a := by rw [← γ.source, hγ, p.source]
  obtain rfl : y = K b := by rw [← γ.target, hγ, p.target]
  obtain rfl : γ = p.map hK := Path.ext (funext hγ)
  obtain rfl : δ = q.map hK := Path.ext (funext hδ)
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact (SimplyConnectedSpace.paths_homotopic p q).map ⟨K, hK⟩

/-- One side of a square is homotopic to the other three sides. -/
theorem exists_sides {x y : X} (γ : Path x y) {K : I × I → X} (hK : Continuous K)
    (hγ : ∀ t, γ t = K (t, 0)) :
    ∃ δ : Path x y, γ.Homotopic δ ∧
      ∀ t, ∃ q : I × I, (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 1) ∧ δ t = K q := by
  let bottom : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let top : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((1 : I), (1 : I)) (1, 0) :=
    ⟨⟨fun t => (1, σ t), by fun_prop⟩, by simp, by simp⟩
  obtain rfl : x = K (0, 0) := by rw [← γ.source, hγ]
  obtain rfl : y = K (1, 0) := by rw [← γ.target, hγ]
  refine ⟨((left.trans top).trans right).map hK,
    homotopic_of_square bottom ((left.trans top).trans right) hK hγ fun _ => rfl,
    fun t => ⟨((left.trans top).trans right) t, ?_, rfl⟩⟩
  rw [Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply]
    split_ifs
    exacts [Or.inl rfl, Or.inr (Or.inr rfl)]
  · exact Or.inr (Or.inl rfl)

end FactorizationHomology
