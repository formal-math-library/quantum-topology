/-
Homotopies relative to fixed points, composed.
-/
import Mathlib.Topology.Homotopy.Basic

/-!
# Composites of homotopies relative to fixed points

* `ContinuousMap.HomotopicRel.comp_fixing`: homotopies relative to a set compose, when the maps
  applied first fix the set.
* `ContinuousMap.HomotopicRel.iterate_fixing`: iterates of homotopic maps that fix the set are
  homotopic relative to it.
-/

open Set unitInterval

namespace ContinuousMap.HomotopicRel

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {S : Set X}

/-- Maps homotopic relative to `S` after maps homotopic relative to `S`, the latter fixing `S`,
are homotopic relative to `S`. -/
theorem comp_fixing {f f' : C(X, Y)} {h h' : C(X, X)} (hf : f.HomotopicRel f' S)
    (hh : h.HomotopicRel h' S) (hfix : ∀ x ∈ S, h x = x) :
    (f.comp h).HomotopicRel (f'.comp h') S := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hh
  refine ⟨⟨F.toHomotopy.comp G.toHomotopy, fun t x hx => ?_⟩⟩
  show F (t, G (t, x)) = f (h x)
  rw [G.eq_fst t hx, hfix x hx, F.eq_fst t hx]

/-- Iterates of homotopic maps fixing `S` are homotopic relative to `S`. -/
theorem iterate_fixing {f f' : C(X, X)} (hf : f.HomotopicRel f' S) (hfix : ∀ x ∈ S, f x = x)
    (m : ℕ) {a a' : C(X, X)} (ha : ⇑a = (⇑f)^[m]) (ha' : ⇑a' = (⇑f')^[m]) :
    a.HomotopicRel a' S := by
  induction m generalizing a a' with
  | zero =>
    obtain rfl : a = a' := DFunLike.coe_injective (ha.trans ha'.symm)
    exact HomotopicRel.refl a
  | succ m ih =>
    let b : C(X, X) := ⟨(⇑f)^[m], f.continuous.iterate m⟩
    let b' : C(X, X) := ⟨(⇑f')^[m], f'.continuous.iterate m⟩
    obtain rfl : a = f.comp b := DFunLike.coe_injective (ha.trans (Function.iterate_succ' _ m))
    obtain rfl : a' = f'.comp b' :=
      DFunLike.coe_injective (ha'.trans (Function.iterate_succ' _ m))
    exact comp_fixing hf (ih rfl rfl) fun x hx => Function.iterate_fixed (hfix x hx) m

end ContinuousMap.HomotopicRel
