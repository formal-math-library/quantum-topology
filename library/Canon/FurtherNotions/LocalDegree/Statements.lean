/-
Preserving orientation at a point is having the local degree one there.
-/
import Canon.Topology.OrientationPreserving
import Canon.Topology.OrientationPreserving.LocalDegree

/-!
# Orientation-preserving maps have local degree one

`IsOrientationPreservingAt` asks for a deformation of the map into a translation near the point.
The local degree, `ComparisonTheorems.LocalDegree.HasLocalDegreeOn`, is defined by singular homology.  For
every map of a finite-dimensional real normed space to itself the first condition says that the
local degree is one.
-/

open AlgebraicTopology CategoryTheory Set

universe u

namespace ComparisonTheorems.LocalDegree

/-- **Preserving orientation is having the local degree one.**  Let `g` be any map of a real normed
space `E` of finite dimension `n` to itself, and `x` a point of `E`.

* For every open neighbourhood `W` of `x` the inclusion induces an isomorphism of
  `H_n(W, W ∖ {x}; ℤ)` to `H_n(E, E ∖ {x}; ℤ)`.
* The translation that carries `x` to `g x` induces an isomorphism of `H_n(E, E ∖ {x}; ℤ)` to
  `H_n(E, E ∖ {g x}; ℤ)`, and this group is infinite cyclic.
* One integer `d` is the local degree of `g` at `x` in every open neighbourhood `W` of `x` on which
  `g` is continuous and takes the value `g x` only at `x`, and no other integer is.
* The map `g` preserves orientation at `x`, in the sense that near `x` it can be deformed into a
  translation, if and only if in some such neighbourhood its local degree at `x` is one.
* In dimension zero both conditions hold for every `g`.

Catalogue: qt-thm-w-std-bridge-1-2-is-orientation-preserving-at
First proved or stated (we believe): Standard. -/
theorem isOrientationPreservingAt_iff_hasLocalDegreeOn_one {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : E → E) (x : E) :
    (∀ (W : Set E) (hx : x ∈ W), IsOpen W →
        IsIso (localHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (⟨x, hx⟩ : W) x
          (fun _ h => Subtype.ext h) (Module.finrank ℝ E))) ∧
      IsIso (localHomologyMap ⟨fun y => y + (g x - x), continuous_id.add continuous_const⟩ x (g x)
        (fun _ h => (eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)) (Module.finrank ℝ E)) ∧
      Nonempty (relativeHomology ℤ (univ : Set E) {g x}ᶜ (subset_univ _) (Module.finrank ℝ E) ≃ₗ[ℤ]
        ℤ) ∧
      (∃ d : ℤ, ∀ W : Set E, IsOpen W → x ∈ W → ContinuousOn g W →
        (∀ y ∈ W, g y = g x → y = x) → ∀ e : ℤ, HasLocalDegreeOn g W x e ↔ e = d) ∧
      (IsOrientationPreservingAt g x ↔ ∃ W : Set E, HasLocalDegreeOn g W x 1) ∧
      (Module.finrank ℝ E = 0 →
        IsOrientationPreservingAt g x ∧ ∃ W : Set E, HasLocalDegreeOn g W x 1) :=
  sorry

end ComparisonTheorems.LocalDegree
