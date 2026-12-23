/-
Shear-bend parameters of a pleated surface under a diagonal exchange.
-/
import Canon.Lemmas.Checks.FareySet.ShearBendCoordinates

/-!
# Shear-bend parameters under a diagonal exchange

A pleated surface with pleating locus `T` sends the cusps to points at infinity that are different
for the two ends of a lifted edge, and other cusps may have the same point.  Let `T'` be obtained
from `T` by the exchange of the edge `i`, and let `u` be the parameter of `i`.  The same points
belong to a pleated surface with pleating locus `T'` exactly when `1 + u` does not vanish, and its
parameters are those of the coordinate change at `q = 1` (Bonahon and Liu, Lemma 32).

## Main results

* `Checks.FareySet.separates_iff_of_isFlip`: when the surface can be pleated along `T'`.
* `Checks.FareySet.ratio_of_isFlip`: the parameters along `T'`.
-/

open Hyperbolic

namespace Checks.FareySet

open _root_.FareySet _root_.FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T T' : IdealTriangulation G p cusp ι} {i : ι}
  {z : C → OnePoint ℂ}

/-- The points of the cusps separate the ends of the lifted edges of `T`. -/
def Separates (T : IdealTriangulation G p cusp ι) (z : C → OnePoint ℂ) : Prop :=
  ∀ a b : C, T.IsEdge s(a, b) → z a ≠ z b

/-- The number `x h` is the cross-ratio of the points of every lifted square over the edge `h`. -/
def IsRatio (T : IdealTriangulation G p cusp ι) (z : C → OnePoint ℂ) (x : ι → ℂ) : Prop :=
  ∀ (h : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
    x h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)

/-- A pleated surface has points with a cross-ratio for every inner edge. -/
theorem isRatio_extend {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    {x : {i : ι // T.IsInnerEdge i} → ℂ} (h : T.IsShearBendCoordinates r z x) :
    IsRatio T z (extend x) := fun i v₁ v₂ v₃ v₄ hq hi => by
  rw [extend, dif_pos (isInnerEdge_of_isLiftedSquare hq hi)]
  exact h.2.2 _ v₁ v₂ v₃ v₄ hq hi

/-- The points of the cusps give every triangulation its cross-ratios. -/
theorem exists_isRatio {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (heq : ∀ (g : G) (c : C), z (g • c) = pslBoundary (r g) (z c))
    (T : IdealTriangulation G p cusp ι) : ∃ x : ι → ℂ, IsRatio T z x := by
  have h := fun i : {i : ι // T.IsInnerEdge i} =>
    (T.existsUnique_squareRatio (shearBendRatio_smul_of_equivariant heq) i.2).exists
  choose x hx using h
  refine ⟨extend x, fun i v₁ v₂ v₃ v₄ hq hi => ?_⟩
  rw [extend, dif_pos (isInnerEdge_of_isLiftedSquare hq hi)]
  exact hx _ v₁ v₂ v₃ v₄ hq hi

/-- Points with these properties are those of a pleated surface. -/
theorem isShearBendCoordinates_of_isRatio
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (heq : ∀ (g : G) (c : C), z (g • c) = pslBoundary (r g) (z c)) (hz : Separates T z)
    {x : ι → ℂ} (hx : IsRatio T z x) : T.IsShearBendCoordinates r z fun i => x i.1 :=
  ⟨heq, hz, fun i v₁ v₂ v₃ v₄ hq hi => hx i.1 v₁ v₂ v₃ v₄ hq hi⟩

section Flip

variable (hf : T.IsFlip T' i) (hz : Separates T z) {x x' : ι → ℂ} (hx : IsRatio T z x)
include hf hz hx

/-- **The points belong to a pleated surface along `T'`** exactly when the parameter of the
exchanged edge is not `-1`. -/
theorem separates_iff_of_isFlip : Separates T' z ↔ 1 + x i ≠ 0 := by
  have := T.isFareyAction
  have key : ∀ v₁ v₂ v₃ v₄ : C, T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
      (1 + x i ≠ 0 ↔ z v₁ ≠ z v₃) := fun v₁ v₂ v₃ v₄ hq hl => by
    obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := id hq
    refine ⟨fun h e => h ?_, fun h => ?_⟩
    · rw [hx i _ _ _ _ hq hl, one_add_shearBendRatio (hz _ _ e34) (hz _ _ e12), e,
        idealBracket_eq_zero_iff.2 (rfl : z v₃ = z v₃), mul_zero, neg_zero, zero_div]
    · rw [hx i _ _ _ _ hq hl]
      exact one_add_shearBendRatio_ne_zero (hz _ _ e24) h.symm (hz _ _ e34) (hz _ _ e12)
  constructor
  · intro h
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a c =>
      obtain ⟨d, b, hq, -, hdb⟩ := hf.exists_isLiftedSquare hs
      exact (key _ _ _ _ hq hs).2 (h _ _ (T'.isEdge_of_label_eq_some hdb))
  · intro h a b hab
    by_cases hi : T'.label s(a, b) = some i
    · obtain ⟨c, d, -, hq, hcd⟩ := hf.symm.exists_isLiftedSquare hi
      exact (key _ _ _ _ hq (by rwa [Sym2.eq_swap])).1 h
    · exact hz a b (hf.symm.isEdge_of_label_ne hab hi)

/-- **The change of the parameters**: for an inner edge `h` other than the exchanged edge `i`, with
`u = x i`, one has `x' h * (1 + u⁻¹) ^ c(i, h) = x h * (1 + u) ^ c(h, i)`. -/
theorem ratio_of_isFlip (hz' : Separates T' z) (hx' : IsRatio T' z x') {h : ι} (hne : h ≠ i)
    (hh : T.IsInnerEdge h) :
    x' h * (1 + (x i)⁻¹) ^ T.cornerCount i h = x h * (1 + x i) ^ T.cornerCount h i :=
  hf.squareRatio_of_ne hz hz' hx hx' hne hh

end Flip

end Checks.FareySet
