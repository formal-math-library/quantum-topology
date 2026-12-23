/-
Loops through the front of the square, moved to another base point on the front edge.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Loops through the front of the square

Two paths in the image of the strip `[-1, 1] × [-1, -1/12]` in front of the feet are homotopic
relative to their ends as soon as their preimages have the same ends, the strip being convex.  So
moving the base point along the front edge conjugates a loop `a · m · b⁻¹` whose outer parts run
in the strip by a segment of the edge.

## Main results

* `FiniteTypeFoundations.homotopic_of_frontSquare`.
* `FiniteTypeFoundations.homotopic_conj`, `homotopicWithin_of_homotopic`.
-/

open Set
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The strip of the square in front of the feet. -/
def frontSquare : Set (ℝ × ℝ) :=
  Icc (-1) 1 ×ˢ Icc (-1) (-(1 / 12))

theorem convex_frontSquare : Convex ℝ frontSquare :=
  (convex_Icc _ _).prod (convex_Icc _ _)

/-- **Paths in the strip with the same ends are homotopic.** -/
theorem homotopic_of_frontSquare {X : Type} [TopologicalSpace X] (Φ : C(frontSquare, X)) {x y : X}
    (γ δ : Path x y) (u v : C(I, frontSquare)) (hγ : ∀ t, Φ (u t) = γ t) (hδ : ∀ t, Φ (v t) = δ t)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : γ.Homotopic δ := by
  let w : I × I → frontSquare := fun p =>
    ⟨(1 - (p.1 : ℝ)) • (u p.2 : ℝ × ℝ) + (p.1 : ℝ) • (v p.2 : ℝ × ℝ),
      convex_frontSquare (u p.2).2 (v p.2).2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
  have hw : Continuous w := Continuous.subtype_mk (by fun_prop) _
  refine ⟨{ toFun := fun p => Φ (w p)
            continuous_toFun := Φ.continuous.comp hw
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · show Φ (w (0, t)) = γ t
    rw [← hγ t]
    exact congrArg Φ (Subtype.ext (by simp [w]))
  · show Φ (w (1, t)) = δ t
    rw [← hδ t]
    exact congrArg Φ (Subtype.ext (by simp [w]))
  · show Φ (w (s, t)) = γ t
    rw [← hγ t]
    refine congrArg Φ (Subtype.ext ?_)
    rcases ht with rfl | (rfl : t = 1)
    · simp [w, h0, ← add_smul]
    · simp [w, h1, ← add_smul]

/-- **Moving the base point**: if the outer parts of two loops differ by the path `c`, the loops
differ by conjugation with it. -/
theorem homotopic_conj {X : Type} [TopologicalSpace X] {x x' p q : X} {c : Path x' x}
    {a : Path x p} {b : Path x q} {a' : Path x' p} {b' : Path x' q} (m : Path p q)
    (ha : a'.Homotopic (c.trans a)) (hb : b'.Homotopic (c.trans b)) :
    ((a'.trans m).trans b'.symm).Homotopic
      ((c.trans ((a.trans m).trans b.symm)).trans c.symm) := by
  refine ((ha.hcomp (.refl m)).hcomp hb.symm₂).trans ?_
  rw [Path.trans_symm, ← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- Homotopic loops of a subspace are homotopic within it. -/
theorem homotopicWithin_of_homotopic {X : Type} [TopologicalSpace X] {S : Set X} {x : S}
    {p q : Path x x} (h : p.Homotopic q) :
    HomotopicWithin S (x : X) (fun s => (p s : X)) fun s => (q s : X) := by
  obtain ⟨F⟩ := h
  exact ⟨⟨fun z => (F z : X), continuous_subtype_val.comp F.continuous⟩,
    fun s => congrArg Subtype.val (F.apply_zero s), fun s => congrArg Subtype.val (F.apply_one s),
    fun t => ⟨congrArg Subtype.val (F.source t), congrArg Subtype.val (F.target t)⟩,
    fun z => (F z).2⟩

/-- Loops homotopic within a subspace are homotopic loops of it. -/
theorem homotopic_of_homotopicWithin {X : Type} [TopologicalSpace X] {S : Set X} {x : S}
    {p q : Path x x} (h : HomotopicWithin S (x : X) (fun s => (p s : X)) fun s => (q s : X)) :
    p.Homotopic q := by
  obtain ⟨F, h0, h1, hx, hS⟩ := h
  exact ⟨{ toFun := fun z => ⟨F z, hS z⟩
           continuous_toFun := F.continuous.subtype_mk _
           map_zero_left := fun t => Subtype.ext (h0 t)
           map_one_left := fun t => Subtype.ext (h1 t)
           prop' := fun s t ht => Subtype.ext (by
             rcases ht with rfl | (rfl : t = 1)
             · exact (hx s).1.trans (congrArg Subtype.val p.source).symm
             · exact (hx s).2.trans (congrArg Subtype.val p.target).symm) }⟩

end FiniteTypeFoundations

end
