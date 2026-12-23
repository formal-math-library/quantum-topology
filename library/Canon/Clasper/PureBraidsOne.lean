/-
The group `P₁(S, n)` of the homotopically trivial pure braids in a thickened surface, after
Habiro, Claspers and finite type invariants of links, §5.3.
-/
import Canon.Clasper.StringLinkMonoid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Homotopically trivial pure braids

Let `S` be a surface and `x 0, …, x (n - 1)` distinct points of its interior.  A string link over
these points in the thickened surface `S × [0, 1]` is homotopically trivial, or `C₁`-equivalent
to the trivial string link `1_n`, if it is homotopic to `1_n` with fixed end points; during the
homotopy the strands may cross themselves and each other.  The classes of such string links form
the submonoid `L₁(S, n)` of the monoid of string links, and `P₁(S, n) = P(S, n) ∩ L₁(S, n)` is
the group of the homotopically trivial pure braids.

A strand is homotopic to the vertical arc over its point with fixed end points just when the
loop that it follows in `S` is homotopic to the constant loop; this is how the product of two
homotopically trivial string links is seen to be homotopically trivial.

## Main definitions

* `Clasper.VerticalStringLink.IsHomotopicToTrivial γ`: the string link `γ` is homotopic to the
  trivial string link with fixed end points.
* `Clasper.StringLinkClass.homotopicallyTrivial`: the submonoid `L₁(S, n)` of the classes of
  the homotopically trivial string links.
* `Clasper.StringLinkClass.pureBraidsOne`: the group `P₁(S, n)`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

namespace VerticalStringLink

/-- The string link `γ` over the points `x 0, …, x (n - 1)` in the thickened surface
`S × [0, 1]` is homotopic to the trivial string link with fixed end points: for each `i` there
is a continuous map `F` of the square into `S × [0, 1]` such that `t ↦ F (0, t)` is the `i`-th
strand of `γ`, `t ↦ F (1, t)` is the vertical arc `t ↦ (x i, t)`, and `F (s, 0) = (x i, 0)` and
`F (s, 1) = (x i, 1)` for all `s`.  The maps `t ↦ F (s, t)` need not be embeddings, and the
homotopies of different strands are not related. -/
def IsHomotopicToTrivial (γ : VerticalStringLink I x) : Prop :=
  ∀ i, ∃ F : unitInterval × unitInterval → S × unitInterval, Continuous F ∧
    (∀ t, (F (0, t)).1 = γ.strand i t ∧ ((F (0, t)).2 : ℝ) = γ.height i t) ∧
    (∀ t, F (1, t) = ((x i : S), t)) ∧ ∀ s, F (s, 0) = ((x i : S), 0) ∧ F (s, 1) = ((x i : S), 1)

/-- The loop in `S` at the point `x i` that the `i`-th strand of a string link follows: the
strand, pushed down to `S`. -/
def strandLoop (γ : VerticalStringLink I x) (i : Fin n) : Path (x i : S) (x i) where
  toFun t := γ.strand i t
  continuous_toFun := (γ.contMDiff_strand i).continuous.comp continuous_subtype_val
  source' := γ.strand_of_nonpos i le_rfl
  target' := γ.strand_of_one_le i le_rfl

theorem strandLoop_trivial (x : Fin n ↪ I.interior S) (i : Fin n) :
    (trivial x).strandLoop i = Path.refl (x i : S) :=
  rfl

/-- The loop of a strand of a stack runs along the loop of the strand of the lower string link
and then along that of the upper one. -/
theorem strandLoop_stack (γ γ' : VerticalStringLink I x) (i : Fin n) :
    (stack (1 / 2) one_half_pos one_half_lt_one γ γ').strandLoop i =
      (γ.strandLoop i).trans (γ'.strandLoop i) := by
  ext t
  rw [Path.trans_apply]
  show (stack (1 / 2) one_half_pos one_half_lt_one γ γ').strand i t = _
  rw [stack_strand, rescale_strand, rescale_strand]
  split_ifs with h
  · show γ.strand i (((t : ℝ) - 0) / (1 / 2)) = γ.strand i (2 * (t : ℝ))
    congr 1
    ring
  · show γ'.strand i (((t : ℝ) - 1 / 2) / (1 - 1 / 2)) = γ'.strand i (2 * (t : ℝ) - 1)
    congr 1
    ring

theorem height_nonneg (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ γ.height i t := by
  rcases ht.eq_or_lt with rfl | h
  · exact (γ.height_of_nonpos i le_rfl).ge
  · exact (γ.height_pos i h).le

/-- A string link is homotopic to the trivial string link with fixed end points if and only if
the loop of each of its strands is homotopic to the constant loop: the heights of a strand can
always be moved to those of the vertical arc along straight lines. -/
theorem isHomotopicToTrivial_iff (γ : VerticalStringLink I x) :
    γ.IsHomotopicToTrivial ↔ ∀ i, (γ.strandLoop i).Homotopic (Path.refl (x i : S)) := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · obtain ⟨F, hF, h0, h1, hs⟩ := h i
    refine ⟨{ toFun := fun p => (F p).1
              continuous_toFun := continuous_fst.comp hF
              map_zero_left := fun t => (h0 t).1
              map_one_left := fun t => congrArg Prod.fst (h1 t)
              prop' := fun s t ht => ?_ }⟩
    rcases ht with rfl | rfl
    · exact (congrArg Prod.fst (hs s).1).trans (γ.strandLoop i).source.symm
    · exact (congrArg Prod.fst (hs s).2).trans (γ.strandLoop i).target.symm
  · obtain ⟨G⟩ := h i
    have hmem : ∀ p : unitInterval × unitInterval,
        (1 - (p.1 : ℝ)) * γ.height i p.2 + p.1 * p.2 ∈ Set.Icc (0 : ℝ) 1 := fun p => by
      have h0 := γ.height_nonneg i p.2.2.1
      have h1 := γ.height_le_one i p.2.2.2
      have s0 := p.1.2.1
      have s1 := p.1.2.2
      have t0 := p.2.2.1
      have t1 := p.2.2.2
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 s1) h0) (mul_nonneg s0 t0)
      · nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 s1),
          mul_le_mul_of_nonneg_left t1 s0]
    refine ⟨fun p => (G p, ⟨(1 - (p.1 : ℝ)) * γ.height i p.2 + p.1 * p.2, hmem p⟩),
      G.continuous.prodMk (Continuous.subtype_mk ?_ _), fun t => ⟨G.apply_zero t, ?_⟩,
      fun t => ?_, fun s => ⟨?_, ?_⟩⟩
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((γ.contDiff_height i).continuous.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
    · show (1 - ((0 : unitInterval) : ℝ)) * γ.height i t + ((0 : unitInterval) : ℝ) * t = _
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    · refine Prod.ext (G.apply_one t) (Subtype.ext ?_)
      show (1 - ((1 : unitInterval) : ℝ)) * γ.height i t + ((1 : unitInterval) : ℝ) * t = t
      rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    · refine Prod.ext (G.source s) (Subtype.ext ?_)
      show (1 - (s : ℝ)) * γ.height i ((0 : unitInterval) : ℝ) + s * ((0 : unitInterval) : ℝ) =
        ((0 : unitInterval) : ℝ)
      rw [Set.Icc.coe_zero, γ.height_of_nonpos i le_rfl, mul_zero, mul_zero, add_zero]
    · refine Prod.ext (G.target s) (Subtype.ext ?_)
      show (1 - (s : ℝ)) * γ.height i ((1 : unitInterval) : ℝ) + s * ((1 : unitInterval) : ℝ) =
        ((1 : unitInterval) : ℝ)
      rw [Set.Icc.coe_one, γ.height_of_one_le i le_rfl, mul_one, mul_one, sub_add_cancel]

end VerticalStringLink

namespace StringLinkClass

open VerticalStringLink

/-- The submonoid `L₁(S, n)` of the monoid of string links `L(S, n)`: the classes of the string
links that are homotopically trivial, that is, homotopic to the trivial string link `1_n` with
fixed end points.  The trivial string link is such a string link, and so is the stack of two of
them. -/
def homotopicallyTrivial : Submonoid (StringLinkClass I x) where
  carrier := {a | ∃ γ : VerticalStringLink I x, γ.IsHomotopicToTrivial ∧ mk γ = a}
  mul_mem' := by
    rintro _ _ ⟨γ, hγ, rfl⟩ ⟨γ', hγ', rfl⟩
    refine ⟨_, (isHomotopicToTrivial_iff _).2 fun i => ?_, rfl⟩
    rw [strandLoop_stack]
    exact (((isHomotopicToTrivial_iff γ).1 hγ i).hcomp
      ((isHomotopicToTrivial_iff γ').1 hγ' i)).trans
        ⟨Path.Homotopy.reflTrans (Path.refl (x i : S))⟩
  one_mem' := ⟨trivial x, fun i => ⟨fun p => ((x i : S), p.2),
    continuous_const.prodMk continuous_snd, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun _ => ⟨rfl, rfl⟩⟩, rfl⟩

/-- The group `P₁(S, n)` of the **homotopically trivial pure braids**: the classes of pure
braids over the points `x 0, …, x (n - 1)` of `S` that are `C₁`-equivalent to the trivial string
link `1_n`, that is, homotopically trivial.  It is the intersection
`P₁(S, n) = P(S, n) ∩ L₁(S, n)` of the pure braid group `pureBraids` with the submonoid
`homotopicallyTrivial` of the classes of the string links that are homotopic to `1_n` with fixed
end points, inside the monoid of string links `L(S, n)`.

See more: habiro-claspers p.43
See more: habiro-claspers p.43
Convention: `C₁`-equivalence to `1_n` is taken in the form that the source gives for it, homotopy to `1_n` with fixed end points, in which strands may cross; `P₁` is a submonoid of the monoid of string links inside `pureBraids`, whose classes are invertible; `S` is any manifold, `n` may be zero. -/
def pureBraidsOne : Submonoid (StringLinkClass I x) :=
  pureBraids ⊓ homotopicallyTrivial

end StringLinkClass

end Clasper

end
