/-
Blocks: thickened holed rectangles in an oriented manifold.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.SlamBlock
import Canon.Manifold.Orientation.Euclidean

/-!
# Blocks

A block of `g` holes in an oriented three-dimensional manifold is a map of space that near the
holed rectangle is injective, smooth with smooth inverse, and orientation preserving.  Only its
germ at the rectangle matters.

## Main definitions

* `FieldTheoryResults.Orbifold.IsBlock o g e`: the map `e` is a block of `g` holes.

## Main results

* `FieldTheoryResults.Orbifold.isCompact_holedRect`: the holed rectangle is compact.
-/

open Set Metric Bornology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The holed rectangle is compact. -/
theorem isCompact_holedRect (g : ℕ) : IsCompact (holedRect g) := by
  refine isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := g + 2)).subset fun x hx => ?_)
  · simp only [holedRect, ofPred_and, ofPred_forall]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_Icc.preimage (by fun_prop)).inter ((isClosed_Icc.preimage (by fun_prop)).inter
        (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))))
  · obtain ⟨h1, ⟨h0, h0'⟩, ⟨h2, h2'⟩, -⟩ := hx
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, h1]
    constructor <;> nlinarith [g.cast_nonneg (α := ℝ)]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A block of `g` holes**: near the holed rectangle an oriented chart, backwards. -/
def IsBlock (o : Manifold.Orientation I M) (g : ℕ) (e : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ∃ d : ℝ, 0 < d ∧ InjOn e (thickening d (holedRect g)) ∧
    ∀ x ∈ thickening d (holedRect g), IsLocalDiffeomorphAt (𝓡 3) I ∞ e x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e x

/-- The inclusion of the space is a block. -/
theorem isBlock_id (g : ℕ) : IsBlock (Manifold.Orientation.euclidean 3) g id :=
  ⟨1, one_pos, injOn_id _, fun x _ =>
    ⟨(Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x,
      Manifold.Orientation.preservesAt_id _ x⟩⟩

/-- A diffeomorphism that preserves the orientation carries blocks to blocks. -/
theorem IsBlock.comp_diffeomorph {o : Manifold.Orientation I M} {g : ℕ}
    {e : EuclideanSpace ℝ (Fin 3) → M}
    (he : IsBlock o g e) {H' : Type*} [TopologicalSpace H']
        {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hΦ : o.Preserves o' Φ) : IsBlock o' g (Φ ∘ e) := by
  obtain ⟨d, hd, hinj, hloc⟩ := he
  refine ⟨d, hd, fun x hx y hy h => hinj hx hy (Φ.injective h), fun x hx => ?_⟩
  obtain ⟨hl, hp⟩ := hloc x hx
  exact ⟨IsLocalDiffeomorphAt.comp (hf := hl) (hg := Φ.isLocalDiffeomorph (e x)),
    (hΦ (e x)).comp hp (Φ.contMDiff.mdifferentiable (by simp) (e x))
      (hl.mdifferentiableAt (by simp))⟩

end FieldTheoryResults.Orbifold

end
