/-
A fold over the disc is a closed ball.
-/
import Canon.Lemmas.Bordism.DiscHeight
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Pinch
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Slab
import Canon.Lemmas.BordismPresentation.Model.Build

/-!
# The standard handle of index zero

A fold over a disc is the product of the disc with a segment, pinched over the rim: a closed
ball.  So the unit of the disc and the reversed disc is an empty slab with a free ball.

## Main results

* `BordismPresentation.Generation.exists_ball_of_isFoldMap`: the ball.
* `BordismPresentation.Generation.hasCell_nu`: the cell of index zero.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Generation

/-- A fold over a bordism homeomorphic to the closed disc, with the rim its outgoing end, is a
closed ball. -/
theorem exists_ball_of_isFoldMap {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
    {S' : BordismB N M} {r : S.carrier → S'.carrier}
    {W : TwoBordism (BordismB.cylinder M) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsFoldMap r W q)
    (κ : S.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hκ : ∀ p, ‖(κ p : ℂ)‖ = 1 ↔ ∃ y, p = S.outCollar (halfLineMk 0, y)) :
    ∃ b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.carrier,
      Continuous b ∧ Bijective b := by
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_pinched_ball
  have : CompactSpace (I × closedBall (0 : ℂ) 1) :=
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1); inferInstance
  have hg : ∀ x x', Φ x = Φ x' ↔ q (x.1, κ.symm x.2) = q (x'.1, κ.symm x'.2) := by
    intro x x'
    rw [hΦf, hq.eq_iff]
    refine or_congr ⟨fun h => h ▸ rfl, fun h => ?_⟩ ⟨fun h => ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (κ.symm.injective h₂)
    · obtain ⟨y, hy⟩ := (hκ (κ.symm x.2)).1 (by rw [κ.apply_symm_apply]; exact h.2)
      exact ⟨y, hy, (congrArg κ.symm h.1.symm).trans hy⟩
    · rintro ⟨y, hy, hy'⟩
      exact ⟨κ.symm.injective (hy.trans hy'.symm), by
        have h := (hκ (κ.symm x.2)).2 ⟨y, hy⟩
        rwa [κ.apply_symm_apply] at h⟩
  obtain ⟨b, hbi, -, hbr⟩ := exists_descend Φ.continuous hΦ
    (g := fun x : I × closedBall (0 : ℂ) 1 => q (x.1, κ.symm x.2))
    (hq.continuous.comp (continuous_fst.prodMk (κ.symm.continuous.comp continuous_snd))) hg
  refine ⟨b, b.continuous, hbi, range_eq_univ.1 ?_⟩
  rw [hbr]
  exact ((surjective_id.prodMap κ.symm.surjective).range_comp q).trans hq.surjective.range_eq

/-- A standard disc is homeomorphic to the closed disc, the rim being its outgoing end. -/
theorem exists_homeomorph_of_isStandardDisc
    {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}
    (h : IsStandardDisc W ι) : ∃ κ : W.carrier ≃ₜ closedBall (0 : ℂ) 1,
      ∀ p, ‖(κ p : ℂ)‖ = 1 ↔ ∃ y, p = W.outCollar (halfLineMk 0, y) := by
  have hm : ∀ x, ι x ∈ closedBall (0 : ℂ) 1 := fun x => h.2.1 ▸ mem_range_self x
  have hb : Bijective fun x => (⟨ι x, hm x⟩ : closedBall (0 : ℂ) 1) :=
    ⟨fun x y hxy => h.1.1 (congrArg Subtype.val hxy), fun z => by
      obtain ⟨x, hx⟩ := (h.2.1.symm ▸ z.2 : (z : ℂ) ∈ range ι)
      exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨(h.1.2.1.continuous.subtype_mk hm).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hb), fun p => ?_⟩
  show ‖ι p‖ = 1 ↔ _
  rw [norm_eq_one_iff_of_isStandardDisc h]
  constructor
  · rintro ⟨⟨t, y⟩, ht, rfl⟩
    have : t = halfLineMk 0 :=
      (Manifold.halfLineMk_coord t).symm.trans (congrArg halfLineMk ht)
    exact ⟨y, by rw [this]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- A fold over a disc, from the cylinder over a manifold without points, is an empty slab with
a free ball. -/
theorem hasCell_of_isFoldMap {m : ℕ} {M N : ClosedOrientedManifold m} [IsEmpty M.carrier]
    {S : BordismB M N} {S' : BordismB N M} {r : S.carrier → S'.carrier}
    {W : TwoBordism (BordismB.cylinder M) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hq : Fold.IsFoldMap r W q)
    (κ : S.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hκ : ∀ p, ‖(κ p : ℂ)‖ = 1 ↔ ∃ y, p = S.outCollar (halfLineMk 0, y)) :
    HasCell (Class.mk W) (∅ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
      fun x => x.2.elim := by
  obtain ⟨b, hb, hbb⟩ := exists_ball_of_isFoldMap hq κ hκ
  have := isEmpty_cylinder_carrier M
  exact ⟨W, fun q => isEmptyElim q.1, b, rfl,
    ⟨continuous_of_const fun q => isEmptyElim q.1, fun q => isEmptyElim q.1,
      fun p => isEmptyElim p, fun _ x => isEmptyElim x, fun _ x => isEmptyElim x⟩,
    ⟨hb, hbb.1, by rw [hbb.2.range_eq, union_univ], fun x => x.2.elim,
      fun _ hx => hx.elim fun q _ => isEmptyElim q.1⟩⟩

/-- **The unit of the disc and the reversed disc is an empty slab with a free ball.** -/
theorem hasCell_nu {J : Model.BuildInput} (hJ : J.IsCircleInput) :
    HasCell (S := BordismB.cylinder (ClosedOrientedManifold.empty 1)) J.nu
      (∅ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) fun x => x.2.elim := by
  obtain ⟨V, q, hV, hq⟩ := hJ.nu
  obtain ⟨ι, κ, -, ⟨-, -, D, κ₀, hD, hDD, -⟩, -⟩ := hJ.circleCells
  obtain rfl := eq_of_heq hDD
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_isStandardDisc hD
  exact hV ▸ hasCell_of_isFoldMap (M := ClosedOrientedManifold.empty 1) hq φ hφ

end BordismPresentation.Generation
