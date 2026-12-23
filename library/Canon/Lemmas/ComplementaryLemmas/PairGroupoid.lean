import Canon.AlgebraicGeometry.Stack.Artin

/-!
The scheme `S` presented as an algebraic stack by a smooth covering `U → S`: the atlas is `U` and an
arrow is a pair of points of `U` over the same point of `S`.
-/

namespace ComplementaryLemmas

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {S : Scheme.{u}}

/-- The groupoid `U ×_S U ⇉ U` of a smooth morphism `p : U → S`: an arrow `(a, b)` goes from `b` to
`a`, and `(a, b) ∘ (b, d) = (a, d)`. -/
noncomputable def pairGroupoid {U : Scheme.{u}} (p : U ⟶ S) [Smooth p] : ArtinStack S where
  obj := U
  arr := pullback p p
  toBase := p
  src := pullback.snd p p
  tgt := pullback.fst p p
  unit := pullback.diagonal p
  inv := pullback.lift (pullback.snd p p) (pullback.fst p p) pullback.condition.symm
  comp := pullback.lift (pullback.fst (pullback.snd p p) (pullback.fst p p) ≫ pullback.fst p p)
    (pullback.snd (pullback.snd p p) (pullback.fst p p) ≫ pullback.snd p p)
    (by simp only [Category.assoc, pullback.condition, pullback.condition_assoc])
  src_toBase := pullback.condition.symm
  unit_src := by
    simp only [pullback.diagonal_snd]
  unit_tgt := by
    simp only [pullback.diagonal_fst]
  inv_src := by
    simp only [pullback.lift_snd]
  inv_tgt := by
    simp only [pullback.lift_fst]
  comp_src := by
    simp only [pullback.lift_snd]
  comp_tgt := by
    simp only [pullback.lift_fst]
  unit_comp := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst]
  comp_unit := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_snd]
  inv_comp := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst,
      pullback.diagonal_snd]
  comp_inv := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.diagonal_fst,
      pullback.diagonal_snd]
  assoc := by
    apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc]
  smooth_src := inferInstance
  smooth_tgt := inferInstance

end ComplementaryLemmas
