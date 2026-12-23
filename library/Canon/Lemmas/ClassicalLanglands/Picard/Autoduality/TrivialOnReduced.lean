import Canon.Lemmas.ClassicalLanglands.Mukai.SeesawProduct
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass

/-!
# Classes trivial on rational points are trivial

Let `X` be proper and integral over an algebraically closed field, with a rational point `x`, and
`S` reduced and locally of finite type. A class on `X × S` that is trivial along `x` and at every
rational point of `S` is trivial: this is the seesaw theorem, read on classes.

## Main results

* `AlgebraicGeometry.Scheme.LineClass.eq_one_of_forall_rational_point`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme.LineClass

open Scheme.Modules

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [IsIntegral X.left]

/-- A class on `X × S` trivial along a point of `X` and at every rational point of the reduced
scheme `S` is trivial. -/
theorem eq_one_of_forall_rational_point (x : 𝟙_ _ ⟶ X) [IsReduced S.left]
    [LocallyOfFiniteType S.hom] (d : (X ⊗ S).left.LineClass)
    (hx : along (lift (toUnit S ≫ x) (𝟙 S)) d = 1)
    (h : ∀ s : 𝟙_ _ ⟶ S, along (X ◁ s) d = 1) : d = 1 := by
  obtain ⟨L, hL, rfl⟩ := mk_surjective d
  obtain ⟨τ⟩ := mk_eq_one_iff.1 hx
  refine mk_eq_one_iff.2 (nonempty_iso_unit_of_forall_slice
    (IsPullback.of_hasPullback X.hom S.hom) _ ?_ hL τ fun b hb j hjX hjS ↦ ?_)
  · exact congrArg CommaMorphism.left (lift_snd (toUnit S ≫ x) (𝟙 S))
  -- the slice over a rational point is the product with it
  let s : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ S := Over.homMk b hb
  let m : X.left ⟶ (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    pullback.lift (𝟙 _) X.hom ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hm : m ≫ (X ◁ s).left = j := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Over.whiskerLeft_left_fst, hjX]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, Over.whiskerLeft_left_snd, hjS]
      exact pullback.lift_snd_assoc _ _ _ _
  obtain ⟨θ⟩ := mk_eq_one_iff.1 (h s)
  exact ⟨(pullbackCongr hm.symm).app L ≪≫ ((pullbackComp m _).app L).symm ≪≫
    (Scheme.Modules.pullback m).mapIso θ ≪≫ pullbackUnitIso m⟩

end AlgebraicGeometry.Scheme.LineClass
