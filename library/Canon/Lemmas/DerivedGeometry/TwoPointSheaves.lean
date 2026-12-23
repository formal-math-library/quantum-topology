import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints
import Canon.Lemmas.DerivedGeometry.QCohCoproduct

/-!
# Sheaves on two points

Sheaves on the constant prestack with two points are pairs of sheaves on the point.

## Main results

* `LanglandsTheory.RankOne.bijective_points_sect`: the points of two points.
* `LanglandsTheory.RankOne.isIso_lift_sect`: the sheaves on two points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Every simplex of points of two points is one of the point named by exactly one of them. -/
theorem bijective_points_sect (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ _ : ULift.{u + 1} Bool, (point k).points.obj n =>
      (Hom.points (twoPointPrestack.sect k p.1.down)).app n p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨b⟩, x⟩ ⟨⟨c⟩, y⟩ h
    obtain rfl : x = y := congrArg Prod.fst h
    obtain rfl : b = c := congrArg
      (fun w : (nerve (Discrete (ULift.{u + 1} Bool))).obj n => (w.obj 0).as.down)
      (congrArg Prod.snd h)
    rfl
  · rintro ⟨a, w⟩
    let w' : ComposableArrows (Discrete (ULift.{u + 1} Bool)) n.unop.len := w
    refine ⟨⟨⟨(w'.obj 0).as.down⟩, a⟩, Prod.ext rfl ?_⟩
    refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
    exact Discrete.ext (Discrete.eq_of_hom (w'.map (homOfLE (Fin.zero_le i))))

/-- Sheaves on two points are pairs of sheaves on the point. -/
theorem isIso_lift_sect (b : Bool) :
    IsIso (lift (underlyingPullback (twoPointPrestack.sect k b))
      (underlyingPullback (twoPointPrestack.sect k !b))) := by
  have hp : ∀ (Y : Prestack k) (Δ : SimplexCategoryᵒᵖ) (y : (QCoh Y : SSet.{u + 1}).obj Δ),
      (qcohProj Y).app Δ y.1 = (SSet.const (NFin.pt.{u + 1} 1) :
        (QCoh Y : SSet.{u + 1}) ⟶ _).app Δ y := fun Y Δ y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (qcohProj Y) (NFin.pt 1)) Δ) y
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun Δ =>
    (isIso_iff_bijective _).2 ⟨fun y y' h => ?_, fun p => ?_⟩
  · refine Subtype.ext (pullback_jointly_injective
      (fun i : ULift.{u + 1} Bool => twoPointPrestack.sect k i.down) bijective_points_sect Δ
      ((hp _ _ y).trans (hp _ _ y').symm) fun i => ?_)
    rcases Bool.eq_or_eq_not i.down b with e | e <;> rw [e]
    · exact congrArg (fun q => q.1.1) h
    · exact congrArg (fun q => q.2.1) h
  · obtain ⟨p₁, p₂⟩ := p
    let x : ∀ i : ULift.{u + 1} Bool, (QCohTensor (point k) : SSet.{u + 1}).obj Δ :=
      fun i => if i.down = b then p₁.1 else p₂.1
    obtain ⟨y, hy, hy'⟩ := exists_pullback_eq
      (fun i : ULift.{u + 1} Bool => twoPointPrestack.sect k i.down) bijective_points_sect Δ
      ((qcohProj (point k)).app Δ p₁.1) x (fun i => by
        dsimp only [x]
        split
        · rfl
        · exact (hp _ _ p₂).trans (hp _ _ p₁).symm)
    have hmem : y ∈ (QCoh (twoPointPrestack k)).obj Δ := by
      change (qcohProj (twoPointPrestack k)).app Δ y ∈
        (Subcomplex.ofSimplex (NFin.pt.{u + 1} 1)).obj Δ
      rw [hy]
      exact p₁.2
    refine ⟨⟨y, hmem⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact (hy' ⟨b⟩).trans (if_pos rfl)
    · exact (hy' ⟨!b⟩).trans (if_neg (by cases b <;> decide))

end LanglandsTheory.RankOne

end
