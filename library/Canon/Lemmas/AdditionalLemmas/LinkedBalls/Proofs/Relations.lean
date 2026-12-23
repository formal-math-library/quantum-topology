/-
The relations of the category of linked balls identify isotopic cobordisms.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.Classes

/-!
# The relations between cobordisms of linked balls

The relations of the category of linked balls are isotopies relative to both spheres, composites and
cylinders.  Between two cobordisms they amount to the isotopies of the outer ball that fix its
sphere.

* `AdditionalLemmas.LinkedBalls.eqvGen_ballRel_iff`: the cobordisms that the relations identify.
* `AdditionalLemmas.LinkedBalls.framed_eqvGen_ballRel_iff`: the framed cobordisms that they identify.
-/

open CategoryTheory FoamCat FurtherNotions.LinkedBalls

noncomputable section

namespace AdditionalLemmas.LinkedBalls

/-- **The relations identify two cobordisms exactly if these are isotopic**: the congruence that
they generate on words of cobordisms is isotopy on single cobordisms. -/
theorem eqvGen_ballRel_iff {X Y : BallLink} {f g : BallCobordism X Y} :
    Relation.EqvGen (@HomRel.CompClosure (Paths BallLink) _
      (@BallRel BallLink _ id _ fun f => f) X Y)
      (@Quiver.Hom.toPath BallLink _ X Y f) (@Quiver.Hom.toPath BallLink _ X Y g) ↔
        f.Equivalent g :=
  (Quotient.functor_homRel_eq_compClosure_eqvGen _ _ _).symm.trans homMk_eq_iff

/-- **The relations identify two framed cobordisms exactly if these are isotopic**, with their
framings. -/
theorem framed_eqvGen_ballRel_iff {A B : FramedBallLink} {f g : A ⟶ B} :
    Relation.EqvGen (@HomRel.CompClosure (Paths FramedBallLink) _
      (@BallRel FramedBallLink _ (fun A => A.1.1) _ fun f => f.1) A B) f.toPath g.toPath ↔
        f.1.Equivalent g.1 :=
  (Quotient.functor_homRel_eq_compClosure_eqvGen _ _ _).symm.trans framed_map_toPath_eq_iff

end AdditionalLemmas.LinkedBalls

end
