/-
The collars of the sides matter for the equivalence of oriented bordisms between bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.CylinderTwist
import Canon.Lemmas.Bordism.Unoriented.TwistSides

/-!
# The sides of an oriented bordism between bordisms

The mapping cylinder of the Dehn twist of the cylinder over the circle and the cylinder are
carried into one another by orientation-preserving diffeomorphisms which respect the collars of
the source, of the target and of one of the two sides, and are not equivalent.

## Main results

* `BordismB.exists_sideDiffeomorph_not_equiv`: the two bordisms.
* `BordismB.exists_endsDiffeomorph_not_equiv`: in particular they are diffeomorphic relative to
  source and target.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace BordismB

open TwoBordism

/-- Over the circle there are two oriented bordisms between bordisms which are not equivalent,
although one orientation-preserving diffeomorphism between them respects the collars of the
source, of the target and of the first side, and another respects those of the source, of the
target and of the second side. -/
theorem exists_sideDiffeomorph_not_equiv :
    ∃ (M : ClosedOrientedManifold 1) (_ : Nonempty M.carrier) (S : BordismB M M)
      (W W' : TwoBordism S S),
      (∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧ ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.targetCollar p) = W'.targetCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
            ψ (W.inCollar p) = W'.inCollar p) ∧
      (∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧ ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.targetCollar p) = W'.targetCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
            ψ (W.outCollar p) = W'.outCollar p) ∧
      ¬ W.Equiv W' := by
  let rot : Circle × circle.forget.carrier → circle.forget.carrier :=
    fun p : Circle × Circle => p.1 * p.2
  have hone : ∀ x, rot (1, x) = x := fun x : Circle => one_mul x
  have hmul : ∀ z w x, rot (z, rot (w, x)) = rot (z * w, x) :=
    fun z w (x : Circle) => (mul_assoc z w x).symm
  let τ := Unoriented.BordismB.turnCollarDiffeo (M := circle.forget) rot
    Unoriented.BordismB.contMDiff_circle_mul hone hmul
  let p : CollarDiffeo (cylinder circle) (cylinder circle) :=
    ⟨τ.toDiffeomorph, preserves_of_collarDiffeo_forget circle τ, τ.inCollar, τ.outCollar⟩
  obtain ⟨ψ, ε, hε, hs, ht, hin, -⟩ := Unoriented.BordismB.exists_endsDiffeomorph
    (M := circle.forget) rot Unoriented.BordismB.contMDiff_circle_mul hone hmul (c := 0)
    (by rw [mul_zero, Circle.exp_zero])
  obtain ⟨ψ', ε', hε', hs', ht', -, hout⟩ := Unoriented.BordismB.exists_endsDiffeomorph
    (M := circle.forget) rot Unoriented.BordismB.contMDiff_circle_mul hone hmul (c := 1)
    (by rw [mul_one, Circle.exp_two_pi])
  refine ⟨circle, ⟨(1 : Circle)⟩, cylinder circle,
    mappingCylinder p.toDiffeomorph p.preserves p.inCollar p.outCollar,
    TwoBordism.cylinder (cylinder circle), ⟨ψ, ?_, ε, hε, hs, ht, hin rfl⟩,
    ⟨ψ', ?_, ε', hε', hs', ht', hout rfl⟩, fun h => ?_⟩
  · exact preserves_of_sourceCollar
      (W := mappingCylinder p.toDiffeomorph p.preserves p.inCollar p.outCollar)
      (W' := TwoBordism.cylinder (cylinder circle))
      (fun w => exists_isPreconnected_cylinder (cylinder circle) w) ψ hε hs
  · exact preserves_of_sourceCollar
      (W := mappingCylinder p.toDiffeomorph p.preserves p.inCollar p.outCollar)
      (W' := TwoBordism.cylinder (cylinder circle))
      (fun w => exists_isPreconnected_cylinder (cylinder circle) w) ψ' hε' hs'
  · exact Unoriented.BordismB.ofDiffeo_turnCollarDiffeo_ne_id (M := circle.forget) rot
      Unoriented.BordismB.contMDiff_circle_mul hone hmul id continuous_id (fun _ _ => rfl)
      (1 : Circle) (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2 h.forget)

/-- Over the circle there are two oriented bordisms between bordisms which some
orientation-preserving diffeomorphism carries into one another respecting the collars of source
and target, and which are not equivalent. -/
theorem exists_endsDiffeomorph_not_equiv :
    ∃ (M : ClosedOrientedManifold 1) (_ : Nonempty M.carrier) (S : BordismB M M)
      (W W' : TwoBordism S S),
      (∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧ ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (W.targetCollar p) = W'.targetCollar p) ∧
      ¬ W.Equiv W' :=
  let ⟨M, hM, S, W, W', ⟨ψ, hψ, ε, hε, hs, ht, _⟩, _, h⟩ := exists_sideDiffeomorph_not_equiv
  ⟨M, hM, S, W, W', ⟨ψ, hψ, ε, hε, hs, ht⟩, h⟩

end BordismB

end
