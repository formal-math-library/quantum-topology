import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedTuples
import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.CobordismLow.Structured.Proofs.Frames.Regular

/-!
# The frames of a point

For the orthogonal group acting on itself the orbits of pairs of a framed bordism and a point are
the framed bordisms, and their map to the bordisms with fields of classes is restriction to
topological simplices followed by the classes at the unit: a weak equivalence at every index, so
local.

## Main results

* `CobordismLow.isWeakEquivalence_frameFieldMap_orthogonal`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow

attribute [local instance] framedBordModObj framedBordIsModHom

variable {n : ℕ}

/-- A framed bordism, as the orbit of itself and the unit. -/
noncomputable def atUnit (d : Local.Index n) :
    (Functor.uncurry.obj (PBordFrGamma n n)).obj d ⟶
      (pointOrbits (n := n) (Matrix.orthogonalGroup (Fin n) ℝ)).obj d where
  app L := ↾fun x ↦ Quot.mk _
    (x, oneApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) L)
  naturality L L' f := by
    let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)
    ext x
    exact congrArg (fun u : G.obj L' ↦ Quot.mk _
      (((Functor.uncurry.obj (PBordFrGamma n n)).obj d).map f x, u)) (map_oneApp G f).symm

/-- Every orbit is that of exactly one framed bordism and the unit. -/
theorem isIso_atUnit (d : Local.Index n) : IsIso (atUnit (n := n) d) := by
  let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)
  have : ∀ L, IsIso ((atUnit (n := n) d).app L) := fun L ↦ by
    refine (isIso_iff_bijective _).2
      ⟨Function.LeftInverse.injective
        (g := Quot.lift (fun z : _ × G.obj L ↦ smulApp G
          ((Functor.uncurry.obj (PBordFrGamma n n)).obj d) (invApp G z.2) z.1) ?_) fun x ↦ ?_,
        fun v ↦ ?_⟩
    · rintro ⟨x, u⟩ _ ⟨g, rfl⟩
      show _ = smulApp G _ (invApp G (mulApp G g u)) (smulApp G _ g x)
      rw [invApp_mulApp_rev, ← mulApp_smulApp, mulApp_assoc, invApp_mulApp, mulApp_oneApp]
    · show smulApp G _ (invApp G (oneApp G L)) x = x
      rw [invApp_oneApp, oneApp_smulApp]
    · obtain ⟨⟨x, u⟩, rfl⟩ := Quot.exists_rep v
      refine ⟨smulApp G _ (invApp G u) x, (Quot.sound ⟨invApp G u, Prod.ext rfl ?_⟩).symm⟩
      exact (invApp_mulApp G u).symm
  exact NatIso.isIso_of_isIso_app _

/-- At the unit the map to fields is restriction followed by the classes at the unit. -/
theorem atUnit_frameFieldMap (d : Local.Index n) :
    atUnit d ≫ (frameFieldMap (Matrix.orthogonalGroup (Fin n) ℝ)).app d =
      (Functor.uncurry.map (framedComparison n)).app d ≫
      (ofFramingRegular n).app (Bridge.toCanonGamma.obj d.1, d.2) :=
  rfl

/-- Over a point the orbits map to the bordisms with classes by weak equivalences. -/
theorem isWeakEquivalence_frameFieldMap_orthogonal (d : Local.Index n) :
    IsWeakEquivalence ((frameFieldMap (n := n) (Matrix.orthogonalGroup (Fin n) ℝ)).app d) := by
  have := isIso_atUnit (n := n) d
  have hR := (NatTrans.isIso_iff_isIso_app _).1 (isIso_ofFramingRegular (n := n))
    (Bridge.toCanonGamma.obj d.1, d.2)
  have e : (frameFieldMap (n := n) (Matrix.orthogonalGroup (Fin n) ℝ)).app d = inv (atUnit d) ≫
      (Functor.uncurry.map (framedComparison n)).app d ≫
        (ofFramingRegular n).app (Bridge.toCanonGamma.obj d.1, d.2) :=
    (IsIso.eq_inv_comp _).2 (atUnit_frameFieldMap d)
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_framedComparison_app n d.1 d.2).comp
      (@isWeakEquivalence_of_isIso _ _ _ hR))

end CobordismLow
