import Canon.CobordismLow.Structured.Proofs.Frames.Pairing
import Canon.CobordismLow.Structured.Proofs.Frames.Rotate
import Canon.CobordismLow.Structured.Proofs.Mapping.FrameOrbits

/-!
# Framed bordisms and points modulo the orthogonal group, as bordisms with classes

For a space `P` with an action of the orthogonal group, a framed bordism over an extended
simplex and a simplex of `P` give a family over the topological simplex with fields of classes.
This is unchanged by the simplices of the orthogonal group, so it is a map out of the orbits.
For the frames of a bundle the orbits are those of `CobordismLow.frameOrbits`.

## Main definitions

* `CobordismLow.smoothPointPairing P d`: the pairing at an index.
* `CobordismLow.pointOrbits P`: the diagram of orbits.
* `CobordismLow.frameFieldMap P`: its map to the bordisms with fields of classes.
* `CobordismLow.pointOrbitsMap c hc`: the map of orbits of an equivariant map.

## Main results

* `CobordismLow.pointOrbitsMap_frameFieldMap`: naturality in `P`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow

attribute [local instance] framedBordModObj framedBordIsModHom

variable {n : ℕ}

variable (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- The orbits of the pairs of a framed bordism and a point under the orthogonal group. -/
noncomputable def pointOrbits : Local.Diagram n :=
  PairOrbit.diagram
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (Functor.uncurry.obj (PBordFrGamma n n))
    (ContinuousMap.yonedaPresheaf extSimplexTop P)

/-- The pairing of framed bordisms and points into bordisms with fields of classes: restriction
to topological simplices followed by the pairing there. -/
noncomputable def smoothPointPairing (d : Local.Index n) :
    (Functor.uncurry.obj (PBordFrGamma n n)).obj d ⊗ ContinuousMap.yonedaPresheaf extSimplexTop P ⟶
      (Opens.fieldBord (structureClassType n P)).obj d :=
  (Functor.uncurry.map (framedComparison n)).app d ▷ _ ≫ pointPairing P d

/-- Its values are the structures of the restricted families of points. -/
theorem smoothPointPairing_apply (d : Local.Index n) (L : SimplexCategoryᵒᵖ)
    (x : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj L)
    (u : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj L) :
    (smoothPointPairing P d).app L (x, u) =
      frameFamily (a := L.unop) (stdRestrict u) (FramedTuple.toOfDim (a := L.unop) x) :=
  rfl

/-- The pairing is natural in the indices. -/
theorem smoothPointPairing_natural (d d' : Local.Index n) (f : d ⟶ d') :
    (Functor.uncurry.obj (PBordFrGamma n n)).map f ▷ _ ≫ smoothPointPairing P d' =
      smoothPointPairing P d ≫ (Opens.fieldBord (structureClassType n P)).map f := by
  rw [smoothPointPairing, smoothPointPairing, ← comp_whiskerRight_assoc, NatTrans.naturality,
    comp_whiskerRight, Category.assoc, Category.assoc, pointPairing_natural]

/-- The pairing does not change when framings and points are moved by the same matrices. -/
theorem smoothPointPairing_invariant (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
    (x : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj c)
    (u : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c) :
    (smoothPointPairing P d).app c
        (smulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _ g x,
          smulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) _ g u) =
      (smoothPointPairing P d).app c (x, u) := by
  rw [smoothPointPairing_apply, smoothPointPairing_apply]
  refine (congrArg (frameFamily _) (toOfDim_rotate g x)).trans ?_
  exact frameFamily_changeBy (g.comp ⟨stdToExt, continuous_stdToExt⟩) (stdRestrict u)
    (FramedTuple.toOfDim (a := c.unop) x)

/-- A point turns a framed bordism into a bordism with fields of classes, compatibly with the
orthogonal group: the map out of the orbits. -/
noncomputable def frameFieldMap : pointOrbits (n := n) P ⟶
    Opens.fieldBord (structureClassType n P) :=
  PairOrbit.desc (smoothPointPairing P) (smoothPointPairing_natural P)
    (smoothPointPairing_invariant P)

section Functorial

variable {P} {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Q]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q] (c : C(P, Q))
  (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) x, c (g • x) = g • c x)

/-- An equivariant map of spaces, on orbits. -/
noncomputable def pointOrbitsMap : pointOrbits (n := n) P ⟶ pointOrbits Q where
  app d :=
    { app := fun L ↦ ↾Quot.map
        (fun z : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj L ×
          (ContinuousMap.yonedaPresheaf extSimplexTop P).obj L ↦
            (z.1, (c.comp (z.2 : C(extSimplexTop.obj L.unop, P)) :
              (ContinuousMap.yonedaPresheaf extSimplexTop Q).obj L)))
        fun z _ ⟨g, hg⟩ ↦ ⟨g, by
          subst hg
          exact Prod.ext rfl (ContinuousMap.ext fun s ↦
            hc ((show C(extSimplexTop.obj L.unop, Matrix.orthogonalGroup (Fin n) ℝ) from g) s)
              ((show C(extSimplexTop.obj L.unop, P) from z.2) s))⟩
      naturality := fun L L' f ↦ by
        ext ⟨z⟩
        rfl }
  naturality d d' f := by
    ext L ⟨z⟩
    rfl

/-- The map to bordisms with fields of classes is natural in the space. -/
theorem pointOrbitsMap_frameFieldMap :
    pointOrbitsMap c hc ≫ frameFieldMap Q =
      frameFieldMap P ≫ Opens.fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc) := by
  ext d L ⟨z⟩
  rfl

end Functorial

end CobordismLow
