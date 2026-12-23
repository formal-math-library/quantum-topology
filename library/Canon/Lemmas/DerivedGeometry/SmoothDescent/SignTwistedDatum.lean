import Canon.Lemmas.DerivedGeometry.SmoothDescent.SignLoopLegs
import Canon.Lemmas.DerivedGeometry.SmoothDescent.StructureSheafDatum

/-!
# A descent datum twisted by the signs of loops

On the constant prestack of the classifying space of the signs, the sign of the edge of a leg
gives a descent datum of the rings along a point, glued by the signs.  A loop at the point with
sign `-1` gives two legs at the point, joined by an edge of the slice over the loop, whose
identification is minus one.

## Main definitions and results

* `DerivedGeometry.signTwistedDatum k`: the datum;
* `DerivedGeometry.sectionMap_signLoop`: the loop acts trivially on the structure sheaf.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace DerivedGeometry

open Prestack

open classifyingPrestack

variable (k : Type u) [CommRing k]

/-- The datum of the rings glued by the signs of the two legs. -/
def signTwistedDatum [Algebra ℚ k] :
    ModuleDescentDatum (animatedAlgebras.piZero k) (signSpace k).proj (signPoint k) :=
  signedDatum (animatedAlgebras.piZero k) (signSpace k).proj (signPoint k)
    (fun _ _ x => edgeSign k (slicePointEdge x.1).edge) (by
      intro i j w w' e
      let e₁ := e.map ((overlap (signPoint k) i j).ι ≫ snd _ _ ≫ fst _ _)
      let e₂ := e.map ((overlap (signPoint k) i j).ι ≫ snd _ _ ≫ snd _ _)
      change edgeSign k (slicePointEdge w'.1.2.1).edge * edgeSign k (slicePointEdge w'.1.2.2).edge =
        edgeSign k (slicePointEdge w.1.2.1).edge * edgeSign k (slicePointEdge w.1.2.2).edge
      have h : (forgetEdge e₂).edge = (forgetEdge e₁).edge := e.edge.2.2.trans e.edge.2.1.symm
      refine (congrArg₂ (· * ·) (edgeSign_slicePointEdge k e₁)
        (edgeSign_slicePointEdge k e₂)).trans ?_
      refine (mul_mul_mul_comm _ _ _ _).trans ?_
      refine (congrArg (fun a => edgeSign k (forgetEdge e₁).edge * edgeSign k a * _) h).trans ?_
      exact (congrArg (· * _) (Int.units_mul_self _)).trans (one_mul _))

/-- Two legs at the point of opposite signs, joined over the loop. -/
theorem exists_signLoopLegs :
    ∃ (x y : PointOver (signPoint k) PUnit.unit
        ((dgPoints.point (signSpace k)).app _ (signLoopPoint k)))
      (e : SSet.Edge x.1 y.1),
      (e.map (atlasMap (signPoint k) PUnit.unit)).edge =
          ((signLoop k).map (dgPoints.point (signSpace k))).edge ∧
        edgeSign k (slicePointEdge x.1).edge = 1 ∧ edgeSign k (slicePointEdge y.1).edge = -1 := by
  obtain ⟨s, t, ω, hs, ht, hω, hs', ht'⟩ :=
    exists_loopLegs ((signLoop k).map (dgPoints.point (signSpace k)))
  refine ⟨⟨s, hs⟩, ⟨t, ht⟩, ω, hω, ?_, ?_⟩
  · exact (congrArg (edgeSign k) hs').trans (edgeSign_σ k _)
  · exact (congrArg (edgeSign k) ht').trans rfl

variable [Algebra ℚ k]

/-- The loop acts on the module of the structure sheaf at its point by the identity. -/
theorem sectionMap_signLoop :
    SemifreePair.edge (𝟙 (⟨algebraOf ((dgPoints.algebra (signSpace k)).app _ (signLoopPoint k)),
        SemifreeModule.unit
          (algebraOf ((dgPoints.algebra (signSpace k)).app _ (signLoopPoint k))).1.obj⟩ :
        SemifreePair k)) =
      (sectionMap (signSpace k) (freeSheaf (signSpace k) 0)).app _ (signLoop k).edge := by
  let P : SemifreePair k := ⟨groundSemifree k, SemifreeModule.unit (groundSemifree k).1.obj⟩
  let free := freeSection (k := k) fun _ : PUnit.{u + 1} => (0 : ℤ)
  have hs : sectionMap (signSpace k) (freeSheaf (signSpace k) 0) =
      dgPoints.algebra (signSpace k) ≫ free := (homVertexEquiv _ _).symm_apply_apply _
  refine Eq.trans ?_ (congrArg (fun φ : (dgPoints (signSpace k) : SSet.{u + 1}) ⟶ moduleFamily k =>
    φ.app _ (signLoop k).edge) hs).symm
  refine Eq.trans ?_ (σ_naturality_apply free 0 (algebraVertex (groundSemifree k))).symm
  refine (congrArg ((SemifreePair.toFamily k).app (op ⦋1⦌))
    (show ComposableArrows.mk₁ (𝟙 P) = (nerve (SemifreePair k)).σ 0 (ComposableArrows.mk₀ P) from
      ComposableArrows.ext₁ rfl rfl (by simp; rfl))).trans ?_
  refine (σ_naturality_apply (SemifreePair.toFamily k) 0 _).trans (congrArg _ ?_)
  refine Eq.trans ?_ (tupleVertex_tupleOf (free.app _ (algebraVertex (groundSemifree k))))
  exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- At legs of signs `1` and `-1` the twisted datum is glued by minus one. -/
theorem signTwistedDatum_iso_apply {z : (signSpace k).points _⦋0⦌}
    (x y : PointOver (signPoint k) PUnit.unit z) (hx : edgeSign k (slicePointEdge x.1).edge = 1)
    (hy : edgeSign k (slicePointEdge y.1).edge = -1) :
    ((signTwistedDatum k).iso PUnit.unit PUnit.unit z x y).hom
        (ModuleCat.oneTmul (projectionMap (animatedAlgebras.piZero k) (signSpace k).proj
          (signPoint k) x) ((signTwistedDatum k).obj PUnit.unit) (1 : pointRing _ _ _)) =
      -ModuleCat.oneTmul (projectionMap (animatedAlgebras.piZero k) (signSpace k).proj
          (signPoint k) y) ((signTwistedDatum k).obj PUnit.unit) (1 : pointRing _ _ _) := by
  refine (signedDatum_iso_oneTmul_one _ _ _ _ _ _ _ _ x y).trans ?_
  rw [hx, hy, one_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  exact neg_one_smul _ _

end DerivedGeometry
