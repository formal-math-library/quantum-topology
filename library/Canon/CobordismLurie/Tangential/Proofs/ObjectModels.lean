import Canon.CobordismLurie.LiftedTangential.Proofs.Theories
import Canon.CobordismLurie.Tangential.Proofs
import Canon.CobordismLurie.Tangential.Proofs.FramedTheories
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismLurie.Tangential.EquivariantValues
import Canon.Lemmas.CobordismLurie.Tangential.FramePoints

/-!
# Field theories on `(X, E)`-manifolds and other models of the objects of the target

The cobordism hypothesis for manifolds over a space `X` with a vector bundle `E` describes the field
theories with values in `C` by the equivariant maps from the bundle of frames of `E` to the objects
of `C`, on which `O(n)` acts.  The action is one on a space that is equivalent to the objects, such
as the framed field theories with their values at the framed point, which
`HigherBord.PBordStrGamma.evalFrames` takes.  The choice does not matter: every other such space
gives equivalent spaces of equivariant maps, with the same values.

## Main results

* `CobordismLurie.areWeaklyEquivalentOver_frameValues`: the theorem for any space with the action of
  `O(n)` on the fully dualizable objects.
* `CobordismLurie.isWeakEquivalence_evalFrames_and_areWeaklyEquivalentOver`: the comparison map for
  the framed theories is an equivalence, and every other such space gives the same.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherBord

noncomputable section

namespace CobordismLurie

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- For a target with duals, a row of weak equivalences over the maps from the frames to the objects
joins the field theories to the equivariant maps from the frames to any Kan complex that is
equivalent, with its action and over the objects of `C`, to the framed theories. -/
theorem areWeaklyEquivalentOver_frameValues_of_areEquivalentOver (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    {A : Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ))} [SSet.KanComplex A.X] {e : A.X ⟶ (C.obj (1 : ℕ)).core}
    (hA : AreEquivalentOver (framedTheoriesOver n C) ⟨A, e⟩) :
    AreWeaklyEquivalentOver (Over.mk (PBordStrGamma.frameValues n E C))
      (equivariantValues (ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace) ⟨A, e⟩) := by
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := AnyUniverse.hasKanLevels_of_complete hC _ _
  have : SSet.KanComplex (framedTheoriesOver n C).1.X :=
    LiftedTangential.kanComplex_core_symmMonoidalFun _ hC
  exact .trans _ _ _ (.rel _ _ ⟨Over.homMk (U := Over.mk (PBordStrGamma.frameValues n E C))
    (V := equivariantValues _ (framedTheoriesOver n C)) (PBordStrGamma.evalFrames n E C)
    (PBordStrGamma.evalFrames_comp_evalPoint n E C),
    (tangential_cobordism_hypothesis_proved n hn C hC hd E).2.1⟩)
    (areWeaklyEquivalentOver_equivariantValues (CobordismLow.smulApp_frames_injective E) hA)

/-- **Field theories as equivariant maps to the fully dualizable objects.**  Let `C` have duals, and
let `A`, with `e` to the fully dualizable objects of `C`, be a Kan complex that carries the action
of `O(n)` on these objects.  The field theories on bordisms with an `(X, E)`-structure, sent to
their values at the points with the structures of the frames of `E`, are equivalent to the
equivariant maps from the bundle of frames to `A`, as spaces over the maps from the frames to the
objects of `C`.  When `A` is the space of framed theories, `HigherBord.PBordStrGamma.evalFrames` is
such an equivalence. -/
theorem areWeaklyEquivalentOver_frameValues {hC : IsSymmetricMonoidalComplete C} (hd : HasDuals C)
    {A : Mod SSet.{0} (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ)))} [SSet.KanComplex A.X]
    {e : A.X ⟶ (fullyDualizableCore C hC : SSet.{0})} (hA : IsFullyDualizableAction C hC A e) :
    AreWeaklyEquivalentOver (Over.mk (PBordStrGamma.frameValues n E C))
      (equivariantValues (ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace)
        ⟨(Mod.comap (liftSSetIso _).hom).obj A, e ≫ (fullyDualizableCore C hC).ι⟩) :=
  have : SSet.KanComplex ((Mod.comap (liftSSetIso (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.orthogonalGroup (Fin n) ℝ))).hom).obj A).X := inferInstanceAs (SSet.KanComplex A.X)
  areWeaklyEquivalentOver_frameValues_of_areEquivalentOver E hA.1 hC hd
    (.trans _ _ _ (areEquivalentOver_framedTheoriesMod hC) (hA.2.2.comap (liftSSetIso _).hom))

/-- **The comparison map for frames and the objects of the target.**  Let `C` have duals.  The map
`HigherBord.PBordStrGamma.evalFrames` from the field theories on bordisms with an `(X, E)`-structure
to the equivariant maps from the frames to the framed theories is a weak equivalence, and it keeps
the values at the points with the structures of the frames.  Let `A`, with `e` to the fully
dualizable objects of `C`, be any other Kan complex that carries the action of `O(n)` on these
objects.  Then the equivariant maps from the frames to the framed theories are equivalent to those
to `A`, as spaces over the maps from the frames to the objects of `C`. -/
theorem isWeakEquivalence_evalFrames_and_areWeaklyEquivalentOver (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    IsWeakEquivalence (PBordStrGamma.evalFrames n E C) ∧
      PBordStrGamma.evalFrames n E C ≫ (equivariantValues _ (framedTheoriesOver n C)).hom =
        PBordStrGamma.frameValues n E C ∧
      ∀ (A : Mod SSet.{0} (liftSSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ)))) [SSet.KanComplex A.X]
        (e : A.X ⟶ (fullyDualizableCore C hC : SSet.{0})), IsFullyDualizableAction C hC A e →
        AreWeaklyEquivalentOver
          (equivariantValues (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace) (framedTheoriesOver n C))
          (equivariantValues _
            ⟨(Mod.comap (liftSSetIso _).hom).obj A, e ≫ (fullyDualizableCore C hC).ι⟩) := by
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := AnyUniverse.hasKanLevels_of_complete hC _ _
  have : SSet.KanComplex (framedTheoriesOver n C).1.X :=
    LiftedTangential.kanComplex_core_symmMonoidalFun _ hC
  refine ⟨(tangential_cobordism_hypothesis_proved n hn C hC hd E).2.1,
    PBordStrGamma.evalFrames_comp_evalPoint n E C, fun A _ e hA => ?_⟩
  have : SSet.KanComplex ((Mod.comap (liftSSetIso (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.orthogonalGroup (Fin n) ℝ))).hom).obj A).X := inferInstanceAs (SSet.KanComplex A.X)
  exact areWeaklyEquivalentOver_equivariantValues (CobordismLow.smulApp_frames_injective E)
    (.trans _ _ _ (areEquivalentOver_framedTheoriesMod hC) (hA.2.2.comap (liftSSetIso _).hom))

end CobordismLurie
