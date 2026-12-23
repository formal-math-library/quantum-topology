/-
The state space of a closed framed manifold and the action on it do not depend on the marked
bordism that is the manifold.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Independence
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.MarkingMonodromy
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Theories
import Canon.PrTensor.FramedFieldTheory.StateSpace

/-!
# Independence of the marked bordism

Any two bordisms with identifications of one closed framed manifold are joined by an edge of
bordisms, and every mapping class has a square of mapping loops on that edge.  So their state
spaces are isomorphic by an isomorphism that carries the action of the framed mapping class
group at the one to that at the other.

## Main results

* `BraidedDualizability.FFT.exists_linearEquiv_mappingClassAction_two`,
  `exists_linearEquiv_mappingClassAction_three`: the equivariant isomorphisms.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open PrTensor
open scoped Manifold ContDiff

namespace BraidedDualizability.FFT

variable {K : Type u} [Field K]

/-- For two marked bordisms of one closed framed surface an isomorphism of the values of a
theory carries the monodromies of the mapping loops of each class to each other. -/
theorem exists_iso_monodromy_two {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m m' : FramedBordism.Marked X) :
    ∃ θ : (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj
          (hoCat.mk (FramedBordism.surfaceCell.{u} m)) ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj
          (hoCat.mk (FramedBordism.surfaceCell.{u} m')),
      ∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.SurfaceLoop.{u} m a)
        (l' : FramedBordism.SurfaceLoop.{u} m' a),
        (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map
            (hoCat.homOfPath l.path l.source l.target) ≫ θ.hom =
          θ.hom ≫ ((hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map
            (hoCat.homOfPath l'.path l'.source l'.target) :) :=
  (exists_iso_monodromy 2 Z
    (extendedFrGamma.contraction (n := 2)
      (loopBaseObj (k := 2) (F := framedBord.{u} 2) (ULift.up m.vertex)))
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := 2) _ L)
    (ULift.up m.vertex) (ULift.up m'.vertex)
    (FramedBordism.hasUnitFaces_two (p := ULift.up m.vertex) m.isClosedFramedManifold)
    (FramedBordism.hasUnitFaces_two (p := ULift.up m'.vertex) m'.isClosedFramedManifold)
    (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) X.carrier
      X.isTangentFraming m.embedding a)
    (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) X.carrier
      X.isTangentFraming m'.embedding a)
    (fun a q hq r hr hl hl' => by
      obtain ⟨μ, hμ⟩ := exists_monoidHom_monodromy_two Z (p := ULift.up m.vertex)
        m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
      exact (hμ a q (hq 0) (hq 1) hl).trans (hμ a r (hr 0) (hr 1) hl').symm)
    (fun a q hq r hr hl hl' => by
      obtain ⟨μ, hμ⟩ := exists_monoidHom_monodromy_two Z (p := ULift.up m'.vertex)
        m'.isClosedFramedManifold (hFr := X.isTangentFraming) m'.isMarking
      exact (hμ a q (hq 0) (hq 1) hl).trans (hμ a r (hr 0) (hr 1) hl').symm)
    (exists_markingEdges (n := 2) (ULift.up m.vertex) (ULift.up m'.vertex)
      m.isClosedFramedManifold m'.isClosedFramedManifold m.isMarking m'.isMarking)).imp
    fun _ h a l l' => h a l.path (Fin.forall_fin_two.2 ⟨l.source, l.target⟩) l'.path
      (Fin.forall_fin_two.2 ⟨l'.source, l'.target⟩) l.isMappingLoop l'.isMappingLoop

/-- For two marked bordisms of one closed framed 3-manifold an isomorphism of the values of a
theory carries the monodromies of the mapping loops of each class to each other. -/
theorem exists_iso_monodromy_three {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m m' : FramedBordism.Marked X) :
    ∃ θ : (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).obj
          (hoCat.mk (FramedBordism.threeManifoldCell.{u} m)) ≅
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).obj
          (hoCat.mk (FramedBordism.threeManifoldCell.{u} m')),
      ∀ (a : Manifold.FramedMCG X.isTangentFraming) (l : FramedBordism.ThreeManifoldLoop.{u} m a)
        (l' : FramedBordism.ThreeManifoldLoop.{u} m' a),
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map
            (hoCat.homOfPath l.path l.source l.target) ≫ θ.hom =
          θ.hom ≫ ((hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map
            (hoCat.homOfPath l'.path l'.source l'.target) :) :=
  (exists_iso_monodromy 3 Z
    (extendedFrGamma.contraction (n := 3)
      (loopBaseObj (k := 3) (F := framedBord.{u} 3) (ULift.up m.vertex)))
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := 3) _ L)
    (ULift.up m.vertex) (ULift.up m'.vertex)
    (FramedBordism.hasUnitFaces_three (p := ULift.up m.vertex) m.isClosedFramedManifold)
    (FramedBordism.hasUnitFaces_three (p := ULift.up m'.vertex) m'.isClosedFramedManifold)
    (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) X.carrier
      X.isTangentFraming m.embedding a)
    (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) X.carrier
      X.isTangentFraming m'.embedding a)
    (fun a q hq r hr hl hl' => by
      obtain ⟨μ, hμ⟩ := exists_monoidHom_monodromy_three Z (p := ULift.up m.vertex)
        m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
      exact (hμ a q (hq 0) (hq 1) hl).trans (hμ a r (hr 0) (hr 1) hl').symm)
    (fun a q hq r hr hl hl' => by
      obtain ⟨μ, hμ⟩ := exists_monoidHom_monodromy_three Z (p := ULift.up m'.vertex)
        m'.isClosedFramedManifold (hFr := X.isTangentFraming) m'.isMarking
      exact (hμ a q (hq 0) (hq 1) hl).trans (hμ a r (hr 0) (hr 1) hl').symm)
    (exists_markingEdges (n := 3) (ULift.up m.vertex) (ULift.up m'.vertex)
      m.isClosedFramedManifold m'.isClosedFramedManifold m.isMarking m'.isMarking)).imp
    fun _ h a l l' => h a l.path (Fin.forall_fin_two.2 ⟨l.source, l.target⟩) l'.path
      (Fin.forall_fin_two.2 ⟨l'.source, l'.target⟩) l.isMappingLoop l'.isMappingLoop

/-- An isomorphism of values that intertwines two endomorphisms does so also after reading. -/
theorem exists_iso_readValue {U W : NUpleSimplicialSpace.{u + 1} 1} {C : Type*} [Category C]
    (f : U ⟶ W) (L : C ⥤ hoCat W) [L.IsEquivalence] {x y : hoCat U}
    (θ : (hoCat.map f).obj x ≅ (hoCat.map f).obj y) :
    ∃ ι : (readValue f L).obj x ≅ (readValue f L).obj y, ∀ (p : x ⟶ x) (q : y ⟶ y),
      (hoCat.map f).map p ≫ θ.hom = θ.hom ≫ (hoCat.map f).map q →
        (readValue f L).map p ≫ ι.hom = ι.hom ≫ (readValue f L).map q :=
  ⟨L.inv.mapIso θ, fun _ _ h => (L.inv.map_comp _ _).symm.trans
    ((congrArg L.inv.map h).trans (L.inv.map_comp _ _))⟩

/-- Any two marked bordisms of one closed framed surface give isomorphic representations of its
framed mapping class group. -/
theorem exists_linearEquiv_mappingClassAction_two
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    {P : TensPresentation K A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m m' : FramedBordism.Marked X) :
    ∃ ψ : TensPresentation.stateSpace hP Z m ≃ₗ[K] TensPresentation.stateSpace hP Z m',
      ∀ a x, ψ (TensPresentation.mappingClassAction hP Z m a x) =
        TensPresentation.mappingClassAction hP Z m' a (ψ x) := by
  obtain ⟨θ, hθ⟩ := exists_iso_monodromy_two Z m m'
  obtain ⟨ι, hι⟩ := exists_iso_readValue (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)
    (TensPresentation.unitLoops hP) θ
  refine ⟨(TensPresentation.evalAtField.mapIso ι).toLinearEquiv, fun a x => ?_⟩
  exact mapIso_toLinearEquiv_map TensPresentation.evalAtField ι
    (hι _ _ (hθ a (FramedBordism.nonempty_surfaceLoop.{u} m a).some
      (FramedBordism.nonempty_surfaceLoop.{u} m' a).some)) x

/-- Any two marked bordisms of one closed framed 3-manifold give isomorphic representations of
its framed mapping class group. -/
theorem exists_linearEquiv_mappingClassAction_three {S : SubBrTens K}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {P : BrTensPresentation S A}
    {e : (A.obj (0 : ℕ)).Obj} (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m m' : FramedBordism.Marked X) :
    ∃ ψ : BrTensPresentation.stateSpace hP Z m ≃ₗ[K] BrTensPresentation.stateSpace hP Z m',
      ∀ a x, ψ (BrTensPresentation.mappingClassAction hP Z m a x) =
        BrTensPresentation.mappingClassAction hP Z m' a (ψ x) := by
  obtain ⟨θ, hθ⟩ := exists_iso_monodromy_three Z m m'
  obtain ⟨ι, hι⟩ := exists_iso_readValue (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)
    (BrTensPresentation.unitLoops hP) θ
  refine ⟨(BrTensPresentation.evalAtField.mapIso ι).toLinearEquiv, fun a x => ?_⟩
  exact mapIso_toLinearEquiv_map BrTensPresentation.evalAtField ι
    (hι _ _ (hθ a (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some
      (FramedBordism.nonempty_threeManifoldLoop.{u} m' a).some)) x

end BraidedDualizability.FFT
