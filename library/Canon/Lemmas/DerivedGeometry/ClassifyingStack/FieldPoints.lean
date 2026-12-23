import Canon.Lemmas.MainEquivalence.ClassifyingPrestack.TorsorEdges
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusLines

/-!
# Points of classifying stacks over the ground field

The points of a classifying stack over the ground field are the torsors.  Those of a split torus are
all isomorphic, so its classifying stack has one point over the field up to equivalence.

## Main results

* `DerivedGeometry.nonempty_torusHom`: over a local ring torsors of a split torus are isomorphic.
* `DerivedGeometry.nonempty_edge_of_torsors`: then any two points over the field are joined.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat HopfAlgebra SatakeTheory.DerivedFoundations
  SatakeTheory.CoarseFunctor

namespace DerivedGeometry

/-- Over a local ring any two torsors of a split torus are isomorphic. -/
theorem nonempty_torusHom {k Λ B : Type u} [Field k] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [CommRing B] [Algebra k B] [IsLocalRing B] (U V : AffineTorsor k (AddMonoidAlgebra k Λ) B) :
    Nonempty (AffineTorsor.Hom (AlgHom.id k B) U V) := by
  have e (U : AffineTorsor k (AddMonoidAlgebra k Λ) B) χ : Nonempty (torusWeight U χ ≃ₗ[B] B) :=
    Module.Invertible.free_iff_linearEquiv.1 inferInstance
  let b := Module.Free.chooseBasis ℤ Λ
  let f i := (e U (b i)).some.trans (e V (b i)).some.symm
  obtain ⟨g, -⟩ := exists_torusHom (ψ := AlgHom.id k B) b (fun i => (f i).toAddMonoidHom)
    (fun i s x => (f i).map_smul s x)
    fun i => top_unique fun y _ => Submodule.subset_span ((f i).surjective y)
  exact ⟨g⟩

variable {k H : Type u} [Field k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- If any two torsors over the ground field are isomorphic, then any two points of the classifying
stack over it are joined by an edge. -/
theorem nonempty_edge_of_torsors (h : IsClassifyingStack k H η)
    (hT : ∀ U V : AffineTorsor k H k, Nonempty (AffineTorsor.Hom (AlgHom.id k k) U V))
    {z z' : Z.points _⦋0⦌} (hz : Z.proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)))
    (hz' : Z.proj.app _ z' = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) : Nonempty (SSet.Edge z z') := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨ψ, hψ⟩ := exists_torsorsMap_isClassifyingStack h
  have hE := isEquivalenceOver_torsors h ψ hψ
  let P := ClassicalPrestack.torsors k H
  have hP := P.leftFibrations_pointsProjection.innerFibration
  have hq : leftFibrations (classicalPointsProjection Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) isPullback_classicalPoints h.1
  have := hq.innerFibration
  let s : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (CommAlgCat.of k k)
  have hF := hE.isEquivalence_fibreMap s
  have := isEquivalence_hoFunctor_map hF
  have := hF.2.1
  -- every point over the ground field is that of a torsor
  have key : ∀ z : Z.points _⦋0⦌,
      Z.proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) s →
      ∃ w : P.points _⦋0⦌, P.pointsProjection.app _ w = s ∧
        Nonempty (SSet.Edge (ψ.left.app _ w) z) ∧ Nonempty (SSet.Edge z (ψ.left.app _ w)) := by
    intro z hz
    let y : (fibre (classicalPointsProjection Z.obj) s : SSet.{u + 1}) _⦋0⦌ :=
      ⟨⟨(z, s), hz⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
    obtain ⟨w, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
      (F := (hoFunctor.map (InfinityCat.fibreMap (toClassicalPoints ψ) hE.1 s)).toFunctor)
      (Truncated.HomotopyCategory.mk y)
    obtain ⟨w, rfl⟩ := w.mk_surjective
    let j : (fibre (classicalPointsProjection Z.obj) s : SSet.{u + 1}) ⟶ Z.points :=
      (fibre (classicalPointsProjection Z.obj) s).ι ≫ (classicalPointsInclusion Z.obj).left
    obtain ⟨a, -⟩ := TwoCells.exists_homMk_eq (E := fibre (classicalPointsProjection Z.obj) s)
      (x := (InfinityCat.fibreMap (toClassicalPoints ψ) hE.1 s).app _ w) (y := y) i.hom
    obtain ⟨b, -⟩ := TwoCells.exists_homMk_eq (E := fibre (classicalPointsProjection Z.obj) s)
      (x := y) (y := (InfinityCat.fibreMap (toClassicalPoints ψ) hE.1 s).app _ w) i.inv
    exact ⟨w.1, (vertex_mem_fibre_iff _ _ _).1 w.2, ⟨a.map j⟩, ⟨b.map j⟩⟩
  obtain ⟨w, hw, -, ⟨a⟩⟩ := key z hz
  obtain ⟨w', hw', ⟨c⟩, -⟩ := key z' hz'
  have hb : ∀ x x' : LocallyTrivialTorsor k H, x.base = CommAlgCat.of k k →
      x'.base = CommAlgCat.of k k → Nonempty (x ⟶ x') := by
    rintro ⟨-, U, hU⟩ ⟨-, V, hV⟩ rfl rfl
    exact ⟨⟨𝟙 _, (hT U V).some⟩⟩
  obtain ⟨f⟩ := hb (w.obj 0) (w'.obj 0) (congrArg (fun x => x.obj 0) hw)
    (congrArg (fun x => x.obj 0) hw')
  let b : SSet.Edge (X := P.points) w w' := nerve.homEquiv.symm f
  exact ⟨(TwoCells.exists_homMk_eq (SSet.edgeClass a ≫ SSet.edgeClass (b.map ψ.left) ≫
    SSet.edgeClass c)).choose⟩

end DerivedGeometry
