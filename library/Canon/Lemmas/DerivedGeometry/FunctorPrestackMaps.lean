import Canon.Lemmas.DerivedGeometry.FunctorPrestackPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Canon.Lemmas.InfinityCat.UniqueLiftsReflection
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# The prestack of a functor is its right Kan extension

A map of a prestack `X` to the prestack `A ↦ F(π₀ A)` of a functor `F` from commutative algebras to
sets is given by its values on the points of `X` over ordinary algebras.  So `A ↦ F(π₀ A)` is the
right Kan extension of `F` along the embedding of ordinary algebras in animated ones.

## Main results

* `DerivedGeometry.exists_edge_classicalPoint`: points over ordinary algebras are reflective.
* `DerivedGeometry.existsUnique_hom_functorPrestack`: maps to `A ↦ F(π₀ A)`.
-/

universe u

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Points over ordinary algebras are reached by an edge from every point, through which the edges
to such points factor. -/
theorem exists_edge_classicalPoint (X : Prestack k) (x : X.points _⦋0⦌) :
    ∃ (y : (classicalPoints X.obj).left _⦋0⦌)
      (e : SSet.Edge x ((classicalPointsInclusion X.obj).left.app _ y)),
      (∀ (z : (classicalPoints X.obj).left _⦋0⦌)
        (a : SSet.Edge x ((classicalPointsInclusion X.obj).left.app _ z)),
        ∃ g : SSet.Edge y z, Nonempty (SSet.Edge.CompStruct e
          (g.map (classicalPointsInclusion X.obj).left) a)) ∧
      IsInvertibleEdge ((e.map X.proj).map (animatedAlgebras.piZero k)) := by
  have := animatedAlgebras.quasicategory k
  let G := animatedAlgebras.ofAlgebraFunctor k
  let A := X.proj.app _ x
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  have hu : IsUnitTransformation (C := animatedAlgebras k)
      (D := (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) (animatedAlgebras.piZero k) G adj.unit :=
    adj.isUnitTransformation
  obtain ⟨e, hee, he⟩ := hu.2.2 A
  have hi : IsInvertibleEdge (e.map (animatedAlgebras.piZero k)) := by
    have h : e = MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit A := SSet.Edge.ext hee
    rw [h]
    exact (isInvertibleEdge_iff_isIso_homEquiv _).2 (animatedAlgebras.isIso_piZero_unit adj A)
  obtain ⟨y, f, hy, hf⟩ := X.property.exists_edge_lift x e
  let v : (classicalPoints X.obj).left _⦋0⦌ := ⟨(y, (animatedAlgebras.piZero k).app _ A), hy⟩
  refine ⟨v, f, fun z a => ?_, ?_⟩
  · obtain ⟨g, ⟨s⟩⟩ := he.exists_compStruct ((a.map X.proj).ofEq rfl z.2)
    obtain ⟨g', hg, ⟨t⟩⟩ := X.property.exists_comparison f a
      (b := (g.map G).ofEq hy.symm z.2.symm) (s.ofEq hf.symm rfl rfl)
    let c : (classicalPoints X.obj).left _⦋1⦌ := ⟨(g'.edge, g.edge), hg⟩
    exact ⟨SSet.Edge.mk c (Subtype.ext (Prod.ext g'.src_eq g.src_eq))
      (Subtype.ext (Prod.ext g'.tgt_eq g.tgt_eq)), ⟨t⟩⟩
  · exact isInvertibleEdge_of_edge_eq (f := e.map (animatedAlgebras.piZero k))
      (congrArg ((animatedAlgebras.piZero k).app _) hf).symm hi

/-- **The prestack `A ↦ F(π₀ A)` is the right Kan extension of `F`**: maps to it are given by their
values on points over ordinary algebras. -/
theorem existsUnique_hom_functorPrestack {X : Prestack k} {F : CommAlgCat.{u} k ⥤ Type u}
    {m : (classicalPoints X.obj).left ⟶ (nerve F.Elements : SSet.{u + 1})}
    (hm : m ≫ nerveMap (CategoryOfElements.π F) = classicalPointsAlgebra X.obj) :
    ∃! f : X ⟶ functorPrestack F, classicalPointsMap f.hom ≫ classicalElements F = m := by
  have := animatedAlgebras.quasicategory k
  have := X.property.innerFibration
  have : Quasicategory X.points := quasicategory_of_innerFibration X.proj
  have hF := ReducedPoints.isDiscreteLeftFibration_ofFunctor F
  have sq : IsPullback _ (functorPrestack F).proj _ (animatedAlgebras.piZero k) :=
    isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection _
  have hX : (classicalPointsInclusion X.obj).left ≫ X.proj =
      classicalPointsAlgebra X.obj ≫ animatedAlgebras.ofAlgebraFunctor k :=
    (isPullback_fibreProduct X.proj (animatedAlgebras.ofAlgebraFunctor k)).w
  obtain ⟨s, ⟨hs, hst⟩, huniq⟩ := (hF.of_isPullback sq).existsUnique_extension (b := X.proj)
    (j := (classicalPointsInclusion X.obj).left) (t := m ≫ elementsInclusion F) (fun x => by
      obtain ⟨y, e, he, hi⟩ := exists_edge_classicalPoint X x
      exact ⟨y, e, he, fun w' hw' => hF.existsUnique_of_isPullback sq hi hw'⟩)
    (by rw [Category.assoc, elementsInclusion_proj, reassoc_of% hm, hX])
  have key (f : X ⟶ functorPrestack F) : classicalPointsMap f.hom ≫ classicalElements F = m ↔
      (classicalPointsInclusion X.obj).left ≫ Prestack.Hom.points f = m ≫ elementsInclusion F := by
    have h₁ : (classicalPointsMap f.hom ≫ classicalElements F) ≫ elementsInclusion F =
        (classicalPointsInclusion X.obj).left ≫ Prestack.Hom.points f := by
      rw [Category.assoc, classicalElements_elementsInclusion]
      exact (Subcomplex.lift_ι_assoc _ (range_classicalPointsMap_le f.hom) _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerRight_fst _ _)))
    refine ⟨fun h => by rw [← h₁, h],
      fun h => (isPullback_elementsInclusion F).hom_ext (h₁.trans h) ?_⟩
    rw [hm, Category.assoc, classicalElements_π]
    exact classicalPointsMap_algebra f.hom
  refine ⟨ObjectProperty.homMk (Over.homMk s hs), (key _).2 hst, fun f hf => ?_⟩
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (huniq _ ⟨Prestack.Hom.points_proj f, (key f).1 hf⟩))

end DerivedGeometry

end
