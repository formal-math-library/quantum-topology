import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftSection

/-!
# The classifying stack and its point exist

A natural transformation of product-preserving diagrams of Kan complexes on polynomial algebras
is an edge of animated algebras.  The scalars give such an edge from the discrete animated
algebra `k` to the animated algebra of the ground dg algebra, and the point over the end of a lift
of this edge at the trivial torsor extends to a map from `pt`, the ground algebra being strongly
initial when dg algebras model animated algebras.

## Main results

* `DerivedGeometry.animatedAlgebras.nonempty_edge_of_natTrans`
* `DerivedGeometry.animatedAlgebras.nonempty_edge_ground`
* `DerivedGeometry.exists_isTrivialTorsorPoint`
* `DerivedGeometry.exists_classifyingStack_point`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

/-- The diagrams of Kan complexes on polynomial algebras, evaluated. -/
def diagramPair (k : Type u) [CommRing k] :
    AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ ×
        ((PolynomialAlgebraCat k)ᵒᵖ ⥤
          ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y) ⥤
      ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y :=
  AsSmall.down.prod (𝟭 _) ⋙ Functor.uncurry.obj (Functor.flip (𝟭 _))

/-- A chain of diagrams of Kan complexes, evaluated on a chain of polynomial algebras. -/
def diagramPairMap (k : Type u) [CommRing k] :
    opIndex (PolynomialAlgebraCat k) ⊗
        (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤
          ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y) : SSet.{u + 1}) ⟶
      SSet.infinityCategoryOfSpaces.{u} where
  app d := ↾fun (p : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len ×
      ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤
        ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y) d.unop.len) =>
    CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙ Functor.prod' p.1 p.2 ⋙ diagramPair k)
  naturality d d' g := by
    ext p
    exact CoherentNerve.ofOrderFunctor_comp g.unop.toOrderHom.uliftMap
      (CoherentNerve.down.{u} _ ⋙ Functor.prod' p.1 p.2 ⋙ diagramPair k)

/-- At a fixed diagram evaluation gives the diagram. -/
theorem diagramPairMap_const (G : (PolynomialAlgebraCat k)ᵒᵖ ⥤
    ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y) :
    lift (𝟙 (opIndex (PolynomialAlgebraCat k)))
        (SSet.const (X := opIndex (PolynomialAlgebraCat k))
          (ComposableArrows.mk₀ G : (nerve _ : SSet.{u + 1}) _⦋0⦌)) ≫
      diagramPairMap k = spacesOfFunctor G := by
  ext d x
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b h => ?_
  simp [diagramPair, Functor.prod', Functor.uncurry]
  rfl

/-- A natural transformation between the diagrams of two animated algebras gives an edge. -/
theorem nonempty_edge_of_natTrans
    {G G' : (PolynomialAlgebraCat k)ᵒᵖ ⥤
      ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y} (α : G ⟶ G')
    {A A' : (animatedAlgebras k) _⦋0⦌} (hA : SSet.homOfVertex A.1 = spacesOfFunctor G)
    (hA' : SSet.homOfVertex A'.1 = spacesOfFunctor G') : Nonempty (SSet.Edge A A') := by
  let ψ := curry (diagramPairMap k)
  have hv : ∀ {F : (PolynomialAlgebraCat k)ᵒᵖ ⥤
      ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y}
      {B : (animatedAlgebras k) _⦋0⦌}, SSet.homOfVertex B.1 = spacesOfFunctor F →
      ψ.app (op ⦋0⦌) (ComposableArrows.mk₀ F) = B.1 := fun {F B} hB => by
    rw [← SSet.diagramVertex_homOfVertex_eq (ψ.app _ (ComposableArrows.mk₀ F)),
      ← SSet.diagramVertex_homOfVertex_eq B.1, hB]
    exact congrArg SSet.diagramVertex
      ((homOfVertex_curry (diagramPairMap k) _).trans (diagramPairMap_const F))
  let e := (nerve.edgeMk α).map ψ
  have hs : ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}).δ 1 e.edge = A.1 := e.src_eq.trans (hv hA)
  have ht : ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}).δ 0 e.edge = A'.1 := e.tgt_eq.trans (hv hA')
  exact ⟨SSet.Edge.mk ⟨e.edge, InfinityCat.mem_fullSubcomplex_of_edge e
    (Set.mem_of_eq_of_mem (hv hA) ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 A.2))
    (Set.mem_of_eq_of_mem (hv hA') ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 A'.2))⟩
    (Subtype.ext hs) (Subtype.ext ht)⟩

/-- The scalars give an edge from the discrete `k` to the animated algebra of the ground dg
algebra. -/
theorem nonempty_edge_ground :
    Nonempty (SSet.Edge
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)))
      ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) := by
  refine nonempty_edge_of_natTrans (G := pointsFunctor (k := k) (CommAlgCat.of k k))
    (G' := cyclePoints (groundAlgebra k))
    { app := fun a => ObjectProperty.homMk
        { app := fun l => ↾fun g : a.unop.Ring →ₐ[k] k => (Algebra.ofId k _).comp g
          naturality := fun l l' θ => by
            ext g
            exact AlgHom.ext fun x =>
              (((cycleAlgebra (groundAlgebra k)).map θ).hom.commutes _).symm }
      naturality := fun a b f => rfl }
    ((homOfVertex_curry _ _).trans (algebraPointsMap_const k _)) ?_
  exact toPresheaves_vertex _

end animatedAlgebras

variable (k) (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- For every map from the classifying prestack to a prestack, some map from the point is the
trivial torsor: its value at the ground ring is joined to the image of the trivial torsor. -/
theorem exists_isTrivialTorsorPoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj) :
    ∃ π : Prestack.point k ⟶ Z, IsTrivialTorsorPoint k H η π := by
  obtain ⟨e⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
  have hw : Z.proj.app (op ⦋0⦌) (η.left.app _ (trivialTorsor k H)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  obtain ⟨d, hd₁, hd⟩ := InfinityCat.exists_edge_from Z.property (η.left.app _ (trivialTorsor k H))
    e.edge (e.src_eq.trans hw.symm)
  have hd₀ : Z.proj.app (op ⦋0⦌) (Z.points.δ 0 d) =
      (toAnimated k).app _ (algebraVertex (groundSemifree k)) :=
    (NatTrans.naturality_apply Z.proj (SimplexCategory.δ (0 : Fin 2)).op d).trans
      ((congrArg _ hd).trans e.tgt_eq)
  obtain ⟨σ, hσ, hσa⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Z.property (𝟙 _)
    (InfinityCat.IsEquivalence.isStronglyInitial_app hT (isStronglyInitial_groundSemifree k))
    (Z.points.δ 0 d) hd₀
  exact ⟨ObjectProperty.homMk (Over.homMk σ hσ), ⟨SSet.Edge.mk d hd₁ hσa.symm⟩⟩

/-- When dg algebras model animated algebras, the classifying stack with the point of the
trivial torsor exists. -/
theorem exists_classifyingStack_point (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ (Z : Prestack k) (η : classifyingPoints k H ⟶ Z.obj) (π : Prestack.point k ⟶ Z),
      IsClassifyingStack k H η ∧ IsTrivialTorsorPoint k H η π := by
  obtain ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H hT (Z := ⟨W, h.1⟩) η
  exact ⟨⟨W, h.1⟩, η, π, h, hπ⟩

end DerivedGeometry
