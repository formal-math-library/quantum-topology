import Canon.Bridge.Proofs.DerivedGeometry.MoorePointsSpace
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.Presheaves.StrictPointsColimit
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsAtObject
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictCocone
import Canon.Lemmas.InfinityCat.ColimitHigher

/-!
# Colimits of polynomial algebras in animated algebras

A family of points of a diagram of polynomial algebras in the cycles of `S ⊗ Ω(Δ^•)` gives a
colimit of animated algebras as soon as, at every polynomial algebra `a`, the pairs of a simplex
and a map from `a` to its algebra give the points of `S` at `a` up to weak equivalence: the
spaces of points of polynomial algebras are discrete, and colimits of discrete spaces are given
by their elements.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.6.

## Main results

* `DerivedGeometry.isColimitCocone_pointsCocone_comp_toAnimated`: the criterion.
* `DerivedGeometry.isColimitCocone_pointsCocone_comp_toAnimated_of_isSifted`: a sifted shape with
  a Moore equivalence out of the algebra of the diagram.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory SSet CoherentNerve

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {S : SemifreeObj k} (c : PointsFamily p (cycleAlgebra S.1)) (a : PolynomialAlgebraCat k)

/-- The labelling of the shape in spaces at `a`. -/
abbrev valueLabelling :
    PointsLabelling (polynomialInclusion k ⋙ underlying (enrichedPointsAt a))
      ((enrichedPointsAt a).obj S) K :=
  (pointsLabelling c).mapFunctor (enrichedPointsAt a)

/-- The value at `a` of the cocone of a family is the cocone of the labelling there. -/
theorem pointsCocone_comp_evalAt :
    (pointsCocone c ≫ toPresheaves k) ≫ SSet.evalAt _ (opVertex a) =
      (valueLabelling c a).toStrictCocone.cylinder := by
  refine Eq.trans (congrArg (fun f : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ DGAlgebra k =>
    (f ≫ toPresheaves k) ≫ SSet.evalAt _ (opVertex a))
      (PointsLabelling.cylinder_toStrictCocone (pointsLabelling c)))
    (Eq.trans ?_ (PointsLabelling.cylinder_toStrictCocone (valueLabelling c a)).symm)
  ext d x
  refine (toPresheaves_evalAt a d _).trans ?_
  exact (((pointsLabelling c).comap (fst K Δ[1])).nerveMap_mapFunctor_app (snd K Δ[1])
    _ (enrichedPointsAt a)).symm

/-- The maps to a polynomial algebra, as constant points. -/
def constantPointsMap :
    coyoneda.obj (op a) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      (polynomialInclusion k ⋙ underlying (enrichedPointsAt a)) ⋙ ObjectProperty.ι _ :=
  Functor.whiskerRight (polynomialPointsOut a) (ObjectProperty.ι _)

/-- Over a `ℚ`-algebra the points of a polynomial algebra are discrete. -/
theorem isWeakEquivalence_constantPointsMap [Algebra ℚ k] (b : PolynomialAlgebraCat k) :
    Canon.IsWeakEquivalence ((constantPointsMap a).app b) := by
  have : IsIso ((constantPointsMap a).app b) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    let e := AlgEquiv.ofBijective (tautologicalPoint b d) (bijective_tautologicalPoint b d)
    exact Function.bijective_iff_has_inverse.2 ⟨fun φ => e.symm.toAlgHom.comp φ,
      fun g => AlgHom.ext fun y => e.symm_apply_apply _,
      fun φ => AlgHom.ext fun y => e.apply_symm_apply _⟩
  exact .of_isIso _

/-- A simplex with elements over its chain is a simplex with a map to its algebra. -/
def elementsToTotal :
    (valueLabelling c a).elements (coyoneda.obj (op a)) ⟶ diagramPointsTotal p a where
  app n := ↾fun z => ⟨z.1.1, InfinityCat.DiscretePoints.elementAt (valueLabelling c a) z 0⟩
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => congrArg (Sigma.mk (K.map θ z.1.1)) ?_
    exact (InfinityCat.DiscretePoints.elementAt_map (valueLabelling c a) θ z).symm

theorem isIso_elementsToTotal : IsIso (elementsToTotal c a) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun z z' h => ?_, fun ⟨σ, u⟩ => ?_⟩
  · obtain ⟨hσ, hu⟩ := Sigma.mk.inj_iff.1 h
    have key : ∀ (el el' : (coyoneda.obj (op a)).Elements) (B B' : PolynomialAlgebraCat k)
        (e : el.1 = B) (e' : el'.1 = B'), B = B' →
        HEq ((coyoneda.obj (op a)).map (eqToHom e) el.2)
          ((coyoneda.obj (op a)).map (eqToHom e') el'.2) → el = el' := by
      rintro ⟨_, x⟩ ⟨_, x'⟩ B B' rfl rfl rfl hx
      simp only [eqToHom_refl, Functor.map_id_apply, heq_eq_eq] at hx
      rw [hx]
    exact Subtype.ext (Prod.ext hσ (PointsLabelling.elementsChain_ext _ _
      (z.2.trans ((congrArg (valueLabelling c a).chain hσ).trans z'.2.symm))
      (key _ _ _ _ _ _ (congrArg (fun s => (diagramChain p s).obj 0) hσ) hu)))
  · let s : ComposableArrows (coyoneda.obj (op a)).Elements n.unop.len :=
      { obj := fun i => ⟨(diagramChain p σ).obj i,
          u ≫ (diagramChain p σ).map (homOfLE (Fin.zero_le i))⟩
        map := fun {i j} f => ⟨(diagramChain p σ).map f, (Category.assoc _ _ _).trans
          (congrArg (u ≫ ·) ((diagramChain p σ).map_comp _ _).symm)⟩
        map_id := fun i => Subtype.ext ((diagramChain p σ).map_id i)
        map_comp := fun f g => Subtype.ext ((diagramChain p σ).map_comp f g) }
    refine ⟨⟨(σ, s), rfl⟩, congrArg (Sigma.mk σ) ?_⟩
    exact (Category.comp_id _).trans
      ((congrArg (u ≫ ·) ((diagramChain p σ).map_id 0)).trans (Category.comp_id u))

/-- The composite points at `a` are the map to the points. -/
theorem elementsPoints_eq [∀ d, Unique (InfinityCat.DiscretePoints.ptKan.{u}.obj.obj d)] :
    InfinityCat.DiscretePoints.elementsPoints (constantPointsMap a) (valueLabelling c a) =
      SSet.uliftFunctor.{u + 1, u}.map (elementsToTotal c a ≫ pointsTotalToSpace c a ≫
        (SSet.pointsIso InfinityCat.DiscretePoints.ptKan.{u}.obj (pointsSpace S.1 a)).inv) := by
  ext d ⟨z⟩
  apply ULift.ext
  refine Functor.functorHom_ext fun e θ => ConcreteCategory.hom_ext _ _ fun _ => ?_
  refine Eq.trans ?_ (congrArg ((pointsSpace S.1 a).map θ)
    (pointsTotalToSpace_app c a z.1.1
      (InfinityCat.DiscretePoints.elementAt (valueLabelling c a) z 0))).symm
  refine AlgHom.ext fun y => Subtype.ext ?_
  exact congrArg (fun f : (polynomialDGAlgebra k (diagramSource p z.1.1).arity).1 ⟶
    (tensorForms S.1).obj e => f.hom.toAlgHom
      ((show a.Ring →ₐ[k] (diagramSource p z.1.1).Ring from
        InfinityCat.DiscretePoints.elementAt (valueLabelling c a) z 0) y))
    (constants_descForms (CommDGAlgCat.ofZeroCyclesHom (c.point z.1.1) ≫ (tensorForms S.1).map θ)
      ((formsIncl S.1).app e))

/-- **A family of points gives a colimit of animated algebras if its pairs give the points of
the algebra.** -/
theorem isColimitCocone_pointsCocone_comp_toAnimated [Algebra ℚ k]
    (h : ∀ a, Canon.IsWeakEquivalence (pointsTotalToSpace c a)) :
    InfinityCat.IsColimitCocone (pointsCocone c ≫ toAnimated k)
      ((toAnimated k).app (op ⦋0⦌) (CoherentNerve.vertexOf S)) := by
  have : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  refine InfinityCat.isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_
  change InfinityCat.IsColimitCocone (pointsCocone c ≫ toPresheaves k)
    ((toPresheaves k).app (op ⦋0⦌) (CoherentNerve.vertexOf S))
  refine InfinityCat.isColimitCocone_of_evalAt
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun f : SSet.uliftFunctor.{u + 1, u}.obj K ⟶
      DGAlgebra k => f ≫ toPresheaves k) (ι₁_pointsCocone c)).trans (const_comp _ _))) fun v => ?_
  obtain ⟨a, rfl⟩ : ∃ a, opVertex a = v :=
    ⟨(AsSmall.down.obj (nerveEquiv v)).unop, ComposableArrows.ext₀ rfl⟩
  rw [pointsCocone_comp_evalAt, toPresheaves_evalAt_vertexOf]
  refine InfinityCat.isColimitCocone_iff_isColimitCylinder.2
    (InfinityCat.DiscretePoints.isColimitCylinder_toStrictCocone (constantPointsMap a)
      (valueLabelling c a) (isWeakEquivalence_constantPointsMap a) ?_)
  let _ : ∀ d, Unique (InfinityCat.DiscretePoints.ptKan.{u}.obj.obj d) :=
    fun _ => SSet.stdSimplex.objEquiv.unique
  have := isIso_elementsToTotal c a
  rw [elementsPoints_eq]
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 ((Canon.IsWeakEquivalence.of_isIso _).comp
        ((h a).comp (.of_isIso _)))))))

/-- For a sifted shape a family of points gives a colimit of animated algebras when the map out
of the algebra of the diagram is a Moore equivalence. -/
theorem isColimitCocone_pointsCocone_comp_toAnimated_of_isSifted [Algebra ℚ k]
    (hK : InfinityCat.IsSifted K)
    (hc : IsMooreEquivalence (algebraGroupMap (diagramAlgebra.desc p c))) :
    InfinityCat.IsColimitCocone (pointsCocone c ≫ toAnimated k)
      ((toAnimated k).app (op ⦋0⦌) (CoherentNerve.vertexOf S)) :=
  isColimitCocone_pointsCocone_comp_toAnimated c fun a =>
    isWeakEquivalence_pointsTotalToSpace c a hK hc

end DerivedGeometry

end
