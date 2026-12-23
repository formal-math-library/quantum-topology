import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.ExteriorProduct
import Canon.DerivedGeometry.PrestackProduct
import Canon.DerivedGeometry.QCoh
import Canon.DerivedGeometry.SheafModule.Basic
import Canon.InfinityCat.CoCartesianSections.Sanity
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.MapOfAlgebraEdge
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.QCohTwistedSheaf
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.FurtherTheory.DerivedGeometry.Sheaves.LaxSection
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.FunctorModule.Map
import Canon.Lemmas.InfinityCat.FunctorModule.Start
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.FurtherNotions.PointModules.BaseChange
import Canon.Lemmas.FurtherNotions.PointModules.Members
import Canon.Lemmas.FurtherNotions.PointModules.Sections
import Canon.Lemmas.FurtherNotions.PointModules.Skyscraper

/-!
# Tests for quasi-coherent sheaves on a prestack

* Sheaves on `Spec R` are the modules over `R`, by their values at the identity point, which is
  initial among the dg points; pullback along a map of algebras is base change, left adjoint to
  restriction of scalars.  The dg points of any prestack are equivalent to its points, and those of
  the point are all dg algebras.
* The affine line over a field has skyscrapers: the pullback of the sheaf at `a` to a point `b` is
  zero if and only if `b` is not `a`.
* The modules over the points of `Y` are a coCartesian fibration over these points with the modules
  over the algebra of a point as fibre, and the sheaves are its coCartesian sections.  Over the
  identity point of `Spec k` stands the ground ring, but no tuple of copies of it and no module over
  the polynomials in one variable; over two points with one algebra stand the same modules.
* An object of `QCoh(Y)`, and more generally a tuple of such, is a coCartesian section of the
  module family over the dg points of `Y`; on every map of points it is a coCartesian edge over
  the map of algebras, and its value at a point is a module over the algebra of that point.
  A family of modules over the points that does not respect base change is no sheaf; there is one
  on the point over `ℚ`.
* Sheaves form a symmetric monoidal infinity-category with the tensor product of each point, and
  pullback is symmetric monoidal.  The tensor product is the pullback of the external product
  along the diagonal.
* Colimits of sheaves are formed at each point, and not every map of sheaves is an equivalence.
* On the empty prestack there is exactly one tuple of sheaves of each length.
* Pullback preserves small colimits and is linear over complexes.
* Pullback is strictly functorial and commutes with evaluation; it depends on the map, two maps
  of the point to a doubled point having different pullbacks.  A dg point is a map from `Spec` of
  its algebra, and the value of sheaves there is their pullback along this map.
* The identity point of `Spec` of an algebra is a dg point with that algebra.
* At an initial dg point every module is the value of a sheaf, and on the point evaluation
  identifies the tuples of sheaves with those of modules over the ground ring; the point has the
  structure sheaf and the zero sheaf, so every prestack has a sheaf.
* The structure sheaf is pulled back to the structure sheaf, whose values are the algebras of the
  points.  There are tuples of sheaves of every length, and pullback keeps the length.
-/

namespace DerivedGeometry.QCohSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat (NFin homVertexEquiv)

variable {k : Type u} [CommRing k]

/-- Sheaves on `Spec R` are the modules over `R`, by their values at the identity point. -/
theorem exists_isEquivalence_spec [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ e : (Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) ⟶
        moduleCategory R,
      InfinityCat.IsEquivalence e ∧ e ≫ moduleCategoryIncl R = (Prestack.QCoh _).ι ≫
        Prestack.evaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R)) ≫ (Mod _).ι :=
  ⟨Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R)),
    (SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint _).2.2, rfl⟩

/-- The identity point of `Spec R` is initial among the dg points of `Spec R`. -/
theorem isStronglyInitial_dgIdentityPoint [Algebra ℚ k] (R : (DGAlgebra k) _⦋0⦌) :
    InfinityCat.IsStronglyInitial (X := Prestack.dgPoints (Prestack.Spec ((toAnimated k).app _ R)))
      (Prestack.Spec.dgIdentityPoint R) :=
  SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint R

/-- Every point of a prestack has a presentation, unique up to a contractible choice: the dg points
are equivalent to the points. -/
theorem isEquivalence_dgPoints_fst [Algebra ℚ k] (Y : Prestack k) :
    InfinityCat.IsEquivalence ((Prestack.dgPoints Y).ι ≫ fst _ _) :=
  SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y

/-- The dg points of the point are all dg algebras. -/
theorem isIso_algebra_point : IsIso (Prestack.dgPoints.algebra (Prestack.point k)) :=
  ⟨Subcomplex.lift (lift (toAnimated k) (𝟙 _)) (by rintro d _ ⟨R, rfl⟩; rfl), by
    rw [← cancel_mono (Prestack.dgPoints _).ι]
    ext d x
    exacts [x.2.symm, rfl], rfl⟩

/-- The affine prestack `Spec R` of a semifree algebra. -/
noncomputable def affine (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : Prestack k :=
  Prestack.Spec ((toAnimated k).app _ (algebraVertex R))

/-- The values of the sheaves on `Spec R` at the identity point, modules over `R`. -/
noncomputable def valueAtIdentity [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (Prestack.QCoh (affine R) : SSet.{u + 1}) ⟶ moduleCategory R :=
  Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint (algebraVertex R))

/-- Between affine prestacks, pullback along a map `φ` of algebras is base change of modules: its
right adjoint restricts scalars along `φ` at the identity points. -/
theorem exists_isLeftAdjoint_underlyingPullback [Algebra ℚ k]
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) :
    ∃ (f : affine S ⟶ affine R)
        (G : (Prestack.QCoh (affine S) : SSet.{u + 1}) ⟶ Prestack.QCoh (affine R))
        (G₁ : moduleCategory S ⟶ moduleCategory R),
      Prestack.IsMapOfAlgebraEdge ((algebraEdge φ).map (toAnimated k)) f ∧
        InfinityCat.IsLeftAdjoint (Prestack.underlyingPullback f) G ∧
        IsRestrictionOfScalars φ G₁ ∧
        InfinityCat.AreNaturallyEquivalent (G ≫ valueAtIdentity R) (valueAtIdentity S ≫ G₁) :=
  let ⟨f, hf⟩ := Prestack.exists_isMapOfAlgebraEdge ((algebraEdge φ).map (toAnimated k))
  let ⟨G, G₁, h⟩ := FurtherNotions.PointModules.exists_isLeftAdjoint_pullback_spec hf
  ⟨f, G, G₁, hf, h⟩

/-- Pullback preserves small colimits. -/
theorem preservesSmallColimits_underlyingPullback [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    PreservesSmallColimits.{u} (Prestack.underlyingPullback f) :=
  FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback f

/-- Sheaves have small colimits, and these are formed at each dg point. -/
theorem isColimitCocone_iff [Algebra ℚ k] (Y : Prestack k) (K : SSet.{u + 1})
    (hK : ∀ n, Small.{u} (K.obj n)) :
    InfinityCat.HasColimitsOfShape K (Prestack.QCoh Y : SSet.{u + 1}) ∧
      ∀ (d : K ⊗ Δ[1] ⟶ (Prestack.QCoh Y : SSet.{u + 1}))
        (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌), ι₁ ≫ d = SSet.const x →
          (InfinityCat.IsColimitCocone d x ↔ ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
            InfinityCat.IsColimitCocone (d ≫ Prestack.underlyingEvaluation Y y)
              ((Prestack.underlyingEvaluation Y y).app _ x)) :=
  FurtherTheory.SheafColimits.hasColimitsOfShape_qcoh_and_detects hK Y

/-- The skyscraper at a point `a` of the affine line over a field of characteristic zero: its
pullback to a point `b` is zero if and only if `b` is another point. -/
theorem exists_isZero_pullback_iff_ne {K : Type u} [Field K] [CharZero K] (a : K) :
    ∃ F : (Prestack.QCoh (Prestack.Spec ((toAnimated K).app _ (algebraVertex
        (polynomialDGAlgebra K 1)))) : SSet.{u + 1}) _⦋0⦌,
      ∀ b : K, ∃ f : Prestack.Spec ((toAnimated K).app _ (algebraVertex (groundSemifree K))) ⟶
          Prestack.Spec ((toAnimated K).app _ (algebraVertex (polynomialDGAlgebra K 1))),
        Prestack.IsMapOfAlgebraEdge ((algebraEdge (FurtherNotions.PointModules.lineValue b)).map
          (toAnimated K)) f ∧
        (Limits.IsZero (hoObj ((Prestack.underlyingPullback f).app _ F)) ↔ b ≠ a) := by
  have h b := Prestack.exists_isMapOfAlgebraEdge
    ((algebraEdge (FurtherNotions.PointModules.lineValue b)).map (toAnimated K))
  obtain ⟨f, hf⟩ := h a
  obtain ⟨F, h₀, h₁⟩ := FurtherNotions.PointModules.exists_isZero_pullback_line hf
  refine ⟨F, fun b => ?_⟩
  rcases eq_or_ne b a with rfl | hb
  · exact ⟨f, hf, iff_of_false h₀ fun h => h rfl⟩
  · obtain ⟨g, hg⟩ := h b
    exact ⟨g, hg, iff_of_true (h₁ b g hg (sub_ne_zero.2 hb).isUnit) hb⟩

/-- The modules over one point are the modules over its algebra. -/
theorem exists_fibre_iso (Y : Prestack k) (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : (InfinityCat.fibre (Prestack.modulesOverPoints.proj Y) y : SSet.{u + 1}) ≅
        (InfinityCat.underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)) : SSet.{u + 1}),
      e.hom ≫ (InfinityCat.underlying (modProj _)).ι ≫ (Mod _).ι =
        (InfinityCat.fibre (Prestack.modulesOverPoints.proj Y) y).ι ≫
          Prestack.modulesOverPoints.module Y :=
  FurtherNotions.PointModules.exists_fibre_iso Y y

/-- The modules over the points of `Y` are a coCartesian fibration over these points, and its
coCartesian sections are the sheaves on `Y`. -/
theorem exists_isEquivalence_sections [Algebra ℚ k] (Y : Prestack k) :
    InfinityCat.IsCoCartesianFibration (Prestack.modulesOverPoints.proj Y) ∧
      ∃ θ : (InfinityCat.coCartesianSections (Prestack.modulesOverPoints.proj Y)
          (fst (Prestack.dgPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) : SSet.{u + 1}) ⟶
            (Prestack.QCoh Y : SSet.{u + 1}),
        InfinityCat.IsEquivalence θ :=
  ⟨FurtherNotions.PointModules.isCoCartesianFibration_proj Y,
    (FurtherNotions.PointModules.exists_isEquivalence_sections Y).imp fun _ h => h.1⟩

/-- Over the identity point of `Spec k` stands the ground ring, but several copies of it are not one
module, and the polynomials in one variable are a module over another algebra. -/
theorem mem_modulesOverPoints_ground [Nontrivial k] :
    let x := Prestack.Spec.dgIdentityPoint (algebraVertex (groundSemifree k))
    (x, tupleVertex (unitTuple (groundSemifree k))) ∈
        (Prestack.modulesOverPoints _).obj (op ⦋0⦌) ∧
      (∀ n ≠ 1, (x, tupleVertex ⟨groundSemifree k, InfinityCat.FinPtd.of n,
        fun _ => SemifreeModule.unit _⟩) ∉ (Prestack.modulesOverPoints _).obj (op ⦋0⦌)) ∧
      (x, tupleVertex (unitTuple (polynomialDGAlgebra k 1))) ∉
        (Prestack.modulesOverPoints _).obj (op ⦋0⦌) :=
  FurtherNotions.PointModules.ground_members

/-- A module over a point remembers the point and not only the algebra: the ground ring is a module
over two different points of a doubled point. -/
theorem exists_modulesOverPoints_proj_ne :
    ∃ (Y : Prestack ℚ) (x x' : (Prestack.modulesOverPoints Y : SSet.{1}) _⦋0⦌),
      (Prestack.modulesOverPoints.module Y).app _ x =
          (Prestack.modulesOverPoints.module Y).app _ x' ∧
        (Prestack.modulesOverPoints.proj Y).app _ x ≠
          (Prestack.modulesOverPoints.proj Y).app _ x' := by
  obtain ⟨h₁, h₂⟩ := tupleVertex_mem (unitTuple (groundSemifree ℚ)) rfl
  let y b := (Prestack.dgPointsMap (Prestack.TwistedSheaf.atBit b)).app _ (Prestack.groundPoint ℚ)
  let x b : (Prestack.modulesOverPoints Prestack.TwistedSheaf.twoPoints : SSet.{1}) _⦋0⦌ :=
    ⟨(y b, tupleVertex (unitTuple (groundSemifree ℚ))),
      ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 h₁).symm,
      (InfinityCat.vertex_mem_fibre_iff _ _ _).2 ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 h₂)⟩
  refine ⟨_, x true, x false, rfl, fun h => ?_⟩
  have h' : Prestack.TwistedSheaf.bit true = Prestack.TwistedSheaf.bit false :=
    congrArg (fun z => z.1.1.2) h
  exact Bool.noConfusion (congrArg (fun z => (nerveEquiv z).as.down) h')

/-- A vertex of `QCohTensor Y` over a pointed set `t` is a coCartesian section over `t`. -/
theorem vertex_mem_iff [Algebra ℚ k] (Y : Prestack k)
    (s : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k) (t : NFin.{u + 1} _⦋0⦌) :
    ((homVertexEquiv _ _ s, t) :
        ((ihom (Prestack.dgPoints Y : SSet.{u + 1})).obj (moduleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
        (Prestack.QCohTensor Y).obj (op ⦋0⦌) ↔
      s ≫ moduleFamilyToAlgebra k = Prestack.dgPoints.algebra Y ∧
        s ≫ moduleFamilyToNFin k = SSet.const t ∧
        ∀ e, InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (s.app _ e) := by
  refine (InfinityCat.CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff
    (moduleFamilyProj k) (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) s t).trans ?_
  rw [InfinityCat.IsCoCartesianSection, ← and_assoc]
  refine and_congr_left' ?_
  rw [moduleFamilyProj, comp_lift, lift_whiskerRight, Category.id_comp]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · have h' := h =≫ fst (DGAlgebra k) NFin.{u + 1}
    rwa [lift_fst, lift_fst] at h'
  · have h' := h =≫ snd (DGAlgebra k) NFin.{u + 1}
    rwa [lift_snd, lift_snd] at h'

/-- Not every family of modules over the algebras of the points is a sheaf: on the point over `ℚ`
there is one by single modules that does not respect base change. -/
theorem exists_family_not_mem_QCohTensor :
    ∃ s : (Prestack.dgPoints (Prestack.point ℚ) : SSet.{1}) ⟶ moduleFamily ℚ,
      s ≫ moduleFamilyToAlgebra ℚ = Prestack.dgPoints.algebra (Prestack.point ℚ) ∧
        s ≫ moduleFamilyToNFin ℚ = SSet.const (NFin.pt.{1} 1) ∧
        (homVertexEquiv _ _ s, NFin.pt.{1} 1) ∉
          (Prestack.QCohTensor (Prestack.point ℚ)).obj (op ⦋0⦌) := by
  obtain ⟨s, hs, hs', e, he⟩ := FurtherTheory.exists_section_not_isCoCartesianEdge
  refine ⟨Prestack.dgPoints.algebra _ ≫ s, by rw [Category.assoc, hs, Category.comp_id],
    by rw [Category.assoc, hs', SSet.comp_const], fun h => he ?_⟩
  exact ((vertex_mem_iff (Prestack.point ℚ) _ _).1 h).2.2 ⟨((toAnimated ℚ).app _ e, e), rfl⟩

/-- There are families of single modules over the points that underlie no sheaf. -/
theorem exists_family_ne_sheaf :
    ∃ s : (Prestack.dgPoints (Prestack.point ℚ) : SSet.{1}) ⟶ moduleFamily ℚ,
      s ≫ moduleFamilyToAlgebra ℚ = Prestack.dgPoints.algebra (Prestack.point ℚ) ∧
        s ≫ moduleFamilyToNFin ℚ = SSet.const (NFin.pt.{1} 1) ∧
        ∀ F : (Prestack.QCoh (Prestack.point ℚ) : SSet.{1}) _⦋0⦌,
          (homVertexEquiv _ _).symm F.1.1.1 ≠ s := by
  obtain ⟨s, h₁, h₂, h⟩ := exists_family_not_mem_QCohTensor
  refine ⟨s, h₁, h₂, fun F hF => h ?_⟩
  rw [← hF, Equiv.apply_symm_apply, ← (InfinityCat.vertex_mem_fibre_iff _ _ _).1 F.2]
  exact F.1.2

/-- The sheaves on a prestack are a symmetric monoidal infinity-category, whose tensor product is
formed at each dg point. -/
theorem isSymmetricMonoidal_qcohProj [Algebra ℚ k] (Y : Prestack k) :
    InfinityCat.IsSymmetricMonoidal (Prestack.qcohProj Y) ∧
      ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        InfinityCat.IsSymMonFunctor (Prestack.qcohProj Y) (modProj _) (Prestack.evaluation Y y) :=
  have := quasicategory_dgAlgebra k
  ⟨Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y,
    Prestack.isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) Y⟩

/-- Not every map of sheaves is an equivalence: none from a zero sheaf to a nonzero one is. -/
theorem exists_edge_not_invertible [Algebra ℚ k] [Nontrivial k] :
    ∃ (Y : Prestack k) (e : (Prestack.QCoh Y : SSet.{u + 1}) _⦋1⦌),
      ¬ InfinityCat.IsInvertibleEdge
        (Edge.mk' (e.1 : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋1⦌)) := by
  obtain ⟨f, hf⟩ := Prestack.exists_isMapOfAlgebraEdge
    ((algebraEdge (FurtherNotions.PointModules.lineValue (0 : k))).map (toAnimated k))
  obtain ⟨g, hg⟩ := Prestack.exists_isMapOfAlgebraEdge
    ((algebraEdge (FurtherNotions.PointModules.lineValue (1 : k))).map (toAnimated k))
  obtain ⟨F, h₀, h₁⟩ := FurtherNotions.PointModules.exists_isZero_pullback_line hf
  have h₂ := h₁ 1 g hg (by simp)
  have := (isSymmetricMonoidal_qcohProj
    (Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))).1.1.1
  have := InfinityCat.quasicategory_fibre (Prestack.qcohProj
    (Prestack.Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) (NFin.pt 1)
  obtain ⟨e, -⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (h₂.to_ (hoObj ((Prestack.underlyingPullback f).app _ F)))
  refine ⟨_, e.edge, fun h => h₀ ?_⟩
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.edge.2
  obtain rfl : φ = SimplexCategory.σ 0 := Subsingleton.elim _ _
  obtain ⟨e', he', hi⟩ := InfinityCat.exists_invertible_fibre_edge h hφ.symm
  obtain rfl : e' = e.edge := Subtype.ext he'
  have := (InfinityCat.isInvertibleEdge_iff_isIso_class e).1
    (InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) (f' := e) rfl hi)
  exact h₂.of_iso (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm

/-- Pullback respects tensor products. -/
theorem isSymMonFunctor_pullback [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    InfinityCat.IsSymMonFunctor (Prestack.qcohProj Y) (Prestack.qcohProj X) (Prestack.pullback f) :=
  have := quasicategory_dgAlgebra k
  Prestack.isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f

/-- Pullback is restriction of the families along the map of dg points. -/
theorem pullback_ι [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    Prestack.pullback f ≫ (Prestack.QCohTensor X).ι = (Prestack.QCohTensor Y).ι ≫
      (MonoidalClosed.pre (Prestack.dgPointsMap f)).app (moduleFamily k) ▷ NFin.{u + 1} :=
  rfl

/-- The algebra of a dg point presents the algebra of the point under it. -/
theorem proj_dgPoint (Y : Prestack k) (x : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Y.proj.app _ x.1.1 = (toAnimated k).app _ ((Prestack.dgPoints.algebra Y).app _ x) :=
  x.2

/-- A section carries each map of points to a coCartesian edge over the map of algebras. -/
theorem section_edge [Algebra ℚ k] (Y : Prestack k)
    (x : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌)
    (e : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
      (((homVertexEquiv _ _).symm x.1.1).app _ e) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2.2 e

/-- Evaluation is evaluation of sections at the point. -/
theorem evaluation_ι [Algebra ℚ k] (Y : Prestack k)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Prestack.evaluation Y y ≫ (Mod _).ι = InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
      (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) y :=
  Subcomplex.lift_ι _ _

/-- The value of a tuple of sheaves at a point is a tuple of modules over the algebra of that
point, of the same length. -/
theorem evaluation_vertex [Algebra ℚ k] (Y : Prestack k)
    (x : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((Prestack.evaluation Y y).app _ x).1 = ((homVertexEquiv _ _).symm x.1.1).app _ y ∧
      (moduleFamilyToAlgebra k).app _ ((Prestack.evaluation Y y).app _ x).1 =
        (Prestack.dgPoints.algebra Y).app _ y ∧
      (moduleFamilyToNFin k).app _ ((Prestack.evaluation Y y).app _ x).1 =
        (Prestack.qcohProj Y).app _ x := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (evaluation_ι Y y) (op ⦋0⦌)) x
    rw [NatTrans.comp_app_apply] at h
    exact h.trans (InfinityCat.CoCartesianSectionsSanity.coCartesianSectionsEval_vertex
      (moduleFamilyProj k) (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) y x)
  · obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1
      ((Prestack.evaluation Y y).app _ x).2
    rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply] at hf
    exact hf.symm
  · have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Prestack.evaluation_proj Y y) (op ⦋0⦌)) x
    rw [modProj, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
    exact h

/-- An object of `QCoh Y` is a single sheaf: a vertex of the tuples of sheaves of length one. -/
theorem mem_QCoh_iff [Algebra ℚ k] (Y : Prestack k)
    (x : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌) :
    x ∈ (Prestack.QCoh Y).obj (op ⦋0⦌) ↔ (Prestack.qcohProj Y).app _ x = NFin.pt.{u + 1} 1 :=
  InfinityCat.vertex_mem_fibre_iff _ _ x

/-- A prestack without points. -/
theorem exists_empty : ∃ Y : Prestack k, ∀ n, IsEmpty (Y.points _⦋n⦌) := by
  refine ⟨⟨Over.mk (⊥ : (animatedAlgebras k).Subcomplex).ι, ?_⟩, fun n => ⟨fun x => x.2.elim⟩⟩
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {f g} sq => ?_⟩
  have v : (Λ[_, i] : SSet.{u + 1}).obj (op ⦋0⦌) :=
    ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [mem_horn_iff]
      intro h
      obtain ⟨j, hj⟩ := exists_ne i
      have := Set.eq_univ_iff_forall.1 h j
      simp [hj] at this
      exact hj this.symm⟩
  exact (f.app _ v).2.elim

/-- On a prestack without points there is exactly one tuple of sheaves of each length. -/
theorem existsUnique_vertex_of_isEmpty [Algebra ℚ k] (Y : Prestack k)
    (hY : ∀ n, IsEmpty (Y.points _⦋n⦌)) (t : NFin.{u + 1} _⦋0⦌) :
    ∃! x : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌, (Prestack.qcohProj Y).app _ x = t := by
  have hK : ∀ d, IsEmpty ((Prestack.dgPoints Y : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun x => (hY d.unop.len).false x.1.1⟩
  let s : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k :=
    { app := fun d => ↾fun x => (hK d).elim x
      naturality := fun d _ _ => by ext x; exact (hK d).elim x }
  have huniq : ∀ {Z : SSet.{u + 1}} (f g : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ Z), f = g :=
    fun f g => by ext d x; exact (hK d).elim x
  refine ⟨⟨(homVertexEquiv _ _ s, t), (vertex_mem_iff Y s t).2
    ⟨huniq _ _, huniq _ _, fun e => (hK _).elim e⟩⟩, rfl, ?_⟩
  rintro ⟨⟨a, t'⟩, hm⟩ rfl
  obtain ⟨a, rfl⟩ := (homVertexEquiv _ _).surjective a
  obtain rfl := huniq a s
  rfl

/-- Pullback along the identity changes nothing. -/
theorem pullback_id [Algebra ℚ k] (Y : Prestack k) : Prestack.pullback (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (Prestack.QCohTensor Y).ι, pullback_ι,
    show Prestack.dgPointsMap (𝟙 Y) = 𝟙 _ from rfl, MonoidalClosed.pre_id, NatTrans.id_app,
    MonoidalCategory.id_whiskerRight, Category.comp_id, Category.id_comp]

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem pullback_comp [Algebra ℚ k] {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prestack.pullback (f ≫ g) = Prestack.pullback g ≫ Prestack.pullback f := by
  rw [← cancel_mono (Prestack.QCohTensor X).ι, Category.assoc, pullback_ι, pullback_ι,
    reassoc_of% (pullback_ι g), show Prestack.dgPointsMap (f ≫ g) =
      Prestack.dgPointsMap f ≫ Prestack.dgPointsMap g from rfl,
    MonoidalClosed.pre_map, NatTrans.comp_app, comp_whiskerRight]

/-- The value of a pullback at a point is the value at its image. -/
theorem pullback_evaluation [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y)
    (x : (Prestack.dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    Prestack.pullback f ≫ Prestack.evaluation X x ≫ (Mod _).ι =
      Prestack.evaluation Y ((Prestack.dgPointsMap f).app _ x) ≫ (Mod _).ι := by
  rw [evaluation_ι, evaluation_ι, InfinityCat.coCartesianSectionsEval,
    InfinityCat.coCartesianSectionsEval]
  have h₁ : Prestack.pullback f ≫ (Prestack.QCohTensor X).ι ≫ fst _ _ =
      ((Prestack.QCohTensor Y).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre (Prestack.dgPointsMap f)).app (moduleFamily k) := by
    rw [reassoc_of% (pullback_ι f), whiskerRight_fst, Category.assoc]
  have h₂ : Prestack.pullback f ≫ lift (SSet.const x) (𝟙 _) =
      lift (SSet.const x) (𝟙 _) ≫ (Prestack.dgPoints X : SSet.{u + 1}) ◁ Prestack.pullback f := by
    rw [comp_lift, SSet.comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
  refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans
    (Category.assoc _ _ _)).trans ?_
  refine ((congrArg (lift (SSet.const x) (𝟙 _) ≫ ·)
    ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.uncurry h₁).trans
        (MonoidalClosed.uncurry_pre_app _ _ (Prestack.dgPointsMap f))))).trans ?_)
  rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
  rfl

/-- A dg point `y` is a map to `Y` from `Spec` of its algebra, and the value of sheaves at `y` is
their pullback along this map, taken at the identity point. -/
theorem exists_pullback_evaluation_eq [Algebra ℚ k] (Y : Prestack k)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ f : Prestack.Spec ((toAnimated k).app _ ((Prestack.dgPoints.algebra Y).app _ y)) ⟶ Y,
      (Prestack.dgPointsMap f).app _ (Prestack.Spec.dgIdentityPoint _) = y ∧
        Prestack.pullback f ≫ Prestack.evaluation _ (Prestack.Spec.dgIdentityPoint _) =
          Prestack.evaluation Y y := by
  have := animatedAlgebras.quasicategory k
  let R := (Prestack.dgPoints.algebra Y).app _ y
  obtain ⟨f, hf, hfy⟩ := Y.property.exists_map_of_isStronglyInitial
    (Prestack.Spec ((toAnimated k).app _ R)).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity _) y.1.1
    (y.2.trans (Prestack.Spec.proj_identityPoint _).symm)
  let g : Prestack.Spec ((toAnimated k).app _ R) ⟶ Y := ObjectProperty.homMk (Over.homMk f hf)
  have h : (Prestack.dgPointsMap g).app _ (Prestack.Spec.dgIdentityPoint R) = y :=
    Subtype.ext (Prod.ext hfy rfl)
  refine ⟨g, h, (cancel_mono (Mod R).ι).1 ((pullback_evaluation g _).trans ?_)⟩
  rw [h]

/-- The value of a tensor product of sheaves at a point is the tensor product of the values. -/
theorem isTensorOf_evaluation [Algebra ℚ k] (Y : Prestack k)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) {n : ℕ}
    {F : Fin n → (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    {E : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsTensorOf (Prestack.qcohProj Y) F E) :
    InfinityCat.IsTensorOf (modProj _) (fun i => (Prestack.evaluation Y y).app _ (F i))
      ((Prestack.evaluation Y y).app _ E) :=
  h.map ((isSymmetricMonoidal_qcohProj Y).2 y)

/-- Two sheaves on `Y` have an external product on `Y × Y`, and its pullback along the diagonal is
their tensor product. -/
theorem exists_isTensorOf_pullback_diagonal [Algebra ℚ k] (Y : Prestack k)
    (F G : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ E : (Prestack.QCoh (Prestack.prod Y Y) : SSet.{u + 1}) _⦋0⦌,
      InfinityCat.IsTensorOf (Prestack.qcohProj _)
        ![((Prestack.underlyingPullback (Prestack.prod.fst Y Y)).app _ F).1,
          ((Prestack.underlyingPullback (Prestack.prod.snd Y Y)).app _ G).1] E.1 ∧
      InfinityCat.IsTensorOf (Prestack.qcohProj Y) ![F.1, G.1]
        ((Prestack.underlyingPullback (Prestack.prod.lift (𝟙 Y) (𝟙 Y))).app _ E).1 := by
  let C : InfinityCat.SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj (Prestack.prod Y Y), (isSymmetricMonoidal_qcohProj _).1⟩
  obtain ⟨x, E, r₀, r₁, r, ⟨hr₀, cr₀⟩, ⟨hr₁, cr₁⟩, hr, cr⟩ :=
    InfinityCat.Operators.exists_isTensorTriple (C := C)
      ((Prestack.underlyingPullback (Prestack.prod.fst Y Y)).app _ F)
      ((Prestack.underlyingPullback (Prestack.prod.snd Y Y)).app _ G)
  have h : InfinityCat.IsTensorOf (Prestack.qcohProj _)
      ![((Prestack.underlyingPullback (Prestack.prod.fst Y Y)).app _ F).1,
        ((Prestack.underlyingPullback (Prestack.prod.snd Y Y)).app _ G).1] E.1 :=
    ⟨x, Fin.forall_fin_two.2 ⟨⟨r₀, cr₀, hr₀⟩, ⟨r₁, cr₁, hr₁⟩⟩, r, cr, hr⟩
  have key {p : Prestack.prod Y Y ⟶ Y} (hp : Prestack.prod.lift (𝟙 Y) (𝟙 Y) ≫ p = 𝟙 Y)
      (M : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌) :
      (Prestack.pullback (Prestack.prod.lift (𝟙 Y) (𝟙 Y))).app _
        ((Prestack.pullback p).app _ M) = M := by
    rw [← NatTrans.comp_app_apply, ← pullback_comp, hp, pullback_id]
    rfl
  refine ⟨E, h, (congrArg (fun v => InfinityCat.IsTensorOf (Prestack.qcohProj Y) v _)
    (funext fun i => ?_)).mp (h.map (isSymMonFunctor_pullback (Prestack.prod.lift (𝟙 Y) (𝟙 Y))))⟩
  match i with
  | 0 => exact key (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (Limits.pullback.lift_fst _ _ _))) F.1
  | 1 => exact key (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (Limits.pullback.lift_snd _ _ _))) G.1

/-- The identity point of `Spec` of an algebra is a dg point with that algebra. -/
theorem algebra_dgIdentityPoint (R : (DGAlgebra k) _⦋0⦌) :
    (Prestack.dgPoints.algebra (Prestack.Spec ((toAnimated k).app _ R))).app _
      (Prestack.Spec.dgIdentityPoint R) = R :=
  rfl

/-- The algebra as a module over itself, at the identity point of its `Spec`, is a module over a
point; its point and its module are these two. -/
theorem exists_modulesOverPoints_unit (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ x : (Prestack.modulesOverPoints (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) :
        SSet.{u + 1}) _⦋0⦌,
      (Prestack.modulesOverPoints.proj _).app _ x =
          Prestack.Spec.dgIdentityPoint (algebraVertex R) ∧
        (Prestack.modulesOverPoints.module _).app _ x = tupleVertex (unitTuple R) := by
  obtain ⟨h₁, h₂⟩ := tupleVertex_mem (unitTuple R) rfl
  refine ⟨⟨(Prestack.Spec.dgIdentityPoint (algebraVertex R), tupleVertex (unitTuple R)),
    ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 h₁).symm, ?_⟩, rfl, rfl⟩
  exact (InfinityCat.vertex_mem_fibre_iff _ _ _).2
    ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 h₂)

/-- The algebra of a module over a point is that of the point, and it is a single module. -/
theorem modulesOverPoints_algebra (Y : Prestack k)
    (x : (Prestack.modulesOverPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (moduleFamilyToAlgebra k).app _ ((Prestack.modulesOverPoints.module Y).app _ x) =
      (Prestack.dgPoints.algebra Y).app _ ((Prestack.modulesOverPoints.proj Y).app _ x) ∧
    (moduleFamilyToNFin k).app _ ((Prestack.modulesOverPoints.module Y).app _ x) =
      NFin.pt.{u + 1} 1 :=
  ⟨x.2.1.symm, (InfinityCat.vertex_mem_fibre_iff _ _ _).1 x.2.2⟩

/-- The module at a point of a single sheaf is its value there. -/
theorem underlyingEvaluation_ι [Algebra ℚ k] (Y : Prestack k)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Prestack.underlyingEvaluation Y y ≫ (InfinityCat.underlying (modProj _)).ι =
      (Prestack.QCoh Y).ι ≫ Prestack.evaluation Y y :=
  Subcomplex.lift_ι _ _

/-- Pullback of single sheaves is pullback, and is functorial. -/
theorem underlyingPullback_comp [Algebra ℚ k] {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prestack.underlyingPullback g ≫ Prestack.underlyingPullback f =
      Prestack.underlyingPullback (f ≫ g) ∧
      Prestack.underlyingPullback f ≫ (Prestack.QCoh X).ι =
        (Prestack.QCoh Y).ι ≫ Prestack.pullback f := by
  refine ⟨?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (Prestack.QCoh X).ι, Category.assoc, Prestack.underlyingPullback,
    Prestack.underlyingPullback, Prestack.underlyingPullback, Subcomplex.lift_ι,
    Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, Category.assoc, pullback_comp]

open InfinityCat (functorModule NMarked) in
/-- Pullback is linear over complexes: it is the functor underlying a map of the sheaves as modules
over complexes. -/
theorem exists_linear_underlyingPullback [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    ∃ (L : Prestack.sheafModule Y ⟶ Prestack.sheafModule X)
      (hL : L ≫ functorModule.toBase _ _ = functorModule.toBase _ _),
      L ≫ functorModule.toAlgebra _ _ = functorModule.toAlgebra _ _ ∧
      (∀ e, InfinityCat.IsCoCartesianEdge (functorModule.toBase _ _) e →
        InfinityCat.IsCoCartesianEdge (functorModule.toBase _ _) (L.app _ e)) ∧
      InfinityCat.fibreMap L hL (NMarked.pt 0) ≫ FurtherNotions.functorModuleFamily _ _ 0 =
        FurtherNotions.functorModuleFamily _ _ 0 ≫ Prestack.underlyingPullback f := by
  have hp := isSymMonFunctor_pullback f
  have e : Prestack.pullback (Prestack.toPoint Y) ≫ Prestack.pullback f =
      Prestack.pullback (Prestack.toPoint X) := by
    rw [← pullback_comp]
    exact congrArg Prestack.pullback
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w f.hom)))
  refine ⟨functorModule.map hp e, functorModule.map_toBase hp e, functorModule.map_toAlgebra hp e,
    fun x hx => functorModule.isCoCartesianEdge_map hp e (isSymmetricMonoidal_qcohProj _).1
      (isSymmetricMonoidal_qcohProj _).1 (isSymmetricMonoidal_qcohProj _).1
      (isSymMonFunctor_pullback _) (isSymMonFunctor_pullback _) hx,
    (cancel_mono (Prestack.QCoh X).ι).1 ?_⟩
  have h₁ := InfinityCat.fibreMap (functorModule.map hp e) (functorModule.map_toBase hp e)
    (NMarked.pt 0) ≫= FurtherNotions.functorModuleFamily_ι (Prestack.qcohProj X) _ 0
  have h₂ := FurtherNotions.functorModuleFamily_ι (Prestack.qcohProj Y)
    (Prestack.pullback (Prestack.toPoint Y)) 0 =≫ Prestack.pullback f
  refine ((Category.assoc _ _ _).trans h₁).trans (Eq.trans ?_ (h₂.symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (underlyingPullback_comp f (𝟙 Y)).2.symm).trans
      (Category.assoc _ _ _).symm))))
  rw [InfinityCat.fibreMap, Subcomplex.lift_ι_assoc, functorModule.map]
  simp only [Category.assoc, Limits.pullback.lift_fst_assoc,
    InfinityCat.selfModule.map_arrow_assoc, InfinityCat.map_arrowEnd]

open Prestack InfinityCat in
/-- Pullback is linear over complexes, in terms of the structure maps of sheaves as a module. -/
theorem underlyingPullback_linear [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    ∃ (L : sheafModule Y ⟶ sheafModule X) (hL : L ≫ sheafBase X = sheafBase Y),
      L ≫ sheafScalars X = sheafScalars Y ∧
      (∀ e, IsCoCartesianEdge (sheafBase Y) e → IsCoCartesianEdge (sheafBase X) (L.app _ e)) ∧
      fibreMap L hL (NMarked.pt 0) ≫ FurtherNotions.functorModuleFamily _ _ 0 =
        FurtherNotions.functorModuleFamily _ _ 0 ≫ underlyingPullback f :=
  exists_linear_underlyingPullback f

/-- Every single module over the algebra of an initial dg point is the value there of a sheaf. -/
theorem exists_sheaf_of_isStronglyInitial [Algebra ℚ k] (Y : Prestack k)
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : InfinityCat.IsStronglyInitial y)
    (M : (InfinityCat.underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) _⦋0⦌) :
    ∃ x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
      (Prestack.evaluation Y y).app _ x.1 = M.1 := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  have := Prestack.rlp_evaluation_of_isStronglyInitial
    (isCoCartesianFibration_moduleFamilyProj k) Y hy _
      (MorphismProperty.monomorphisms.infer_property (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι)
  have sq : CommSq ((Subcomplex.isInitialBot).to _) (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
      (Prestack.evaluation Y y) (SSet.yonedaEquiv.symm M.1) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hv : (Prestack.evaluation Y y).app _ (SSet.yonedaEquiv sq.lift) = M.1 := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨⟨SSet.yonedaEquiv sq.lift, (mem_QCoh_iff Y _).2 ?_⟩, hv⟩
  rw [← Prestack.evaluation_proj Y y, NatTrans.comp_app_apply, hv]
  exact (InfinityCat.vertex_mem_fibre_iff _ _ _).1 M.2

/-- The point has the structure sheaf, whose value at the ground ring is that ring, and another
sheaf, whose value there is zero. -/
theorem exists_sheaves_point [Algebra ℚ k] :
    ∃ (y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (x x' : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
      ((Prestack.evaluation _ y).app _ x.1).1 = tupleVertex (unitTuple (groundSemifree k)) ∧
        x ≠ x' := by
  let a := algebraVertex (groundSemifree k)
  let y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ a, a), rfl⟩
  have hy : InfinityCat.IsStronglyInitial y :=
    (Prestack.isStronglyInitial_dgPoint_iff _ Prestack.trivialFibrations_point y).1
      (isStronglyInitial_groundSemifree k)
  let X : SemifreeTuple k := ⟨groundSemifree k, InfinityCat.FinPtd.of 1,
    fun _ => SemifreeModule.free _ (fun e : PEmpty.{u + 1} => e.elim)⟩
  obtain ⟨x, hx⟩ := exists_sheaf_of_isStronglyInitial _ hy (unitObject (groundSemifree k))
  obtain ⟨x', hx'⟩ := exists_sheaf_of_isStronglyInitial _ hy
    ⟨⟨tupleVertex X, (tupleVertex_mem X rfl).1⟩, (tupleVertex_mem X rfl).2⟩
  refine ⟨y, x, x', congrArg Subtype.val hx, fun h => ?_⟩
  subst h
  have hT : tupleOf (tupleVertex (unitTuple (groundSemifree k))) = tupleOf (tupleVertex X) :=
    congrArg tupleOf (congrArg Subtype.val (hx.symm.trans hx'))
  have hB : Nonempty ((a : Fin (tupleOf (tupleVertex (unitTuple (groundSemifree k)))).index.card) ×
      ((tupleOf (tupleVertex (unitTuple (groundSemifree k)))).obj a).basis) :=
    ⟨⟨(0 : Fin 1), PUnit.unit⟩⟩
  rw [hT] at hB
  obtain ⟨⟨i, e⟩⟩ := hB
  exact (show PEmpty.{u + 1} from e).elim

/-- Quasi-coherent sheaves on the point are the modules over the ground ring: with all tuples
and tensor products, evaluation at a dg point presenting the ground ring is a trivial fibration
onto them, over pointed finite sets. -/
theorem rlp_evaluation_point [Algebra ℚ k] :
    ∃ y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra (Prestack.point k)).app _ y = algebraVertex (groundSemifree k) ∧
        (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
          (Prestack.evaluation (Prestack.point k) y) ∧
        Prestack.evaluation (Prestack.point k) y ≫ modProj _ =
          Prestack.qcohProj (Prestack.point k) := by
  let a := algebraVertex (groundSemifree k)
  let y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ a, a), rfl⟩
  have hy : InfinityCat.IsStronglyInitial y :=
    (Prestack.isStronglyInitial_dgPoint_iff _ Prestack.trivialFibrations_point y).1
      (isStronglyInitial_groundSemifree k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  exact ⟨y, rfl, Prestack.rlp_evaluation_of_isStronglyInitial
    (isCoCartesianFibration_moduleFamilyProj k) _ hy, Prestack.evaluation_proj _ y⟩

/-- On the point every tuple of modules over the ground ring, of any length, is the value of a tuple
of sheaves. -/
theorem exists_surjective_evaluation_point [Algebra ℚ k] :
    ∃ y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra (Prestack.point k)).app _ y = algebraVertex (groundSemifree k) ∧
        Function.Surjective ((Prestack.evaluation (Prestack.point k) y).app (op ⦋0⦌)) := by
  obtain ⟨y, hy, h, -⟩ := rlp_evaluation_point (k := k)
  refine ⟨y, hy, fun m => ?_⟩
  have := h _ (MorphismProperty.monomorphisms.infer_property
    (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι)
  have sq : CommSq ((Subcomplex.isInitialBot).to _) (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
      (Prestack.evaluation (Prestack.point k) y) (SSet.yonedaEquiv.symm m) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨SSet.yonedaEquiv sq.lift, by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]⟩

/-- On the point every module over the ground ring is the value of a sheaf. -/
theorem exists_surjective_underlyingEvaluation_point [Algebra ℚ k] :
    ∃ y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra (Prestack.point k)).app _ y = algebraVertex (groundSemifree k) ∧
        Function.Surjective
          ((Prestack.underlyingEvaluation (Prestack.point k) y).app (op ⦋0⦌)) := by
  obtain ⟨y, hy, h⟩ := exists_surjective_evaluation_point (k := k)
  refine ⟨y, hy, fun M => ?_⟩
  obtain ⟨x, hx⟩ := h M.1
  refine ⟨⟨x, (mem_QCoh_iff _ x).2 ?_⟩, Subtype.ext hx⟩
  rw [← Prestack.evaluation_proj _ y, NatTrans.comp_app_apply, hx]
  exact (InfinityCat.vertex_mem_fibre_iff _ _ _).1 M.2

/-- The structure sheaf of `Y` is pulled back to the structure sheaf of `X`, whose value at each
point is the algebra of the point. -/
theorem exists_underlyingPullback_unit [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) :
    ∃ O, ∀ (x : (Prestack.dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (R : {R : CommDGAlgCat.{u} k // IsSemifree R}),
      (Prestack.dgPoints.algebra X).app _ x = algebraVertex R →
        ((Prestack.evaluation X x).app _ ((Prestack.underlyingPullback f).app (op ⦋0⦌) O).1).1 =
          tupleVertex (unitTuple R) := by
  refine ⟨Prestack.structureSheaf Y, fun x R h => ?_⟩
  have h₁ : ((Prestack.underlyingPullback f).app (op ⦋0⦌) (Prestack.structureSheaf Y)).1 =
      (Prestack.structureSheaf X).1 := Prestack.pullback_structureSheaf f
  rw [h₁]
  refine (Prestack.evaluation_structureSheaf X x).trans ?_
  rw [h]
  exact unitSection_algebraVertex R

/-- Pullback is defined on the tuples of sheaves, of which there are some of every length, and keeps
the length. -/
theorem exists_pullback_length [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y) (n : ℕ) :
    ∃ t, (Prestack.qcohProj X).app (op ⦋0⦌) ((Prestack.pullback f).app (op ⦋0⦌) t) =
      NFin.pt.{u + 1} n := by
  obtain ⟨F, -, -, -, G, -, -⟩ := (isSymmetricMonoidal_qcohProj Y).1.segal n
  let t := SSet.yonedaEquiv
    (Limits.Pi.lift (fun _ => SSet.yonedaEquiv.symm (Prestack.structureSheaf Y)) ≫ G)
  refine ⟨t.1, ?_⟩
  rw [← NatTrans.comp_app_apply, Prestack.pullback_proj]
  exact (InfinityCat.vertex_mem_fibre_iff _ _ _).1 t.2

/-- Every prestack has a sheaf, the pullback of the structure sheaf of the point. -/
theorem nonempty_QCoh [Algebra ℚ k] (Y : Prestack k) :
    Nonempty ((Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
  let ⟨_, x, _⟩ := exists_sheaves_point (k := k)
  ⟨(Prestack.underlyingPullback (Prestack.toPoint Y)).app _ x⟩

/-- Pullback depends on the map: two maps of the point to a doubled point pull some sheaf back to
two different sheaves. -/
theorem exists_underlyingPullback_ne :
    ∃ (Y : Prestack ℚ) (f g : Prestack.point ℚ ⟶ Y),
      Prestack.underlyingPullback f ≠ Prestack.underlyingPullback g :=
  let ⟨Y, f, g, _, _, _, _, h⟩ := Prestack.exists_homotopy_pullback_ne
  ⟨Y, f, g, h⟩

/-- If two points of `Y` over one point of `X` evaluate sheaves alike, pullbacks along the two
maps have the same value there. -/
theorem pullback_values_eq {k : Type} [CommRing k] [Algebra ℚ k] {X Y : Prestack k} (f g : X ⟶ Y)
    (z : (Prestack.dgPoints X : SSet.{1}) _⦋0⦌)
    (h : Prestack.evaluation Y ((Prestack.dgPointsMap f).app _ z) ≫ (Mod _).ι =
      Prestack.evaluation Y ((Prestack.dgPointsMap g).app _ z) ≫ (Mod _).ι)
    (t : (Prestack.QCohTensor Y : SSet.{1}) _⦋0⦌) :
    let value := InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
      (Prestack.dgPoints.algebra X ▷ NFin.{1}) z
    value.app _ ((Prestack.pullback f).app _ t) = value.app _ ((Prestack.pullback g).app _ t) := by
  intro value
  rw [evaluation_ι, evaluation_ι] at h
  rw [Prestack.coCartesianSectionsEval_pullback, Prestack.coCartesianSectionsEval_pullback, h]

/-- The maps of dg points keep the algebra. -/
theorem dgPointsMap_algebra_eq {X Y : Prestack k} (f g : X ⟶ Y)
    (z : (Prestack.dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.dgPoints.algebra Y).app _ ((Prestack.dgPointsMap f).app _ z) =
      (Prestack.dgPoints.algebra Y).app _ ((Prestack.dgPointsMap g).app _ z) :=
  rfl

/-- The value of a sheaf depends on the point and not only on its algebra: two points of the
doubled point with the ground ring as algebra give some sheaf two different modules. -/
theorem exists_evaluation_ne :
    ∃ (Y : Prestack ℚ) (y y' : (Prestack.dgPoints Y : SSet.{1}) _⦋0⦌),
      (Prestack.dgPoints.algebra Y).app _ y = (Prestack.dgPoints.algebra Y).app _ y' ∧
        Prestack.evaluation Y y ≫ (Mod _).ι ≠ Prestack.evaluation Y y' ≫ (Mod _).ι :=
  let ⟨s, hs⟩ := Prestack.TwistedSheaf.exists_twistedSheaf_values
  ⟨Prestack.TwistedSheaf.twoPoints, _, _, dgPointsMap_algebra_eq _ _ (Prestack.groundPoint ℚ),
    fun h => hs (pullback_values_eq _ _ _ h s.1)⟩

/-- Some single sheaf has different modules at two points with the same algebra. -/
theorem exists_underlyingEvaluation_ne :
    ∃ (Y : Prestack ℚ) (F : (Prestack.QCoh Y : SSet.{1}) _⦋0⦌)
      (y y' : (Prestack.dgPoints Y : SSet.{1}) _⦋0⦌),
      (Prestack.dgPoints.algebra Y).app _ y = (Prestack.dgPoints.algebra Y).app _ y' ∧
        ((Prestack.underlyingEvaluation Y y).app _ F).1.1 ≠
          ((Prestack.underlyingEvaluation Y y').app _ F).1.1 := by
  obtain ⟨F, hF⟩ := Prestack.TwistedSheaf.exists_twistedSheaf_values
  refine ⟨_, F, _, _, dgPointsMap_algebra_eq (Prestack.TwistedSheaf.atBit true)
    (Prestack.TwistedSheaf.atBit false) (Prestack.groundPoint ℚ), fun h => hF ?_⟩
  rw [Prestack.coCartesianSectionsEval_pullback, Prestack.coCartesianSectionsEval_pullback]
  exact h

/-- The pointed sets with one and with no further element differ. -/
theorem pt_zero_ne_pt_one : NFin.pt.{u + 1} 0 ≠ NFin.pt.{u + 1} 1 := fun h => by
  have := congrArg InfinityCat.FinPtd.card (nerveEquiv.symm.injective h)
  exact absurd this (by decide)

/-- A sheaf is not a tuple of length zero: with that length its family is no section, and an
empty tuple of sheaves is not a sheaf. -/
theorem not_mem_QCoh [Algebra ℚ k] :
    (∃ (Y : Prestack k) (x : (Prestack.QCohTensor Y : SSet.{u + 1}) _⦋0⦌),
      x ∉ (Prestack.QCoh Y).obj (op ⦋0⦌)) ∧
    ∀ x : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      (x.1.1.1, NFin.pt.{u + 1} 0) ∉ (Prestack.QCohTensor (Prestack.point k)).obj (op ⦋0⦌) := by
  constructor
  · obtain ⟨Y, hY⟩ := exists_empty (k := k)
    obtain ⟨x, hx, -⟩ := existsUnique_vertex_of_isEmpty Y hY (NFin.pt 0)
    exact ⟨Y, x, fun h => pt_zero_ne_pt_one (hx.symm.trans ((mem_QCoh_iff Y x).1 h))⟩
  · intro x hx
    obtain ⟨y, -⟩ := exists_sheaves_point (k := k)
    have h₁ := (vertex_mem_iff (Prestack.point k) ((homVertexEquiv _ _).symm x.1.1.1) _).1
      (by rw [Equiv.apply_symm_apply]; exact hx)
    have h₂ := (vertex_mem_iff (Prestack.point k) ((homVertexEquiv _ _).symm x.1.1.1) _).1
      (by rw [Equiv.apply_symm_apply]; exact x.1.2)
    have h := congrArg (fun f : _ ⟶ NFin.{u + 1} => f.app (op ⦋0⦌) y) (h₁.2.1.symm.trans h₂.2.1)
    refine pt_zero_ne_pt_one ((InfinityCat.const_app_zero _ _).symm.trans (h.trans ?_))
    exact (InfinityCat.const_app_zero _ _).trans ((mem_QCoh_iff _ x.1).1 x.2)

end DerivedGeometry.QCohSanity
