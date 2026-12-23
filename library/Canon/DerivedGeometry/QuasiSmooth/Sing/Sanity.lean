import Canon.DerivedGeometry.AlmostFiniteType.Sanity
import Canon.DerivedGeometry.DG.Differentials.Sanity
import Canon.DerivedGeometry.DG.SingularityLocus.Sanity
import Canon.DerivedGeometry.QuasiSmooth.DerivedFibre.Sanity
import Canon.DerivedGeometry.QuasiSmooth.Sing
import Canon.Lemmas.AlgebraicGeometry.PlaneMinusOrigin
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.OpenCover
import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Presentation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Trivial
import Canon.Lemmas.DerivedGeometry.ProperPushforward.LaftLocality
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Comparison
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Inputs
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Loops
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Pullback
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Representable
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.PointLocus
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineScheme
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Invariance
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.OpenPart
import Canon.Lemmas.FurtherTheory.QuasiSmooth.ClassicalPoints
import Canon.Lemmas.FurtherTheory.QuasiSmooth.ClassicalTruncation
import Canon.Lemmas.FurtherTheory.QuasiSmooth.ScalingAction
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.LeftFibrationComposite
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.DerivedGeometry.SingularSupport.OddGeneratorClass
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Tests of the scheme of singularities of a derived scheme

* Both functors are Zariski sheaves. The square of each chart is a pullback and the chart of the
  classical scheme an open immersion; related points are glued and nothing else is, as for the
  projective line from two lines.
* The classical scheme is the classical truncation and has the points of the underlying scheme, so
  for the plane without the origin it has points that lie in no chart. For an affine derived scheme
  it is the spectrum of `H₀`.
* Over a point of a chart the singularities are the maps on classes linear along it, closed in the
  product with affine space by coordinate classes, and scalars act along the fibres of the
  projection.
* The self-intersection of the origin in the line has one point as classical scheme and the affine
  line as scheme of singularities; those of the line are its zero section alone. The point `Spec k`,
  over any ring `k` with `ℚ` inside, has `Spec k` as classical scheme and, if `k` is a field,
  `Spec k` as scheme of singularities.
-/

noncomputable section

universe u

open CategoryTheory Opposite CommDGAlgCat DerivedGeometry.DGModule DerivedGeometry.DG

open SatakeTheory.AnimatedEquivalence (isDerivedStack_spec isEquivalence_toAnimated)

namespace DerivedGeometry.QuasiSmoothSingSanity

section Schemes

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)
  (hstack : IsDerivedStack Y.obj) (hcover : Prestack.HasAffineOpenCover Y)
  (hqs : Prestack.IsQuasiSmooth Y)

/-- The classical scheme is a Zariski sheaf. -/
theorem isSheaf_classicalSchemePoints :
    Presheaf.IsSheaf (zariskiTopology k) (Y.classicalSchemePoints hstack hcover) :=
  ((presheafToSheaf (zariskiTopology k) (Type (u + 1))).obj _).property

/-- The scheme of singularities is a Zariski sheaf. -/
theorem isSheaf_singularityScheme :
    Presheaf.IsSheaf (zariskiTopology k) (Y.singularityScheme hstack hcover hqs) :=
  ((presheafToSheaf (zariskiTopology k) (Type (u + 1))).obj _).property

variable {Y}

/-- The square of a chart commutes. -/
theorem singularityMap_singularityProjection (y : Prestack.AffineChart Y) :
    y.singularityMap hstack hcover hqs ≫ Y.singularityProjection hstack hcover hqs =
      y.singularityBase ≫ y.classicalMap hstack hcover := by
  let G := (unopUnop _ ⋙ Prestack.chartPoints Y :
    (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  refine (uliftYonedaEquiv_symm_comp _ _).trans (Eq.trans (congrArg uliftYonedaEquiv.symm ?_)
    (uliftYonedaEquiv_symm_map y.baseHom.op.op _))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((sheafificationAdjunction
    (zariskiTopology k) (Type (u + 1))).unit.naturality
      (Functor.whiskerLeft (unopUnop _) (Prestack.chartProjection Y))) _) _).symm.trans ?_
  refine Eq.trans ?_
    (NatTrans.naturality_apply (toSheafify (zariskiTopology k) G) y.baseHom.op.op _)
  exact congrArg ((toSheafify (zariskiTopology k) G).app _) (congrArg (Quot.mk _)
    (congrArg (Sigma.mk y) ((Category.comp_id y.baseHom).trans (Category.id_comp y.baseHom).symm)))

/-- A map of charts glues them in the classical scheme. -/
theorem classicalMap_glue (y y' : Prestack.AffineChart Y) (f : y.algebra.1 ⟶ y'.algebra.1)
    (hf : Prestack.IsChartMap y y' f) :
    uliftYoneda.{u + 1}.map (CommAlgCat.ofHom (zeroHomologyMap f) :
        y.classicalAlgebra ⟶ y'.classicalAlgebra).op ≫ y.classicalMap hstack hcover =
      y'.classicalMap hstack hcover := by
  let g : y.classicalAlgebra ⟶ y'.classicalAlgebra := CommAlgCat.ofHom (zeroHomologyMap f)
  let G := (unopUnop _ ⋙ Prestack.chartPoints Y :
    (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  refine (uliftYonedaEquiv_symm_map g.op.op _).symm.trans (congrArg uliftYonedaEquiv.symm ?_)
  refine (NatTrans.naturality_apply (toSheafify (zariskiTopology k) G) g.op.op _).symm.trans ?_
  exact congrArg ((toSheafify (zariskiTopology k) G).app _)
    (Quot.sound ⟨f, hf, (Category.comp_id g).trans (Category.id_comp g).symm⟩)

/-- A point of the singularities in a chart and its image along a map of charts are one point of
the scheme of singularities. -/
theorem singularityMap_glue {S : CommAlgCat.{u} k} (y y' : Prestack.AffineChart Y)
    (a : y.singularityAlgebra ⟶ S) (b : y'.singularityAlgebra ⟶ S)
    (h : Prestack.SingularityStep a b) :
    (y.singularityMap hstack hcover hqs).app _ (ULift.up a.op :
        (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S))) =
      (y'.singularityMap hstack hcover hqs).app _ (ULift.up b.op :
        (uliftYoneda.{u + 1}.obj (op y'.singularityAlgebra)).obj (op (op S))) := by
  let G := (unopUnop _ ⋙ Prestack.singularityChartPoints Y :
    (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  refine ((NatTrans.naturality_apply (toSheafify (zariskiTopology k) G) a.op.op _).symm.trans
    ?_).trans (NatTrans.naturality_apply (toSheafify (zariskiTopology k) G) b.op.op _)
  refine congrArg ((toSheafify (zariskiTopology k) G).app _) ?_
  exact (congrArg (fun m => Quot.mk _ (Sigma.mk y m)) (Category.id_comp a)).trans
    ((Quot.sound h).trans (congrArg (fun m => Quot.mk _ (Sigma.mk y' m))
      (Category.id_comp b)).symm)

omit [Algebra ℚ k] in
/-- Every point of the classical scheme in a chart lifts to the zero section. -/
theorem exists_zero_section {S : CommAlgCat.{u} k} (y : Prestack.AffineChart Y)
    (b : y.classicalAlgebra ⟶ S) :
    ∃ a : y.singularityAlgebra ⟶ S, y.baseHom ≫ a = b ∧ ∀ c, y.classValue a c = 0 := by
  let z : DG.SingularityRing y.algebra.1 →ₐ[y.algebra.1.zeroHomology] y.algebra.1.zeroHomology :=
    SymmetricAlgebra.lift 0
  let z' : y.singularityAlgebra ⟶ y.classicalAlgebra :=
    CommAlgCat.ofHom (AlgHom.restrictScalars k z)
  have hr : ∀ r : y.algebra.1.zeroHomology, z (algebraMap _ _ r) = r := fun r => AlgHom.commutes z r
  have hz : y.baseHom ≫ z' = 𝟙 y.classicalAlgebra := by
    ext r
    exact hr r
  refine ⟨z' ≫ b, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ b) hz).trans (Category.id_comp b)), fun c => ?_⟩
  have hc : z (SymmetricAlgebra.ι _ _ c) = 0 :=
    (SymmetricAlgebra.lift_ι_apply _ c).trans (LinearMap.zero_apply c)
  exact (congrArg b.hom hc).trans (map_zero b.hom)

omit [Algebra ℚ k] in
/-- The projection of the singularities over a chart has a section, the zero section. -/
theorem isSplitEpi_singularityBase (y : Prestack.AffineChart Y) :
    IsSplitEpi y.singularityBase := by
  obtain ⟨a, ha, -⟩ := exists_zero_section y (𝟙 y.classicalAlgebra)
  have : IsSplitEpi y.baseHom.op := ⟨⟨a.op, congrArg Quiver.Hom.op ha⟩⟩
  exact inferInstanceAs (IsSplitEpi (uliftYoneda.{u + 1}.map y.baseHom.op))

end Schemes

section Descent

variable {k : Type u} [CommRing k]

/-- Maps from the spectra of a family of algebras into a Zariski sheaf that agree on related points
factor uniquely through the sheaf generated by the glued points. -/
theorem existsUnique_desc_gluedPoints {ι : Type (u + 1)} (A : ι → CommAlgCat.{u} k)
    (r : ∀ ⦃i j : ι⦄ ⦃S : CommAlgCat.{u} k⦄, (A i ⟶ S) → (A j ⟶ S) → Prop)
    (hr : ∀ ⦃i j : ι⦄ ⦃S S' : CommAlgCat.{u} k⦄ (g : S ⟶ S') (a : A i ⟶ S) (b : A j ⟶ S),
      r a b → r (a ≫ g) (b ≫ g))
    {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1)} (hF : Presheaf.IsSheaf (zariskiTopology k) F)
    (η : ∀ i, uliftYoneda.{u + 1}.obj (op (A i)) ⟶ F)
    (hη : ∀ (i j : ι) (S : CommAlgCat.{u} k) (a : A i ⟶ S) (b : A j ⟶ S), r a b →
      (η i).app _ (ULift.up a.op : (uliftYoneda.{u + 1}.obj (op (A i))).obj (op (op S))) =
        (η j).app _ (ULift.up b.op : (uliftYoneda.{u + 1}.obj (op (A j))).obj (op (op S)))) :
    ∃! g : sheafify (zariskiTopology k) (unopUnop _ ⋙ gluedPoints A r hr) ⟶ F, ∀ i,
      uliftYonedaEquiv.symm ((toSheafify (zariskiTopology k)
        (unopUnop _ ⋙ gluedPoints A r hr)).app _ (Quot.mk _ ⟨i, 𝟙 (A i)⟩)) ≫ g = η i := by
  let P := (unopUnop _ ⋙ gluedPoints A r hr : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  let ψ : P ⟶ F :=
    { app := fun T => TypeCat.ofHom (fun z => Quot.lift
        (fun p : Σ i, (A i ⟶ T.unop.unop) =>
          (η p.1).app T (ULift.up p.2.op : (uliftYoneda.{u + 1}.obj (op (A p.1))).obj T))
        (fun p q h => hη p.1 q.1 _ p.2 q.2 h) z)
      naturality := by
        intro T T' g
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        obtain ⟨p, rfl⟩ := Quot.exists_rep x
        exact NatTrans.naturality_apply (η p.1) g
          (ULift.up p.2.op : (uliftYoneda.{u + 1}.obj (op (A p.1))).obj T) }
  refine ⟨sheafifyLift (zariskiTopology k) ψ hF, fun i => ?_, fun g hg => ?_⟩
  · refine (congrArg (· ≫ _) (uliftYonedaEquiv_symm_comp _ _).symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (toSheafify_sheafifyLift (zariskiTopology k) ψ hF)).trans
      ((uliftYonedaEquiv_symm_comp _ _).trans ((Equiv.symm_apply_eq _).2 ?_)))
    exact congrArg (fun m => (η i).app _ (ULift.up m)) (op_id)
  · refine sheafify_hom_ext _ _ _ hF ((NatTrans.ext ?_).trans
      (toSheafify_sheafifyLift (zariskiTopology k) ψ hF).symm)
    funext T
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨⟨i, a⟩, rfl⟩ := Quot.exists_rep x
    refine Eq.trans ?_ (congrArg (fun m =>
      m.app T (ULift.up a.op : (uliftYoneda.{u + 1}.obj (op (A i))).obj T)) (hg i))
    refine congrArg (g.app T) (Eq.trans ?_
      (NatTrans.naturality_apply (toSheafify (zariskiTopology k) P) a.op.op _))
    exact congrArg ((toSheafify (zariskiTopology k) P).app T)
      (congrArg (fun m => Quot.mk _ (Sigma.mk i m)) (Category.id_comp a).symm)

variable [Algebra ℚ k] {Y : Prestack k} (hstack : IsDerivedStack Y.obj)
  (hcover : Prestack.HasAffineOpenCover Y)

/-- The classical scheme is the universal Zariski sheaf receiving the spectra of the charts
compatibly with the maps of charts: maps out of it are the compatible families on the charts. -/
theorem existsUnique_desc_classicalMap {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1)}
    (hF : Presheaf.IsSheaf (zariskiTopology k) F)
    (η : ∀ y : Prestack.AffineChart Y, uliftYoneda.{u + 1}.obj (op y.classicalAlgebra) ⟶ F)
    (hη : ∀ (y y' : Prestack.AffineChart Y) (S : CommAlgCat.{u} k)
      (a : y.classicalAlgebra ⟶ S) (b : y'.classicalAlgebra ⟶ S), Prestack.ChartStep a b →
        (η y).app _ (ULift.up a.op :
            (uliftYoneda.{u + 1}.obj (op y.classicalAlgebra)).obj (op (op S))) =
          (η y').app _ (ULift.up b.op :
            (uliftYoneda.{u + 1}.obj (op y'.classicalAlgebra)).obj (op (op S)))) :
    ∃! g : Y.classicalSchemePoints hstack hcover ⟶ F,
      ∀ y, y.classicalMap hstack hcover ≫ g = η y :=
  existsUnique_desc_gluedPoints (fun y : Prestack.AffineChart Y => y.classicalAlgebra)
    Prestack.ChartStep Prestack.ChartStep.comp hF η hη

/-- The scheme of singularities is the universal Zariski sheaf receiving the spectra of the
singularity rings of the charts compatibly with the maps of charts. -/
theorem existsUnique_desc_singularityMap (hqs : Prestack.IsQuasiSmooth Y)
    {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1)} (hF : Presheaf.IsSheaf (zariskiTopology k) F)
    (η : ∀ y : Prestack.AffineChart Y, uliftYoneda.{u + 1}.obj (op y.singularityAlgebra) ⟶ F)
    (hη : ∀ (y y' : Prestack.AffineChart Y) (S : CommAlgCat.{u} k)
      (a : y.singularityAlgebra ⟶ S) (b : y'.singularityAlgebra ⟶ S),
      Prestack.SingularityStep a b →
        (η y).app _ (ULift.up a.op :
            (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S))) =
          (η y').app _ (ULift.up b.op :
            (uliftYoneda.{u + 1}.obj (op y'.singularityAlgebra)).obj (op (op S)))) :
    ∃! g : Y.singularityScheme hstack hcover hqs ⟶ F,
      ∀ y, y.singularityMap hstack hcover hqs ≫ g = η y :=
  existsUnique_desc_gluedPoints (fun y : Prestack.AffineChart Y => y.singularityAlgebra)
    Prestack.SingularityStep Prestack.SingularityStep.comp hF η hη

end Descent

section UnderlyingScheme

open AlgebraicGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The classical scheme of a derived scheme has the points of the scheme underlying it, and every
chart becomes an open immersion into that scheme. -/
theorem exists_classicalSchemePoints_iso_underlyingScheme (hstack : IsDerivedStack Y.obj)
    (hcover : Prestack.HasAffineOpenCover Y) {X₀ : Over (Spec (CommRingCat.of k))}
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve X₀}
    (he : IsUnderlyingScheme Y.obj X₀ e) :
    ∃ (F : ∀ y : Prestack.AffineChart Y,
        (algSpec (CommRingCat.of k)).obj (op y.classicalAlgebra) ⟶ X₀)
      (I : Y.classicalSchemePoints hstack hcover ≅
        FurtherTheory.QuasiSmooth.schemePointsPresheaf X₀),
      (∀ y, IsOpenImmersion (F y).left) ∧
        ∀ y, uliftYonedaEquiv (y.classicalMap hstack hcover ≫ I.hom) = ULift.up (F y) :=
  FurtherTheory.QuasiSmooth.exists_classicalSchemePointsIso (isEquivalence_toAnimated k) he hstack
    hcover

/-- The plane over the rationals. -/
abbrev plane : CommAlgCat.{0} ℚ :=
  CommAlgCat.of ℚ (MvPolynomial (Fin 2) ℚ)

/-- The plane without the origin. -/
abbrev puncturedPlane : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk ((PlaneMinusOrigin.punctured ℚ).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ plane)))

open AlmostFiniteTypeSanity in
/-- The plane without the origin is a derived scheme. -/
theorem exists_isUnderlyingScheme_puncturedPlane :
    ∃ (Z : Prestack ℚ) (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve puncturedPlane),
      IsDerivedStack Z.obj ∧ Prestack.HasAffineOpenCover Z ∧
        IsUnderlyingScheme Z.obj puncturedPlane e := by
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_spec (discreteVertex plane)
  replace he := he.comp_iso ((algSpec (CommRingCat.of ℚ)).mapIso
    (CommAlgCat.isoMk (componentsEquiv plane).symm).op)
  obtain ⟨s, hsv, hs, -⟩ := Prestack.exists_pointFunction_extends he
  let U := PlaneMinusOrigin.punctured ℚ
  have hP := isZariskiOpen_pointLocus hs U
  obtain ⟨e', he', -⟩ := Prestack.exists_isUnderlyingMap_subprestack he
    (fun _ _ a => hP.mem_of_edge a) (U := U) fun v => by
      rw [← Prestack.range_classicalPointFunction he, ← hsv]
      rfl
  exact ⟨_, e', isDerivedStack_pointLocus (isDerivedStack_spec _) hs _,
    Prestack.HasAffineOpenCover.subprestack (fun x _ =>
      ⟨_, AffineOpenPoints.isAffineOpenPoint_identityPoint _,
        (AffineOpenPoints.isStronglyInitial_identityPoint _).nonempty_edge x⟩) hP, he'⟩

/-- Value: the classical scheme of the plane without the origin has points that lie in no chart, as
two charts cover it and it is not affine: sheafification adds points. -/
theorem exists_point_in_no_chart :
    ∃ (Z : Prestack ℚ) (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve puncturedPlane)
      (hstack : IsDerivedStack Z.obj) (hcover : Prestack.HasAffineOpenCover Z),
      IsUnderlyingScheme Z.obj puncturedPlane e ∧
        ∃ (S : CommAlgCat.{0} ℚ) (x : (Z.classicalSchemePoints hstack hcover).obj (op (op S))),
          ∀ (y : Prestack.AffineChart Z) (a : y.classicalAlgebra ⟶ S),
            (y.classicalMap hstack hcover).app _ (ULift.up a.op :
              (uliftYoneda.{1}.obj (op y.classicalAlgebra)).obj (op (op S))) ≠ x := by
  obtain ⟨Z, e, hstack, hcover, he⟩ := exists_isUnderlyingScheme_puncturedPlane
  refine ⟨Z, e, hstack, hcover, he, ?_⟩
  obtain ⟨F, I, hF, hI⟩ :=
    exists_classicalSchemePoints_iso_underlyingScheme hstack hcover he
  let X₀ := puncturedPlane
  let U := PlaneMinusOrigin.punctured ℚ
  let A := MvPolynomial (Fin 2) ℚ
  let L : Fin 2 → Type := fun i => Localization.Away (MvPolynomial.X i : A)
  let S : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (L 0 × L 1)
  let ψ : Spec (CommRingCat.of (L 0 × L 1)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (L 0 × L 1)))
  have hψ : Set.range ψ = U := by
    refine Set.Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, rfl⟩
      have hu : ∀ i, IsUnit (algebraMap A (L i) (MvPolynomial.X i)) := fun i =>
        IsLocalization.Away.algebraMap_isUnit (S := L i) _
      by_contra hp
      obtain ⟨h0, h1⟩ := not_or.1 (fun h => hp (TopologicalSpace.Opens.mem_sup.2 h))
      replace h0 : algebraMap A (L 0 × L 1) (MvPolynomial.X 0) ∈ p.asIdeal := not_not.1 h0
      replace h1 : algebraMap A (L 0 × L 1) (MvPolynomial.X 1) ∈ p.asIdeal := not_not.1 h1
      refine p.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      obtain ⟨u, hu0⟩ := (hu 0).exists_left_inv
      obtain ⟨v, hv1⟩ := (hu 1).exists_left_inv
      convert add_mem (p.asIdeal.mul_mem_left (u, 0) h0) (p.asIdeal.mul_mem_left (0, v) h1)
      ext <;> simp [Prod.algebraMap_apply, hu0, hv1]
    · rcases TopologicalSpace.Opens.mem_sup.1 hq with h | h
      · obtain ⟨p, rfl⟩ := (Set.ext_iff.1 (PrimeSpectrum.localization_away_comap_range (L 0)
          (MvPolynomial.X 0 : A)) q).2 h
        exact ⟨PrimeSpectrum.comap (RingHom.fst (L 0) (L 1)) p, rfl⟩
      · obtain ⟨p, rfl⟩ := (Set.ext_iff.1 (PrimeSpectrum.localization_away_comap_range (L 1)
          (MvPolynomial.X 1 : A)) q).2 h
        exact ⟨PrimeSpectrum.comap (RingHom.snd (L 0) (L 1)) p, rfl⟩
  let l : Spec (CommRingCat.of (L 0 × L 1)) ⟶ (U : Scheme) :=
    IsOpenImmersion.lift U.ι ψ (by rw [U.range_ι, hψ])
  have hl : l ≫ U.ι = ψ := IsOpenImmersion.lift_fac _ _ _
  let σ : (algSpec (CommRingCat.of ℚ)).obj (op S) ⟶ X₀ := Over.homMk l (by
    show l ≫ U.ι ≫ _ = _
    rw [← Category.assoc, hl]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (IsScalarTower.algebraMap_eq ℚ A (L 0 × L 1)).symm))
  refine ⟨S, I.inv.app _ (ULift.up σ :
    (FurtherTheory.QuasiSmooth.schemePointsPresheaf X₀).obj (op (op S))), fun y a ha => ?_⟩
  have hσ : (algSpec (CommRingCat.of ℚ)).map a.op ≫ F y = σ := by
    have h₁ := congrArg (I.hom.app (op (op S))) ha
    replace h₁ := h₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app I.inv_hom_id _)
      (ULift.up σ : (FurtherTheory.QuasiSmooth.schemePointsPresheaf X₀).obj (op (op S))))
    have h₂ := (NatTrans.naturality_apply (y.classicalMap hstack hcover ≫ I.hom) a.op.op
      (ULift.up (𝟙 (op y.classicalAlgebra)) :
        (uliftYoneda.{1}.obj (op y.classicalAlgebra)).obj (op (op y.classicalAlgebra))))
    have h₃ : (y.classicalMap hstack hcover ≫ I.hom).app (op (op y.classicalAlgebra))
        (ULift.up (𝟙 (op y.classicalAlgebra)) :
          (uliftYoneda.{1}.obj (op y.classicalAlgebra)).obj (op (op y.classicalAlgebra))) =
        ULift.up (F y) := hI y
    rw [h₃] at h₂
    exact congrArg ULift.down ((h₂.symm.trans (congrArg
      ((y.classicalMap hstack hcover ≫ I.hom).app (op (op S)))
        (congrArg ULift.up (Category.comp_id a.op)))).trans h₁)
  have hsurj : Function.Surjective (F y).left := fun q => by
    obtain ⟨p, hp⟩ : ∃ p, ψ p = U.ι q :=
      (Set.ext_iff.1 hψ _).2 ((Set.ext_iff.1 U.range_ι _).1 (Set.mem_range_self q))
    refine ⟨((algSpec (CommRingCat.of ℚ)).map a.op).left p, ?_⟩
    apply U.ι.isOpenEmbedding.injective
    refine Eq.trans ?_ hp
    rw [← hl, ← show (σ.left) = l from rfl, ← hσ]
    rfl
  have := hF y
  have : Epi (F y).left.base := (TopCat.epi_iff_surjective _).2 hsurj
  have : IsIso (F y).left := IsOpenImmersion.isIso (F y).left
  have : IsAffine ((algSpec (CommRingCat.of ℚ)).obj (op y.classicalAlgebra)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of y.classicalAlgebra)))
  exact PlaneMinusOrigin.not_isAffine_punctured ℚ (IsAffine.of_isIso (inv (F y).left))

end UnderlyingScheme

section Scaling

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)
  (hstack : IsDerivedStack Y.obj) (hcover : Prestack.HasAffineOpenCover Y)
  (hqs : Prestack.IsQuasiSmooth Y)

/-- The scalars act on the singularities along the fibres of the projection, naturally in the
algebra of values and with weight one on the classes, so that units act invertibly. -/
theorem exists_scalingAction :
    ∃ act : ∀ T : (CommAlgCat.{u} k)ᵒᵖᵒᵖ, T.unop.unop →
        (Y.singularityScheme hstack hcover hqs).obj T →
          (Y.singularityScheme hstack hcover hqs).obj T,
      (∀ T T' (g : T ⟶ T') z x, (Y.singularityScheme hstack hcover hqs).map g (act T z x) =
        act T' (g.unop.unop.hom z) ((Y.singularityScheme hstack hcover hqs).map g x)) ∧
      (∀ T z x, (Y.singularityProjection hstack hcover hqs).app T (act T z x) =
        (Y.singularityProjection hstack hcover hqs).app T x) ∧
      (∀ T x, act T 1 x = x) ∧ (∀ T z z' x, act T (z * z') x = act T z (act T z' x)) ∧
      ∀ (y : Prestack.AffineChart Y) (S : CommAlgCat.{u} k) (z : S)
        (a : y.singularityAlgebra ⟶ S),
        ∃ b : y.singularityAlgebra ⟶ S, y.baseHom ≫ b = y.baseHom ≫ a ∧
          (∀ c, y.classValue b c = z * y.classValue a c) ∧
          act (op (op S)) z ((y.singularityMap hstack hcover hqs).app _ (ULift.up a.op :
              (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)))) =
            (y.singularityMap hstack hcover hqs).app _ (ULift.up b.op :
              (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S))) := by
  let G := (unopUnop _ ⋙ Prestack.singularityChartPoints Y :
    (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  refine ⟨fun T z x => FurtherTheory.QuasiSmooth.scaleSection Y hstack hcover hqs z x,
    fun T T' g z x => FurtherTheory.QuasiSmooth.map_scaleSection Y hstack hcover hqs g z x,
    fun T z x => FurtherTheory.QuasiSmooth.scaleSection_projection Y hstack hcover hqs z x,
    fun T x => FurtherTheory.QuasiSmooth.scaleSection_one Y hstack hcover hqs x,
    fun T z z' x => FurtherTheory.QuasiSmooth.scaleSection_mul Y hstack hcover hqs z z' x,
    fun y S z a => ?_⟩
  refine ⟨FurtherTheory.QuasiSmooth.scalePoint z a,
    FurtherTheory.QuasiSmooth.baseHom_scalePoint z a,
    FurtherTheory.QuasiSmooth.classValue_scalePoint z a, ?_⟩
  have hval : ∀ m : y.singularityAlgebra ⟶ S,
      (y.singularityMap hstack hcover hqs).app _ (ULift.up m.op :
          (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S))) =
        (toSheafify (zariskiTopology k) G).app (op (op S)) (Quot.mk _ ⟨y, m⟩) := fun m =>
    (NatTrans.naturality_apply (toSheafify (zariskiTopology k) G) m.op.op _).symm.trans
      (congrArg ((toSheafify (zariskiTopology k) G).app (op (op S)))
        (congrArg (fun m' => Quot.mk _ (Sigma.mk y m')) (Category.id_comp m)))
  exact (congrArg (FurtherTheory.QuasiSmooth.scaleSection Y hstack hcover hqs z) (hval a)).trans
    ((FurtherTheory.QuasiSmooth.scaleSection_chart Y hstack hcover hqs z y a).trans (hval _).symm)

/-- The scalars act by `act` on the singularities along the fibres of the projection, naturally in
the algebra of values and with weight one on the classes, so that units act invertibly. -/
def IsScalingAction (act : ∀ T : (CommAlgCat.{u} k)ᵒᵖᵒᵖ, T.unop.unop →
    (Y.singularityScheme hstack hcover hqs).obj T →
      (Y.singularityScheme hstack hcover hqs).obj T) : Prop :=
  (∀ T T' (g : T ⟶ T') z x, (Y.singularityScheme hstack hcover hqs).map g (act T z x) =
    act T' (g.unop.unop.hom z) ((Y.singularityScheme hstack hcover hqs).map g x)) ∧
  (∀ T z x, (Y.singularityProjection hstack hcover hqs).app T (act T z x) =
    (Y.singularityProjection hstack hcover hqs).app T x) ∧
  (∀ T x, act T 1 x = x) ∧ (∀ T z z' x, act T (z * z') x = act T z (act T z' x)) ∧
  ∀ (y : Prestack.AffineChart Y) (S : CommAlgCat.{u} k) (z : S)
    (a : y.singularityAlgebra ⟶ S),
    ∃ b : y.singularityAlgebra ⟶ S, y.baseHom ≫ b = y.baseHom ≫ a ∧
      (∀ c, y.classValue b c = z * y.classValue a c) ∧
      act (op (op S)) z ((y.singularityMap hstack hcover hqs).app _ (ULift.up a.op :
          (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)))) =
        (y.singularityMap hstack hcover hqs).app _ (ULift.up b.op :
          (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)))

/-- **The scalars act on the singularities.** -/
theorem exists_isScalingAction : ∃ act, IsScalingAction Y hstack hcover hqs act :=
  exists_scalingAction Y hstack hcover hqs

end Scaling

section Glued

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} (A : ι → CommAlgCat.{u} k)
  (r : ∀ ⦃i j : ι⦄ ⦃S : CommAlgCat.{u} k⦄, (A i ⟶ S) → (A j ⟶ S) → Prop)
  (hr : ∀ ⦃i j : ι⦄ ⦃S S' : CommAlgCat.{u} k⦄ (g : S ⟶ S') (a : A i ⟶ S) (b : A j ⟶ S),
    r a b → r (a ≫ g) (b ≫ g))

/-- The points of the members map naturally and jointly onto the glued points, related points to
one. -/
theorem gluedPoints_glue :
    ∃ incl : ∀ (i : ι) (S : CommAlgCat.{u} k), (A i ⟶ S) → (gluedPoints A r hr).obj S,
      (∀ i S S' (g : S ⟶ S') a, (gluedPoints A r hr).map g (incl i S a) = incl i S' (a ≫ g)) ∧
        (∀ S x, ∃ i a, incl i S a = x) ∧ ∀ i j S a b, r a b → incl i S a = incl j S b :=
  ⟨fun i _ a => Quot.mk _ ⟨i, a⟩, fun _ _ _ _ _ => rfl,
    fun _ x => Quot.inductionOn x fun p => ⟨p.1, p.2, rfl⟩, fun _ _ _ _ _ h => Quot.sound h⟩

/-- When no two points are related the glued points are the disjoint union. -/
theorem gluedPoints_disjoint (h : ∀ ⦃i j : ι⦄ ⦃S : CommAlgCat.{u} k⦄ (a : A i ⟶ S)
      (b : A j ⟶ S), ¬ r a b) (S : CommAlgCat.{u} k) :
    Nonempty ((gluedPoints A r hr).obj S ≃ Σ i, (A i ⟶ S)) :=
  ⟨{ toFun := Quot.lift id fun a b hab => (h a.2 b.2 hab).elim
     invFun := fun p => Quot.mk _ p
     left_inv := fun x => Quot.inductionOn x fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- Two points are glued exactly when a zigzag of related points joins them. -/
theorem gluedPoints_eq_iff :
    ∃ incl : ∀ (i : ι) (S : CommAlgCat.{u} k), (A i ⟶ S) → (gluedPoints A r hr).obj S,
      (∀ S x, ∃ i a, incl i S a = x) ∧ ∀ i j S (a : A i ⟶ S) (b : A j ⟶ S),
        incl i S a = incl j S b ↔
          Relation.EqvGen (fun p q : Σ i, (A i ⟶ S) => r p.2 q.2) ⟨i, a⟩ ⟨j, b⟩ :=
  ⟨fun i _ a => Quot.mk _ ⟨i, a⟩, fun _ x => Quot.inductionOn x fun p => ⟨p.1, p.2, rfl⟩,
    fun _ _ _ _ _ => Quot.eq⟩

end Glued

section ProjectiveLine

/-- The two coordinate rings of the projective line. -/
abbrev lineCharts (k : Type u) [CommRing k] : ULift.{u + 1} Bool → CommAlgCat.{u} k :=
  fun _ => CommAlgCat.of k (Polynomial k)

/-- Points of the first line go to points of the second with inverse coordinate. -/
abbrev inverseCoordinate (k : Type u) [CommRing k] ⦃i j : ULift.{u + 1} Bool⦄
    ⦃S : CommAlgCat.{u} k⦄ (a : lineCharts k i ⟶ S) (b : lineCharts k j ⟶ S) : Prop :=
  i.down = false ∧ j.down = true ∧ a.hom Polynomial.X * b.hom Polynomial.X = 1

/-- Inverse coordinates stay inverse. -/
theorem inverseCoordinate_comp (k : Type u) [CommRing k] ⦃i j : ULift.{u + 1} Bool⦄
    ⦃S S' : CommAlgCat.{u} k⦄ (g : S ⟶ S') (a : lineCharts k i ⟶ S) (b : lineCharts k j ⟶ S)
    (h : inverseCoordinate k a b) : inverseCoordinate k (a ≫ g) (b ≫ g) :=
  ⟨h.1, h.2.1, ((map_mul g.hom _ _).symm.trans (congrArg g.hom h.2.2)).trans (map_one g.hom)⟩

/-- Value: two lines glued by inverting the coordinate have as points over a field the projective
line, the field and one point at infinity. -/
theorem gluedPoints_projectiveLine (k : Type u) [Field k] :
    Nonempty ((gluedPoints (lineCharts k) (inverseCoordinate k) (inverseCoordinate_comp k)).obj
      (CommAlgCat.of k k) ≃ Option k) := by
  classical
  let K := CommAlgCat.of k k
  let f : (Σ i, (lineCharts k i ⟶ K)) → Option k := fun p =>
    if p.1.down then
      (if p.2.hom Polynomial.X = (0 : k) then none else some ((p.2.hom Polynomial.X : k)⁻¹))
    else some (p.2.hom Polynomial.X)
  have hf : ∀ p q : Σ i, (lineCharts k i ⟶ K), inverseCoordinate k p.2 q.2 → f p = f q := by
    rintro ⟨⟨_ | _⟩, a⟩ ⟨⟨_ | _⟩, b⟩ ⟨hi, hj, h⟩
    · exact Bool.noConfusion hj
    rotate_left
    · exact Bool.noConfusion hi
    · exact Bool.noConfusion hi
    show some (a.hom Polynomial.X) =
      if (b.hom Polynomial.X : k) = 0 then none else some ((b.hom Polynomial.X : k)⁻¹)
    have hb : (b.hom Polynomial.X : k) ≠ 0 := right_ne_zero_of_mul_eq_one h
    rw [if_neg hb]
    exact congrArg some (eq_inv_of_mul_eq_one_left h)
  let at' : k → (lineCharts k ⟨false⟩ ⟶ K) := fun c => CommAlgCat.ofHom (Polynomial.aeval c)
  let g : Option k → (gluedPoints (lineCharts k) (inverseCoordinate k)
      (inverseCoordinate_comp k)).obj K := fun o =>
    o.elim (Quot.mk _ ⟨⟨true⟩, CommAlgCat.ofHom (Polynomial.aeval (0 : k))⟩)
      fun c => Quot.mk _ ⟨⟨false⟩, at' c⟩
  have hat : ∀ c, (at' c).hom Polynomial.X = c := fun c => Polynomial.aeval_X c
  have hext : ∀ {i} (a b : lineCharts k i ⟶ K), a.hom Polynomial.X = b.hom Polynomial.X → a = b :=
    fun a b h => CommAlgCat.hom_ext (Polynomial.algHom_ext h)
  refine ⟨⟨Quot.lift f hf, g, fun x => ?_, fun o => ?_⟩⟩
  · induction x using Quot.ind with
    | mk p =>
      obtain ⟨⟨_ | _⟩, a⟩ := p
      · show g (some (a.hom Polynomial.X)) = _
        exact congrArg (Quot.mk _) (congrArg (Sigma.mk _) (hext _ _ (hat _)))
      · show g (if (a.hom Polynomial.X : k) = 0 then none
          else some ((a.hom Polynomial.X : k)⁻¹)) = _
        split_ifs with h
        · exact congrArg (Quot.mk _) (congrArg (Sigma.mk _)
            (hext _ _ ((Polynomial.aeval_X (0 : k)).trans h.symm)))
        · exact Quot.sound ⟨rfl, rfl, (congrArg (· * _) (hat _)).trans (inv_mul_cancel₀ h)⟩
  · cases o with
    | none =>
      show (if Polynomial.aeval (0 : k) Polynomial.X = (0 : k) then none
        else some ((Polynomial.aeval (0 : k) Polynomial.X)⁻¹)) = none
      rw [if_pos (Polynomial.aeval_X _)]
    | some c => exact congrArg some (hat c)

end ProjectiveLine

section Affine

open Simplicial SSet InfinityCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The spectrum of a dg algebra as a chart of itself. -/
def wholeChart (v : (DGAlgebra k) _⦋0⦌) :
    Prestack.AffineChart (Prestack.Spec ((toAnimated k).app _ v)) :=
  ⟨⟨(Prestack.Spec.identityPoint _, v), Prestack.Spec.proj_identityPoint _⟩,
    AffineOpens.identityPoint_initial_univ _⟩

/-- A chart whose point is initial maps to every chart to whose algebra maps of dg algebras give
all maps of animated algebras. -/
theorem exists_isChartMap_of_initial {Y : Prestack k} (y₀ y : Prestack.AffineChart Y)
    (hy₀ : IsStronglyInitial y₀.1.1.1)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (toAnimated k)
      ((Prestack.dgPoints.algebra Y).app _ y₀.1) ((Prestack.dgPoints.algebra Y).app _ y.1))) :
    ∃ f, Prestack.IsChartMap y₀ y f := by
  have := animatedAlgebras.quasicategory k
  have : (DGAlgebra k).Quasicategory := quasicategory_dgAlgebra k
  have : (SimplicialNerve (semifreeAlgebras k).Obj).Quasicategory := this
  obtain ⟨e₀⟩ := hy₀.nonempty_edge y.1.1.1
  let E := (e₀.map Y.proj).ofEq y₀.1.2 y.1.2
  obtain ⟨m, hm⟩ := (MappingClass.bijective_map_of_isHomotopyEquivalence (toAnimated k) h).2
    (Truncated.HomotopyCategory.homMk E.toTruncated)
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff E (Edge.id _) (g.map (toAnimated k))).2 (by
    refine Eq.trans ?_ (hm.symm.trans (Truncated.mapHomotopyCategory_homMk _ _))
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  obtain ⟨e, he, -⟩ := SSet.leftFibrations.exists_composite Y.2 e₀ (Edge.id y.1.1.1)
    (b := (g.map (toAnimated k)).ofEq y₀.1.2.symm y.1.2.symm)
    (Edge.CompStruct.mk c.simplex c.d₂ (c.d₀.trans
      ((congrArg ((animatedAlgebras k : SSet).σ 0) y.1.2.symm).trans
        (σ_naturality_apply Y.proj (n := 0) 0 y.1.1.1).symm)) c.d₁)
  obtain ⟨f, hf⟩ := exists_algebraEdge_eq
    (g.ofEq (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  exact ⟨f, Edge.mk ⟨(e.edge, g.edge), he⟩ (Subtype.ext (Prod.ext e.src_eq g.src_eq))
    (Subtype.ext (Prod.ext e.tgt_eq g.tgt_eq)), hf.symm⟩

/-- Every chart of an affine derived scheme receives a map of charts from the whole. -/
theorem exists_isChartMap_wholeChart (v : (DGAlgebra k) _⦋0⦌)
    (y : Prestack.AffineChart (Prestack.Spec ((toAnimated k).app _ v))) :
    ∃ f, Prestack.IsChartMap (wholeChart v) y f := by
  have := animatedAlgebras.quasicategory k
  have : (DGAlgebra k).Quasicategory := quasicategory_dgAlgebra k
  exact exists_isChartMap_of_initial (wholeChart v) y (HomInitial.isStronglyInitial_identity _)
    (isFullyFaithful_iff.1 (isEquivalence_toAnimated k).isFullyFaithful_mapSpace _ _)

/-- From the algebra of an initial chart the algebras of all charts receive maps, compatibly with
the maps of charts. -/
theorem exists_chartHoms {Y : Prestack k} (y₀ : Prestack.AffineChart Y)
    (hy₀ : IsStronglyInitial y₀.1.1.1) :
    ∃ φ : ∀ y : Prestack.AffineChart Y,
        y₀.algebra.1.zeroHomology →ₐ[k] y.algebra.1.zeroHomology,
      φ y₀ = AlgHom.id k _ ∧ ∀ (y y' : Prestack.AffineChart Y) (f : y.algebra.1 ⟶ y'.algebra.1),
        Prestack.IsChartMap y y' f → (zeroHomologyMap f).comp (φ y) = φ y' := by
  let e : ∀ y : Prestack.AffineChart Y, Edge y₀.1.1.1 y.1.1.1 := fun y =>
    (hy₀.nonempty_edge y.1.1.1).some
  let φ : ∀ y : Prestack.AffineChart Y, y₀.algebra.1.zeroHomology →ₐ[k] y.algebra.1.zeroHomology :=
    fun y => y.piZeroEquiv.symm.toAlgHom.comp
      ((pointMap (animatedAlgebras.piZero k) Y.proj (e y)).hom.comp y₀.piZeroEquiv.toAlgHom)
  have hφ : ∀ (y : Prestack.AffineChart Y) x, y.piZeroEquiv (φ y x) =
      (pointMap (animatedAlgebras.piZero k) Y.proj (e y)).hom (y₀.piZeroEquiv x) :=
    fun y x => by
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  refine ⟨φ, AlgHom.ext fun x => y₀.piZeroEquiv.injective ?_,
    fun y y' f ⟨E, hE⟩ => AlgHom.ext fun x => y'.piZeroEquiv.injective ?_⟩
  · have h₁ : pointMap (animatedAlgebras.piZero k) Y.proj (Edge.id y₀.1.1.1) = 𝟙 _ := by
      rw [pointMap, Edge.map_id]
      exact nerve.homEquiv_id _
    have h₂ := y₀.pointMap_comp (Edge.id _) (Edge.id _) (e y₀)
    rw [h₁, Category.id_comp] at h₂
    rw [hφ, ← h₂, CommAlgCat.hom_id]
    rfl
  · let ε : Edge y.1.1.1 y'.1.1.1 := Edge.mk E.edge.1.1
      (congrArg (fun w : (Prestack.dgPoints Y : SSet) _⦋0⦌ => w.1.1) E.src_eq)
      (congrArg (fun w : (Prestack.dgPoints Y : SSet) _⦋0⦌ => w.1.1) E.tgt_eq)
    rw [AlgHom.comp_apply, ← Prestack.AffineChart.pointMap_piZeroEquiv E hE ε rfl, hφ, hφ,
      ← y₀.pointMap_comp (e y) ε (e y'), CommAlgCat.hom_comp, AlgHom.comp_apply]

/-- The points in the charts retract onto those of a chart with an initial point. -/
theorem exists_retraction_chartPoints {Y : Prestack k} (y₀ : Prestack.AffineChart Y)
    (hy₀ : IsStronglyInitial y₀.1.1.1) :
    ∃ r : (unopUnop _ ⋙ Prestack.chartPoints Y : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1)) ⟶
        uliftYoneda.{u + 1}.obj (op y₀.classicalAlgebra),
      (uliftYonedaEquiv.symm (Quot.mk _ ⟨y₀, 𝟙 y₀.classicalAlgebra⟩) :
        uliftYoneda.{u + 1}.obj (op y₀.classicalAlgebra) ⟶ unopUnop _ ⋙ Prestack.chartPoints Y) ≫
          r = 𝟙 _ := by
  obtain ⟨φ, hid, hstep⟩ := exists_chartHoms y₀ hy₀
  let F : ∀ y : Prestack.AffineChart Y, y₀.classicalAlgebra ⟶ y.classicalAlgebra := fun y =>
    CommAlgCat.ofHom (φ y)
  have hF : ∀ (y y' : Prestack.AffineChart Y) (f : y.algebra.1 ⟶ y'.algebra.1),
      Prestack.IsChartMap y y' f → F y ≫ CommAlgCat.ofHom (zeroHomologyMap f) = F y' :=
    fun y y' f h => CommAlgCat.hom_ext (hstep y y' f h)
  let P := (unopUnop _ ⋙ Prestack.chartPoints Y : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  let ψ : P ⟶ uliftYoneda.{u + 1}.obj (op y₀.classicalAlgebra) :=
    { app := fun T => TypeCat.ofHom (fun z => Quot.lift
        (fun p : Σ y : Prestack.AffineChart Y, (y.classicalAlgebra ⟶ T.unop.unop) =>
          ULift.up.{u + 1} (F p.1 ≫ p.2).op)
        (fun p q h => by
          obtain ⟨f, hf, hpq⟩ := h
          refine congrArg (fun m => ULift.up.{u + 1} (Quiver.Hom.op m)) ?_
          exact ((congrArg (F p.1 ≫ ·) hpq.symm).trans (Category.assoc _ _ _).symm).trans
            (congrArg (· ≫ q.2) (hF _ _ f hf))) z)
      naturality := by
        intro T T' g
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        obtain ⟨p, rfl⟩ := Quot.exists_rep x
        exact congrArg (fun m => ULift.up.{u + 1} (Quiver.Hom.op m))
          (Category.assoc (F p.1) p.2 g.unop.unop).symm }
  refine ⟨ψ, (uliftYonedaEquiv_symm_comp _ _).trans (Equiv.symm_apply_eq _ |>.2 ?_)⟩
  exact congrArg (fun m => ULift.up.{u + 1} (Quiver.Hom.op m))
    ((Category.comp_id _).trans (CommAlgCat.hom_ext hid))

/-- On a derived scheme with an initial point the classical scheme retracts onto the spectrum of
`H₀` of that point's chart: distinct points of the whole chart stay distinct. -/
theorem exists_retraction_classicalMap {Y : Prestack k} (hstack : IsDerivedStack Y.obj)
    (hcover : Prestack.HasAffineOpenCover Y) (y₀ : Prestack.AffineChart Y)
    (hy₀ : IsStronglyInitial y₀.1.1.1) :
    ∃ r : Y.classicalSchemePoints hstack hcover ⟶
        uliftYoneda.{u + 1}.obj (op y₀.classicalAlgebra),
      y₀.classicalMap hstack hcover ≫ r = 𝟙 _ := by
  obtain ⟨ψ, hψ⟩ := exists_retraction_chartPoints y₀ hy₀
  refine ⟨sheafifyLift _ ψ (isSheaf_uliftYoneda y₀.classicalAlgebra), ?_⟩
  refine Eq.trans ?_ hψ
  refine ((congrArg (· ≫ _) (uliftYonedaEquiv_symm_comp _ _).symm).trans
    (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) ?_)
  exact toSheafify_sheafifyLift (zariskiTopology k) ψ _

/-- An initial chart that maps to every chart is the whole classical scheme. -/
theorem isIso_classicalMap_of_initial {Y : Prestack k} (hstack : IsDerivedStack Y.obj)
    (hcover : Prestack.HasAffineOpenCover Y) (y₀ : Prestack.AffineChart Y)
    (hy₀ : IsStronglyInitial y₀.1.1.1) (h : ∀ y, ∃ f, Prestack.IsChartMap y₀ y f) :
    IsIso (y₀.classicalMap hstack hcover) := by
  let P := (unopUnop _ ⋙ Prestack.chartPoints Y : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  let η : uliftYoneda.{u + 1}.obj (op y₀.classicalAlgebra) ⟶ P :=
    uliftYonedaEquiv.symm (Quot.mk _ ⟨y₀, 𝟙 y₀.classicalAlgebra⟩)
  have hc : η ≫ toSheafify (zariskiTopology k) P = y₀.classicalMap hstack hcover :=
    uliftYonedaEquiv_symm_comp _ _
  obtain ⟨r, hr⟩ := exists_retraction_classicalMap hstack hcover y₀ hy₀
  have hηr : η ≫ (toSheafify (zariskiTopology k) P ≫ r) = 𝟙 _ :=
    (Category.assoc η _ r).symm.trans ((congrArg (· ≫ r) hc).trans hr)
  have : IsSplitMono η := IsSplitMono.mk' ⟨_, hηr⟩
  have hsurj : ∀ T (p : Σ y : Prestack.AffineChart Y, (y.classicalAlgebra ⟶ T)),
      ∃ b : y₀.classicalAlgebra ⟶ T,
        (Quot.mk _ ⟨y₀, b⟩ : (Prestack.chartPoints Y).obj T) = Quot.mk _ p := fun T p => by
    obtain ⟨f, hf⟩ := h p.1
    exact ⟨(CommAlgCat.ofHom (zeroHomologyMap f) :
      y₀.classicalAlgebra ⟶ p.1.classicalAlgebra) ≫ p.2,
      Quot.sound ⟨f, hf, rfl⟩⟩
  have : Epi η := by
    refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ η fun T => ?_
    rw [epi_iff_surjective]
    intro z
    obtain ⟨p, rfl⟩ := Quot.exists_rep z
    obtain ⟨b, hb⟩ := hsurj _ p
    exact ⟨ULift.up b.op, (congrArg (Quot.mk _) (congrArg (Sigma.mk y₀)
      (Category.id_comp b))).trans hb⟩
  have : IsIso η := isIso_of_epi_of_isSplitMono η
  have : IsIso (toSheafify (zariskiTopology k) P) := isIso_toSheafify _
    ((Presheaf.isSheaf_of_iso_iff (asIso η)).1 (isSheaf_uliftYoneda y₀.classicalAlgebra))
  exact hc ▸ (inferInstance : IsIso (η ≫ toSheafify (zariskiTopology k) P))

omit [Algebra ℚ k] in
/-- An affine prestack is covered by its identity point. -/
theorem hasAffineOpenCover_spec (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.HasAffineOpenCover (Prestack.Spec A) := fun x _ =>
  ⟨Prestack.Spec.identityPoint A, AffineOpenPoints.isAffineOpenPoint_identityPoint A,
    (AffineOpenPoints.isStronglyInitial_identityPoint A).nonempty_edge x⟩

/-- The affine derived scheme of a quasi-smooth algebra is quasi-smooth. -/
theorem isQuasiSmooth_specVertex (v : (DGAlgebra k) _⦋0⦌)
    (h : IsQuasiSmoothAlgebra (algebraOf v)) :
    Prestack.IsQuasiSmooth (Prestack.Spec ((toAnimated k).app _ v)) :=
  ⟨isDerivedStack_spec _, fun x _ =>
    ⟨wholeChart v, h, (AffineOpenPoints.isStronglyInitial_identityPoint _).nonempty_edge x⟩⟩

/-- The classical scheme of an affine derived scheme is the spectrum of `H₀` of its algebra: the
chart given by the whole is an isomorphism. -/
theorem isIso_classicalMap_wholeChart (v : (DGAlgebra k) _⦋0⦌)
    (hstack : IsDerivedStack (Prestack.Spec ((toAnimated k).app _ v)).obj)
    (hcover : Prestack.HasAffineOpenCover (Prestack.Spec ((toAnimated k).app _ v))) :
    IsIso ((wholeChart v).classicalMap hstack hcover) :=
  have := animatedAlgebras.quasicategory k
  isIso_classicalMap_of_initial hstack hcover (wholeChart v)
    (HomInitial.isStronglyInitial_identity _)
    (exists_isChartMap_wholeChart v)

/-- Over every chart of a quasi-smooth derived scheme almost of finite type the scheme of
singularities is the spectrum of the singularity ring: the square of the chart is a pullback. -/
theorem isPullback_singularityMap [IsNoetherianRing k] {Y : Prestack k}
    (hstack : IsDerivedStack Y.obj) (hcover : Prestack.HasAffineOpenCover Y)
    (hqs : Prestack.IsQuasiSmooth Y)
    (hfin : ∀ y, Prestack.IsAffineOpenPoint Y y →
      animatedAlgebras.IsAlmostFiniteType (Y.proj.app _ y))
    (y : Prestack.AffineChart Y) :
    IsPullback (y.singularityMap hstack hcover hqs) y.singularityBase
      (Prestack.singularityProjection Y hstack hcover hqs) (y.classicalMap hstack hcover) := by
  have hT := isEquivalence_toAnimated k
  have hbasic := Prestack.exists_basicOpen (Y := Y) hT
  have hq := fun y : Prestack.AffineChart Y =>
    y.isQuasiSmoothAlgebra_of_basicOpen hT hfin hbasic hqs
  exact isPullback_sheafify_gluedPointsMap (hη := Prestack.SingularityStep.chartStep)
    (Prestack.exists_singularityStep_forward hfin hq hT hbasic)
    (Prestack.exists_singularityStep_backward hfin hq hT hbasic)
    (Prestack.span_eq_top_of_eqvGen hfin hq hT hbasic) y

/-- The singularities of a quasi-smooth affine derived scheme almost of finite type are the
spectrum of the singularity ring of its algebra: the chart given by the whole is an
isomorphism. -/
theorem isIso_singularityMap_wholeChart [IsNoetherianRing k] (v : (DGAlgebra k) _⦋0⦌)
    (hstack : IsDerivedStack (Prestack.Spec ((toAnimated k).app _ v)).obj)
    (hcover : Prestack.HasAffineOpenCover (Prestack.Spec ((toAnimated k).app _ v)))
    (hfin : ∀ y, Prestack.IsAffineOpenPoint (Prestack.Spec ((toAnimated k).app _ v)) y →
      animatedAlgebras.IsAlmostFiniteType
        ((Prestack.Spec ((toAnimated k).app _ v)).proj.app _ y))
    (hqs : Prestack.IsQuasiSmooth (Prestack.Spec ((toAnimated k).app _ v))) :
    IsIso ((wholeChart v).singularityMap hstack hcover hqs) :=
  have := isIso_classicalMap_wholeChart v hstack hcover
  (isPullback_singularityMap hstack hcover hqs hfin (wholeChart v)).isIso_fst_of_isIso

/-- **The singularities of an affine derived scheme are the spectrum of the singularity ring.** -/
theorem isIso_singularityMap_specVertex [IsNoetherianRing k] (v : (DGAlgebra k) _⦋0⦌)
    (hfin : ∀ y, Prestack.IsAffineOpenPoint (Prestack.Spec ((toAnimated k).app _ v)) y →
      animatedAlgebras.IsAlmostFiniteType
        ((Prestack.Spec ((toAnimated k).app _ v)).proj.app _ y))
    (hqs : Prestack.IsQuasiSmooth (Prestack.Spec ((toAnimated k).app _ v))) :
    IsIso ((wholeChart v).singularityMap (isDerivedStack_spec _) (hasAffineOpenCover_spec _)
      hqs) :=
  isIso_singularityMap_wholeChart v _ _ hfin hqs

omit [Algebra ℚ k] in
/-- Without classes of degree two but zero the singularity ring is `H₀`. -/
theorem isIso_baseHom_of_subsingleton {Y : Prestack k} (y : Prestack.AffineChart Y)
    [Subsingleton (DegreeTwoClass y.algebra.1)] : IsIso y.baseHom := by
  obtain ⟨z, hz, -⟩ := exists_zero_section y (𝟙 y.classicalAlgebra)
  refine ⟨z, hz, Prestack.AffineChart.point_ext ?_ fun c => ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y.baseHom) hz).trans
      (Category.id_comp _))).trans (Category.comp_id _).symm
  · rw [Subsingleton.elim c 0, Prestack.AffineChart.classValue_zero,
      Prestack.AffineChart.classValue_zero]

/-- A chart from which all charts receive maps, without classes of degree two, is the whole scheme
of singularities when all points of the charts kill the classes. -/
theorem isIso_singularityMap_of_initial {Y : Prestack k}
    (hstack : IsDerivedStack Y.obj) (hcover : Prestack.HasAffineOpenCover Y)
    (hqs : Prestack.IsQuasiSmooth Y) (y₀ : Prestack.AffineChart Y)
    (hy₀ : IsStronglyInitial y₀.1.1.1) (h : ∀ y, ∃ f, Prestack.IsChartMap y₀ y f)
    [Subsingleton (DegreeTwoClass y₀.algebra.1)]
    (hzero : ∀ (y : Prestack.AffineChart Y) (S : CommAlgCat.{u} k)
      (a : y.singularityAlgebra ⟶ S) c, y.classValue a c = 0) :
    IsIso (y₀.singularityMap hstack hcover hqs) := by
  let P := (unopUnop _ ⋙ Prestack.singularityChartPoints Y :
    (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1))
  let η : uliftYoneda.{u + 1}.obj (op y₀.singularityAlgebra) ⟶ P :=
    uliftYonedaEquiv.symm (Quot.mk _ ⟨y₀, 𝟙 y₀.singularityAlgebra⟩)
  have hc : η ≫ toSheafify (zariskiTopology k) P = y₀.singularityMap hstack hcover hqs :=
    uliftYonedaEquiv_symm_comp _ _
  obtain ⟨z, hz, -⟩ := exists_zero_section y₀ (𝟙 y₀.classicalAlgebra)
  have := isIso_baseHom_of_subsingleton y₀
  have : IsIso y₀.singularityBase :=
    inferInstanceAs (IsIso (uliftYoneda.{u + 1}.map y₀.baseHom.op))
  have := isIso_classicalMap_of_initial hstack hcover y₀ hy₀ h
  let r := toSheafify (zariskiTopology k) P ≫ Prestack.singularityProjection Y hstack hcover hqs ≫
    inv (y₀.classicalMap hstack hcover) ≫ inv y₀.singularityBase
  have hηr : η ≫ r = 𝟙 _ :=
    (Category.assoc η _ _).symm.trans ((congrArg (· ≫ _) hc).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (singularityMap_singularityProjection hstack hcover hqs y₀)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc
            (y₀.classicalMap hstack hcover) _)).trans (IsIso.hom_inv_id _))))))
  have : IsSplitMono η := IsSplitMono.mk' ⟨r, hηr⟩
  have hsurj : ∀ T (p : Σ y : Prestack.AffineChart Y, (y.singularityAlgebra ⟶ T)),
      ∃ b : y₀.singularityAlgebra ⟶ T,
        (Quot.mk _ ⟨y₀, b⟩ : (Prestack.singularityChartPoints Y).obj T) = Quot.mk _ p := by
    rintro T ⟨y, a⟩
    obtain ⟨f, hf⟩ := h y
    let w : y₀.classicalAlgebra ⟶ T :=
      (CommAlgCat.ofHom (zeroHomologyMap f) : y₀.classicalAlgebra ⟶ y.classicalAlgebra) ≫
        y.baseHom ≫ a
    refine ⟨z ≫ w, Quot.sound ⟨f, hf, ?_, fun c c' _ => ?_⟩⟩
    · exact (Category.id_comp w).symm.trans
        ((congrArg (· ≫ w) hz).symm.trans (Category.assoc _ _ _))
    · rw [hzero y T a c', hzero y₀ T (z ≫ w) c]
  have : Epi η := by
    refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ η fun T => ?_
    rw [epi_iff_surjective]
    intro x
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, hb⟩ := hsurj _ p
    exact ⟨ULift.up b.op, (congrArg (Quot.mk _) (congrArg (Sigma.mk y₀)
      (Category.id_comp b))).trans hb⟩
  have : IsIso η := isIso_of_epi_of_isSplitMono η
  have : IsIso (toSheafify (zariskiTopology k) P) := isIso_toSheafify _
    ((Presheaf.isSheaf_of_iso_iff (asIso η)).1 (isSheaf_uliftYoneda y₀.singularityAlgebra))
  exact hc ▸ (inferInstance : IsIso (η ≫ toSheafify (zariskiTopology k) P))

end Affine

section Charts

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The classical scheme is the classical truncation: the Zariski sheaf of the components of the
points over discrete algebras. -/
theorem nonempty_classicalSchemePoints_truncation (hstack : IsDerivedStack Y.obj)
    (hcover : Prestack.HasAffineOpenCover Y) :
    Nonempty (Y.classicalSchemePoints hstack hcover ≅ sheafify (zariskiTopology k)
      (unopUnop _ ⋙ FurtherTheory.QuasiSmooth.componentPoints Y)) :=
  FurtherTheory.QuasiSmooth.nonempty_classicalSchemePoints_iso_truncation
    (isEquivalence_toAnimated k) hstack hcover

/-- Distinct points of one chart stay distinct in the classical scheme. -/
theorem mono_classicalMap (hstack : IsDerivedStack Y.obj)
    (hcover : Prestack.HasAffineOpenCover Y) (y : Prestack.AffineChart Y) :
    Mono (y.classicalMap hstack hcover) :=
  FurtherTheory.QuasiSmooth.mono_classicalMap hstack hcover y

/-- The classical algebra of a chart is the ring `π₀` of its point. -/
theorem nonempty_classicalAlgebra_pointRing (y : Prestack.AffineChart Y) :
    Nonempty (y.classicalAlgebra ≅ pointRing (animatedAlgebras.piZero k) Y.proj y.1.1.1) :=
  ⟨CommAlgCat.isoMk y.piZeroEquiv⟩

omit [Algebra ℚ k] in
/-- The fibre of the singularities over a point of a chart: one point for each map on classes that
is linear along the point. -/
theorem existsUnique_singularityBase_fibre (y : Prestack.AffineChart Y) {S : CommAlgCat.{u} k}
    (b : y.classicalAlgebra ⟶ S) (l : DegreeTwoClass y.algebra.1 → S)
    (hadd : ∀ c d, l (c + d) = l c + l d)
    (hsmul : ∀ (h : y.algebra.1.zeroHomology) c, l (h • c) = b.hom h * l c) :
    ∃! t : (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)),
      y.singularityBase.app _ t = ULift.up b.op ∧ ∀ c, y.classValue t.down.unop c = l c := by
  obtain ⟨a, ha, hl⟩ := Prestack.AffineChart.exists_point b l hadd hsmul
  refine ⟨ULift.up a.op, ⟨congrArg (fun m => ULift.up (Quiver.Hom.op m)) ha, hl⟩,
    fun t ht => ULift.ext _ _ (Quiver.Hom.unop_inj ?_)⟩
  exact Prestack.AffineChart.point_ext ((congrArg (fun z => z.down.unop) ht.1).trans ha.symm)
    fun c => (ht.2 c).trans (hl c).symm

/-- The fibre of the scheme of singularities of a quasi-smooth derived scheme over a point of its
classical scheme in a chart is the set of maps on classes that are linear along the point. -/
theorem nonempty_singularityProjection_fibre [IsNoetherianRing k]
    (hstack : IsDerivedStack Y.obj) (hcover : Prestack.HasAffineOpenCover Y)
    (hqs : Prestack.IsQuasiSmooth Y)
    (hfin : ∀ y, Prestack.IsAffineOpenPoint Y y →
      animatedAlgebras.IsAlmostFiniteType (Y.proj.app _ y))
    (y : Prestack.AffineChart Y)
    {S : CommAlgCat.{u} k} (b : y.classicalAlgebra ⟶ S) :
    Nonempty ({x : (Y.singularityScheme hstack hcover hqs).obj (op (op S)) //
        (Y.singularityProjection hstack hcover hqs).app _ x =
          (y.classicalMap hstack hcover).app _ (ULift.up b.op)} ≃
      {l : DegreeTwoClass y.algebra.1 → S // (∀ c d, l (c + d) = l c + l d) ∧
        ∀ (h : y.algebra.1.zeroHomology) c, l (h • c) = b.hom h * l c}) := by
  have hP := isPullback_singularityMap hstack hcover hqs hfin y
  have hp := hP.map ((evaluation _ _).obj (op (op S)))
  rw [Limits.Types.isPullback_iff] at hp
  obtain ⟨hw, hinj, hlift⟩ := hp
  let F : {a : y.singularityAlgebra ⟶ S // y.baseHom ≫ a = b} →
      {x : (Y.singularityScheme hstack hcover hqs).obj (op (op S)) //
        (Y.singularityProjection hstack hcover hqs).app _ x =
          (y.classicalMap hstack hcover).app _ (ULift.up b.op)} := fun a =>
    ⟨(y.singularityMap hstack hcover hqs).app _ (ULift.up a.1.op),
      (ConcreteCategory.congr_hom (NatTrans.congr_app hP.w (op (op S))) (ULift.up a.1.op :
        (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)))).trans
        (congrArg ((y.classicalMap hstack hcover).app _)
          (show y.singularityBase.app _ (ULift.up a.1.op :
              (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S))) =
            ULift.up b.op from congrArg (fun m : y.classicalAlgebra ⟶ S => ULift.up m.op) a.2))⟩
  have hF : Function.Bijective F := by
    refine ⟨fun a a' h => Subtype.ext ?_, fun x => ?_⟩
    · let ta : (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)) :=
        ULift.up a.1.op
      let ta' : (uliftYoneda.{u + 1}.obj (op y.singularityAlgebra)).obj (op (op S)) :=
        ULift.up a'.1.op
      exact congrArg (fun z => z.down.unop) (hinj ta ta'
        ⟨congrArg Subtype.val h,
          congrArg (fun m => ULift.up (Quiver.Hom.op m)) (a.2.trans a'.2.symm)⟩)
    · obtain ⟨a, ha, ha'⟩ := hlift x.1 (ULift.up b.op) x.2
      exact ⟨⟨a.down.unop, congrArg (fun z => z.down.unop) ha'⟩, Subtype.ext ha⟩
  let G : {a : y.singularityAlgebra ⟶ S // y.baseHom ≫ a = b} →
      {l : DegreeTwoClass y.algebra.1 → S // (∀ c d, l (c + d) = l c + l d) ∧
        ∀ (h : y.algebra.1.zeroHomology) c, l (h • c) = b.hom h * l c} := fun a =>
    ⟨y.classValue a.1, Prestack.AffineChart.classValue_add a.1, fun h c =>
      (Prestack.AffineChart.classValue_smul a.1 h c).trans
        (congrArg (fun m : y.classicalAlgebra ⟶ S => m.hom h * y.classValue a.1 c) a.2)⟩
  have hG : Function.Bijective G := by
    refine ⟨fun a a' h => Subtype.ext (Prestack.AffineChart.point_ext (a.2.trans a'.2.symm)
      fun c => congrFun (congrArg Subtype.val h) c), fun l => ?_⟩
    obtain ⟨a, ha, hl⟩ := Prestack.AffineChart.exists_point b l.1 l.2.1 l.2.2
    exact ⟨⟨a, ha⟩, Subtype.ext (funext hl)⟩
  exact ⟨(Equiv.ofBijective F hF).symm.trans (Equiv.ofBijective G hG)⟩

/-- The singularities over a chart that is the derived fibre of `φ : U → 𝔸^m` are closed in
`Z₀ × 𝔸^m`: the coordinate classes generate, and a point is its image in `Z₀` and its `m`
values at them. -/
theorem exists_closedEmbedding [IsNoetherianRing k] (y : Prestack.AffineChart Y) {R : Type u}
    [CommRing R] [Algebra k R] [Algebra.Smooth k R] {m : ℕ} {φ : Fin m → R}
    {θ : R →ₐ[k] y.algebra.1.zeroHomology} (P : DerivedFibrePresentation φ y.algebra θ) :
    ∃ (c : Fin m → DegreeTwoClass y.algebra.1)
      (γ : MvPolynomial (Fin m) y.algebra.1.zeroHomology →ₐ[y.algebra.1.zeroHomology]
        SingularityRing y.algebra.1),
      (∀ i, P.IsCoordinateClass i (c i)) ∧ Function.Surjective γ ∧
        (∀ i, γ (MvPolynomial.X i) = SymmetricAlgebra.ι _ _ (c i)) ∧
        ∀ S : CommAlgCat.{u} k, Function.Injective
          fun a : y.singularityAlgebra ⟶ S => (y.baseHom ≫ a, fun i => y.classValue a (c i)) := by
  obtain ⟨-, -, c, hc, hsurj, -⟩ := P.exists_singularityRing_presentation
  let γ : MvPolynomial (Fin m) y.algebra.1.zeroHomology →ₐ[y.algebra.1.zeroHomology]
      SingularityRing y.algebra.1 :=
    MvPolynomial.aeval fun i => SymmetricAlgebra.ι _ _ (c i)
  have hγ : Function.Surjective γ := fun x => by
    obtain ⟨p, rfl⟩ := hsurj x
    exact ⟨MvPolynomial.map θ.toRingHom p, by
      simp only [γ, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.coe_eval₂Hom]⟩
  refine ⟨c, γ, hc, hγ, fun i => MvPolynomial.aeval_X _ i, fun S a a' h => ?_⟩
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨p, rfl⟩ := hγ x
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show γ (MvPolynomial.C r) = algebraMap _ _ r from MvPolynomial.aeval_C _ r]
    exact congrArg (fun z : y.classicalAlgebra ⟶ S => z.hom r) (congrArg Prod.fst h)
  | add p q hp hq =>
    rw [map_add]
    exact (map_add a.hom _ _).trans ((congrArg₂ (· + ·) hp hq).trans (map_add a'.hom _ _).symm)
  | mul_X p i hp =>
    rw [map_mul, show γ (MvPolynomial.X i) = SymmetricAlgebra.ι _ _ (c i) from
      MvPolynomial.aeval_X _ i]
    exact (map_mul a.hom _ _).trans ((congrArg₂ (· * ·) hp
      (congrFun (congrArg Prod.snd h) i)).trans (map_mul a'.hom _ _).symm)

/-- On a quasi-smooth derived scheme almost of finite type a point of the singularities moves
inside one chart only to itself, if its point of the classical scheme stays. -/
theorem singularityStep_loop_eq [IsNoetherianRing k]
    (hfin : ∀ y, Prestack.IsAffineOpenPoint Y y →
      animatedAlgebras.IsAlmostFiniteType (Y.proj.app _ y)) (hqs : Prestack.IsQuasiSmooth Y)
    {y : Prestack.AffineChart Y} {S : CommAlgCat.{u} k}
    {t t' : y.singularityAlgebra ⟶ S} (hb : y.baseHom ≫ t = y.baseHom ≫ t')
    (h : Prestack.SingularityStep t t') : t = t' := by
  have hT := isEquivalence_toAnimated k
  have hbasic := Prestack.exists_basicOpen (Y := Y) hT
  have hq := fun y : Prestack.AffineChart Y =>
    y.isQuasiSmoothAlgebra_of_basicOpen hT hfin hbasic hqs
  exact Prestack.singularityStep_right_unique hfin hq hT hbasic
    (Prestack.singularityStep_refl hfin hq t) h hb

end Charts

section OddGenerator

open Simplicial DGExamples

/-- On the spectrum of a closed generator of degree one the singularities have a point off the
zero section, the value of a class being one. -/
theorem exists_point_off_zero_section :
    ∃ (Y : Prestack ℚ) (y : Prestack.AffineChart Y)
      (a : y.singularityAlgebra ⟶ y.classicalAlgebra),
      y.baseHom ≫ a = 𝟙 y.classicalAlgebra ∧ (1 : y.classicalAlgebra) ≠ 0 ∧
        ∃ c, y.classValue a c = 1 := by
  let x : (Prestack.dgPoints (Prestack.Spec closedOddVertex) : SSet.{1}) _⦋0⦌ :=
    ⟨(Prestack.Spec.identityPoint closedOddVertex, closedOddAlgebra),
      Prestack.Spec.proj_identityPoint closedOddVertex⟩
  let y : Prestack.AffineChart (Prestack.Spec closedOddVertex) :=
    ⟨x, AffineOpens.identityPoint_initial_univ closedOddVertex⟩
  have ex : ∃ (ξ : DegreeTwoClass y.algebra.1)
      (l : DegreeTwoClass y.algebra.1 →ₗ[y.algebra.1.zeroHomology] y.algebra.1.zeroHomology),
      l ξ = 1 := exists_linearMap_degreeTwoClass
  have : Nontrivial y.algebra.1.zeroHomology := nontrivial_zeroHomology_closedOdd
  obtain ⟨ξ, l, hl⟩ := ex
  let z : SingularityRing y.algebra.1 →ₐ[y.algebra.1.zeroHomology] y.algebra.1.zeroHomology :=
    SymmetricAlgebra.lift l
  let a : y.singularityAlgebra ⟶ y.classicalAlgebra :=
    CommAlgCat.ofHom (AlgHom.restrictScalars ℚ z)
  refine ⟨_, y, a, ?_, one_ne_zero (α := y.algebra.1.zeroHomology), ξ, ?_⟩
  · have hr : ∀ r : y.algebra.1.zeroHomology, z (algebraMap _ _ r) = r := fun r =>
      AlgHom.commutes z r
    ext r
    exact hr r
  · exact (SymmetricAlgebra.lift_ι_apply l ξ).trans hl

/-- Along every endomorphism of the closed odd dual numbers each class is the image of one. -/
theorem exists_isRelatedClass_endomorphism (f : closedOddDual ⟶ closedOddDual)
    (η' : DegreeTwoClass closedOddDual) : ∃ η, IsRelatedClass f η η' := by
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective η'
  have hD : ∀ a : closedOddDual.obj.carrier,
      differentialsMap f (universalDerivation closedOddDual a) =
        universalDerivation closedOddDual (f.hom.toAlgHom a) := fun a => by
    first
    | exact differentialsMap_universalDerivation f a
    | (refine Subtype.ext ?_
       change DGQuotient.mk (tensor closedOddDual closedOddDual).obj (diagonalSquare closedOddDual)
          (tensorMapLinear f f (tm 1 a - tm a 1)) =
        DGQuotient.mk (tensor closedOddDual closedOddDual).obj (diagonalSquare closedOddDual)
          (tm 1 (f.hom.toAlgHom a) - tm (f.hom.toAlgHom a) 1)
       rw [map_sub (tensorMapLinear f f), tensorMapLinear_tm, tensorMapLinear_tm, map_one])
    | (refine Subtype.ext ?_
       change DGQuotient.mk (tensor closedOddDual closedOddDual).obj (diagonalSquare closedOddDual)
          (tensorMapLinear f f (tm a 1 - tm 1 a)) =
        DGQuotient.mk (tensor closedOddDual closedOddDual).obj (diagonalSquare closedOddDual)
          (tm (f.hom.toAlgHom a) 1 - tm 1 (f.hom.toAlgHom a))
       rw [map_sub (tensorMapLinear f f), tensorMapLinear_tm, tensorMapLinear_tm, map_one])
  let R := closedOddDual
  let e : R.obj.carrier := (DualNumber.eps : DualNumber ℚ)
  let l : ℚ := TrivSqZeroExt.snd (f.hom.toAlgHom e : DualNumber ℚ)
  let δ : R.obj.carrier →+ R.obj.carrier :=
    (g'.1 : (differentials R).carrier →+ R.obj.carrier).comp (universalDerivation R)
  have hδ : ∀ a : R.obj.carrier,
      δ a = TrivSqZeroExt.snd (a : DualNumber ℚ) • δ e := fun a => by
    have h1 : δ 1 = 0 := by
      have : universalDerivation R 1 = 0 := by
        rw [← map_one (algebraMap ℚ R.obj.carrier)]
        exact DifferentialsSanity.universalDerivation_algebraMap (R := R) 1
      change (g'.1 : (differentials R).carrier →+ R.obj.carrier) (universalDerivation R 1) = 0
      rw [this, map_zero]
    have ha : a = TrivSqZeroExt.fst (a : DualNumber ℚ) • (1 : R.obj.carrier) +
        TrivSqZeroExt.snd (a : DualNumber ℚ) • e := by
      let a' : DualNumber ℚ := a
      change a' = a'.fst • (1 : DualNumber ℚ) + a'.snd • (DualNumber.eps : DualNumber ℚ)
      ext <;> simp
    conv_lhs => rw [ha]
    rw [map_add, map_rat_smul, map_rat_smul, h1, smul_zero, zero_add]
  have he : TrivSqZeroExt.snd (δ e : DualNumber ℚ) = 0 :=
    mem_oddGrading_zero.1
      (g'.2.1.1 (DifferentialsSanity.universalDerivation_mem (R := R) (n := 1) oddEps_mem))
  have hfix : f.hom.toAlgHom (δ e) = δ e := by
    have h : δ e = algebraMap ℚ R.obj.carrier (TrivSqZeroExt.fst (δ e : DualNumber ℚ)) :=
      TrivSqZeroExt.ext rfl he
    rw [h, AlgHom.commutes]
  have hsnd : ∀ a : R.obj.carrier, TrivSqZeroExt.snd (f.hom.toAlgHom a : DualNumber ℚ) =
      l * TrivSqZeroExt.snd (a : DualNumber ℚ) := fun a => by
    let a' : DualNumber ℚ := a
    have ha : a = algebraMap ℚ R.obj.carrier a'.fst + a'.snd • e := by
      change a' = algebraMap ℚ (DualNumber ℚ) a'.fst + a'.snd • (DualNumber.eps : DualNumber ℚ)
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
    conv_lhs => rw [ha, map_add, AlgHom.commutes, map_smul]
    show (algebraMap ℚ (DualNumber ℚ) a'.fst).snd + a'.snd • l = l * a'.snd
    simp [TrivSqZeroExt.algebraMap_eq_inl', mul_comm]
  let z : R.zeroCycles := algebraMap ℚ R.zeroCycles l
  have key : ∀ a : R.obj.carrier, f.hom.toAlgHom (algebraMap ℚ R.obj.carrier l * δ a) =
      δ (f.hom.toAlgHom a) := fun a => by
    rw [hδ a, hδ (f.hom.toAlgHom a), hsnd, map_mul, AlgHom.commutes, map_smul, hfix,
      mul_smul, Algebra.smul_def l]
  let g : (differentials closedOddDual).homCycles (DGModule.self closedOddDual.obj) (-1) :=
    ⟨(scalarCycle _ z).1.comp g'.1, comp_mem_homCycles (add_zero _) (scalarCycle _ z).2 g'.2⟩
  have hmk : ∀ u v : homCycles (differentials closedOddDual)
      ((DGModule.self closedOddDual.obj).restrictScalars f.hom) (-1),
      (∀ a, u.1 (universalDerivation closedOddDual a) =
        v.1 (universalDerivation closedOddDual a)) →
      @Eq (homHomology (differentials closedOddDual)
        ((DGModule.self closedOddDual.obj).restrictScalars f.hom) (-1))
        (QuotientAddGroup.mk u) (QuotientAddGroup.mk v) := fun u v h => by
    have hu : u.1 ∈ DGModule.gradedHom (differentials closedOddDual)
      ((DGModule.self closedOddDual.obj).restrictScalars f.hom) (-1) := u.2.1
    have hv : v.1 ∈ DGModule.gradedHom (differentials closedOddDual)
      ((DGModule.self closedOddDual.obj).restrictScalars f.hom) (-1) := v.2.1
    have huv : u = v :=
      Subtype.ext (SatakeTheory.DerivedFoundations.eq_of_comp_universalDerivation hu hv
        (AddMonoidHom.ext h))
    rw [huv]
  have hval : ∀ a : closedOddDual.obj.carrier,
      (g'.1 : (differentials closedOddDual).carrier →+ closedOddDual.obj.carrier)
        (differentialsMap f (universalDerivation closedOddDual a)) =
      f.hom.toAlgHom (algebraMap ℚ R.obj.carrier l * δ a) := fun a =>
    (congrArg (fun w => (g'.1 : (differentials closedOddDual).carrier →+
      closedOddDual.obj.carrier) w) (hD a)).trans (key a).symm
  refine ⟨QuotientAddGroup.mk g, ?_⟩
  refine (isRelatedClass_iff_tangentClassMap f).2 ?_
  refine hmk _ _ fun a => ?_
  first
  | exact hval a
  | exact (hval a).symm

/-- On the spectrum of a closed generator of degree one some two points of the singularities lie
over one point of the classical scheme and no map of charts takes one to the other. -/
theorem exists_not_singularityStep :
    ∃ (Y : Prestack ℚ) (y : Prestack.AffineChart Y)
      (a b : y.singularityAlgebra ⟶ y.classicalAlgebra),
      y.baseHom ≫ a = y.baseHom ≫ b ∧ ¬ Prestack.SingularityStep a b := by
  let y : Prestack.AffineChart (Prestack.Spec closedOddVertex) :=
    ⟨⟨(Prestack.Spec.identityPoint closedOddVertex, closedOddAlgebra),
      Prestack.Spec.proj_identityPoint closedOddVertex⟩,
      AffineOpens.identityPoint_initial_univ closedOddVertex⟩
  obtain ⟨ξ, l, hl⟩ : ∃ (ξ : DegreeTwoClass y.algebra.1)
      (l : DegreeTwoClass y.algebra.1 →ₗ[y.algebra.1.zeroHomology] y.algebra.1.zeroHomology),
      l ξ = 1 := exists_linearMap_degreeTwoClass
  let z : SingularityRing y.algebra.1 →ₐ[y.algebra.1.zeroHomology] y.algebra.1.zeroHomology :=
    SymmetricAlgebra.lift l
  let b : y.singularityAlgebra ⟶ y.classicalAlgebra :=
    CommAlgCat.ofHom (AlgHom.restrictScalars ℚ z)
  have hb : y.baseHom ≫ b = 𝟙 y.classicalAlgebra := by
    ext r
    exact AlgHom.commutes z r
  obtain ⟨a, ha, ha'⟩ := exists_zero_section y (𝟙 y.classicalAlgebra)
  refine ⟨_, y, a, b, ha.trans hb.symm, ?_⟩
  rintro ⟨f, -, -, h⟩
  obtain ⟨η, hη⟩ := exists_isRelatedClass_endomorphism f ξ
  have := nontrivial_zeroHomology_closedOdd
  have h' := (h η ξ hη).trans (ha' η)
  exact one_ne_zero (α := closedOddDual.zeroHomology)
    (((SymmetricAlgebra.lift_ι_apply l ξ).trans hl).symm.trans h')

end OddGenerator

section Identity

variable {k : Type} [CommRing k] {Y : Prestack k}

/-- Along the identity map of a chart each point of the singularities moves to itself. -/
theorem singularityStep_self (y : Prestack.AffineChart Y) {S : CommAlgCat.{0} k}
    (a : y.singularityAlgebra ⟶ S) : Prestack.SingularityStep a a := by
  refine ⟨𝟙 _, Prestack.IsChartMap.refl y, ?_, fun c c' hc => ?_⟩
  · have h : (CommAlgCat.ofHom (zeroHomologyMap (𝟙 y.algebra.1)) :
        y.classicalAlgebra ⟶ y.classicalAlgebra) = 𝟙 _ :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl)
    exact (congrArg (· ≫ y.baseHom ≫ a) h).trans (Category.id_comp _)
  · rw [(DG.SingularityLocusSanity.isRelatedClass_id_iff c c').1 hc]

end Identity

section SelfIntersection

open Simplicial DGExamples

/-- The classical algebra of the closed odd dual numbers is the field of rationals. -/
def zeroHomologyClosedOdd : ℚ ≃ₐ[ℚ] closedOddDual.zeroHomology :=
  AlgEquiv.ofBijective (Algebra.ofId ℚ closedOddDual.zeroHomology) (by
    have := nontrivial_zeroHomology_closedOdd
    refine ⟨(Algebra.ofId ℚ closedOddDual.zeroHomology).toRingHom.injective, fun c => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨q, hq⟩ := a.2.1
    exact ⟨q, congrArg (Ideal.Quotient.mk _) (Subtype.ext hq)⟩)

/-- Value: the classical scheme of the self-intersection of the origin in the line is a point. -/
theorem nonempty_classicalSchemePoints_closedOdd :
    Nonempty ((Prestack.Spec closedOddVertex).classicalSchemePoints
        (isDerivedStack_spec closedOddVertex) (hasAffineOpenCover_spec closedOddVertex) ≅
      uliftYoneda.{1}.obj (op (CommAlgCat.of ℚ ℚ))) :=
  have := isIso_classicalMap_wholeChart closedOddAlgebra
    (isDerivedStack_spec closedOddVertex) (hasAffineOpenCover_spec closedOddVertex)
  ⟨(asIso ((wholeChart closedOddAlgebra).classicalMap _ _)).symm ≪≫ uliftYoneda.{1}.mapIso
    (CommAlgCat.isoMk zeroHomologyClosedOdd :
      CommAlgCat.of ℚ ℚ ≅ (wholeChart closedOddAlgebra).classicalAlgebra).op⟩

/-- The self-intersection of the origin is quasi-smooth. -/
theorem isQuasiSmooth_closedOdd : Prestack.IsQuasiSmooth (Prestack.Spec closedOddVertex) := by
  obtain ⟨θ, P, -⟩ := DerivedFibreSanity.exists_isCoordinateClass_ne_zero
  exact isQuasiSmooth_specVertex closedOddAlgebra P.isQuasiSmoothAlgebra

/-- The affine opens of the self-intersection of the origin have algebras almost of finite type. -/
theorem isAlmostFiniteType_affineOpen_closedOdd :
    ∀ y, Prestack.IsAffineOpenPoint (Prestack.Spec closedOddVertex) y →
      animatedAlgebras.IsAlmostFiniteType ((Prestack.Spec closedOddVertex).proj.app _ y) :=
  Prestack.isAlmostFiniteType_of_charts (isEquivalence_toAnimated ℚ)
    (c := fun _ : Unit => wholeChart closedOddAlgebra)
    (fun x _ => ⟨(),
      (AffineOpenPoints.isStronglyInitial_identityPoint closedOddVertex).nonempty_edge x⟩)
    fun _ => by
      rw [show (Prestack.Spec closedOddVertex).proj.app _ (wholeChart closedOddAlgebra).1.1.1 =
        closedOddVertex from Prestack.Spec.proj_identityPoint closedOddVertex]
      exact AlmostFiniteTypeSanity.isAlmostFiniteType_closedOdd

/-- Value: the singularity ring of the self-intersection of the origin is the polynomial ring in
one variable. -/
theorem nonempty_singularityAlgebra_closedOdd :
    Nonempty ((wholeChart closedOddAlgebra).singularityAlgebra ≅
      CommAlgCat.of ℚ (Polynomial ℚ)) := by
  obtain ⟨θ, P, c, hc0, -, hspan⟩ := DerivedFibreSanity.exists_isCoordinateClass_ne_zero
  let H := closedOddDual.zeroHomology
  have hinj : Function.Injective (LinearMap.toSpanSingleton H (DegreeTwoClass closedOddDual) c) :=
    (injective_iff_map_eq_zero _).2 fun a ha => by
      obtain ⟨q, rfl⟩ := zeroHomologyClosedOdd.surjective a
      rcases eq_or_ne q 0 with rfl | hq
      · exact map_zero _
      · refine absurd ?_ hc0
        refine (one_smul H c).symm.trans ?_
        rw [← map_one zeroHomologyClosedOdd, ← inv_mul_cancel₀ hq, map_mul, mul_smul]
        exact (congrArg (zeroHomologyClosedOdd q⁻¹ • ·) ha).trans (smul_zero _)
  let b : Module.Basis PUnit.{1} H (DegreeTwoClass closedOddDual) :=
    (Module.Basis.singleton PUnit.{1} H).map (LinearEquiv.ofBijective _
      ⟨hinj, LinearMap.range_eq_top.1 (by rw [LinearMap.range_toSpanSingleton, hspan])⟩)
  let e : DG.SingularityRing closedOddDual ≃+* Polynomial ℚ :=
    (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv.trans
      ((MvPolynomial.uniqueAlgEquiv H PUnit.{1}).toRingEquiv.trans
        (Polynomial.mapEquiv zeroHomologyClosedOdd.symm.toRingEquiv))
  exact ⟨(CommAlgCat.isoMk (AlgEquiv.ofRingEquiv (f := e.symm)
      (fun q => e.symm.toRingHom.map_rat_algebraMap q)) :
      CommAlgCat.of ℚ (Polynomial ℚ) ≅ (wholeChart closedOddAlgebra).singularityAlgebra).symm⟩

/-- Value: the scheme of singularities of the self-intersection of the origin in the line is the
affine line. -/
theorem nonempty_singularityScheme_closedOdd :
    Nonempty ((Prestack.Spec closedOddVertex).singularityScheme
        (isDerivedStack_spec closedOddVertex) (hasAffineOpenCover_spec closedOddVertex)
        isQuasiSmooth_closedOdd ≅
      uliftYoneda.{1}.obj (op (CommAlgCat.of ℚ (Polynomial ℚ)))) := by
  have := isIso_singularityMap_wholeChart closedOddAlgebra
    (isDerivedStack_spec closedOddVertex) (hasAffineOpenCover_spec closedOddVertex)
    isAlmostFiniteType_affineOpen_closedOdd isQuasiSmooth_closedOdd
  obtain ⟨i⟩ := nonempty_singularityAlgebra_closedOdd
  exact ⟨(asIso ((wholeChart closedOddAlgebra).singularityMap _ _ _)).symm ≪≫
    uliftYoneda.{1}.mapIso i.symm.op⟩

/-- The classical algebra of the self-intersection is `ℚ`. -/
theorem nonempty_classicalAlgebra_closedOdd :
    Nonempty ((wholeChart closedOddAlgebra).classicalAlgebra ≅ CommAlgCat.of ℚ ℚ) :=
  ⟨(CommAlgCat.isoMk zeroHomologyClosedOdd).symm⟩

/-- Non-example: the self-intersection has more singularities than its zero section. -/
theorem not_isIso_baseHom_closedOdd : ¬ IsIso (wholeChart closedOddAlgebra).baseHom := by
  intro h
  let y := wholeChart closedOddAlgebra
  have : Nontrivial y.algebra.1.zeroHomology := nontrivial_zeroHomology_closedOdd
  obtain ⟨ξ, l, hl⟩ : ∃ (ξ : DegreeTwoClass y.algebra.1)
      (l : DegreeTwoClass y.algebra.1 →ₗ[y.algebra.1.zeroHomology] y.algebra.1.zeroHomology),
      l ξ = 1 := exists_linearMap_degreeTwoClass
  obtain ⟨a, ha, ha0⟩ := exists_zero_section y (𝟙 y.classicalAlgebra)
  obtain ⟨b, hb, hbl⟩ := Prestack.AffineChart.exists_point (𝟙 y.classicalAlgebra) l
    (map_add l) fun c ξ => (map_smul l c ξ).trans (smul_eq_mul _ _)
  obtain rfl : a = b := (cancel_epi y.baseHom).1 (ha.trans hb.symm)
  exact one_ne_zero (α := y.algebra.1.zeroHomology) ((hl.symm.trans (hbl ξ).symm).trans (ha0 ξ))

/-- Non-example: the projection over the self-intersection is no isomorphism. -/
theorem not_isIso_singularityBase_closedOdd :
    ¬ IsIso (wholeChart closedOddAlgebra).singularityBase := fun h =>
  not_isIso_baseHom_closedOdd (@isIso_of_op _ _ _ _ _
    (@isIso_of_reflects_iso _ _ _ _ _ _ _ uliftYoneda.{1} h _))

/-- Non-example: the singularities of the self-intersection are not those of a smooth scheme, as
their projection to the classical scheme is no isomorphism. -/
theorem not_isIso_singularityProjection_closedOdd :
    ¬ IsIso (Prestack.singularityProjection (Prestack.Spec closedOddVertex)
      (isDerivedStack_spec closedOddVertex) (hasAffineOpenCover_spec closedOddVertex)
      isQuasiSmooth_closedOdd) := by
  intro h
  exact not_isIso_singularityBase_closedOdd (IsPullback.isIso_snd_of_isIso
    (isPullback_singularityMap (isDerivedStack_spec closedOddVertex)
      (hasAffineOpenCover_spec closedOddVertex) isQuasiSmooth_closedOdd
      isAlmostFiniteType_affineOpen_closedOdd (wholeChart closedOddAlgebra)) h)

end SelfIntersection

section Origin

open Simplicial DGExamples

/-- The resolution of the origin of the line as a semifree algebra. -/
abbrev originModel : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  ⟨pointResolution, (Koszul.generators originEquation).Index,
    (Koszul.generators originEquation).order, _, _, (Koszul.generators originEquation).gen_mem,
    fun i hi => mul_self_eq_zero_of_odd hi ((Koszul.generators originEquation).gen_mem i),
    (Koszul.generators originEquation).basis, (Koszul.generators originEquation).basis_eq⟩

/-- Value: the classical algebra of the origin `ℚ[t, u]`, `d u = t`, is `ℚ`, the cycles `ℚ[t]`
being taken modulo boundaries. -/
theorem nonempty_classicalAlgebra_origin :
    Nonempty ((wholeChart (algebraVertex originModel)).classicalAlgebra ≅ CommAlgCat.of ℚ ℚ) :=
  ⟨CommAlgCat.isoMk pointIso⟩

end Origin

section Line

open Simplicial DGExamples

/-- The affine line as a chart. -/
abbrev lineVertex : (DGAlgebra ℚ) _⦋0⦌ := algebraVertex (polynomialDGAlgebra ℚ 1)

/-- The line is the fibre of the empty family on itself. -/
theorem exists_presentation_line : ∃ θ, Nonempty (DerivedFibrePresentation
    (![] : Fin 0 → MvPolynomial (Fin 1) ℚ) (polynomialDGAlgebra ℚ 1) θ) := by
  obtain ⟨P, -⟩ := DerivedFibreSanity.exists_presentation_self (polynomialDGAlgebra ℚ 1) lineIso
    fun n hn x hx => by
      obtain rfl : x = 0 :=
        eq_zero_of_mem_degreeZeroDeg (k := ℚ) (A := MvPolynomial (Fin 1) ℚ) hn hx.1
      exact zero_mem _
  exact ⟨_, ⟨P⟩⟩

/-- The polynomials in one variable are smooth. -/
theorem smooth_line : Algebra.Smooth ℚ (MvPolynomial (Fin 1) ℚ) :=
  ⟨inferInstance, inferInstance⟩

/-- The line is quasi-smooth. -/
theorem isQuasiSmooth_line :
    Prestack.IsQuasiSmooth (Prestack.Spec ((toAnimated ℚ).app _ lineVertex)) := by
  obtain ⟨θ, ⟨P⟩⟩ := exists_presentation_line
  have := smooth_line
  exact isQuasiSmooth_specVertex lineVertex P.isQuasiSmoothAlgebra

/-- The line has no class of degree two but zero. -/
theorem subsingleton_degreeTwoClass_line :
    Subsingleton (DegreeTwoClass (polynomialDGAlgebra ℚ 1).1) := by
  obtain ⟨θ, ⟨P⟩⟩ := exists_presentation_line
  have := smooth_line
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have h := (DerivedFibreSanity.existsUnique_isCoordinateClass P).2.ge (Submodule.mem_top (x := c))
  rwa [show {c | ∃ i, P.IsCoordinateClass i c} = (∅ : Set _) from
      Set.eq_empty_of_forall_notMem fun c ⟨i, _⟩ => i.elim0, Submodule.span_empty,
    Submodule.mem_bot] at h

/-- The affine opens of the line have algebras almost of finite type. -/
theorem isAlmostFiniteType_affineOpen_line :
    ∀ y, Prestack.IsAffineOpenPoint (Prestack.Spec ((toAnimated ℚ).app _ lineVertex)) y →
      animatedAlgebras.IsAlmostFiniteType
        ((Prestack.Spec ((toAnimated ℚ).app _ lineVertex)).proj.app _ y) := by
  refine Prestack.isAlmostFiniteType_of_charts (isEquivalence_toAnimated ℚ)
    (c := fun _ : Unit => wholeChart lineVertex)
    (fun x _ => ⟨(), (AffineOpenPoints.isStronglyInitial_identityPoint _).nonempty_edge x⟩)
    fun _ => ((wholeChart lineVertex).isAlmostFiniteType_iff).2 ⟨?_, fun n => ?_⟩
  · show Algebra.FiniteType ℚ (polynomialDGAlgebra ℚ 1).1.zeroHomology
    exact Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType ℚ (MvPolynomial (Fin 1) ℚ))
      lineIso.symm
  · show (DGModule.self (polynomialDGAlgebra ℚ 1).1.obj).HasFiniteHomology n
    by_cases hn : n = 0
    · subst hn
      let one' : (DGModule.self (polynomialDGAlgebra ℚ 1).1.obj).carrier :=
        (1 : MvPolynomial (Fin 1) ℚ)
      refine ⟨{one'}, fun z hz => ?_, fun x hx => AddSubgroup.mem_sup_left
        (AddSubgroup.subset_closure ⟨x, mem_degreeZeroDeg_zero _, rfl, one',
          Finset.mem_singleton_self _, (fun p : MvPolynomial (Fin 1) ℚ => mul_one p) x⟩)⟩
      obtain rfl : z = one' := Finset.mem_singleton.1 hz
      exact ⟨mem_degreeZeroDeg_zero (k := ℚ) (1 : MvPolynomial (Fin 1) ℚ), rfl⟩
    · refine ⟨∅, by simp, fun x hx => ?_⟩
      obtain rfl : x = 0 :=
        eq_zero_of_mem_degreeZeroDeg (k := ℚ) (A := MvPolynomial (Fin 1) ℚ) hn hx.1
      exact zero_mem _

/-- Value: the singularity ring of the line is its classical algebra, there being no class but
zero. -/
theorem isIso_baseHom_line : IsIso (wholeChart lineVertex).baseHom :=
  have : Subsingleton (DegreeTwoClass (wholeChart lineVertex).algebra.1) :=
    subsingleton_degreeTwoClass_line
  isIso_baseHom_of_subsingleton (wholeChart lineVertex)

/-- Value: over the line the map to the spectrum of `H₀` is an isomorphism: every fibre is the
zero section alone. -/
theorem isIso_singularityBase_line : IsIso (wholeChart lineVertex).singularityBase :=
  have := isIso_baseHom_line
  inferInstanceAs (IsIso (uliftYoneda.{1}.map (wholeChart lineVertex).baseHom.op))

/-- Value: the scheme of singularities of the line is the line, its projection to the classical
scheme being an isomorphism. -/
theorem isIso_singularityProjection_line :
    IsIso (Prestack.singularityProjection (Prestack.Spec ((toAnimated ℚ).app _ lineVertex))
      (isDerivedStack_spec _) (hasAffineOpenCover_spec _) isQuasiSmooth_line) := by
  have := isIso_singularityMap_wholeChart lineVertex (isDerivedStack_spec _)
    (hasAffineOpenCover_spec _) isAlmostFiniteType_affineOpen_line isQuasiSmooth_line
  have := isIso_classicalMap_wholeChart lineVertex (isDerivedStack_spec _)
    (hasAffineOpenCover_spec _)
  have := isIso_singularityBase_line
  have h : IsIso ((wholeChart lineVertex).singularityMap (isDerivedStack_spec _)
      (hasAffineOpenCover_spec _) isQuasiSmooth_line ≫
      Prestack.singularityProjection _ (isDerivedStack_spec _)
        (hasAffineOpenCover_spec _) isQuasiSmooth_line) := by
    rw [singularityMap_singularityProjection]
    infer_instance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h

end Line

section Point

open Simplicial SSet InfinityCat

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The point `Spec k` as a chart of itself. -/
def pointChart : Prestack.AffineChart (Prestack.point k) :=
  ⟨⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
    rfl⟩,
    AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial (isStronglyInitial_toAnimated_ground k)⟩

/-- The point is covered by itself. -/
theorem hasAffineOpenCover_point : (Prestack.point k).HasAffineOpenCover := fun x _ =>
  ⟨(pointChart k).1.1.1, (pointChart k).2,
    (isStronglyInitial_toAnimated_ground k).nonempty_edge x⟩

variable {k} in
/-- Every chart of the point receives the unit of its algebra as a map of charts. -/
theorem exists_isChartMap_pointChart (y : Prestack.AffineChart (Prestack.point k)) :
    ∃ f, Prestack.IsChartMap (pointChart k) y f := by
  let f := groundMap (pointChart k).algebra.1 y.algebra.1 Function.bijective_id
  let g := (algebraEdge f).ofEq (algebraVertex_algebraOf _) (algebraVertex_algebraOf _)
  exact ⟨f, Edge.mk ⟨((toAnimated k).app _ g.edge, g.edge), rfl⟩
    (Subtype.ext (Prod.ext ((g.map (toAnimated k)).src_eq.trans (pointChart k).1.2.symm) g.src_eq))
    (Subtype.ext (Prod.ext ((g.map (toAnimated k)).tgt_eq.trans y.1.2.symm) g.tgt_eq)), rfl⟩

/-- The classical scheme of `Spec k` is covered by its one chart. -/
theorem isIso_classicalMap_pointChart :
    IsIso ((pointChart k).classicalMap (Prestack.point.isDerivedStack k)
      (hasAffineOpenCover_point k)) :=
  isIso_classicalMap_of_initial _ _ (pointChart k) (isStronglyInitial_toAnimated_ground k)
    exists_isChartMap_pointChart

/-- Value: the classical scheme of `Spec k` is `Spec k`. -/
theorem nonempty_classicalSchemePoints_point :
    Nonempty ((Prestack.point k).classicalSchemePoints (Prestack.point.isDerivedStack k)
        (hasAffineOpenCover_point k) ≅ uliftYoneda.{u + 1}.obj (op (CommAlgCat.of k k))) := by
  have := isIso_classicalMap_pointChart k
  have hb : Function.Bijective (algebraMap k (pointChart k).algebra.1.zeroHomology) := by
    show Function.Bijective (algebraMap k (groundAlgebra k).zeroHomology)
    exact bijective_algebraMap_zeroHomology_scalars
  exact ⟨(asIso ((pointChart k).classicalMap _ _)).symm ≪≫ uliftYoneda.{u + 1}.mapIso
    (CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k _) hb) :
      CommAlgCat.of k k ≅ (pointChart k).classicalAlgebra).op⟩

end Point

section FieldPoint

open Simplicial SSet InfinityCat

variable (k : Type u) [Field k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- An algebra with nonzero `H₀` that receives a map bijective on homology from the field is
classical, with `H₀` the field. -/
theorem classical_of_isHomologyBijective {A : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (f : (groundSemifree k).1 ⟶ A.1) (hf : IsHomologyBijective f)
    [Nontrivial A.1.zeroHomology] :
    Function.Bijective (algebraMap k A.1.zeroHomology) ∧
      ∀ q : ℤ, q ≠ 0 → (DGModule.self A.1.obj).HomologyVanishes q := by
  refine ⟨⟨RingHom.injective _, fun t => ?_⟩, fun q hq x hx => ?_⟩
  · obtain ⟨z, rfl⟩ := (Ideal.Quotient.mk_surjective :
      Function.Surjective (CommDGAlgCat.toZeroHomology A.1)) t
    obtain ⟨b, -, -, c, hc, e⟩ := hf.exists_deg_preimage 0 z.1 z.2.1 z.2.2
    refine ⟨(show k from b), ((CommDGAlgCat.toZeroHomology A.1).commutes _).symm.trans
      (Ideal.Quotient.eq.2 ⟨-c, neg_mem hc, ?_⟩)⟩
    show A.1.obj.d (-c) = algebraMap k A.1.obj.carrier (show k from b) - z.1
    rw [e, map_neg]
    have hb : f.hom.toAlgHom b = algebraMap k A.1.obj.carrier (show k from b) :=
      f.hom.toAlgHom.commutes _
    rw [hb]
    abel
  · obtain ⟨b, hb, -, c, hc, e⟩ := hf.exists_deg_preimage q x hx.1 hx.2
    rw [eq_zero_of_mem_groundDeg k hq hb, map_zero, zero_add] at e
    exact ⟨c, hc, e.symm⟩

/-- Such an algebra is quasi-smooth and has no class of degree two but zero. -/
theorem isQuasiSmoothAlgebra_and_subsingleton {A : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (f : (groundSemifree k).1 ⟶ A.1) (hf : IsHomologyBijective f)
    [Nontrivial A.1.zeroHomology] :
    IsQuasiSmoothAlgebra A ∧ Subsingleton (DegreeTwoClass A.1) := by
  obtain ⟨hb, hv⟩ := classical_of_isHomologyBijective k f hf
  let e := AlgEquiv.ofBijective (Algebra.ofId k A.1.zeroHomology) hb
  have hs : Algebra.Smooth k A.1.zeroHomology := Algebra.Smooth.of_equiv e
  have : Algebra.FiniteType k A.1.zeroHomology := Algebra.FiniteType.equiv inferInstance e
  have h : IsQuasiSmoothAlgebra A := isQuasiSmoothAlgebra_of_smooth_zeroHomology A.2
    fun q hq _ hz hdz => hv q (by omega) ⟨hz, hdz⟩
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  exact ⟨h, (subsingleton_degreeTwoClass_iff_smooth G h).2 ⟨hs, hv⟩⟩

/-- `H₀` of the field is not zero. -/
theorem nontrivial_pointChart : Nontrivial (pointChart k).algebra.1.zeroHomology := by
  exact (AlgEquiv.ofBijective (Algebra.ofId k (groundAlgebra k).zeroHomology)
    bijective_algebraMap_zeroHomology_scalars).symm.toEquiv.nontrivial

/-- The point is quasi-smooth. -/
theorem isQuasiSmooth_point : Prestack.IsQuasiSmooth (Prestack.point k) :=
  have : Nontrivial (groundSemifree k).1.zeroHomology := nontrivial_pointChart k
  ⟨Prestack.point.isDerivedStack k, fun x _ => ⟨pointChart k,
    (isQuasiSmoothAlgebra_and_subsingleton k (A := groundSemifree k) (𝟙 _)
      (isHomologyBijective_id _)).1,
    (isStronglyInitial_toAnimated_ground k).nonempty_edge x⟩⟩

/-- Every point of a chart of the point of a field kills every class. -/
theorem classValue_point (y : Prestack.AffineChart (Prestack.point k)) {S : CommAlgCat.{u} k}
    (a : y.singularityAlgebra ⟶ S) (c : DegreeTwoClass y.algebra.1) : y.classValue a c = 0 := by
  have := animatedAlgebras.quasicategory k
  rcases subsingleton_or_nontrivial y.algebra.1.zeroHomology with h | h
  · have : Subsingleton S := subsingleton_of_zero_eq_one (by
      rw [← map_zero (y.baseHom ≫ a).hom, ← map_one (y.baseHom ≫ a).hom]
      exact congrArg _ (h.elim 0 1))
    exact Subsingleton.elim _ _
  obtain ⟨f, hf⟩ := exists_isChartMap_pointChart y
  have hx := isStronglyInitial_toAnimated_ground k
  obtain ⟨P, hP, hy, hinit⟩ := y.2
  have hF : IsField ((animatedAlgebras.piZeroChain
      ((toAnimated k).app _ (algebraVertex (groundSemifree k)))).obj (0 : Fin 1)) :=
    MulEquiv.isField (Field.toIsField k)
      (RingEquiv.ofBijective _ (bijective_algebraMap_piZeroObj_ground k)).symm.toMulEquiv
  rcases AffineOpens.empty_or_invertible (Y := Prestack.point k) hx hF hP hy hinit with hs | ⟨e, he⟩
  · have : Subsingleton (pointRing (animatedAlgebras.piZero k) (Prestack.point k).proj y.1.1.1) :=
      hs
    exact absurd y.piZeroEquiv.injective.subsingleton (not_subsingleton _)
  obtain ⟨I⟩ := he.nonempty_invStruct
  have hy' : IsStronglyInitial ((toAnimated k).app _ y.1.1.2) :=
    y.1.2 ▸ hx.of_invStruct I
  have hinv : InfinityCat.IsInvertibleEdge ((algebraEdge f).map (toAnimated k)) :=
    IsStronglyInitial.isInvertibleEdge
      (by rw [algebraVertex_algebraOf]; exact hx) (by rw [algebraVertex_algebraOf]; exact hy') _
  have hf' : IsHomologyBijective f :=
    simplexMap_algebraEdge f ▸ isHomologyBijective_simplexMap (algebraEdge f) hinv
  have := (isQuasiSmoothAlgebra_and_subsingleton k (A := y.algebra) f hf').2
  rw [Subsingleton.elim c 0, Prestack.AffineChart.classValue_zero]

/-- Example: the scheme of singularities of the point of a field is the spectrum of the singularity
ring of the whole. -/
theorem isIso_singularityMap_point :
    IsIso ((pointChart k).singularityMap (Prestack.point.isDerivedStack k)
      (hasAffineOpenCover_point k) (isQuasiSmooth_point k)) :=
  have := nontrivial_pointChart k
  have := (isQuasiSmoothAlgebra_and_subsingleton k (A := (pointChart k).algebra)
    (𝟙 (groundSemifree k).1) (isHomologyBijective_id _)).2
  isIso_singularityMap_of_initial _ _ _ _ (isStronglyInitial_toAnimated_ground k)
    exists_isChartMap_pointChart fun y _ => classValue_point k y

/-- Example: the scheme of singularities of the point of a field is `Spec k`, a point with the zero
section alone over it, and its projection is an isomorphism. -/
theorem nonempty_singularityScheme_point :
    Nonempty ((Prestack.point k).singularityScheme (Prestack.point.isDerivedStack k)
      (hasAffineOpenCover_point k) (isQuasiSmooth_point k) ≅
        uliftYoneda.{u + 1}.obj (op (CommAlgCat.of k k))) ∧
    IsIso (Prestack.singularityProjection (Prestack.point k)
      (Prestack.point.isDerivedStack k) (hasAffineOpenCover_point k)
      (isQuasiSmooth_point k)) := by
  let y := pointChart k
  have := isIso_singularityMap_point k
  have := isIso_classicalMap_pointChart k
  have := nontrivial_pointChart k
  have : Subsingleton (DegreeTwoClass y.algebra.1) :=
    (isQuasiSmoothAlgebra_and_subsingleton k (A := y.algebra) (𝟙 (groundSemifree k).1)
      (isHomologyBijective_id _)).2
  have : IsIso y.baseHom := isIso_baseHom_of_subsingleton y
  have : IsIso y.singularityBase := inferInstanceAs (IsIso (uliftYoneda.{u + 1}.map y.baseHom.op))
  have i : CommAlgCat.of k k ≅ y.classicalAlgebra := CommAlgCat.isoMk
    (AlgEquiv.ofBijective (Algebra.ofId k (groundAlgebra k).zeroHomology)
      bijective_algebraMap_zeroHomology_scalars)
  refine ⟨⟨(asIso (y.singularityMap (Prestack.point.isDerivedStack k)
    (hasAffineOpenCover_point k) (isQuasiSmooth_point k))).symm ≪≫
      asIso y.singularityBase ≪≫ uliftYoneda.{u + 1}.mapIso i.op⟩, ?_⟩
  have h : IsIso (y.singularityMap (Prestack.point.isDerivedStack k)
      (hasAffineOpenCover_point k) (isQuasiSmooth_point k) ≫
      Prestack.singularityProjection (Prestack.point k) (Prestack.point.isDerivedStack k)
        (hasAffineOpenCover_point k) (isQuasiSmooth_point k)) := by
    rw [singularityMap_singularityProjection]
    infer_instance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h

end FieldPoint

end DerivedGeometry.QuasiSmoothSingSanity

end
