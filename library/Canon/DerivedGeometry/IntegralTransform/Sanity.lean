/-
Tests of the maps of an integral transform.
-/
import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.MapOfAlgebraEdge
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.FurtherTheory.DerivedGeometry.JoinedPoints
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.FurtherNotions.PointModules.BaseChange
import Canon.Lemmas.FurtherNotions.PointModules.Skyscraper

/-!
# Tests of the maps of an integral transform

The monoidal functor underlying a symmetric monoidal functor carries coCartesian edges to
coCartesian edges and is the same functor on single objects; identities and composites are kept.

Pullback of sheaves is functorial, takes at a point the value at the image of the point, and
preserves the tensor product of any number of sheaves and its unit, the structure sheaf.  On single
sheaves it preserves small colimits, and between affine prestacks it is base change of modules.  The
skyscraper at a point of the affine line is pulled back to zero at every other point and to a
nonzero sheaf at its own.

The map to the path replacement keeps the point of `U` and the path, and the square over the
replacement is Cartesian.  Between two joined points of a constant prestack this square commutes
strictly although the square of the projections does not.
-/

namespace DerivedGeometry.Prestack.IntegralTransformSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet Opposite Limits

section Underlying

/-! ### The monoidal functor underlying a symmetric monoidal functor -/

open InfinityCat

variable {C : Type*} [Category C] {T : C → SSet.{u}} {q : ∀ Y, T Y ⟶ NFin.{u}}
  (F : SymMonPresheaf q) {X Y Z : C}

/-- On the symmetric monoidal infinity-categories the underlying monoidal functor is the symmetric
monoidal functor. -/
theorem underlyingMonoidalFunctor_fst (f : X ⟶ Y) :
    F f ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ ≫ F.1 f :=
  Limits.pullback.lift_fst _ _ _

/-- The underlying monoidal functor lies over `N(Δᵒᵖ)`. -/
theorem underlyingMonoidalFunctor_proj (f : X ⟶ Y) :
    F f ≫ associativeMonoidal (q X) = associativeMonoidal (q Y) :=
  Limits.pullback.lift_snd _ _ _

/-- Between symmetric monoidal infinity-categories it is a monoidal functor. -/
theorem isMonoidalFunctor_underlyingMonoidalFunctor (f : X ⟶ Y) [IsSymmetricMonoidal (q X)]
    [hY : IsSymmetricMonoidal (q Y)] :
    IsMonoidalFunctor (associativeMonoidal (q Y)) (associativeMonoidal (q X)) (F f) := by
  refine ⟨underlyingMonoidalFunctor_proj F f, fun e he =>
    IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_⟩
  exact (congrArg (fun φ : associativeMonoidalTotal (q Y) ⟶ T X =>
    IsCoCartesianEdge (q X) (φ.app _ e)) (underlyingMonoidalFunctor_fst F f)).mpr
      ((F.2.1 f).2 _
        ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hY.isCoCartesianFibration
          (IsPullback.of_hasPullback (q Y) (NDelta.cut 1)) e).2 he))

/-- On single objects it is the symmetric monoidal functor. -/
theorem underlyingMonoidalFunctor_underlying (f : X ⟶ Y) :
    fibreMap (F f) (underlyingMonoidalFunctor_proj F f) (NDelta.corolla 1) ≫
        associativeUnderlying (q X) =
      associativeUnderlying (q Y) ≫ fibreMap (F.1 f) (F.2.1 f).1 (NFin.pt 1) := by
  refine (cancel_mono (underlying (q X)).ι).1 ?_
  simp only [associativeUnderlying, fibreMap, Category.assoc, Subcomplex.lift_ι,
    Subcomplex.lift_ι_assoc]
  rw [underlyingMonoidalFunctor_fst]

/-- The monoidal functor underlying an identity is the identity. -/
theorem underlyingMonoidalFunctor_id : F (𝟙 Y) = 𝟙 _ := by
  apply Limits.pullback.hom_ext
  · rw [underlyingMonoidalFunctor_fst, F.2.2.1, Category.comp_id, Category.id_comp]
  · exact (underlyingMonoidalFunctor_proj F (𝟙 Y)).trans (Category.id_comp _).symm

/-- The monoidal functor underlying a composite is the composite. -/
theorem underlyingMonoidalFunctor_comp (f : X ⟶ Y) (g : Y ⟶ Z) : F (f ≫ g) = F g ≫ F f := by
  apply Limits.pullback.hom_ext
  · rw [underlyingMonoidalFunctor_fst, Category.assoc, underlyingMonoidalFunctor_fst,
      ← Category.assoc, F.2.2.2, ← Category.assoc, underlyingMonoidalFunctor_fst]
  · exact (underlyingMonoidalFunctor_proj F (f ≫ g)).trans
      (((congrArg _ (underlyingMonoidalFunctor_proj F f)).trans
        (underlyingMonoidalFunctor_proj F g)).symm.trans (Category.assoc _ _ _).symm)

end Underlying

/-! ### Pullback of sheaves -/

variable {k : Type u} [CommRing k]

section

variable [Algebra ℚ k]

/-- Monoidal pullback along the identity is the identity. -/
theorem monoidalPullback_id (Y : Prestack k) : monoidalPullback (𝟙 Y) = 𝟙 _ :=
  underlyingMonoidalFunctor_id _

/-- Monoidal pullback along a composite is the composite, in the opposite order. -/
theorem monoidalPullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    monoidalPullback (f ≫ g) = monoidalPullback g ≫ monoidalPullback f :=
  underlyingMonoidalFunctor_comp _ f g

/-- The value of a monoidal pullback at a point is the value at its image. -/
theorem monoidalPullback_evaluation {X Y : Prestack k} (f : X ⟶ Y)
    (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    monoidalPullback f ≫ Limits.pullback.fst _ _ ≫ evaluation X x ≫ (Mod _).ι =
      Limits.pullback.fst _ _ ≫ evaluation Y ((dgPointsMap f).app _ x) ≫ (Mod _).ι := by
  rw [reassoc_of% (monoidalPullback_fst f)]
  exact congrArg (Limits.pullback.fst _ _ ≫ ·) (pullback_evaluation_ι f x)

variable {X Y : Prestack k} (f : X ⟶ Y)

/-- The tensor product of any number of sheaves is pulled back to the tensor product of their
pullbacks. -/
theorem isTensorOf_monoidalPullback {n : ℕ} {M : Fin n → (QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    {T : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌} (h : InfinityCat.IsTensorOf (qcohProj Y) M T) :
    InfinityCat.IsTensorOf (qcohProj X) (fun i => (monoidalPullback.1 f).app _ (M i))
      ((monoidalPullback.1 f).app _ T) :=
  h.map (monoidalPullback.2.1 f)

/-- Along every map of prestacks pullback of sheaves is a monoidal functor. -/
theorem isMonoidalFunctor_monoidalPullback :
    InfinityCat.IsMonoidalFunctor (InfinityCat.associativeMonoidal (qcohProj Y))
      (InfinityCat.associativeMonoidal (qcohProj X)) (monoidalPullback f) :=
  have := quasicategory_dgAlgebra k
  Prestack.isMonoidalFunctor_monoidalPullback (isCoCartesianFamily_moduleFamilyProj k) f

/-- On the underlying infinity-categories, which are those of sheaves, monoidal pullback is
pullback of sheaves. -/
theorem monoidalPullback_underlying :
    InfinityCat.fibreMap (monoidalPullback f) (monoidalPullback_proj f)
          (InfinityCat.NDelta.corolla.{u + 1} 1) ≫ InfinityCat.associativeUnderlying (qcohProj X) =
        InfinityCat.associativeUnderlying (qcohProj Y) ≫ underlyingPullback f ∧
      IsIso (InfinityCat.associativeUnderlying (qcohProj Y)) := by
  refine ⟨(cancel_mono (QCoh X).ι).1 ?_, InfinityCat.isIso_associativeUnderlying _⟩
  simp only [InfinityCat.associativeUnderlying, InfinityCat.fibreMap, underlyingPullback,
    Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  rw [monoidalPullback_fst]

/-- On single sheaves monoidal pullback preserves small colimits. -/
theorem exists_preservesSmallColimits_monoidalPullback :
    ∃ u : (QCoh Y : SSet.{u + 1}) ⟶ QCoh X,
      InfinityCat.fibreMap (monoidalPullback f) (monoidalPullback_proj f)
            (InfinityCat.NDelta.corolla.{u + 1} 1) ≫
          InfinityCat.associativeUnderlying (qcohProj X) =
        InfinityCat.associativeUnderlying (qcohProj Y) ≫ u ∧ PreservesSmallColimits.{u} u :=
  ⟨_, (monoidalPullback_underlying f).1,
    FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback f⟩

/-- The affine prestack of a semifree algebra. -/
noncomputable def affine (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : Prestack k :=
  Spec ((toAnimated k).app _ (algebraVertex R))

/-- The values of the sheaves on `affine R` at the identity point, modules over `R`. -/
noncomputable def valueAtIdentity (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (QCoh (affine R) : SSet.{u + 1}) ⟶ moduleCategory R :=
  underlyingEvaluation _ (Spec.dgIdentityPoint (algebraVertex R))

/-- Between affine prestacks monoidal pullback along a map `φ` of algebras is base change of
modules: on single sheaves it is left adjoint to a functor that restricts scalars along `φ`. -/
theorem exists_isLeftAdjoint_monoidalPullback {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) :
    ∃ (f : affine S ⟶ affine R) (u : (QCoh (affine R) : SSet.{u + 1}) ⟶ QCoh (affine S))
        (G : (QCoh (affine S) : SSet.{u + 1}) ⟶ QCoh (affine R))
        (G₁ : moduleCategory S ⟶ moduleCategory R),
      IsMapOfAlgebraEdge ((algebraEdge φ).map (toAnimated k)) f ∧
        InfinityCat.fibreMap (monoidalPullback f) (monoidalPullback_proj f)
              (InfinityCat.NDelta.corolla.{u + 1} 1) ≫
            InfinityCat.associativeUnderlying (qcohProj _) =
          InfinityCat.associativeUnderlying (qcohProj _) ≫ u ∧
        InfinityCat.IsLeftAdjoint u G ∧ IsRestrictionOfScalars φ G₁ ∧
        InfinityCat.AreNaturallyEquivalent (G ≫ valueAtIdentity R) (valueAtIdentity S ≫ G₁) := by
  obtain ⟨f, hf⟩ := exists_isMapOfAlgebraEdge ((algebraEdge φ).map (toAnimated k))
  obtain ⟨G, G₁, h⟩ := FurtherNotions.PointModules.exists_isLeftAdjoint_pullback_spec hf
  exact ⟨f, _, G, G₁, hf, (monoidalPullback_underlying f).1, h⟩

/-- A single sheaf is a vertex of the monoidal infinity-category of sheaves, and its monoidal
pullback along every map is the pulled back sheaf. -/
theorem exists_vertex (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ a : (InfinityCat.associativeMonoidalTotal (qcohProj Y)) _⦋0⦌,
      (InfinityCat.associativeMonoidal (qcohProj Y)).app _ a = InfinityCat.NDelta.corolla 1 ∧
      ∀ {X : Prestack k} (f : X ⟶ Y),
        (Limits.pullback.fst (qcohProj X) _).app _ ((monoidalPullback f).app _ a) =
          ((underlyingPullback f).app _ F).1 := by
  obtain ⟨a, ha, ha'⟩ := InfinityCat.exists_app_of_isPullback
    (IsPullback.of_hasPullback (qcohProj Y) (InfinityCat.NDelta.cut.{u + 1} 1)) F.1
      (InfinityCat.NDelta.corolla.{u + 1} 1)
      (((InfinityCat.vertex_mem_fibre_iff _ _ F.1).1 F.2).trans InfinityCat.cut_corolla.symm)
  exact ⟨a, ha', fun f => (ConcreteCategory.congr_hom
    (NatTrans.congr_app (monoidalPullback_fst f) (op ⦋0⦌)) a).trans
      (congrArg ((Prestack.pullback f).app (op ⦋0⦌)) ha)⟩

/-- The structure sheaf, a unit for the tensor product, is pulled back to the structure sheaf. -/
theorem monoidalPullback_structureSheaf :
    ∃ O : (InfinityCat.associativeMonoidalTotal (qcohProj Y)) _⦋0⦌,
      (Limits.pullback.fst (qcohProj Y) _).app _ O = (structureSheaf Y).1 ∧
        (Limits.pullback.fst (qcohProj X) _).app _ ((monoidalPullback f).app _ O) =
          (structureSheaf X).1 ∧
        InfinityCat.IsUnitVertex (qcohProj X) (structureSheaf X).1 := by
  obtain ⟨O, -, hO⟩ := exists_vertex (structureSheaf Y)
  refine ⟨O, ?_, (hO f).trans (pullback_structureSheaf f), isUnitVertex_structureSheaf X⟩
  have h := (hO (𝟙 Y)).trans (pullback_structureSheaf (𝟙 Y))
  rwa [monoidalPullback_id] at h

end

/-- The skyscraper at a point `a` of the affine line over a field of characteristic zero: its
monoidal pullback to a point `b` is zero if and only if `b` is another point. -/
theorem exists_isZero_monoidalPullback_iff_ne {K : Type u} [Field K] [CharZero K] (a : K) :
    ∃ F : (InfinityCat.associativeMonoidalTotal
        (qcohProj (affine (polynomialDGAlgebra K 1)))) _⦋0⦌,
      ∀ b : K, ∃ (f : affine (groundSemifree K) ⟶ affine (polynomialDGAlgebra K 1))
          (G : (QCoh (affine (groundSemifree K)) : SSet.{u + 1}) _⦋0⦌),
        IsMapOfAlgebraEdge ((algebraEdge (FurtherNotions.PointModules.lineValue b)).map
          (toAnimated K)) f ∧
        (Limits.pullback.fst (qcohProj _) _).app _ ((monoidalPullback f).app _ F) = G.1 ∧
        (Limits.IsZero (hoObj G) ↔ b ≠ a) := by
  have h b := exists_isMapOfAlgebraEdge
    ((algebraEdge (FurtherNotions.PointModules.lineValue b)).map (toAnimated K))
  obtain ⟨f, hf⟩ := h a
  obtain ⟨F, h₀, h₁⟩ := FurtherNotions.PointModules.exists_isZero_pullback_line hf
  obtain ⟨F', -, hF'⟩ := exists_vertex F
  refine ⟨F', fun b => ?_⟩
  rcases eq_or_ne b a with rfl | hb
  · exact ⟨f, _, hf, hF' f, iff_of_false h₀ fun h => h rfl⟩
  · obtain ⟨g, hg⟩ := h b
    exact ⟨g, _, hg, hF' g, iff_of_true (h₁ b g hg (sub_ne_zero.2 hb).isUnit) hb⟩

/-- Monoidal pullback depends on the map: along two maps of prestacks some sheaf is pulled back to
a nonzero sheaf and to zero, as a skyscraper on the affine line is at its own point and at
another. -/
theorem exists_monoidalPullback_ne (K : Type u) [Field K] [CharZero K] :
    ∃ (X Y : Prestack K) (f g : X ⟶ Y)
      (F : (InfinityCat.associativeMonoidalTotal (qcohProj Y)) _⦋0⦌)
      (G H : (QCoh X : SSet.{u + 1}) _⦋0⦌),
      (Limits.pullback.fst (qcohProj X) _).app _ ((monoidalPullback f).app _ F) = G.1 ∧
        (Limits.pullback.fst (qcohProj X) _).app _ ((monoidalPullback g).app _ F) = H.1 ∧
        ¬ Limits.IsZero (hoObj G) ∧ Limits.IsZero (hoObj H) := by
  obtain ⟨F, hF⟩ := exists_isZero_monoidalPullback_iff_ne (0 : K)
  obtain ⟨f, G, -, hG, h⟩ := hF 0
  obtain ⟨g, H, -, hH, h'⟩ := hF 1
  exact ⟨_, _, f, g, F, G, H, hG, hH, fun h₀ => h.1 h₀ rfl, h'.2 one_ne_zero⟩

variable {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- The map to the path replacement keeps the point of `U`. -/
theorem toPathReplacement_snd :
    fibreProduct.toPathReplacement f g ≫ fibreProduct.snd (𝟙 V) g = fibreProduct.snd f g := by
  ext1
  ext1
  change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫
    Limits.pullback.snd V.obj.hom U.obj.hom = Limits.pullback.fst _ _ ≫ _
  erw [Limits.pullback.lift_fst_assoc, Category.assoc, Limits.pullback.lift_snd]

/-- The map to the path replacement keeps the path. -/
theorem toPathReplacement_homotopy :
    Hom.points (fibreProduct.toPathReplacement f g) ▷ Δ[1] ≫
        InfinityCat.pathFibreProduct.homotopy (𝟙 V : V ⟶ V).hom g.hom =
      InfinityCat.pathFibreProduct.homotopy f.hom g.hom := by
  change Limits.pullback.lift _ _ _ ▷ Δ[1] ≫
    Limits.pullback.snd _ _ ▷ Δ[1] ≫ VerticalPath.ev V.obj.hom = _
  rw [← comp_whiskerRight_assoc]
  exact congrArg (fun t => t ▷ Δ[1] ≫ VerticalPath.ev V.obj.hom)
    (Limits.pullback.lift_snd _ _ _)

/-- The path replacement of `g` is stable under base change: the square over `f` is Cartesian. -/
theorem isPullback_toPathReplacement :
    IsPullback (Hom.points (fibreProduct.toPathReplacement f g)) (Hom.points (fibreProduct.fst f g))
      (Hom.points (pathReplacement.proj g)) (Hom.points f) :=
  InfinityCat.pathFibreProduct.isPullback_mapFirst f.hom g.hom

variable (k) in
/-- **The replacement makes the square strict.**  There are maps and a point of their fibre
product whose two images in the base differ, while the square over the path replacement
commutes at it. -/
theorem exists_strict_not_strict :
    ∃ (X U V : Prestack k) (f : X ⟶ V) (g : U ⟶ V) (z : (fibreProduct f g).points _⦋0⦌),
      (Hom.points (fibreProduct.toPathReplacement f g ≫ pathReplacement.proj g)).app _ z =
          (Hom.points (fibreProduct.fst f g ≫ f)).app _ z ∧
        (Hom.points (fibreProduct.fst f g ≫ f)).app _ z ≠
          (Hom.points (fibreProduct.snd f g ≫ g)).app _ z := by
  let a := animatedAlgebras.ofAlgebra (k := k) k
  let v (b : Bool) : Codiscrete (ULift.{u + 1} Bool) := Codiscrete.mk (ULift.up b)
  let e : (nerve (Codiscrete (ULift.{u + 1} Bool))) _⦋1⦌ :=
    ComposableArrows.mk₁ (X₀ := v false) (X₁ := v true) ⟨⟩
  let x : Over.mk (SSet.const a : Δ[0] ⟶ _) ⟶ (point k).obj :=
    Over.homMk (SSet.const a) (Category.comp_id _)
  let G : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (FurtherTheory.joinedPoints k).points :=
    lift (SSet.const a) (CartesianMonoidalCategory.snd _ _ ≫ yonedaEquiv.symm e)
  have hG : G ≫ (FurtherTheory.joinedPoints k).obj.hom =
      CartesianMonoidalCategory.fst _ _ ≫ SSet.const a :=
    (lift_fst _ _).trans (SSet.comp_const _ _).symm
  have h₀ : ι₀ ≫ G = x.left ≫ (FurtherTheory.joinedPoints.sect k false).hom.left :=
    yonedaEquiv.injective (Prod.ext rfl (ComposableArrows.ext₀ rfl))
  have h₁ : ι₁ ≫ G = x.left ≫ (FurtherTheory.joinedPoints.sect k true).hom.left :=
    yonedaEquiv.injective (Prod.ext rfl (ComposableArrows.ext₀ rfl))
  refine ⟨_, _, _, FurtherTheory.joinedPoints.sect k false, FurtherTheory.joinedPoints.sect k true,
    (InfinityCat.pathFibreProduct.ofPath x x G hG h₀ h₁).left.app _ (yonedaEquiv (𝟙 _)),
    by rw [fibreProduct.toPathReplacement_proj], fun h => ?_⟩
  have h' : v false = v true := congrArg (fun y => nerveEquiv y.2) h
  simp [v] at h'

end DerivedGeometry.Prestack.IntegralTransformSanity
