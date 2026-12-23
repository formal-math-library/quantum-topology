import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.ShapeEvaluation
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.CobordismGeneral.GeneralLinear.BorelRestriction
import Canon.Lemmas.CobordismGeneral.GeneralLinear.ClassifyingOrbits
import Canon.Lemmas.CobordismGeneral.GeneralLinear.FramedTheories
import Canon.Lemmas.CobordismGeneral.GeneralLinear.OrbitRestriction
import Canon.Lemmas.CobordismGeneral.GeneralLinear.Orthonormalisation
import Canon.Lemmas.CobordismGeneral.GeneralLinear.StructureOrbits
import Canon.Lemmas.CobordismGeneral.GeneralLinear.UniversalSpace
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.HigherCat.ExtendedSingularHomotopy
import Canon.Lemmas.HigherCat.PairingReindex
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# The comparison out of the shape of the structures

On the span between the frames and the shape of the structures the comparison map restricts to
the restriction along the frames, since the chosen points do not enter on constant chains at the
point. A semilinear map from the frames to the universal space gives a section of the span. Over
every cartesian space the constant structures of frames are a weak equivalence to all structures
on orbits, so restriction along the section followed by the second leg lifts against all
monomorphisms: the comparison map is a weak homotopy equivalence when restriction along the
frames is one, and the square determines it up to homotopy.

## Main results

* `CobordismGeneral.evalShape_comp_frameShapeSpan`: the square with the restriction along the
  frames.
* `CobordismGeneral.exists_frameShape_orbit`: the constant chains on the frames, on orbits.
* `CobordismGeneral.isWeakEquivalence_frameShape`: the map from the frames to the shape is a
  weak equivalence.
* `CobordismGeneral.isEquivariantWeakEquivalence_frameShapeSpan`: both legs are weak
  equivalences.
* `CobordismGeneral.isWeakEquivalence_evalShape`: the comparison map is a weak equivalence.
* `CobordismGeneral.homotopyClass_eq_evalShape`: it is determined up to homotopy.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Limits

namespace CobordismGeneral

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The constant structures of frames over the point, followed by a pullback, are the constant
structures of frames. -/
theorem frameStructureMap_comp_restrict (U : CartesianSpaceᵒᵖ) :
    extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier) ≫
        ((structurePresheaf n E).map (isInitialPointSpace.to U)).hom =
      extSing.map (frameStructureMap U.unop.carrier) :=
  rfl

/-- **Constant chains on the frames, on orbits**: the singular frames map semilinearly to the
left derived shape of the structures, by their constant chains paired with a map `e` to the
universal space, and the map of orbits is a monomorphism and a weak homotopy equivalence. -/
theorem exists_frameShape_orbit :
    ∃ (e : ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace ⟶
        homotopyFixedPoints.universalSpace
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
      (hq : IsSemilinear (orthogonalToGL n) (borelChain (structurePresheaf n E)
        (extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)) e)),
      Mono (semilinearOrbitMap _ hq) ∧
        HigherCat.IsWeakEquivalence (semilinearOrbitMap _ hq) := by
  obtain ⟨e, he⟩ := exists_isSemilinear_universalSpace (orthogonalToGL n)
    (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (CobordismLow.smulApp_frames_injective E)
  let a : ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E) ⟶
      ((structurePresheaf n E).obj (op (wholeSpace 0))).X :=
    extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)
  have ha : IsSemilinear (orthogonalToGL n) a := isSemilinear_frameStructureMap _
  have hne : ∀ U : CartesianSpaceᵒᵖ, Nonempty U.unop.carrier := fun U => nonempty_carrier U.unop
  have hfree : ∀ (U : CartesianSpaceᵒᵖ) (k : SimplexCategoryᵒᵖ)
      (x : ((structurePresheaf n E).obj U).X.obj k), Function.Injective fun g :
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj k =>
          smulApp _ ((structurePresheaf n E).obj U).X g x := fun U k x =>
    have := hne U
    smulApp_familyStructure_injective k x
  have hom : ∀ U : CartesianSpaceᵒᵖ, Mono (semilinearOrbitMap
      (a ≫ ((structurePresheaf n E).map (isInitialPointSpace.to U)).hom)
      (isSemilinear_comp_hom ha ((structurePresheaf n E).map (isInitialPointSpace.to U)))) :=
    fun U => have := hne U; mono_semilinearOrbitMap_frameStructureMap (U := U.unop.carrier)
  have how : ∀ U : CartesianSpaceᵒᵖ, HigherCat.IsWeakEquivalence (semilinearOrbitMap
      (a ≫ ((structurePresheaf n E).map (isInitialPointSpace.to U)).hom)
      (isSemilinear_comp_hom ha ((structurePresheaf n E).map (isInitialPointSpace.to U)))) :=
    fun U => by
      obtain ⟨u₀⟩ := hne U
      obtain ⟨γ, h₀, h₁⟩ := exists_contraction U.unop u₀
      exact isWeakEquivalence_semilinearOrbitMap_frameStructureMap u₀ γ h₀ h₁
  exact ⟨e, isSemilinear_borelChain ha he,
    mono_semilinearOrbitMap_borelChain isInitialPointSpace ha he hom,
    isWeakEquivalence_semilinearOrbitMap_borelChain isInitialPointSpace ha he hfree hom how⟩

/-- **The singular frames map to the left derived shape of the structures** by a weak homotopy
equivalence: the constant chains on their constant structures, paired with any map to the
universal space. -/
theorem isWeakEquivalence_frameShape
    (e : ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace ⟶
      homotopyFixedPoints.universalSpace
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))) :
    HigherCat.IsWeakEquivalence (borelChain (structurePresheaf n E)
      (extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)) e) := by
  let a : ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E) ⟶
      ((structurePresheaf n E).obj (op (wholeSpace 0))).X :=
    extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)
  have hne : ∀ U : CartesianSpaceᵒᵖ, Nonempty U.unop.carrier := fun U => nonempty_carrier U.unop
  have hm : ∀ U : CartesianSpaceᵒᵖ,
      Mono (a ≫ ((structurePresheaf n E).map (isInitialPointSpace.to U)).hom) := fun U => by
    have := hne U
    rw [show a ≫ ((structurePresheaf n E).map (isInitialPointSpace.to U)).hom =
      extSing.map (frameStructureMap U.unop.carrier) from frameStructureMap_comp_restrict U]
    refine (NatTrans.mono_iff_mono_app _).2 fun k => (mono_iff_injective _).2 fun x y h => ?_
    exact ContinuousMap.ext fun s => injective_frameStructureMap U.unop.carrier
      (congrArg (fun f : C(ExtSimplex k.unop.len, FamilyStructure n E U.unop.carrier) => f s) h)
  have hw : ∀ U : CartesianSpaceᵒᵖ, HigherCat.IsWeakEquivalence
      (a ≫ ((structurePresheaf n E).map (isInitialPointSpace.to U)).hom) := fun U => by
    obtain ⟨u₀⟩ := hne U
    obtain ⟨γ, h₀, h₁⟩ := exists_contraction U.unop u₀
    rw [show a ≫ ((structurePresheaf n E).map (isInitialPointSpace.to U)).hom =
      extSing.map (frameStructureMap U.unop.carrier) from frameStructureMap_comp_restrict U]
    exact extSing.isWeakEquivalence_map (frameStructureHomotopyEquiv u₀ γ h₀ h₁)
  exact isWeakEquivalence_borelChain isInitialPointSpace hm hw

/-- The families of maps of the second leg of the span are those of the frames of the first. -/
theorem shapeTotal_frameShapeSpan (c : SimplexCategoryᵒᵖ)
    (z : (frameShapeSpan n E).1.X.obj c) :
    shapeTotal n E ((frameShapeSpan n E).2.2.hom.app c z) =
      frameTotal (⇑(show C(ExtSimplex c.unop.len, Bundle.OrthonormalFrameB n E) from
        (frameShapeSpan n E).2.1.hom.app c z)) :=
  rfl

/-- **The square with the restriction along the frames.** -/
theorem evalShape_comp_frameShapeSpan (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    PBordStrGamma.evalShape n E C ≫ SSet.Subcomplex.ι _ ≫
        (MonoidalClosed.pre (frameShapeSpan n E).2.2.hom).app
          (symmMonoidalFun (PBordFrGamma n n) C).core =
      PBordStrGamma.evalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
        (MonoidalClosed.pre (frameShapeSpan n E).2.1.hom).app
          (symmMonoidalFun (PBordFrGamma n n) C).core := by
  rw [← CobordismLow.ihomPrecomp_eq_pre, ← CobordismLow.ihomPrecomp_eq_pre]
  ext k T
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext z
  exact symmMonoidalFun.pair_app_eq (PBordFrGamma.shapePairing n E)
    (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
    (fun _ _ f K => PBordFrGamma.shapePairing_app f K)
    (PBordFrGamma.frame (n := n) (d := n) E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
    (frameShapeSpan n E).2.2.hom (frameShapeSpan n E).2.1.hom
    (fun m K d x r => StableStrTuple.postcomp_congr (shapeTotal_frameShapeSpan d r)
      (isFibrewiseIso_shapeTotal _) (isFibrewiseIso_frameTotal _) x)
    C _ z

variable (e : ContinuousMap.yonedaPresheaf extSimplexTop
    (Bundle.orthonormalFrameBundle n E).TotalSpace ⟶
  homotopyFixedPoints.universalSpace
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))

/-- The section of the first leg of the span given by a map to the universal space. -/
noncomputable def spanSection : ContinuousMap.yonedaPresheaf extSimplexTop
    (Bundle.orthonormalFrameBundle n E).TotalSpace ⟶ (frameShapeSpan n E).1.X :=
  lift (𝟙 _) e

/-- It is a section. -/
theorem spanSection_fst : spanSection e ≫ (frameShapeSpan n E).2.1.hom = 𝟙 _ :=
  lift_fst _ _

/-- Followed by the second leg it is the constant chains on the constant structures of the
frames, paired with the map to the universal space. -/
theorem spanSection_snd : spanSection e ≫ (frameShapeSpan n E).2.2.hom =
    borelChain (structurePresheaf n E)
      (extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)) e :=
  rfl

/-- The first leg of the span is a weak equivalence, and so is the second when its composite
with a section is. -/
theorem isEquivariantWeakEquivalence_frameShapeSpan
    (hw : HigherCat.IsWeakEquivalence (borelChain (structurePresheaf n E)
      (extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)) e)) :
    IsEquivariantWeakEquivalence (frameShapeSpan n E).2.1 ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.2 := by
  have hp : HigherCat.IsWeakEquivalence (frameShapeSpan n E).2.1.hom :=
    isWeakEquivalence_fst_universalSpace _
  refine ⟨hp, (hp.of_comp_right ?_).of_comp_left ((spanSection_snd e).symm ▸ hw)⟩
  exact (spanSection_fst e).symm ▸ isWeakEquivalence_id _

/-- A square of restrictions along the legs of a span, restricted along a section of one leg. -/
theorem pre_section_eq {T A B P Q Z Y : SSet.{0}} {f : T ⟶ A} {g : T ⟶ B}
    {ι : A ⟶ (ihom Q).obj Y} {ι' : B ⟶ (ihom P).obj Y} {p : Z ⟶ P} {q : Z ⟶ Q} {q₀ : P ⟶ Q}
    (h : f ≫ ι ≫ (MonoidalClosed.pre q).app Y = g ≫ ι' ≫ (MonoidalClosed.pre p).app Y)
    {s : P ⟶ Z} (hp : s ≫ p = 𝟙 P) (hq : s ≫ q = q₀) :
    f ≫ ι ≫ (MonoidalClosed.pre q₀).app Y = g ≫ ι' := by
  rw [← hq, MonoidalClosed.pre_map, NatTrans.comp_app, reassoc_of% h, ← NatTrans.comp_app,
    ← MonoidalClosed.pre_map, hp, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]

/-- Restriction along the constant chains on the frames lifts against all monomorphisms, when
their map of orbits is a monomorphism and a weak equivalence. -/
theorem hasLiftingProperty_restrictAlong_borelChain
    (hq : IsSemilinear (orthogonalToGL n) (borelChain (structurePresheaf n E)
      (extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)) e))
    [Mono (semilinearOrbitMap _ hq)]
    (horb : HigherCat.IsWeakEquivalence (semilinearOrbitMap _ hq))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    {A B : SSet.{0}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i (restrictAlong _ hq (isSemilinear_symmMonoidalFun_core C)) := by
  let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)
  have := kanComplex_symmMonoidalFun_core (PBordFrGamma n n) hC
  have := kanComplex_orbit_universalSpace G
  let v : ((borelHomotopyColimit CartesianSpaceᵒᵖ G).obj (structurePresheaf n E)).X ⟶
    homotopyFixedPoints.universalSpace G := snd _ _
  have : IsModHom G v := (isModHom_iff_smulApp G _ _ v).2 fun _ _ _ => rfl
  exact hasLiftingProperty_restrictAlong (isSemilinear_symmMonoidalFun_core C) _ hq
    (fun _ p => smulApp_universalSpace_injective G p) v horb i

/-- A map to the equivariant maps out of the shape that has the square with the restriction
along the frames restricts to it along the constant chains on the frames. -/
theorem comp_restrictAlong_borelChain
    (hq : IsSemilinear (orthogonalToGL n) (borelChain (structurePresheaf n E)
      (extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)) e))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (g : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶
      ((equivariantHom
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          ((borelHomotopyColimit CartesianSpaceᵒᵖ
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
                (structurePresheaf n E)).X
          (symmMonoidalFun (PBordFrGamma n n) C).core : SSet.Subcomplex _) : SSet.{0}))
    (h : g ≫ SSet.Subcomplex.ι _ ≫ (MonoidalClosed.pre (frameShapeSpan n E).2.2.hom).app
          (symmMonoidalFun (PBordFrGamma n n) C).core =
        PBordStrGamma.evalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (frameShapeSpan n E).2.1.hom).app
            (symmMonoidalFun (PBordFrGamma n n) C).core) :
    g ≫ restrictAlong _ hq (isSemilinear_symmMonoidalFun_core C) =
      PBordStrGamma.evalFrames n E C := by
  apply (cancel_mono (equivariantHom
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (symmMonoidalFun (PBordFrGamma n n) C).core).ι).1
  refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (restrictAlong_ι _ _ hq)).trans ?_)
  exact pre_section_eq h (spanSection_fst e) (spanSection_snd e)

/-- **The comparison map is a weak homotopy equivalence** when restriction along the frames is
one and the constant chains on the frames are, on orbits, a monomorphism and a weak
equivalence. -/
theorem isWeakEquivalence_evalShape
    (hq : IsSemilinear (orthogonalToGL n) (borelChain (structurePresheaf n E)
      (extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier)) e))
    [Mono (semilinearOrbitMap _ hq)]
    (horb : HigherCat.IsWeakEquivalence (semilinearOrbitMap _ hq))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hfr : HigherCat.IsWeakEquivalence (PBordStrGamma.evalFrames n E C)) :
    HigherCat.IsWeakEquivalence (PBordStrGamma.evalShape n E C) := by
  have hr : HigherCat.IsWeakEquivalence
      (restrictAlong _ hq (isSemilinear_symmMonoidalFun_core C)) :=
    CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
      hasLiftingProperty_restrictAlong_borelChain e hq horb C hC i
  exact hr.of_comp_right ((comp_restrictAlong_borelChain e hq C _
    (evalShape_comp_frameShapeSpan C)).symm ▸ hfr)

omit e in
/-- **The comparison map is determined up to homotopy** by the square with the restriction
along the frames. -/
theorem homotopyClass_eq_evalShape
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (g : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶
      ((equivariantHom
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          ((borelHomotopyColimit CartesianSpaceᵒᵖ
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
                (structurePresheaf n E)).X
          (symmMonoidalFun (PBordFrGamma n n) C).core : SSet.Subcomplex _) : SSet.{0}))
    (h : g ≫ SSet.Subcomplex.ι _ ≫ (MonoidalClosed.pre (frameShapeSpan n E).2.2.hom).app
          (symmMonoidalFun (PBordFrGamma n n) C).core =
        PBordStrGamma.evalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (frameShapeSpan n E).2.1.hom).app
            (symmMonoidalFun (PBordFrGamma n n) C).core) :
    HomotopyClass.mk g = HomotopyClass.mk (PBordStrGamma.evalShape n E C) := by
  obtain ⟨e, hq, hm, horb⟩ := exists_frameShape_orbit (n := n) (E := E)
  obtain ⟨s, -, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary
    (restrictAlong _ hq (isSemilinear_symmMonoidalFun_core C))
    fun k => hasLiftingProperty_restrictAlong_borelChain e hq horb C hC _
  have key : ∀ f : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶ _,
      HomotopyClass.mk f =
      HomotopyClass.mk ((f ≫ restrictAlong _ hq (isSemilinear_symmMonoidalFun_core C)) ≫ s) :=
    fun f => ((HomotopyClass.mk_comp_congr_right f (HomotopyClass.mk_eq_of_homotopy H)).trans
      (congrArg HomotopyClass.mk (Category.comp_id f))).symm.trans
      (congrArg HomotopyClass.mk (Category.assoc f _ _).symm)
  exact (key g).trans ((congrArg (fun f => HomotopyClass.mk (f ≫ s))
    ((comp_restrictAlong_borelChain e hq C g h).trans
      (comp_restrictAlong_borelChain e hq C _ (evalShape_comp_frameShapeSpan C)).symm)).trans
    (key _).symm)

end CobordismGeneral
