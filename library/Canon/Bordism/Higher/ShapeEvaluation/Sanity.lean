import Canon.Bordism.Higher.FrameEvaluation.Sanity
import Canon.Bordism.Higher.ShapeEvaluation
import Canon.HigherCat.InvertibleTheories
import Canon.Lemmas.CobordismGeneral.GeneralLinear.ShapeComparison
import Canon.Lemmas.FurtherTheory.ShapeChoice
import Canon.Lemmas.Topology.BundleMapInducing

/-!
# Tests for the comparison map out of the shape of the structures and for its span

* On the chain of identities at any cartesian space with the constant structures of a family of
  frames the comparison map is the restriction along the frames, whatever the simplex of the
  universal space; evaluated at the point, it is the value at the point with the structure of the
  frame. It commutes with the general linear group, so its values at constant structures given by
  any linear frames are translates of these.
* The identity field theory has different values at different frames and over different points, so
  the map is not constant; on the Möbius line its values are self-dual.
* In the framed case, for the trivial bundle over a point, its value at the standard frame is the
  field theory itself, and it is a weak equivalence if the target is symmetric monoidal complete.
* It is natural in the structures: restricting field theories along a map of bundles amounts to
  following the structures with it. A frame is a map from the trivial bundle over a point, and the
  value at a frame is the restriction along it. The map is also natural in the target.
* On the span the map is the restriction along the frames, and for a symmetric monoidal complete
  target it is an equivalence exactly when that restriction is, and is determined up to homotopy.
* The choice of points in the chains is harmless: every other choice gives a homotopic map.
* Both legs of the span are weak equivalences, and the first together with the coordinate in
  the universal space is bijective. The second leg keeps that coordinate, takes the value of the
  combination of the vectors of the frame at every point of the trivial family over `ℝ^0`, and
  is injective.
-/

namespace HigherBord

namespace ShapeEvaluationSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Bundle
open HigherCat CobordismGeneral

section General

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

variable (n E) in
/-- The simplex of the shape at the constant chain on a cartesian space `U` with the constant
structures of a family of frames and a simplex of the universal space. -/
noncomputable def constFrames (U : CartesianSpace) {c : SimplexCategoryᵒᵖ}
    (β : C(ExtSimplex c.unop.len, OrthonormalFrameB n E))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj c) :
    ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj c :=
  ((ofObj (structurePresheaf n E ⋙ Mod.forget _) (op U)).app c
    ((extSing.map (frameStructureMap (n := n) (E := E) U.carrier)).app c β), e)

/-- On constant chains with the constant structures of frames, at every cartesian space, the
comparison map is the restriction along the frames. -/
theorem evalShape_constFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {k c : SimplexCategoryᵒᵖ} (θ : k ⟶ c) (U : CartesianSpace)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k)
    (β : C(ExtSimplex c.unop.len, OrthonormalFrameB n E))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj c) :
    ((PBordStrGamma.evalShape n E C).app k T).1.app c θ (constFrames n E U β e) =
      ((PBordStrGamma.evalFrames n E C).app k T).1.app c θ β := by
  let q : ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E) ⊗
      homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)) ⟶
      ((borelHomotopyColimit CartesianSpaceᵒᵖ
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
            (structurePresheaf n E)).X :=
    lift (fst _ _ ≫ extSing.map (frameStructureMap (n := n) (E := E) U.carrier) ≫
      ofObj (structurePresheaf n E ⋙ Mod.forget _) (op U)) (snd _ _)
  exact symmMonoidalFun.pair_app_eq (PBordFrGamma.shapePairing n E)
    (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
    (fun _ _ f K => PBordFrGamma.shapePairing_app f K)
    (PBordFrGamma.frame (n := n) (d := n) E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
    q (fst _ _)
    (fun m K d x r => StableStrTuple.postcomp_congr
      (rfl : shapeTotal n E (q.app d r) =
        frameTotal (⇑(show C(ExtSimplex d.unop.len, OrthonormalFrameB n E) from r.1)))
      (isFibrewiseIso_shapeTotal _) (isFibrewiseIso_frameTotal _) x)
    C ((symmMonoidalFun _ C).core.map θ T) (β, e)

/-- At a constant frame and every cartesian space, evaluated at the point, the comparison map
gives the value of the field theory at the point with the structure of the frame. -/
theorem evalPoint_evalShape (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (U : CartesianSpace)
    (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj k) :
    (PBordFrGamma.evalPoint n C).app k
        (((PBordStrGamma.evalShape n E C).app k T).1.app k (𝟙 k)
          ((ofObj (structurePresheaf n E ⋙ Mod.forget _) (op U)).app k
            ((extSing.map (frameStructureMap (n := n) (E := E) U.carrier)).app k
              (ContinuousMap.const _ (TotalSpace.mk x b))), e)) =
      (PBordStrGamma.evalPoint x b C).app k T :=
  (congrArg ((PBordFrGamma.evalPoint n C).app k) (evalShape_constFrames C (𝟙 k) U T _ e)).trans
    (FrameEvaluationSanity.evalPoint_evalFrames C x b k T)

variable (n E) in
/-- The family of framed field theories that the comparison map gives to a simplex `T` of field
theories at the constant structures of a family `β` of frames on a cartesian space. -/
noncomputable abbrev frameValue (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (U : CartesianSpace)
    {k : SimplexCategoryᵒᵖ}
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k)
    (β : C(ExtSimplex k.unop.len, OrthonormalFrameB n E))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj k) :
    (symmMonoidalFun (PBordFrGamma n n) C).core.obj k :=
  ((PBordStrGamma.evalShape n E C).app k T).1.app k (𝟙 k) (constFrames n E U β e)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The comparison map commutes with every simplex of the general linear group: at the translate
of constant frames, a family of linear frames, its value is the translate of its value at the
frames. -/
theorem evalShape_smul_constFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (U : CartesianSpace) {k : SimplexCategoryᵒᵖ}
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj k)
    (β : C(ExtSimplex k.unop.len, OrthonormalFrameB n E))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj k) :
    ((PBordStrGamma.evalShape n E C).app k T).1.app k (𝟙 k)
        (smulApp _ _ γ (constFrames n E U β e)) = smulApp _ _ γ (frameValue n E C U T β e) :=
  ((PBordStrGamma.evalShape n E C).app k T).2 k (𝟙 k) γ _

/-- The identity field theory tells the frames of a fibre apart through the comparison map. -/
theorem evalShape_id_injective (U : CartesianSpace) (x : X)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (op ⦋0⦌)) :
    Function.Injective fun b : OrthonormalBasis (Fin n) ℝ (E x) =>
      frameValue n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) U
        (symmMonoidalFun.ofNatTrans (𝟙 _)) (ContinuousMap.const _ (TotalSpace.mk x b)) e :=
  fun _ _ h => FrameEvaluationSanity.evalFrames_id_injective x
    ((evalShape_constFrames _ _ U _ _ e).symm.trans (h.trans (evalShape_constFrames _ _ U _ _ e)))

/-- The identity field theory tells the frames over different points apart. -/
theorem evalShape_id_ne_of_ne (U : CartesianSpace) {x y : X} (hxy : x ≠ y)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) (b' : OrthonormalBasis (Fin n) ℝ (E y))
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (op ⦋0⦌)) :
    frameValue n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) U
        (symmMonoidalFun.ofNatTrans (𝟙 _)) (ContinuousMap.const _ (TotalSpace.mk x b)) e ≠
      frameValue n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) U
        (symmMonoidalFun.ofNatTrans (𝟙 _)) (ContinuousMap.const _ (TotalSpace.mk y b')) e :=
  fun h => FrameEvaluationSanity.evalFrames_id_ne_of_ne hxy b b'
    ((evalShape_constFrames _ _ U _ _ e).symm.trans (h.trans (evalShape_constFrames _ _ U _ _ e)))

variable (n E) in
/-- The space of field theories on bordisms with an `(X, E)`-structure. -/
noncomputable abbrev theories (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : SSet.{0} :=
  (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core

variable (n E) in
/-- The space of equivariant maps from the shape of the structures to the framed field theories. -/
noncomputable abbrev shapeMaps (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : SSet.{0} :=
  (equivariantHom
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
    ((borelHomotopyColimit CartesianSpaceᵒᵖ
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
        (structurePresheaf n E)).X
    (symmMonoidalFun (PBordFrGamma n n) C).core : SSet.Subcomplex _)

variable (n E) in
/-- An equivariant map from the shape, read on the apex of the span along its second leg. -/
noncomputable def alongStructures (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    shapeMaps n E C ⟶
      (ihom (frameShapeSpan n E).1.X).obj (symmMonoidalFun (PBordFrGamma n n) C).core :=
  SSet.Subcomplex.ι _ ≫ (MonoidalClosed.pre (frameShapeSpan n E).2.2.hom).app _

variable (n E) in
/-- The restriction of field theories along the frames, read on the apex of the span along its
first leg. -/
noncomputable def alongFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    theories n E C ⟶
      (ihom (frameShapeSpan n E).1.X).obj (symmMonoidalFun (PBordFrGamma n n) C).core :=
  PBordStrGamma.evalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
    (MonoidalClosed.pre (frameShapeSpan n E).2.1.hom).app _

/-- **Lurie's form is recovered**: read on the span, the comparison map is the restriction along
the frames. -/
theorem evalShape_frameShapeSpan (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    PBordStrGamma.evalShape n E C ≫ alongStructures n E C = alongFrames n E C :=
  evalShape_comp_frameShapeSpan C

/-- For a symmetric monoidal complete target, every map with that property is homotopic to the
comparison map: no choice that keeps it can change the map up to homotopy. -/
theorem evalShape_unique (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hC : IsSymmetricMonoidalComplete C) (g : theories n E C ⟶ shapeMaps n E C)
    (h : g ≫ alongStructures n E C = alongFrames n E C) :
    HomotopyClass.mk g = HomotopyClass.mk (PBordStrGamma.evalShape n E C) :=
  homotopyClass_eq_evalShape C hC g h

/-- **Proposition 4.1.28 and Lurie's theorem for these structures are the same claim**: for a
symmetric monoidal complete target the comparison map is a weak equivalence exactly when the
restriction to the orthonormal frames is one. -/
theorem evalShape_isWeakEquivalence_iff (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence (PBordStrGamma.evalShape n E C) ↔
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) := by
  obtain ⟨e, hq, hm, horb⟩ := exists_frameShape_orbit (n := n) (E := E)
  refine ⟨fun h => ?_, fun h => isWeakEquivalence_evalShape e hq horb C hC h⟩
  exact comp_restrictAlong_borelChain e hq C _ (evalShape_comp_frameShapeSpan C) ▸
    h.comp (CobordismLow.isWeakEquivalence_of_rlp fun i _ =>
      hasLiftingProperty_restrictAlong_borelChain e hq horb C hC i)

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The general linear group acts freely on the shape, so that its equivariant maps are the
homotopy fixed points. -/
theorem shape_free {k : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj k)
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj k)
    (h : smulApp _ _ g z = z) : g = oneApp _ k :=
  universalSpace_free _ g z.2 (congrArg Prod.snd h)

/-- The first leg of the span forgets a weakly contractible factor: it is a weak equivalence. -/
theorem frameShapeSpan_fst_isWeakEquivalence :
    IsWeakEquivalence (frameShapeSpan n E).2.1.hom :=
  isWeakEquivalence_fst_universalSpace _

/-- The second leg of the span is a weak equivalence as well: the shape of the structures is
weakly equivalent to the frames. -/
theorem frameShapeSpan_snd_isWeakEquivalence :
    IsWeakEquivalence (frameShapeSpan n E).2.2.hom := by
  obtain ⟨e, -, -, -⟩ := exists_frameShape_orbit (n := n) (E := E)
  exact (isEquivariantWeakEquivalence_frameShapeSpan e (isWeakEquivalence_frameShape e)).2

/-- A simplex of the apex is a family of frames with a simplex of the universal space, read off
by the two legs. -/
theorem frameShapeSpan_legs_bijective (c : SimplexCategoryᵒᵖ) :
    Function.Bijective fun z : (frameShapeSpan n E).1.X.obj c =>
      (((frameShapeSpan n E).2.1.hom.app c z :
          (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace).obj c),
        ((frameShapeSpan n E).2.2.hom.app c z).2) :=
  ⟨fun _ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h), fun w => ⟨w, rfl⟩⟩

/-- On the second leg the structure, at every parameter, point of the trivial family over
`ℝ^0` and tangent vector, is the combination of the vectors of the frame with the coordinates
of the tangent vector. -/
theorem frameShapeSpan_snd_value (c : SimplexCategoryᵒᵖ) (z : (frameShapeSpan n E).1.X.obj c)
    (s : ExtSimplex c.unop.len) (v w : EuclideanSpace ℝ (Fin n))
    (u : (wholeSpace 0).carrier) :
    ((show C(ExtSimplex c.unop.len, FamilyStructure n E (wholeSpace 0).carrier) from
        ((((frameShapeSpan n E).2.2.hom.app c z).1 : ComposableArrows _ _).obj 0).2)
          s).toContinuousMap ((v, u), w) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
        ((show C(ExtSimplex c.unop.len, OrthonormalFrameB n E) from
          (frameShapeSpan n E).2.1.hom.app c z) s).proj
        (∑ i, w i • ((show C(ExtSimplex c.unop.len, OrthonormalFrameB n E) from
          (frameShapeSpan n E).2.1.hom.app c z) s).basis i) :=
  frameStructure_toContinuousMap_apply _ ((v, u), w)

/-- The second leg is injective. -/
theorem frameShapeSpan_snd_injective (c : SimplexCategoryᵒᵖ) :
    Function.Injective ((frameShapeSpan n E).2.2.hom.app c) := by
  intro z z' h
  have : Nonempty (wholeSpace 0).carrier := ⟨pointSpaceOrigin⟩
  refine (frameShapeSpan_legs_bijective c).1 ?_
  refine Prod.ext ?_ (congrArg (fun a : ((borelHomotopyColimit CartesianSpaceᵒᵖ
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
    (structurePresheaf n E)).X.obj c => a.2) h)
  refine ContinuousMap.ext fun s => injective_frameStructureMap (E := E) (wholeSpace 0).carrier ?_
  let d := fun a : ((borelHomotopyColimit CartesianSpaceᵒᵖ
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
        (structurePresheaf n E)).X.obj c =>
    (a.1 : ComposableArrows _ _).obj 0
  exact congrArg (fun f : C(ExtSimplex c.unop.len,
      FamilyStructure n E (wholeSpace 0).carrier) => f s)
    (eq_of_heq (Sigma.ext_iff.1 (congrArg d h)).2)

end General

/-- For the trivial bundle over a point, whose theories are the framed ones, the value of the
comparison map at the standard frame is the field theory itself. -/
theorem evalShape_standardFrame (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (U : CartesianSpace) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (PBordFrGamma n n) C).core.obj k)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj k) :
    frameValue n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C U T
      (ContinuousMap.const _ (standardFrame n)) e = T :=
  (evalShape_constFrames C (𝟙 k) U T _ e).trans
    (FrameEvaluationSanity.evalFrames_app_standardFrame n C k T)

/-- Hence in that case the comparison map is injective in every dimension. -/
theorem evalShape_injective (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : SimplexCategoryᵒᵖ) :
    Function.Injective
      ((PBordStrGamma.evalShape n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C).app k) :=
  fun T T' h => (evalShape_standardFrame n C (wholeSpace 0) k T (fun _ => oneApp _ k)).symm.trans
    ((congrArg (fun a => a.1.app k (𝟙 k) (constFrames n _ (wholeSpace 0)
      (ContinuousMap.const _ (standardFrame n)) (fun _ => oneApp _ k))) h).trans
      (evalShape_standardFrame n C (wholeSpace 0) k T' (fun _ => oneApp _ k)))

/-- **The framed case of the equivalence**: for the trivial bundle over a point and a symmetric
monoidal complete target the comparison map is a weak equivalence. -/
theorem evalShape_isWeakEquivalence_framed (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence
      (PBordStrGamma.evalShape n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C) :=
  (evalShape_isWeakEquivalence_iff C hC).2 (@isWeakEquivalence_of_isIso _ _ _
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun k =>
      (isIso_iff_bijective _).2 (FrameEvaluationSanity.evalFrames_bijective n C k)))

section Maps

variable {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The comparison map for a type of structure, read as a family of framed field theories. -/
noncomputable abbrev toFamilies (ξ : TangentialType n) :=
  PBordStrGamma.evalShape n ξ.bundle.E C ≫ SSet.Subcomplex.ι _

/-- **The comparison map is natural in the structures**: restricting field theories along a map
`φ` of bundles amounts to following the structures with `φ`. -/
theorem evalShape_naturality {ξ η : TangentialType n} (φ : ξ ⟶ η) :
    (symmMonoidalFun.precomp ((TangentialType.bordisms n).map φ) C).app _ ≫ toFamilies C ξ =
      toFamilies C η ≫ (MonoidalClosed.pre ((borelHomotopyColimit CartesianSpaceᵒᵖ _).map
          ((TangentialType.structures n).map φ)).hom).app _ :=
  curry_shapePairing_naturality φ C

/-- **The comparison map is natural in the target**: a map `f` of targets may be composed with the
field theories or with the framed field theories that they restrict to. -/
theorem evalShape_naturality_target {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (f : C ⟶ C')
    (ξ : TangentialType n) :
    (FurtherTheory.theorySpace _).map f ≫ toFamilies C' ξ =
      toFamilies C ξ ≫ (ihom _).map ((FurtherTheory.theorySpace (PBordFrGamma n n)).map f) :=
  rfl

/-- **The choice of points in the chains is harmless**: reading the structures at any other points
of the chains that are compatible gives a homotopic map, for every target. -/
theorem evalShape_choice (v : FurtherTheory.ChainPoint (𝟙_ SSet.{0})) (ξ : TangentialType n) :
    HomotopyClass.mk ((ρ_ _).inv ≫ v.eval ξ.bundle.E C) =
      HomotopyClass.mk (PBordStrGamma.evalShape n ξ.bundle.E C) :=
  v.mk_rightUnitor_inv_eval C

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The map to `E` from the trivial bundle over a point that is given by a frame of a fibre. -/
noncomputable def ofFrame (b : OrthonormalFrameB n E) :
    (⟨PUnit, ⟨Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))⟩⟩ : TangentialType n) ⟶ ⟨X, ⟨E⟩⟩ :=
  ⟨⟨.const _ b.proj, fun _ => b.basis.repr.symm.toLinearEquiv⟩,
    (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin n)) E b.proj).comp
      (b.basis.repr.symm.continuous.comp (continuous_snd.comp
        (Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous))⟩

/-- **Lurie's description of the equivalence**: at a frame the comparison map restricts a field
theory to the framed bordisms, with the structure that the frame gives to them. -/
theorem evalShape_const_frame [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (U : CartesianSpace) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k)
    (b : OrthonormalFrameB n E)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj k) :
    frameValue n E C U T (ContinuousMap.const _ b) e = ((symmMonoidalFun.precomp
      ((TangentialType.bordisms n).map (ofFrame b)) C).app _).app k T := by
  refine Eq.trans ?_ (evalShape_standardFrame n C U k _ e)
  exact (congrArg (fun f => (f.app k T).app k (𝟙 k) (constFrames n _ U
    (ContinuousMap.const _ (standardFrame n)) e)) (evalShape_naturality C (ofFrame b))).symm

end Maps

/-- The value at the point of the framed field theory that the comparison map gives to a field
theory `Z` on the Möbius line, with values in a group, at a frame `p` and a cartesian space. -/
noncomputable def mobiusValue {A : Type} [AddCommGroup A]
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) MobiusLine 1 1)
      ((gammaConst 1).obj (AddCommMonCat.of A))).Obj) (p : OrthonormalFrameB 1 MobiusLine)
    (U : CartesianSpace) (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf
      extSimplexTop (Matrix.GeneralLinearGroup (Fin 1) ℝ))).obj (op ⦋0⦌)) : A :=
  gammaConst.toElement ((PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of A))).app
    (op ⦋0⦌) (((PBordStrGamma.evalShape 1 MobiusLine
      ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
        (constFrames 1 MobiusLine U (ContinuousMap.const _ p) e)))

/-- On the Möbius line, with values in a group, the comparison map takes at every frame and
every cartesian space a value at the point that is its own inverse. -/
theorem evalShape_mobius_self_dual {A : Type} [AddCommGroup A]
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) MobiusLine 1 1)
      ((gammaConst 1).obj (AddCommMonCat.of A))).Obj) (p : OrthonormalFrameB 1 MobiusLine)
    (U : CartesianSpace) (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf
      extSimplexTop (Matrix.GeneralLinearGroup (Fin 1) ℝ))).obj (op ⦋0⦌)) :
    mobiusValue Z p U e = -mobiusValue Z p U e := by
  unfold mobiusValue
  rw [evalShape_constFrames _ _ U Z (ContinuousMap.const _ p) e]
  exact FrameEvaluationSanity.evalFrames_mobius_self_dual Z p

end ShapeEvaluationSanity

end HigherBord
