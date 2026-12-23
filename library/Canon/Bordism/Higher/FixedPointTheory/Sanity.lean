import Canon.Bordism.Higher.FixedPointTheory
import Canon.Bordism.Higher.PointEvaluation.Sanity
import Canon.Lemmas.Bordism.Higher.CharacterFixedPoint
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.HigherCat.AffineFixedPoint
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.FixedPointMapHomotopy
import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.HigherCat.TranslationFixedPoint
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Topology.ClassifyingReduction.Sanity

/-!
# Tests for the map from field theories to homotopy fixed points

* The equivariant map of a field theory `Z` is the restriction of `Z` along the frames in the
  image of `φ`: the framed field theory that it assigns to a point `q` of the principal bundle
  takes on a framed bordism the value of `Z` on that bordism with the structure of the frame
  `φ q`, and at the point the value of `Z` at the point with that structure. For the identity
  field theory of the bordisms with an `(X, E)`-structure this value is the point with the
  structure of that frame, so the framed field theories of the identity field theory at two
  points of `Q` differ when their frames differ.
* The framed field theory at `g • q` is the one at `q` moved by `g`, which acts through `χ`:
  on a framed bordism it takes the value of `Z` with the structure of the frame `χ g • φ q`.
* The equivariant map factors through the maps from all frames of `E` that are equivariant
  for the orthogonal group, as in the cobordism hypothesis for `(X, E)`-manifolds, followed
  by the restriction along `φ`.
* The total space `Q` is path connected, so the framed field theories of `Z` at two points
  of `Q` lie in one path component, and so do the values of `Z` at the point with the
  structures of their frames.
* The target is the space of homotopy fixed points, `Q` being `EG`. In the other model, with
  the universal space of `G` for `EG`: an equivariant map `u` from the universal space to `Q`
  exists, any two are joined by an edge, and restriction along `u` is a weak equivalence from
  the equivariant maps from `Q` to the homotopy fixed points. So the map is a weak equivalence
  exactly when its composite with this restriction is one, and these composites for two choices
  of `u` are homotopic.
* This composite sends a field theory `Z` to a homotopy fixed point whose underlying framed
  field theory is the framed field theory of `Z` at the point of `Q` underlying `u`, so its
  value at the point is the value of `Z` at the point with the structure of that frame; on
  simplices of field theories of every dimension it restricts along the simplices of frames
  `φ (u e)`, parameter by parameter. It depends up to paths on the path component of `Z` only,
  and the value at the point lies in the path component of the value of `Z` at the point with
  the structure of the frame of any point of `Q`.
* For the trivial group, with the point, the trivial bundle and its standard frame as
  classifying pair, the bordisms with the structure are the framed bordisms; the equivariant
  maps from the point are the framed field theories, the homotopy fixed point of a framed
  field theory is the constant map at it from the universal space, and the map, in either
  model, is an isomorphism, the underlying framed field theory being its inverse: the cobordism
  hypothesis for the trivial group is the framed one.
* The equivariant maps of the two constant framed field theories with values in the truth
  values lie in two path components, and so do their homotopy fixed points. With values in the
  interval `Δ[1]` the constant theories at the two ends differ, and their homotopy fixed points
  lie in one path component.
* Being a field theory of a homotopy fixed point does not depend on `u`; every field theory is
  one of a homotopy fixed point unique up to paths, and has its framed field theory in the path
  component of the underlying one. For the trivial group this is lying in one path component
  with the underlying framed field theory: it fails for the two constant theories with values in
  the truth values, and holds in both directions between the two different ones at the ends of
  the interval.
* The homotopy fixed points are compared, not only their underlying framed field theories. With
  values in the nerve of a discrete group every continuous homomorphism to this group gives a
  homotopy fixed point with the constant framed field theory as its underlying one, and the
  constant field theory is one of the trivial homomorphism only; the integers, with the circle,
  have another one.
* For the translations of the line by the integers, acting through the rotations of the
  plane by integer angles, with the circle, its trivial plane bundle and the line as
  classifying pair, the framed field theory that the identity field theory gives at the point
  `t` of the line takes at the point the value the point over the class of `t` with the
  standard frame rotated by the angle `t`; at `0` and `1` the framed field theories differ.
  The line has a homotopy fixed point with any given underlying point, and all homotopy fixed
  points of the integers on the line lie in one path component: the homotopy fixed points of
  a field theory formed with two of them can differ but lie in one path component.
-/

namespace HigherBord

namespace FixedPointTheorySanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

section Theory

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- The framed field theory that the equivariant map of a field theory `Z` assigns to the
point `q` of the principal bundle. -/
noncomputable abbrev framedTheory
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q : Q) :
    (symmMonoidalFun (PBordFrGamma n n) A).core _⦋0⦌ :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
    (ContinuousMap.const _ q)

/-- The homotopy fixed points of `G`, which acts through `χ`, on the space of framed field
theories with values in `A`. -/
abbrev FixedPoint (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : Type :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
    (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌

/-- The framed field theory underlying a homotopy fixed point. -/
noncomputable abbrev underlying (h : FixedPoint χ A) :
    (symmMonoidalFun (PBordFrGamma n n) A).core _⦋0⦌ :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h

/-- The homotopy fixed point of the field theory `Z` on bordisms with the structure, in the
model of the homotopy fixed points with the universal space for `EG`: the composite of the value
at `Z` of the map with the equivariant map `u` from the universal space to `Q`. -/
noncomputable abbrev fixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    FixedPoint χ A :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  (homotopyFixedPoints.precomp u).app (op ⦋0⦌)
    ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z)

/-- The point of `Q` underlying a homotopy fixed point of `G` on `Q`. -/
noncomputable abbrev basePoint
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) : Q :=
  extSing.vertexEquiv Q ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u)

/-- The restriction of the field theories on bordisms with an `(X, E)`-structure along all
frames of `E`, as a map to the simplicial set of maps from the frames to the framed field
theories; its simplices are equivariant for the orthogonal group. -/
noncomputable abbrev framesMap (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core ⟶
      (ihom (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E))).obj
        (symmMonoidalFun (PBordFrGamma n n) A).core :=
  equivariantHom.curry
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (PBordStrGamma.restrictFramesMap E A) (PBordStrGamma.restrictFramesMap_smulApp E A) ≫
    (equivariantHom
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E))
      (symmMonoidalFun (PBordFrGamma n n) A).core).ι

/-- The map of the homotopy fixed point of a field theory `Z` formed with `u` is the composite
of the map `u` with the equivariant map of `Z`. -/
theorem fixedPoint_val
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    (fixedPoint hφ u Z).1 =
      u.1.comp ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z).1 := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  exact (congrArg Subtype.val (homotopyFixedPoints.precomp_app_zero u _)).trans
    (homotopyFixedPoints.map_app_zero_val _ u)

/-- The equivariant map of a field theory `Z` is the map from the singular simplices of `Q`
that restricts `Z` along the frames in the image of `φ`. -/
theorem app_val_eq
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z).1 =
      Functor.HomObj.ofNatTrans
        (extSing.map ⟨φ, hφ.2.2.1⟩ ≫ PBordStrGamma.restrictFrames Z) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  exact equivariantHom.curry_app_vertex _ _ _ Z

/-- The framed field theory at the point `q` is the restriction of the field theory along
the frame `φ q`. -/
theorem framedTheory_eq
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q : Q) :
    framedTheory hφ Z q =
      (PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ (φ q)) := by
  have e0 : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  change (PBordStrGamma.restrictFramesMap E A).app (op ⦋0⦌)
      ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map (𝟙 _) Z,
        _) = (PBordStrGamma.restrictFramesMap E A).app (op ⦋0⦌)
      ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map
        (⦋0⦌.const ⦋0⦌ 0).op Z, _)
  rw [e0]
  rfl

/-- The value on a framed bordism `x` of the framed field theory at the point `q` is the
value of the field theory on `x` with the structure of the frame `φ q`: the bordism is sent
to the point `pr q` and its framing is followed by the isometry of the frame. -/
theorem evalAt_framedTheory
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q : Q)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt A K x).app (op ⦋0⦌) (framedTheory hφ Z q) =
      (symmMonoidalFun.evalAt A K
        (StableStrTuple.frame (ContinuousMap.const _ (φ q)) x)).app (op ⦋0⦌) Z := by
  rw [framedTheory_eq]
  exact PBordStrGamma.evalAt_restrictFrames Z _ K x

/-- The value at the point of the framed field theory at `q` is the value of the field
theory at the point with the structure of the frame `φ q`. -/
theorem evalPoint_framedTheory
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q : Q) :
    (PBordFrGamma.evalPoint n A).app (op ⦋0⦌) (framedTheory hφ Z q) =
      (PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ q)) (φ q).snd
        A).app (op ⦋0⦌) Z := by
  rw [framedTheory_eq]
  exact PointEvaluationSanity.evalPoint_restrictFrames Z (φ q)

/-- The identity field theory of the bordisms with an `(X, E)`-structure goes to the map
whose framed field theory at `q` takes at the point the value the point with the structure
of the frame `φ q`. -/
theorem evalPoint_framedTheory_id
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (q : Q) :
    (PBordFrGamma.evalPoint n (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app (op ⦋0⦌)
        (framedTheory hφ (symmMonoidalFun.ofNatTrans (𝟙 _)) q) =
      PBordStrGamma.point ((Bundle.orthonormalFrameBundle n E).proj (φ q)) (φ q).snd :=
  (evalPoint_framedTheory hφ _ q).trans (PointEvaluationSanity.strEvalPoint_ofNatTrans_id _ _)

/-- The frames matter: the framed field theories that the identity field theory gives at two
points of `Q` are equal only if the two points have the same frame. -/
theorem framedTheory_id_eq_imp
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {q q' : Q}
    (h : framedTheory (A := PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) hφ
        (symmMonoidalFun.ofNatTrans (𝟙 _)) q =
      framedTheory hφ (symmMonoidalFun.ofNatTrans (𝟙 _)) q') : φ q = φ q' := by
  have h1 := (evalPoint_framedTheory_id hφ q).symm.trans
    ((congrArg ((PBordFrGamma.evalPoint n _).app (op ⦋0⦌)) h).trans
      (evalPoint_framedTheory_id hφ q'))
  generalize φ q = b at h1
  generalize φ q' = c at h1
  obtain ⟨x, b⟩ := b
  obtain ⟨y, c⟩ := c
  have hxy : x = y := FramedPointSanity.strPoint_proj_injective h1
  subst hxy
  exact congrArg _ (FramedPointSanity.strPoint_injective x h1)

/-- The equivariant map of a field theory on points: the framed field theory at `g • q` is
the framed field theory at `q` moved by `g`, which acts on the framed field theories through
`χ`. -/
theorem framedTheory_smul
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (g : G) (q : Q) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    framedTheory hφ Z (g • q) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core
        (ContinuousMap.const _ g : (ContinuousMap.yonedaPresheaf extSimplexTop G) _⦋0⦌)
        (framedTheory hφ Z q) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  exact ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z).2 (op ⦋0⦌) (𝟙 _)
    (ContinuousMap.const _ g) (ContinuousMap.const _ q)

/-- In terms of the field theory: the framed field theory at `g • q` takes on a framed
bordism `x` the value of the field theory on `x` with the structure of the rotated frame
`χ g • φ q`. -/
theorem evalAt_framedTheory_smul
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (g : G) (q : Q) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt A K x).app (op ⦋0⦌) (framedTheory hφ Z (g • q)) =
      (symmMonoidalFun.evalAt A K
        (StableStrTuple.frame (ContinuousMap.const _ (χ g • φ q)) x)).app (op ⦋0⦌) Z := by
  rw [evalAt_framedTheory, hφ.2.2.2.2]
  rfl

/-- The equivariant restriction on simplices of every dimension: the equivariant map of a
simplex `w` of field theories, evaluated at a point `q` of `Q`, is the simplex of framed field
theories obtained by restricting `w` along the frame `φ q`, parameter by parameter. -/
theorem ihomEvalAt_app
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (q : Q) (c : SimplexCategoryᵒᵖ)
    (w : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.obj c) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    (ihomEvalAt _ _ (ContinuousMap.const _ q)).app c
        ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app c w).1 =
      (PBordStrGamma.restrictFramesMap E A).app c (w, ContinuousMap.const _ (φ q)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  change (PBordStrGamma.restrictFramesMap E A).app c
    ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map (𝟙 c) w, _) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The equivariant restriction factors through the cobordism hypothesis for manifolds with
an `(X, E)`-structure. The restriction of the field theories along all frames of `E` is a map
to the maps from the frames to the framed field theories that are equivariant for the
orthogonal group; the equivariant restriction for a classifying pair is this map followed by
the restriction of such maps along `φ`, from the frames to `Q`. -/
theorem comp_ι_eq
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    PBordStrGamma.toHomotopyFixedPoints (A := A) χ E hφ ≫
        (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
          (ContinuousMap.yonedaPresheaf extSimplexTop Q)
          (symmMonoidalFun (PBordFrGamma n n) A).core).ι =
      framesMap E A ≫ ihomPrecomp (extSing.map ⟨φ, hφ.2.2.1⟩) _ := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  refine NatTrans.ext (funext fun c => ?_)
  ext w
  exact Functor.HomObj.ext (funext fun d => funext fun b => rfl)

omit [IsTopologicalGroup G] [ContinuousSMul G Q] in
/-- The total space of a classifying pair is path connected. -/
theorem joined
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (q q' : Q) : Joined q q' := by
  have h0 : Subsingleton (HomotopyGroup.Pi 0 Q q) := hφ.2.1.2 0 q
  have h1 : Subsingleton (ZerothHomotopy Q) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := Q) (x := q)).symm.subsingleton
  exact Quotient.exact (h1.elim (Quotient.mk _ q) (Quotient.mk _ q'))

/-- The framed field theory underlying a field theory on bordisms with the structure is well
defined up to paths: the framed field theories at two points of `Q` lie in one path
component of the space of framed field theories, the total space `Q` being path
connected. -/
theorem π₀_mk_framedTheory_eq
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q q' : Q) :
    SSet.π₀.mk (framedTheory hφ Z q) = SSet.π₀.mk (framedTheory hφ Z q') := by
  obtain ⟨σ, rfl, rfl⟩ := (extSing.exists_edge_iff_joined q q').2 (joined hφ q q')
  rw [framedTheory_eq, framedTheory_eq]
  have e := SSet.π₀.sound (SSet.Edge.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop Q) σ
    (extSing_δ_one_edge σ) (extSing_δ_zero_edge σ))
  exact ((SSet.mapπ₀_mk (extSing.map ⟨φ, hφ.2.2.1⟩ ≫ PBordStrGamma.restrictFrames Z) _).symm.trans
    (congrArg _ e)).trans (SSet.mapπ₀_mk _ _)

/-- The value at the point of a field theory on bordisms with the structure is well defined
up to paths: its values at the point with the structures of the frames of two points of `Q`
lie in one path component of the space of objects of the target. -/
theorem π₀_mk_evalPoint_eq
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q q' : Q) :
    SSet.π₀.mk (X := (A.obj (1 : ℕ)).core)
        ((PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ q)) (φ q).snd
          A).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ q'))
        (φ q').snd A).app (op ⦋0⦌) Z) := by
  have h := congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint n A)) (π₀_mk_framedTheory_eq hφ Z q q')
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, evalPoint_framedTheory, evalPoint_framedTheory] at h
  exact h

/-- The composite with `u` on simplices of every dimension: the homotopy fixed point of a
simplex `w` of field theories takes at a simplex `e` of the universal space the value the
restriction of `w`, parameter by parameter, along the simplex of frames `φ (u e)`. -/
theorem precomp_app_val_app
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) (c : SimplexCategoryᵒᵖ)
    (w : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.obj c)
    (d : SimplexCategoryᵒᵖ) (b : c ⟶ d)
    (e : (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj d) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    ((PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫
        homotopyFixedPoints.precomp u).app c w).1.app d b e =
      (PBordStrGamma.restrictFramesMap E A).app d
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map b w,
          (extSing.map ⟨φ, hφ.2.2.1⟩).app d (u.1.app d ((c.unop.const ⦋0⦌ 0).op ≫ b) e)) :=
  rfl

/-- The framed field theory underlying the homotopy fixed point of a field theory `Z` is the
framed field theory of `Z` at the point of `Q` underlying `u`. -/
theorem underlying_fixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    underlying (fixedPoint hφ u Z) = framedTheory hφ Z (basePoint u) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  have h3 : (homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)).app (op ⦋0⦌) u =
      ContinuousMap.const _ (basePoint u) :=
    ((extSing.vertexEquiv Q).symm_apply_apply _).symm
  change (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) ((homotopyFixedPoints.precomp u).app
      (op ⦋0⦌) ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z)) =
    ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _)
      (ContinuousMap.const _ (basePoint u))
  rw [← h3, homotopyFixedPoints.forget_precomp_app_zero]

/-- The homotopy fixed point of a field theory `Z` restricts `Z` along one frame: the framed
field theory underlying it takes on a framed bordism `x` the value of `Z` on `x` with the
structure of the frame of the point of `Q` underlying `u`. -/
theorem evalAt_underlying_fixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt A K x).app (op ⦋0⦌) (underlying (fixedPoint hφ u Z)) =
      (symmMonoidalFun.evalAt A K
        (StableStrTuple.frame (ContinuousMap.const _ (φ (basePoint u))) x)).app (op ⦋0⦌) Z := by
  rw [underlying_fixedPoint]
  exact evalAt_framedTheory hφ Z (basePoint u) K x

/-- The value at the point of the homotopy fixed point of a field theory `Z` is the value of
`Z` at the point with the structure of the frame of the point of `Q` underlying `u`. -/
theorem evalPoint_underlying_fixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    (PBordFrGamma.evalPoint n A).app (op ⦋0⦌) (underlying (fixedPoint hφ u Z)) =
      (PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ (basePoint u)))
        (φ (basePoint u)).snd A).app (op ⦋0⦌) Z := by
  rw [underlying_fixedPoint]
  exact evalPoint_framedTheory hφ Z (basePoint u)

/-- The homotopy fixed point of the identity field theory of the bordisms with an
`(X, E)`-structure takes at the point the value the point with the structure of the frame of
the point of `Q` underlying `u`. -/
theorem evalPoint_underlying_fixedPoint_id
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :
    (PBordFrGamma.evalPoint n (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).app (op ⦋0⦌)
        (underlying (fixedPoint hφ u (symmMonoidalFun.ofNatTrans (𝟙 _)))) =
      PBordStrGamma.point ((Bundle.orthonormalFrameBundle n E).proj (φ (basePoint u)))
        (φ (basePoint u)).snd := by
  rw [underlying_fixedPoint]
  exact evalPoint_framedTheory_id hφ (basePoint u)

omit [IsTopologicalGroup G] [ContinuousSMul G Q] in
/-- The total space of a classifying pair has boundary fillers in its singular simplices. -/
theorem exists_boundary_filler
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (m : ℕ) (f : (∂Δ[m] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Q) :
    ∃ g : Δ[m] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Q, ∂Δ[m].ι ≫ g = f :=
  extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2 m f

/-- For every classifying pair the two models compare: there is an equivariant map from the
universal space of `G` to `Q`. -/
theorem nonempty_equivariantMap
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    Nonempty ((homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :=
  nonempty_equivariantHom_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (exists_boundary_filler hφ)

omit [IsTopologicalGroup G] [ContinuousSMul G Q] in
/-- The action on the total space of a classifying pair is free. -/
theorem smul_left_injective
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (q : Q) : Function.Injective fun g : G => g • q := fun g g' h => by
  have h1 : (g'⁻¹ * g) • q = q := by
    rw [mul_smul]
    exact (congrArg (g'⁻¹ • ·) h).trans (inv_smul_smul g' q)
  exact (inv_mul_eq_one.1 (hφ.1.eq_one_of_smul_eq h1)).symm

/-- The singular simplices of the group act freely on those of the total space of a classifying
pair. -/
theorem smulApp_injective
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (c : SimplexCategoryᵒᵖ) (q : (ContinuousMap.yonedaPresheaf extSimplexTop Q).obj c) :
    Function.Injective fun g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c =>
      smulApp _ (ContinuousMap.yonedaPresheaf extSimplexTop Q) g q := fun _ _ h =>
  ContinuousMap.ext fun s => smul_left_injective hφ _ (ContinuousMap.congr_fun h s)

/-- The equivariant maps from `Q` are the homotopy fixed points: restriction along any
equivariant map from the universal space to `Q` is a weak equivalence from them to the homotopy
fixed points in the model with the universal space, so the map does not depend on the model
of `EG`. -/
theorem isWeakEquivalence_precomp
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    IsWeakEquivalence (homotopyFixedPoints.precomp
      (Y := (symmMonoidalFun (PBordFrGamma n n) A).core) u) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  exact homotopyFixedPoints.isWeakEquivalence_precomp (smulApp_injective hφ)
    (exists_boundary_filler hφ) u

/-- The map is a weak equivalence exactly when its composite to the homotopy fixed points in the
model with the universal space is one: the two models state one cobordism hypothesis. -/
theorem isWeakEquivalence_comp_precomp_iff
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    IsWeakEquivalence
        (PBordStrGamma.toHomotopyFixedPoints (A := A) χ E hφ ≫ homotopyFixedPoints.precomp u) ↔
      IsWeakEquivalence (PBordStrGamma.toHomotopyFixedPoints (A := A) χ E hφ) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  exact ⟨fun h => IsWeakEquivalence.of_comp_right (isWeakEquivalence_precomp hφ u A) h,
    fun h => h.comp (isWeakEquivalence_precomp hφ u A)⟩

/-- For every classifying pair the equivariant map from the universal space to `Q` is unique up
to homotopy, and its choice does not matter: the maps from the field theories to the homotopy
fixed points given by any two of them are homotopic. -/
theorem exists_homotopy_precomp
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u u' : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    ∃ H : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core ⊗ Δ[1] ⟶
        homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
          (symmMonoidalFun (PBordFrGamma n n) A).core,
      SSet.ι₀ ≫ H = PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫ homotopyFixedPoints.precomp u ∧
        SSet.ι₁ ≫ H =
          PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫ homotopyFixedPoints.precomp u' := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨e⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (exists_boundary_filler hφ) u u'
  obtain ⟨H, h0, h1⟩ := homotopyFixedPoints.exists_homotopy_precomp
    (Y := (symmMonoidalFun (PBordFrGamma n n) A).core) e
  refine ⟨PBordStrGamma.toHomotopyFixedPoints χ E hφ ▷ Δ[1] ≫ H, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, h0]
  · rw [SSet.ι₁_comp_assoc, h1]

/-- The choice of the homotopy fixed point of `G` on `Q` does not matter: any two of them give
homotopy fixed points of a field theory in one path component. -/
theorem π₀_mk_fixedPoint_eq
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u u' : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    SSet.π₀.mk (fixedPoint hφ u Z) = SSet.π₀.mk (fixedPoint hφ u' Z) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨e⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (exists_boundary_filler hφ) u u'
  exact homotopyFixedPoints.π₀_mk_precomp_app_eq (SSet.π₀.sound e) _

/-- Field theories in one path component go to homotopy fixed points in one path component. -/
theorem π₀_mk_fixedPoint_congr
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    {Z Z' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    (eZ : SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)
      A).core) Z = SSet.π₀.mk Z') :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    SSet.π₀.mk (fixedPoint hφ u Z) = SSet.π₀.mk (fixedPoint hφ u Z') := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  exact (SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀
        (PBordStrGamma.toHomotopyFixedPoints χ E hφ ≫ homotopyFixedPoints.precomp u)) eZ).trans
      (SSet.mapπ₀_mk _ _))

/-- The framed field theory underlying the homotopy fixed point of a field theory `Z` lies in
the path component of the framed field theory of `Z` at any point of `Q`. -/
theorem π₀_mk_underlying_eq
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q : Q) :
    SSet.π₀.mk (underlying (fixedPoint hφ u Z)) = SSet.π₀.mk (framedTheory hφ Z q) :=
  (congrArg SSet.π₀.mk (underlying_fixedPoint hφ u Z)).trans
    (π₀_mk_framedTheory_eq hφ Z (basePoint u) q)

/-- The map is evaluation at the point: the value at the point of the framed field theory
underlying the homotopy fixed point of `Z` lies in the path component of the value of `Z` at
the point with the structure of the frame of any point of `Q`. -/
theorem π₀_mk_evalPoint_underlying_eq
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) (q : Q) :
    SSet.π₀.mk (X := (A.obj (1 : ℕ)).core)
        ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) (underlying (fixedPoint hφ u Z))) =
      SSet.π₀.mk ((PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ q))
        (φ q).snd A).app (op ⦋0⦌) Z) :=
  (congrArg SSet.π₀.mk (evalPoint_underlying_fixedPoint hφ u Z)).trans
    (π₀_mk_evalPoint_eq hφ Z (basePoint u) q)

/-! ### The field theories of a homotopy fixed point -/

/-- A field theory is a field theory of `h` exactly when its homotopy fixed point formed with
any one equivariant map `u` from the universal space lies in the path component of `h`: the
choice of `u` is harmless. -/
theorem isTheoryOfFixedPoint_iff
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (h : FixedPoint χ A) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h ↔
      SSet.π₀.mk (fixedPoint hφ u Z) = SSet.π₀.mk h := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  exact ⟨fun ⟨u', e⟩ => (π₀_mk_fixedPoint_eq hφ u u' Z).trans e, fun e => ⟨u, e⟩⟩

/-- Every field theory is a field theory of a homotopy fixed point, unique up to paths. -/
theorem existsUnique_π₀_isTheoryOfFixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    (∃ h : FixedPoint χ A, PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h) ∧
      ∀ h h' : FixedPoint χ A, PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h →
        (PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h' ↔
          SSet.π₀.mk h = SSet.π₀.mk h') := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨u⟩ := nonempty_equivariantMap hφ
  refine ⟨⟨fixedPoint hφ u Z, u, rfl⟩, fun h h' e => ?_⟩
  rw [isTheoryOfFixedPoint_iff hφ u] at e ⊢
  rw [e]

/-- Being a field theory of `h` depends on the field theory up to paths only. -/
theorem isTheoryOfFixedPoint_congr
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {Z Z' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj}
    (eZ : SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)
      A).core) Z = SSet.π₀.mk Z') (h : FixedPoint χ A) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h ↔
      PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z' h := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨u⟩ := nonempty_equivariantMap hφ
  rw [isTheoryOfFixedPoint_iff hφ u, isTheoryOfFixedPoint_iff hφ u,
    π₀_mk_fixedPoint_congr hφ u eZ]

/-- The models of `EG` agree: two field theories are field theories of one homotopy fixed point
exactly when the map sends them to one path component of the equivariant maps from `Q`. -/
theorem exists_isTheoryOfFixedPoint_and_iff
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z Z' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    (∃ h : FixedPoint χ A, PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h ∧
        PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z' h) ↔
      SSet.π₀.mk ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z) =
        SSet.π₀.mk ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z') := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨u⟩ := nonempty_equivariantMap hφ
  refine ⟨fun ⟨h, e, e'⟩ => ?_, fun e => ⟨fixedPoint hφ u Z, ⟨u, rfl⟩, u, ?_⟩⟩
  · rw [isTheoryOfFixedPoint_iff hφ u] at e e'
    refine (isWeakEquivalence_precomp hφ u A).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact e.trans e'.symm
  · exact ((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (homotopyFixedPoints.precomp u)) e.symm).trans (SSet.mapπ₀_mk _ _)))

/-- If the map is a weak equivalence, as the cobordism hypothesis says, every homotopy fixed
point has a field theory, unique up to paths. -/
theorem exists_isTheoryOfFixedPoint_of_isWeakEquivalence
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (h : FixedPoint χ A) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    IsWeakEquivalence (PBordStrGamma.toHomotopyFixedPoints (A := A) χ E hφ) →
      (∃ Z, PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h) ∧
        ∀ Z Z', PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h →
          PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z' h →
            SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)
              A).core) Z = SSet.π₀.mk Z' := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  intro hw
  obtain ⟨u⟩ := nonempty_equivariantMap hφ
  have hb := ((isWeakEquivalence_comp_precomp_iff hφ u).2 hw).bijective_mapπ₀
  refine ⟨?_, fun Z Z' e e' => hb.1 ?_⟩
  · obtain ⟨z, hz⟩ := hb.2 (SSet.π₀.mk h)
    obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective z
    exact ⟨Z, u, (SSet.mapπ₀_mk _ _).symm.trans hz⟩
  · rw [isTheoryOfFixedPoint_iff hφ u] at e e'
    exact (SSet.mapπ₀_mk _ _).trans ((e.trans e'.symm).trans (SSet.mapπ₀_mk _ _).symm)

/-- A field theory of `h` restricts to the framed field theory underlying `h`: for every point
`q` of `Q` the framed field theory of `Z` at `q` lies in its path component, and the value at
the point of the one is joined to the value of `Z` at the point with the frame `φ q`. -/
theorem π₀_mk_underlying_of_isTheoryOfFixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (h : FixedPoint χ A) (q : Q) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h →
      SSet.π₀.mk (underlying h) = SSet.π₀.mk (framedTheory hφ Z q) ∧
      SSet.π₀.mk (X := (A.obj (1 : ℕ)).core)
          ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌) (underlying h)) =
        SSet.π₀.mk ((PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ q))
          (φ q).snd A).app (op ⦋0⦌) Z) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  rintro ⟨u, e⟩
  have e1 : SSet.π₀.mk (underlying (fixedPoint hφ u Z)) = SSet.π₀.mk (underlying h) :=
    (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (homotopyFixedPoints.forget
      (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (symmMonoidalFun (PBordFrGamma n n) A).core)) e).trans (SSet.mapπ₀_mk _ _))
  have e2 := e1.symm.trans (π₀_mk_underlying_eq hφ u Z q)
  refine ⟨e2, ?_⟩
  have e3 := congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint n A)) e2
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, evalPoint_framedTheory] at e3
  exact e3

section Character

variable {M : Type} [Group M] [TopologicalSpace M] [DiscreteTopology M]

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The constant field theory at a vertex `v` restricts along every frame, parameter by parameter,
to the constant framed field theory at `v`. -/
theorem restrictFramesMap_constObj {K : SSet.{0}} (v : K _⦋0⦌) {c : SimplexCategoryᵒᵖ}
    (b : op ⦋0⦌ ⟶ c)
    (s : (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E)).obj c) :
    (PBordStrGamma.restrictFramesMap E (constSSetGamma n K)).app c
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)
          (constSSetGamma n K)).core.map b (symmMonoidalFun.constObj _ v), s) =
      (symmMonoidalFun.constMap (PBordFrGamma n n) K).app c (K.map b v) := by
  have h := congrArg (fun f => f v) ((symmMonoidalFun.constMap
    (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) K).naturality b)
  rw [← symmMonoidalFun.constMap_app_zero]
  refine (congrArg (fun Z => (PBordStrGamma.restrictFramesMap E (constSSetGamma n K)).app c (Z, s))
    h.symm).trans ?_
  exact CharacterFixedPoint.pair_constMap (PBordFrGamma.frame E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K) c _ s

/-- The constant field theory at the only vertex of the nerve of the group `M`. -/
noncomputable abbrev loopTheory (M : Type) [Group M]
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun B (constSSetGamma n (nerve (SingleObj M)))).Obj :=
  symmMonoidalFun.constObj B (K := nerve (SingleObj M)) (ComposableArrows.mk₀ (SingleObj.star M))

/-- The homotopy fixed point of this field theory is that of the trivial homomorphism from `G` to
`M`. -/
theorem fixedPoint_loopTheory
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) _⦋0⦌) :
    fixedPoint hφ u (loopTheory M _) =
      CharacterFixedPoint.characterFixedPoint (1 : G →ₜ* M) χ := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
  refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b => ?_))
  ext e
  refine (restrictFramesMap_constObj (E := E) (K := nerve (SingleObj M))
    (ComposableArrows.mk₀ (SingleObj.star M)) b _).trans ?_
  exact congrArg ((symmMonoidalFun.constMap (PBordFrGamma n n) (nerve (SingleObj M))).app d)
    (CharacterFixedPoint.characterMap_one_app b e).symm

/-- More than the underlying framed field theories is compared. With values in the nerve of a
discrete group `M` every continuous homomorphism `w` from `G` to `M` gives a homotopy fixed point,
and all of these have the constant framed field theory as their underlying one. But the constant
field theory is a field theory of that of the trivial homomorphism only. -/
theorem isTheoryOfFixedPoint_characterFixedPoint_iff
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (w : G →ₜ* M) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
    underlying (CharacterFixedPoint.characterFixedPoint w χ) = loopTheory M (PBordFrGamma n n) ∧
      (PBordStrGamma.IsTheoryOfFixedPoint χ E hφ (loopTheory M _)
        (CharacterFixedPoint.characterFixedPoint w χ) ↔ w = 1) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
  obtain ⟨u⟩ := nonempty_equivariantMap hφ
  refine ⟨CharacterFixedPoint.forget_characterFixedPoint w χ, ?_⟩
  rw [isTheoryOfFixedPoint_iff hφ u, fixedPoint_loopTheory, eq_comm]
  exact CharacterFixedPoint.π₀_mk_characterFixedPoint_eq_iff w χ

end Character

end Theory

/-! ### The trivial group: framed field theories -/

section Framed

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- With the point, the trivial bundle and its standard frame, the restriction of every
simplex of framed field theories along the standard frame is that simplex. -/
theorem restrictFramesMap_app_standardFrame (c : SimplexCategoryᵒᵖ)
    (w : (symmMonoidalFun (PBordFrGamma n n) A).core.obj c) :
    (PBordStrGamma.restrictFramesMap (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) A).app c
        (w, ContinuousMap.const _ (standardFrame n)) = w :=
  symmMonoidalFun.pair_app_of_id
    (PBordFrGamma.frame (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K) A
    (ContinuousMap.const _ (standardFrame n))
    (fun _ _ _ x => StableStrTuple.frame_standardFrame x) c w

/-- The cobordism hypothesis for the trivial group is the framed one: for the trivial group,
with the point, the trivial bundle and its standard frame as classifying pair, the bordisms
with the structure are the framed bordisms, and the equivariant restriction followed by the
evaluation of equivariant maps at the point of `Q` is the identity of the space of framed
field theories. -/
theorem comp_ihomEvalAt_standardFrame :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    PBordStrGamma.toHomotopyFixedPoints (A := A)
        (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) ≫
      (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (symmMonoidalFun (PBordFrGamma n n) A).core).ι ≫
      ihomEvalAt _ _ (ContinuousMap.const _ PUnit.unit) = 𝟙 _ := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  refine NatTrans.ext (funext fun c => ?_)
  ext w
  change (PBordStrGamma.restrictFramesMap (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    A).app c ((symmMonoidalFun (PBordFrGamma n n) A).core.map (𝟙 c) w, _) = w
  rw [CategoryTheory.Functor.map_id]
  exact restrictFramesMap_app_standardFrame c w

/-- For the trivial group the evaluation of equivariant maps at the point of `Q`, followed by
the equivariant restriction, is the identity of the simplicial set of equivariant maps: an
equivariant map from the point is determined by its value. -/
theorem ihomEvalAt_comp_standardFrame :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    ((equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (symmMonoidalFun (PBordFrGamma n n) A).core).ι ≫
      ihomEvalAt _ _ (ContinuousMap.const _ PUnit.unit)) ≫
      PBordStrGamma.toHomotopyFixedPoints (A := A)
        (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) = 𝟙 _ := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  refine NatTrans.ext (funext fun c => ?_)
  ext a
  refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b => ?_))
  ext s
  have hs : s = (ContinuousMap.yonedaPresheaf extSimplexTop PUnit).map b
      ((ContinuousMap.yonedaPresheaf extSimplexTop PUnit).map (c.unop.const ⦋0⦌ 0).op
        (ContinuousMap.const _ PUnit.unit)) :=
    (subsingleton_extSing_punit d).elim _ _
  refine (restrictFramesMap_app_standardFrame d _).trans ?_
  rw [hs]
  exact (ihom_app_map_id a.1 b _).symm

/-- For the trivial group, with the point, the trivial bundle and its standard frame as
classifying pair, the equivariant restriction is an isomorphism of simplicial sets from the
space of framed field theories to the equivariant maps from the point, with the evaluation at
the point as its inverse. -/
theorem isIso_standardFrame :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    IsIso (PBordStrGamma.toHomotopyFixedPoints (A := A)
      (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      (isClassifyingReduction_standardFrame n)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  exact ⟨⟨_, comp_ihomEvalAt_standardFrame, ihomEvalAt_comp_standardFrame⟩⟩

/-- The equivariant restriction tells the two constant framed field theories with values in
the truth values apart: their images lie in two path components of the equivariant maps. -/
theorem π₀_mk_constTheory_ne (n : ℕ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (boolTarget n) (1 : PUnit →ₜ* _)
    SSet.π₀.mk ((PBordStrGamma.toHomotopyFixedPoints (A := boolTarget n)
        (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n)).app (op ⦋0⦌)
        (PBordFrGamma.constTheory n true)) ≠
      SSet.π₀.mk ((PBordStrGamma.toHomotopyFixedPoints (A := boolTarget n)
        (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n)).app (op ⦋0⦌)
        (PBordFrGamma.constTheory n false)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n (boolTarget n) (1 : PUnit →ₜ* _)
  intro h
  have h1 := congrArg (SSet.mapπ₀ ((equivariantHom
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).core).ι ≫
    ihomEvalAt _ _ (ContinuousMap.const _ PUnit.unit))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h1
  have e : ∀ Z : (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).Obj,
      ((equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
          (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
          (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).core).ι ≫
        ihomEvalAt _ _ (ContinuousMap.const _ PUnit.unit)).app (op ⦋0⦌)
          ((PBordStrGamma.toHomotopyFixedPoints (A := boolTarget n)
            (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
            (isClassifyingReduction_standardFrame n)).app (op ⦋0⦌) Z) = Z := fun Z =>
    congrArg (fun f => f.app (op ⦋0⦌) Z) (comp_ihomEvalAt_standardFrame (A := boolTarget n))
  rw [e, e] at h1
  exact Bool.noConfusion (PBordFrGamma.π₀_mk_constTheory_injective n h1)

/-- For the trivial group a homotopy fixed point on the framed field theories is the constant
map at its underlying framed field theory. -/
theorem eq_trivialFixedPoint_forget
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    h = PBordFrGamma.trivialFixedPoint ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b => ?_))
  ext e
  have he : e = (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)).map b
      (fun _ => oneApp (ContinuousMap.yonedaPresheaf extSimplexTop PUnit) _) :=
    funext fun _ => (subsingleton_extSing_punit d).elim _ _
  rw [he]
  refine (ihom_app_map_id h.1 b _).trans ?_
  exact congrArg (fun z => ((symmMonoidalFun (PBordFrGamma n n) A).core).map b z)
    (homotopyFixedPoints.forget_app_apply _ _ (op ⦋0⦌) h).symm

/-- For the trivial group two framed field theories in one path component are, as homotopy
fixed points, in one path component of the homotopy fixed points. -/
theorem π₀_mk_trivialFixedPoint_eq {y y' : (symmMonoidalFun (PBordFrGamma n n) A).core _⦋0⦌}
    (e : SSet.π₀.mk y = SSet.π₀.mk y') :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    SSet.π₀.mk (PBordFrGamma.trivialFixedPoint y) =
      SSet.π₀.mk (PBordFrGamma.trivialFixedPoint y') := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  have hr : SSet.Subcomplex.range (ihomConstMap (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit))
      (symmMonoidalFun (PBordFrGamma n n) A).core) ≤
      equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop PUnit) _ _ := by
    rintro m _ ⟨x, rfl⟩
    exact ihomConstMap_mem_equivariantHom _ (PBordFrGamma.smulApp_punit n A) x
  exact (SSet.mapπ₀_mk (SSet.Subcomplex.lift _ hr) _).symm.trans
    ((congrArg (SSet.mapπ₀ (SSet.Subcomplex.lift _ hr)) e).trans (SSet.mapπ₀_mk _ _))

/-- For the trivial group the homotopy fixed point of a framed field theory `Z` is `Z` itself,
as the constant map at `Z` from the universal space, whatever the homotopy fixed point `u` of
the trivial group on the point. -/
theorem fixedPoint_standardFrame
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj) :
    (fixedPoint (χ := (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) u Z) =
      PBordFrGamma.trivialFixedPoint Z := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b => ?_))
  ext x
  exact restrictFramesMap_app_standardFrame d _

/-- The cobordism hypothesis for the trivial group is the framed one, in terms of homotopy
fixed points: for the trivial group, with the point, the trivial bundle and its standard frame
as classifying pair, the map, in the model with the universal space, followed by the underlying
framed field theory of a homotopy fixed point is the identity of the space of framed field
theories. -/
theorem comp_forget_standardFrame
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    PBordStrGamma.toHomotopyFixedPoints (A := A)
        (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) ≫ homotopyFixedPoints.precomp u ≫
      homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (symmMonoidalFun (PBordFrGamma n n) A).core = 𝟙 _ := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  refine NatTrans.ext (funext fun c => ?_)
  ext w
  change (homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
    (symmMonoidalFun (PBordFrGamma n n) A).core).app c
      ((homotopyFixedPoints.precomp u).app c
        ((PBordStrGamma.toHomotopyFixedPoints (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
          (isClassifyingReduction_standardFrame n)).app c w)) = w
  rw [homotopyFixedPoints.forget_app_apply]
  change (PBordStrGamma.restrictFramesMap (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    A).app c ((symmMonoidalFun (PBordFrGamma n n) A).core.map (𝟙 c) w, _) = w
  rw [CategoryTheory.Functor.map_id]
  exact restrictFramesMap_app_standardFrame c w

/-- For the trivial group the underlying framed field theory followed by the map is the identity
of the homotopy fixed points, of every dimension: an equivariant map from the universal space
of the trivial group is given by one value. -/
theorem forget_comp_standardFrame
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
        (symmMonoidalFun (PBordFrGamma n n) A).core ≫
      PBordStrGamma.toHomotopyFixedPoints (A := A)
        (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) ≫ homotopyFixedPoints.precomp u = 𝟙 _ := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  refine NatTrans.ext (funext fun c => ?_)
  ext a
  refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b => ?_))
  ext e
  refine (restrictFramesMap_app_standardFrame d _).trans ?_
  have he : e = (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)).map b
      (fun _ => oneApp (ContinuousMap.yonedaPresheaf extSimplexTop PUnit) _) :=
    funext fun _ => (subsingleton_extSing_punit d).elim _ _
  rw [he]
  exact ((congrArg (fun z => (symmMonoidalFun (PBordFrGamma n n) A).core.map b z)
    (homotopyFixedPoints.forget_app_apply _ _ c a))).trans (ihom_app_map_id a.1 b _).symm

/-- **The cobordism hypothesis for the trivial group**: the map, in the model with the universal
space, is an isomorphism, with the underlying framed field theory as inverse. -/
theorem isIso_comp_precomp_standardFrame
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    IsIso (PBordStrGamma.toHomotopyFixedPoints (A := A)
      (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      (isClassifyingReduction_standardFrame n) ≫ homotopyFixedPoints.precomp u) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  exact ⟨⟨_, comp_forget_standardFrame u, forget_comp_standardFrame u⟩⟩

/-- For the trivial group the homotopy fixed point of a framed field theory `Z` lies in the path
component of `h` exactly when `Z` lies in the path component of the framed field theory
underlying `h`. -/
theorem π₀_mk_fixedPoint_standardFrame_iff
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj)
    (h : FixedPoint (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) A) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    SSet.π₀.mk (fixedPoint (χ := (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) u Z) = SSet.π₀.mk h ↔
      SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma n n) A).core) Z =
        SSet.π₀.mk (underlying h) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  rw [fixedPoint_standardFrame u Z]
  constructor
  · intro H
    have h1 := congrArg (SSet.mapπ₀ (homotopyFixedPoints.forget
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (symmMonoidalFun (PBordFrGamma n n) A).core)) H
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h1
    exact (congrArg SSet.π₀.mk (PBordFrGamma.forget_trivialFixedPoint Z).symm).trans h1
  · intro e
    rw [eq_trivialFixedPoint_forget h]
    exact π₀_mk_trivialFixedPoint_eq e

/-- The homotopy fixed points of the two constant framed field theories with values in the truth
values lie in different path components. -/
theorem π₀_mk_fixedPoint_constTheory_iff (n : ℕ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌) (b b' : Bool) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (boolTarget n) (1 : PUnit →ₜ* _)
    SSet.π₀.mk (fixedPoint (χ := (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) u (PBordFrGamma.constTheory n b)) =
      SSet.π₀.mk (fixedPoint (χ := (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) u (PBordFrGamma.constTheory n b')) ↔
      b = b' := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n (boolTarget n) (1 : PUnit →ₜ* _)
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rw [π₀_mk_fixedPoint_standardFrame_iff, fixedPoint_standardFrame] at e
  exact PBordFrGamma.π₀_mk_constTheory_injective n
    (e.trans (congrArg SSet.π₀.mk (PBordFrGamma.forget_trivialFixedPoint _)))

/-- The homotopy fixed point of a field theory matters up to paths: with values in the interval
`Δ[1]`, as a constant target, the constant framed field theories at the two ends of the interval
are different, and yet their homotopy fixed points lie in one path component, the interval
joining the two. -/
theorem π₀_mk_fixedPoint_constObj_interval (n : ℕ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (Δ[1] : SSet.{0}))
      (1 : PUnit →ₜ* _)
    SSet.π₀.mk (fixedPoint (χ := (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ))
          (A := constSSetGamma n (Δ[1] : SSet.{0}))
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
          (isClassifyingReduction_standardFrame n) u
          (symmMonoidalFun.constObj (PBordFrGamma n n) (SSet.stdSimplex.obj₀Equiv.symm 0))) =
        SSet.π₀.mk (PBordFrGamma.trivialFixedPoint
          (symmMonoidalFun.constObj (PBordFrGamma n n) (SSet.stdSimplex.obj₀Equiv.symm 1))) ∧
      symmMonoidalFun.constObj (K := (Δ[1] : SSet.{0})) (PBordFrGamma n n)
          (SSet.stdSimplex.obj₀Equiv.symm 0) ≠
        symmMonoidalFun.constObj (PBordFrGamma n n) (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  refine ⟨(π₀_mk_fixedPoint_standardFrame_iff u _ _).2 ?_, fun h => ?_⟩
  · refine (SSet.π₀.sound (symmMonoidalFun.constEdge (PBordFrGamma n n)
      (SSet.Edge.mk (X := (Δ[1] : SSet.{0})) (SSet.stdSimplex.edge 1 0 1 (by decide)) ?_ ?_))).trans
      (congrArg SSet.π₀.mk (PBordFrGamma.forget_trivialFixedPoint _).symm)
    · apply SSet.stdSimplex.ext
      intro j
      fin_cases j
      rfl
    · apply SSet.stdSimplex.ext
      intro j
      fin_cases j
      rfl
  · exact Fin.zero_ne_one (SSet.stdSimplex.obj₀Equiv.symm.injective
      (symmMonoidalFun.constObj_injective (PBordFrGamma.point n) h))

/-- For the trivial group a field theory is a field theory of `h` exactly when it lies in the
path component of the framed field theory underlying `h`. -/
theorem isTheoryOfFixedPoint_standardFrame_iff
    (Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj)
    (h : FixedPoint (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) A) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
    PBordStrGamma.IsTheoryOfFixedPoint (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) Z h ↔
      SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma n n) A).core) Z =
        SSet.π₀.mk (underlying h) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (1 : PUnit →ₜ* _)
  obtain ⟨u⟩ := nonempty_equivariantMap (χ := (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (isClassifyingReduction_standardFrame n)
  exact (isTheoryOfFixedPoint_iff (χ := (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (isClassifyingReduction_standardFrame n)
    u Z h).trans (π₀_mk_fixedPoint_standardFrame_iff u Z h)

/-- Of the two constant framed field theories with values in the truth values, each is a field
theory of its own constant homotopy fixed point and not of that of the other. -/
theorem isTheoryOfFixedPoint_constTheory_iff (n : ℕ) (b b' : Bool) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (boolTarget n) (1 : PUnit →ₜ* _)
    PBordStrGamma.IsTheoryOfFixedPoint (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n) (PBordFrGamma.constTheory n b)
        (PBordFrGamma.trivialFixedPoint (PBordFrGamma.constTheory n b')) ↔
      b = b' := by
  refine (isTheoryOfFixedPoint_standardFrame_iff _ _).trans ⟨fun e => ?_, fun e => ?_⟩
  · exact PBordFrGamma.π₀_mk_constTheory_injective n
      (e.trans (congrArg SSet.π₀.mk (PBordFrGamma.forget_trivialFixedPoint _)))
  · exact e ▸ (congrArg SSet.π₀.mk (PBordFrGamma.forget_trivialFixedPoint _)).symm

/-- A field theory of a homotopy fixed point need not give it on the nose, and the relation does
not depend on the direction of paths: with values in the interval `Δ[1]`, each of the constant
theories at the two ends, which differ, is a field theory of the constant homotopy fixed point
at the other end. -/
theorem isTheoryOfFixedPoint_interval (n : ℕ) (i j : Fin 2) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (Δ[1] : SSet.{0}))
      (1 : PUnit →ₜ* _)
    PBordStrGamma.IsTheoryOfFixedPoint (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (isClassifyingReduction_standardFrame n)
        (symmMonoidalFun.constObj (K := (Δ[1] : SSet.{0})) (PBordFrGamma n n)
          (SSet.stdSimplex.obj₀Equiv.symm i))
        (PBordFrGamma.trivialFixedPoint
          (symmMonoidalFun.constObj (PBordFrGamma n n) (SSet.stdSimplex.obj₀Equiv.symm j))) := by
  refine (isTheoryOfFixedPoint_standardFrame_iff _ _).2 (Eq.trans ?_
    (congrArg SSet.π₀.mk (PBordFrGamma.forget_trivialFixedPoint _).symm))
  wlog h : i ≤ j generalizing i j
  · exact (this j i (le_of_not_ge h)).symm
  refine SSet.π₀.sound (symmMonoidalFun.constEdge (PBordFrGamma n n)
    (SSet.Edge.mk (X := (Δ[1] : SSet.{0})) (SSet.stdSimplex.edge 1 i j h) ?_ ?_))
  · apply SSet.stdSimplex.ext
    intro k
    fin_cases k
    rfl
  · apply SSet.stdSimplex.ext
    intro k
    fin_cases k
    rfl

end Framed

/-! ### A group that is not trivial: the integers and the circle -/

section Circle

open Bundle.ClassifyingReductionSanity

/-- The translations of the line by the integers act continuously on the line. -/
local instance continuousSMul_zmultiples :
    ContinuousSMul (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ :=
  circle_rotation.1.1.continuousSMul

/-- The homomorphism from the translations of the line by the integers to the orthogonal group
of the plane that sends the translation by `k` to the rotation by the angle `k`, as a
continuous homomorphism. -/
noncomputable abbrev rotationHom :
    Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨rotationInt, continuous_rotation.comp (continuous_ofAdd.comp
    (continuous_subtype_val.comp continuous_toAdd))⟩

/-- A group that is not trivial, acting through a homomorphism that is not trivial. For the
translations of the line by the integers, which act on the framed field theories of
dimension 2 through the rotations of the plane by integer angles, with the circle `ℝ / ℤ`,
its trivial plane bundle and the line as classifying pair, the framed field theory that the
identity field theory gives at the point `t` of the line takes at the point the value the
point over the class of `t` with the structure of the standard frame rotated by the angle
`t`. -/
theorem circle_evalPoint_framedTheory_id (t : ℝ) :
    (PBordFrGamma.evalPoint 2 (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2)).app (op ⦋0⦌)
        (framedTheory (χ := rotationHom) circle_rotation.1 (symmMonoidalFun.ofNatTrans (𝟙 _))
          t) =
      PBordStrGamma.point (E := Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))
        (t : UnitAddCircle)
        (Bundle.rotateBasis (rotation (Multiplicative.ofAdd t))
          (EuclideanSpace.basisFun (Fin 2) ℝ)) :=
  evalPoint_framedTheory_id (χ := rotationHom) circle_rotation.1 t

/-- The action of the group matters: in the example of the circle, the framed field theories
that the identity field theory gives at the points `0` and `1` of the line, which lie over
one point of the circle, are different; their frames differ by the rotation by the angle
`1`. -/
theorem circle_framedTheory_id_ne :
    framedTheory (χ := rotationHom) circle_rotation.1
        (symmMonoidalFun.ofNatTrans (𝟙 (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
          (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2))) 1 ≠
      framedTheory (χ := rotationHom) circle_rotation.1 (symmMonoidalFun.ofNatTrans (𝟙 _)) 0 := by
  intro h
  have h1 := framedTheory_id_eq_imp (χ := rotationHom) circle_rotation.1 h
  have h2 : Bundle.ClassifyingReductionSanity.standardFrame 1 =
      Bundle.ClassifyingReductionSanity.standardFrame 0 :=
    congrArg (fun x : UnitAddCircle => (Bundle.OrthonormalFrameB.mk x
      (EuclideanSpace.basisFun (Fin 2) ℝ) : Bundle.OrthonormalFrameB 2
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))))
      ((AddCircle.coe_period (1 : ℝ)).trans (QuotientAddGroup.mk_zero _).symm)
  change rotation (Multiplicative.ofAdd (1 : ℝ)) •
      Bundle.ClassifyingReductionSanity.standardFrame 1 =
    rotation (Multiplicative.ofAdd (0 : ℝ)) •
      Bundle.ClassifyingReductionSanity.standardFrame 0 at h1
  rw [h2] at h1
  have h3 := Bundle.OrthonormalFrameB.smul_left_injective
    (Bundle.ClassifyingReductionSanity.standardFrame 0) h1
  have h4 := congrArg (fun g : Matrix.orthogonalGroup (Fin 2) ℝ =>
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h3
  have h5 : Real.cos 1 = 1 := by simpa [Bundle.ClassifyingReductionSanity.rotation] using h4
  have h6 := (Real.cos_eq_one_iff_of_lt_of_lt (x := 1) (by linarith [Real.pi_pos])
    (by linarith [Real.two_le_pi])).mp h5
  exact one_ne_zero h6

/-- A homotopy fixed point of the translations of the line by the integers on the line, with
underlying point `t`: the equivariant map from the universal space that sends a family
`(g_0, …, g_q)` of singular simplices of the group to the singular simplex
`s ↦ ∑ i, s_i (g_i s + t)` of the line. -/
noncomputable abbrev lineFixedPoint (t : ℝ) :
    (homotopyFixedPoints
      (ContinuousMap.yonedaPresheaf extSimplexTop
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
      (ContinuousMap.yonedaPresheaf extSimplexTop ℝ)) _⦋0⦌ :=
  extSing.translationFixedPoint
    (fun g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) =>
      ((Multiplicative.toAdd g : AddSubgroup.zmultiples (1 : ℝ)) : ℝ))
    (fun _ _ => rfl) t

/-- The point of the line underlying the homotopy fixed point `lineFixedPoint t` is `t`. -/
theorem basePoint_lineFixedPoint (t : ℝ) : basePoint (lineFixedPoint t) = t :=
  (congrArg (extSing.vertexEquiv ℝ) (extSing.forget_translationFixedPoint _ _ t)).trans
    ((extSing.vertexEquiv ℝ).apply_symm_apply t)

/-- A homotopy fixed point of a group that is not trivial. For the translations of the line
by the integers, acting through the rotations of the plane by integer angles, the homotopy
fixed point of the identity field theory formed with the homotopy fixed point of the line with
underlying point `t` takes at the point the value the point over the class of `t` with the
structure of the standard frame rotated by the angle `t`. -/
theorem circle_evalPoint_underlying_fixedPoint_id (t : ℝ) :
    (PBordFrGamma.evalPoint 2 (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2)).app (op ⦋0⦌)
        (underlying (fixedPoint (χ := rotationHom) circle_rotation.1 (lineFixedPoint t)
          (symmMonoidalFun.ofNatTrans (𝟙 _)))) =
      PBordStrGamma.point (E := Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))
        (t : UnitAddCircle)
        (Bundle.rotateBasis (rotation (Multiplicative.ofAdd t))
          (EuclideanSpace.basisFun (Fin 2) ℝ)) :=
  ((congrArg _ (underlying_fixedPoint (χ := rotationHom) circle_rotation.1 (lineFixedPoint t)
      _)).trans
    (congrArg (fun q => (PBordFrGamma.evalPoint 2 _).app (op ⦋0⦌)
      (framedTheory (χ := rotationHom) circle_rotation.1 (symmMonoidalFun.ofNatTrans (𝟙 _)) q))
      (basePoint_lineFixedPoint t))).trans
    (circle_evalPoint_framedTheory_id t)

/-- The homotopy fixed point of `G` on `Q` matters on the nose: in the example of the circle,
the homotopy fixed points of the identity field theory formed with the homotopy fixed points
of the line with underlying points `0` and `1` have different underlying framed field
theories. -/
theorem circle_underlying_fixedPoint_id_ne :
    underlying (fixedPoint (χ := rotationHom) circle_rotation.1 (lineFixedPoint 1)
        (symmMonoidalFun.ofNatTrans (𝟙 (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
          (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2)))) ≠
      underlying (fixedPoint (χ := rotationHom) circle_rotation.1 (lineFixedPoint 0)
        (symmMonoidalFun.ofNatTrans (𝟙 _))) := fun h =>
  circle_framedTheory_id_ne
    (((congrArg (framedTheory (χ := rotationHom) circle_rotation.1
        (symmMonoidalFun.ofNatTrans (𝟙 _))) (basePoint_lineFixedPoint 1)).symm.trans
      (underlying_fixedPoint (χ := rotationHom) circle_rotation.1 (lineFixedPoint 1) _).symm).trans
      (h.trans ((underlying_fixedPoint (χ := rotationHom) circle_rotation.1 (lineFixedPoint 0)
        _).trans (congrArg (framedTheory (χ := rotationHom) circle_rotation.1
          (symmMonoidalFun.ofNatTrans (𝟙 _))) (basePoint_lineFixedPoint 0)))))

/-- In the example of the circle the homotopy fixed point of the line does not matter up to
paths. All homotopy fixed points of the integers on the line lie in one path component, the
line being convex and the action by translations, and so the homotopy fixed points of a field
theory `Z` formed with any two of them lie in one path component, although they can differ
(`circle_underlying_fixedPoint_id_ne`). -/
theorem circle_π₀_mk_fixedPoint_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (u u' : (homotopyFixedPoints
      (ContinuousMap.yonedaPresheaf extSimplexTop
        (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))))
      (ContinuousMap.yonedaPresheaf extSimplexTop ℝ)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2) A).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A rotationHom
    SSet.π₀.mk u = SSet.π₀.mk u' ∧
      SSet.π₀.mk (fixedPoint (χ := rotationHom) circle_rotation.1 u Z) =
        SSet.π₀.mk (fixedPoint (χ := rotationHom) circle_rotation.1 u' Z) :=
  have h := extSing.π₀_mk_eq_of_translation
    (fun g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) =>
      ((Multiplicative.toAdd g : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)) (fun _ _ => rfl) u u'
  ⟨h, π₀_mk_fixedPoint_eq (χ := rotationHom) circle_rotation.1 u u' Z⟩

/-- In the example of the circle the identity field theory is a field theory of its homotopy
fixed point formed with the homotopy fixed point of the line with underlying point `1`, and of
the one formed with that with underlying point `0`, although these two differ. -/
theorem circle_isTheoryOfFixedPoint :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2) rotationHom
    ∀ t : ℝ, PBordStrGamma.IsTheoryOfFixedPoint rotationHom
      (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) circle_rotation.1
      (symmMonoidalFun.ofNatTrans (𝟙 _))
      (fixedPoint (χ := rotationHom) circle_rotation.1 (lineFixedPoint t)
        (symmMonoidalFun.ofNatTrans (𝟙 _))) :=
  fun t => ⟨lineFixedPoint t, rfl⟩

/-- The underlying framed field theory determines neither a homotopy fixed point nor its field
theories: for the integers, with the circle as classifying space, there are two homotopy fixed
points with one underlying framed field theory, and a field theory of the one that is none of the
other. With values in the nerve of the group of translations these are the ones of the trivial
homomorphism and of the identity of this group. -/
theorem circle_exists_isTheoryOfFixedPoint_not :
    ∃ (χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →ₜ* Matrix.orthogonalGroup (Fin 2) ℝ)
      (φ : ℝ → (Bundle.orthonormalFrameBundle 2
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))).TotalSpace)
      (hφ : Bundle.IsClassifyingReduction
        (χ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* Matrix.orthogonalGroup (Fin 2) ℝ)
        ((↑) : ℝ → UnitAddCircle) φ)
      (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
      (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2) A).Obj)
      (h h' : FixedPoint χ A),
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 A χ
      underlying h = underlying h' ∧ PBordStrGamma.IsTheoryOfFixedPoint χ _ hφ Z h ∧
        ¬ PBordStrGamma.IsTheoryOfFixedPoint χ _ hφ Z h' := by
  have key := isTheoryOfFixedPoint_characterFixedPoint_iff
    (M := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (χ := rotationHom) circle_rotation.1
  refine ⟨rotationHom, _, circle_rotation.1, _, _, _, _,
    (key 1).1.trans (key (ContinuousMonoidHom.id _)).1.symm, (key 1).2.2 rfl,
    fun h => one_ne_zero (α := ℝ) ?_⟩
  exact congrArg Subtype.val (congrArg Multiplicative.toAdd (DFunLike.congr_fun ((key _).2.1 h)
    (Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩)))

end Circle

end FixedPointTheorySanity

end HigherBord
