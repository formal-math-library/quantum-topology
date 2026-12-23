import Canon.Bordism.Higher.FixedPointTheory.Sanity
import Canon.Bordism.Higher.FrameEvaluation.Sanity
import Canon.CobordismLurie.StructureGroup
import Canon.Lemmas.CobordismGeneral.Semilinear
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismLurie.StructureGroup.Line
import Canon.Lemmas.HigherCat.EquivariantEquivalence

/-!
# Tests for the comparison map with homotopy fixed points

* The map is restriction along all frames, then pullback along the map to frames, then
  precomposition with the equivariant map.
* For every classifying pair an equivariant map exists, and any two give homotopic maps; so the
  map through the chosen one is homotopic to the map through every one, and for the trivial group
  over the point it gives the framed theories back.
* Precomposition with any equivariant map is a weak equivalence, so the map is one exactly when
  the map to the equivariant families on the given total space is one.
* Followed by the underlying point and by evaluation at the framed point it is evaluation at the
  point with the structure of one frame, on simplices of every dimension.
* For the trivial group over the point it is an isomorphism, inverse to the underlying point, so
  it gives back the framed theories; two constant theories go to different path components.
* For `G = O(n)` and the frames of a bundle it is restriction along those frames, then
  precomposition with the equivariant map.
* In dimension one, where some element goes to the reflection, the value at the point of an
  image in a group is its own inverse: a self-dual object.
* On the line as classifying pair of a group with one element, equivariant maps through two
  points give different comparison maps.
* For the integers acting on the line, with the circle as base, different choices of equivariant
  map give different comparison maps, which are homotopic.
-/

namespace CobordismLurie.StructureGroupSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
open FixedPointTheorySanity

section General

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {P : Type} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] {pr : P → X}
  {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- The map factors through the map of the cobordism hypothesis for `(X, E)`-manifolds. -/
theorem comparison_eq_evalFrames
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    fixedPointsComparison (C := C) χ E hφ u = PBordStrGamma.evalFrames n E C ≫
      CobordismGeneral.restrictAlong
        (φ := extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ)))
        (extSing.map (⟨φ, hφ.2.2.1⟩ : C(P, (Bundle.orthonormalFrameBundle n E).TotalSpace)))
        (fun _ _ _ => ContinuousMap.ext fun _ => hφ.2.2.2.2 _ _)
        (fun _ _ _ => rfl) ≫
      homotopyFixedPoints.precomp u := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  rfl

/-- At a simplex `e` of the universal space the image of a simplex `T` of theories is the
restriction of `T` along the frames under `u e`, parameter by parameter. -/
theorem comparison_app_val_app
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌)
    (c d : SimplexCategoryᵒᵖ) (b : c ⟶ d)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj c)
    (e : (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj d) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    ((fixedPointsComparison (C := C) χ E hφ u).app c T).1.app d b e =
      ((PBordStrGamma.evalFrames n E C).app c T).1.app d b
        ((extSing.map
          (⟨φ, hφ.2.2.1⟩ : C(P, (Bundle.orthonormalFrameBundle n E).TotalSpace))).app d
          (u.1.app d ((c.unop.const ⦋0⦌ 0).op ≫ b) e)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  exact FixedPointTheorySanity.precomp_app_val_app hφ u c T d b e

/-- The group acts on the image through `χ`: at the vertex `x` of the universal space given by
an element of the group the image of `T` is the underlying theory moved by that element. -/
theorem comparison_evalAt_vertex
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌)
    (x : (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop G)) _⦋0⦌)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    (homotopyFixedPoints.evalAt _ _ x).app (op ⦋0⦌)
        ((fixedPointsComparison (C := C) χ E hφ u).app (op ⦋0⦌) T) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        (symmMonoidalFun (PBordFrGamma n n) C).core
        ((extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ))).app (op ⦋0⦌)
          ((ContinuousMap.yonedaPresheaf extSimplexTop G).map (⦋0⦌.const ⦋0⦌ 0).op (x 0)))
        ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
          ((fixedPointsComparison (C := C) χ E hφ u).app (op ⦋0⦌) T)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  exact homotopyFixedPoints.evalAt_app_eq_smulApp_forget
    (ContinuousMap.yonedaPresheaf extSimplexTop G) _ x _ _

/-- On a field theory the map gives its homotopy fixed point. -/
theorem comparison_app
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    (fixedPointsComparison (C := C) χ E hφ u).app (op ⦋0⦌) Z = fixedPoint hφ u Z :=
  rfl

/-- The underlying framed theory of the image of a simplex of theories is its restriction along
the frame under the base point of the chosen equivariant map. -/
theorem forget_comparison_app
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    (homotopyFixedPoints.forget _ _).app k ((fixedPointsComparison (C := C) χ E hφ u).app k T) =
      ((PBordStrGamma.evalFrames n E C).app k T).1.app k (𝟙 k)
        (ContinuousMap.const _ (φ (basePoint u))) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  rw [homotopyFixedPoints.forget_app_apply]
  have h3 : (homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)).app (op ⦋0⦌) u =
      ContinuousMap.const _ (basePoint u) :=
    ((extSing.vertexEquiv P).symm_apply_apply _).symm
  rw [homotopyFixedPoints.forget_app_apply] at h3
  have he : (fun _ => oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G) k :
        (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj k) =
      (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop G)).map
        (k.unop.const ⦋0⦌ 0).op (fun _ => oneApp _ _) :=
    funext fun _ => (map_oneApp _ _).symm
  have h6 : u.1.app k ((k.unop.const ⦋0⦌ 0).op ≫ 𝟙 k)
      (fun _ => oneApp (ContinuousMap.yonedaPresheaf extSimplexTop G) k) =
      ContinuousMap.const _ (basePoint u) := by
    rw [Category.comp_id, he]
    refine (ihom_app_map_id u.1 _ _).trans ?_
    rw [h3]
    rfl
  refine (FixedPointTheorySanity.precomp_app_val_app hφ u k T k (𝟙 k) _).trans ?_
  rw [h6]
  rfl

/-- Followed by the underlying point and evaluation at the framed point, the map is evaluation
at the point with the structure of the frame under the base point of `u`. -/
theorem comparison_forget_evalPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    fixedPointsComparison (C := C) χ E hφ u ≫ homotopyFixedPoints.forget _ _ ≫
        PBordFrGamma.evalPoint n C =
      PBordStrGamma.evalPoint (φ (basePoint u)).proj (φ (basePoint u)).snd C := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  refine NatTrans.ext (funext fun k => ?_)
  ext T
  exact (congrArg ((PBordFrGamma.evalPoint n C).app k) (forget_comparison_app hφ u k T)).trans
    (FrameEvaluationSanity.evalPoint_evalFrames C _ _ k T)

/-- The comparison maps of any two choices of the equivariant map are homotopic. -/
theorem comparison_homotopic
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u u' : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    ∃ H, SSet.ι₀ ≫ H = fixedPointsComparison (C := C) χ E hφ u ∧
      SSet.ι₁ ≫ H = fixedPointsComparison (C := C) χ E hφ u' :=
  exists_homotopy_precomp hφ u u'

/-- For every classifying pair an equivariant map exists, and every other one gives a homotopic
comparison map. -/
theorem exists_comparison
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    ∃ u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌,
      ∀ u', ∃ H, SSet.ι₀ ≫ H = fixedPointsComparison (C := C) χ E hφ u ∧
        SSet.ι₁ ≫ H = fixedPointsComparison (C := C) χ E hφ u' := by
  obtain ⟨u⟩ := nonempty_equivariantHom_of_free
    (G := ContinuousMap.yonedaPresheaf extSimplexTop G)
    (fun _ p => smulApp_universalSpace_injective _ p)
    (extSing.exists_boundary_filler (X := P) hφ.2.1.1 hφ.2.1.2)
  exact ⟨u, fun u' => comparison_homotopic hφ u u'⟩

/-- The map through the chosen comparison is homotopic to the map through every other one. -/
theorem comparison_default_homotopic
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    ∃ H, SSet.ι₀ ≫ H = fixedPointsComparison (C := C) χ E hφ ∧
      SSet.ι₁ ≫ H = fixedPointsComparison (C := C) χ E hφ u :=
  comparison_homotopic hφ _ u

/-- The total space of a classifying pair serves as universal space: restriction along any
equivariant map from the simplicial universal space is a weak equivalence, whatever the target. -/
theorem isWeakEquivalence_precomp
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Y : SSet.{0}) [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop G) Y]
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :
    IsWeakEquivalence (homotopyFixedPoints.precomp (Y := Y) u) :=
  homotopyFixedPoints.isWeakEquivalence_precomp (CobordismLow.smulApp_extSing_injective hφ.1)
    (extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2) u

/-- Whatever the equivariant map, the comparison map is a weak equivalence exactly when the map
to the equivariant families on the total space of the pair is one. -/
theorem comparison_isWeakEquivalence_iff
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    IsWeakEquivalence (fixedPointsComparison (C := C) χ E hφ u) ↔
      IsWeakEquivalence (PBordStrGamma.toHomotopyFixedPoints (A := C) χ E hφ) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  exact ⟨(isWeakEquivalence_precomp hφ _ u).of_comp_right,
    fun h => h.comp (isWeakEquivalence_precomp hφ _ u)⟩

/-- For `G = O(n)`, with the frames of a bundle as classifying pair, the image of `T` at a simplex
`e` of the universal space is the restriction of `T` along the frames `u e` themselves. -/
theorem comparison_orthogonalGroup
    (hφ : Bundle.IsClassifyingReduction
      ((ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) :
        Matrix.orthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.orthonormalFrameBundle n E).proj id)
    (u : (homotopyFixedPoints
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace)) _⦋0⦌)
    (c d : SimplexCategoryᵒᵖ) (b : c ⟶ d)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj c)
    (e : (homotopyFixedPoints.universalSpace
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))).obj d) :
    ((fixedPointsComparison (C := C)
        (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ)) E hφ u).app c T).1.app d b e =
      ((PBordStrGamma.evalFrames n E C).app c T).1.app d b
        (u.1.app d ((c.unop.const ⦋0⦌ 0).op ≫ b) e) :=
  comparison_app_val_app hφ u c d b T e

end General

section Reflection

open Bundle

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) E]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {χ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ} {P : Type} [TopologicalSpace P] [MulAction G P]
  [ContinuousSMul G P] {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle 1 E).TotalSpace}

/-- The value at the point of the underlying theory of an image is the value of the theory at the
point with the frame under the base point of the equivariant map, for a line bundle. -/
theorem comparison_underlyingValue {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin 1) ℝ) pr φ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1) C).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 1 C χ
    (PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌) ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
        ((fixedPointsComparison χ E hφ u).app (op ⦋0⦌) Z)) =
      (PBordStrGamma.evalPoint (φ (basePoint u)).proj (φ (basePoint u)).snd C).app (op ⦋0⦌) Z := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 1 C χ
  exact (congrArg ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌))
    (forget_comparison_app hφ u (op ⦋0⦌) Z)).trans
    (FrameEvaluationSanity.evalPoint_evalFrames C (φ (basePoint u)).proj
      (φ (basePoint u)).snd (op ⦋0⦌) Z)

/-- Example 2.4.28 of the source, in a group: where some element of `G` goes to the reflection of
the line, as for `G = O(1)`, the fixed point of a theory has a value at the point that is its own
dual, an element equal to its inverse. -/
theorem comparison_selfDual {A : Type} [AddCommGroup A]
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin 1) ℝ) pr φ)
    (g : G) (hg : χ g = -1)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1)) E 1 1)
      ((gammaConst 1).obj (AddCommMonCat.of A))).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 1
      ((gammaConst 1).obj (AddCommMonCat.of A)) χ
    gammaConst.toElement ((PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of A))).app
        (op ⦋0⦌) ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
          ((fixedPointsComparison χ E hφ u).app (op ⦋0⦌) Z))) =
      -gammaConst.toElement ((PBordFrGamma.evalPoint 1
        ((gammaConst 1).obj (AddCommMonCat.of A))).app
        (op ⦋0⦌) ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
          ((fixedPointsComparison χ E hφ u).app (op ⦋0⦌) Z))) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 1
      ((gammaConst 1).obj (AddCommMonCat.of A)) χ
  have hv : (PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌)
      ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌)
        ((fixedPointsComparison χ E hφ u).app (op ⦋0⦌) Z)) =
      (PBordStrGamma.evalPoint (φ (basePoint u)).proj (φ (basePoint u)).snd
        ((gammaConst 1).obj (AddCommMonCat.of A))).app (op ⦋0⦌) Z :=
    comparison_underlyingValue hφ u Z
  rw [hv]
  set b : OrthonormalFrameB 1 E := φ (basePoint u) with hb
  have hP : PathConnectedSpace P := by
    have := hφ.2.1.2 0 (basePoint u)
    exact pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨⟦basePoint u⟧⟩, ⟨fun a c =>
      (HomotopyGroup.pi0EquivZerothHomotopy (X := P) (x := basePoint u)).symm.injective
        (Subsingleton.elim _ _)⟩⟩
  have hj : Joined b ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • b) := by
    have h := (PathConnectedSpace.joined (basePoint u) (g • basePoint u)).map hφ.2.2.1
    rw [hφ.2.2.2.2] at h
    exact hg ▸ h
  have e := congrArg (π₀DiscreteEquiv (Fin 1 → A))
    (PointEvaluationSanity.π₀_mk_strEvalPoint_eq_of_joined Z hj)
  erw [π₀DiscreteEquiv_mk, π₀DiscreteEquiv_mk] at e
  exact eq_neg_of_add_eq_zero_left ((congrArg (_ + ·) (congrArg gammaConst.toElement e)).trans
    (PointEvaluationSanity.strEvalPoint_add_neg_frame Z b))

end Reflection

section TrivialGroup

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- For the trivial group over the point the underlying point is inverse to the map on the left:
framed theories are given back. -/
theorem comparison_forget_trivial
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C (1 : PUnit →ₜ* _)
    fixedPointsComparison (C := C) (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (isClassifyingReduction_standardFrame n)
        u ≫ homotopyFixedPoints.forget _ _ = 𝟙 _ :=
  comp_forget_standardFrame u

/-- For the trivial group over the point the map is an isomorphism. -/
theorem isIso_comparison_trivial
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C (1 : PUnit →ₜ* _)
    IsIso (fixedPointsComparison (C := C) (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (isClassifyingReduction_standardFrame n)
      u) :=
  isIso_comp_precomp_standardFrame u

/-- For the trivial group over the point the map through the chosen comparison gives the framed
theories back. -/
theorem isIso_comparison_default_trivial :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C (1 : PUnit →ₜ* _)
    IsIso (fixedPointsComparison (C := C) (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      (isClassifyingReduction_standardFrame n)) :=
  isIso_comparison_trivial _

/-- The two constant theories with values in the truth values stay apart. -/
theorem comparison_constTheory_iff (n : ℕ)
    (u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)
      (ContinuousMap.yonedaPresheaf extSimplexTop PUnit)) _⦋0⦌) (b b' : Bool) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (boolTarget n) (1 : PUnit →ₜ* _)
    SSet.π₀.mk ((fixedPointsComparison (C := boolTarget n)
        (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (isClassifyingReduction_standardFrame n)
        u).app (op ⦋0⦌) (PBordFrGamma.constTheory n b)) =
      SSet.π₀.mk ((fixedPointsComparison (C := boolTarget n)
        (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (isClassifyingReduction_standardFrame n)
        u).app (op ⦋0⦌) (PBordFrGamma.constTheory n b')) ↔ b = b' :=
  π₀_mk_fixedPoint_constTheory_iff n u b b'

end TrivialGroup

section Line

/-- On the line, equivariant maps through two points give different comparison maps: on the
identity theory their values at the point lie over different points. -/
theorem comparison_line_ne :
    ∀ u u' : (homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (⊥ : Subgroup ℝˣ))
        (ContinuousMap.yonedaPresheaf extSimplexTop ℝ)) _⦋0⦌,
      (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u = ContinuousMap.const _ 0 →
      (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u' = ContinuousMap.const _ 1 →
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 1
        (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 1))) 1 1)
        (1 : (⊥ : Subgroup ℝˣ) →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ)
      fixedPointsComparison
          (C := PBordStrGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 1))) 1 1)
          (1 : (⊥ : Subgroup ℝˣ) →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ)
          (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 1)))
          (isClassifyingReduction_line 1) u ≠
        fixedPointsComparison
          (1 : (⊥ : Subgroup ℝˣ) →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ)
          (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 1)))
          (isClassifyingReduction_line 1) u' := by
  intro u u' hu hu' h
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 1
    (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 1))) 1 1)
    (1 : (⊥ : Subgroup ℝˣ) →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ)
  have e := (comparison_forget_evalPoint (χ := (1 : (⊥ : Subgroup ℝˣ) →ₜ* _))
    (isClassifyingReduction_line 1) u).symm.trans
      ((congrArg
          (fun f => f ≫ homotopyFixedPoints.forget _ _ ≫ PBordFrGamma.evalPoint 1 _) h).trans
        (comparison_forget_evalPoint (χ := (1 : (⊥ : Subgroup ℝˣ) →ₜ* _))
          (isClassifyingReduction_line 1) u'))
  have e1 := congrArg (fun f => f.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))) e
  have e2 := ((PointEvaluationSanity.strEvalPoint_ofNatTrans_id _ _).symm.trans e1).trans
    (PointEvaluationSanity.strEvalPoint_ofNatTrans_id _ _)
  have e3 : basePoint u = basePoint u' := FramedPointSanity.strPoint_proj_injective e2
  have h0 : basePoint u = 0 :=
    (congrArg (extSing.vertexEquiv ℝ) hu).trans ((extSing.vertexEquiv ℝ).apply_symm_apply 0)
  have h1 : basePoint u' = 1 :=
    (congrArg (extSing.vertexEquiv ℝ) hu').trans ((extSing.vertexEquiv ℝ).apply_symm_apply 1)
  exact zero_ne_one (h0.symm.trans (e3.trans h1))

end Line

section Circle

open Bundle.ClassifyingReductionSanity

attribute [local instance] FixedPointTheorySanity.continuousSMul_zmultiples

/-- On the circle the comparison maps for equivariant maps through `1` and through `0` differ on
the identity theory: the rotation between their frames is seen. -/
theorem comparison_circle_ne :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
      (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2) rotationHom
    fixedPointsComparison
        (C := PBordStrGamma (EuclideanSpace ℝ (Fin 2))
          (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2) rotationHom
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) circle_rotation.1
        (lineFixedPoint 1) ≠
      fixedPointsComparison rotationHom
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) circle_rotation.1
        (lineFixedPoint 0) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2
    (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2) rotationHom
  intro h
  have h1 := congrArg (fun f => f.app (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) 2 2)))) h
  dsimp only at h1
  rw [comparison_app (χ := rotationHom) circle_rotation.1,
    comparison_app (χ := rotationHom) circle_rotation.1] at h1
  exact circle_underlying_fixedPoint_id_ne (congrArg (underlying (χ := rotationHom)) h1)

end Circle

end CobordismLurie.StructureGroupSanity
