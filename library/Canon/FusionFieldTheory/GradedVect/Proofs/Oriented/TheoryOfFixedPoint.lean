/-
The field theory on bordisms with a structure group of a homotopy fixed point.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bordism.Higher.FixedPointTheory
import Canon.Bordism.Higher.StructureGroup.Proofs.FramedImplies
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.FramedTheory
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.Lemmas.HigherCat.KanEdge

/-!
# The field theory of a homotopy fixed point

Restriction along the frames is a weak equivalence into every symmetric monoidal complete
`n`-fold Segal space, whether or not it has duals. Hence every homotopy fixed point of a
structure group on the framed field theories has a field theory on the bordisms with the
structure, and the values at the point of the two agree up to equivalence.

## Main results

* `FusionFieldTheory.isWeakEquivalence_evalFrames`
* `FusionFieldTheory.isWeakEquivalence_toHomotopyFixedPoints`
* `FusionFieldTheory.exists_isTheoryOfFixedPoint_isEquivalentObj`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
  CobordismGeneral.StructureGroup

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- Restriction along the frames is a weak equivalence into every symmetric monoidal complete
`n`-fold Segal space; no duals are needed. -/
theorem isWeakEquivalence_evalFrames (hA : IsSymmetricMonoidalComplete A) :
    IsWeakEquivalence (PBordStrGamma.evalFrames n E A) :=
  CobordismLow.isWeakEquivalence_evalFrames_of_isLocal E A
    (CobordismLow.isLocal_frameOrbitsToBord_of_top E fun _ _ _ hU hV hT =>
      CobordismLow.Tower.isLocal_stageTowerι_of_isOpen
        (fun i => CobordismLow.isOpen_coverValues _ _ hU hV i)
        fun σ p => CobordismLow.exists_coverValues _ _ hT
          ((σ.str : Canon.Bordism.TangentField _ σ.family.total).isAdmissible p).2) hA

omit [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The values of a field theory at the points with the structures of two frames joined by a
path lie in one path component of the objects of the target. -/
theorem π₀_mk_evalPoint_eq_of_joined
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    {b b' : Bundle.OrthonormalFrameB n E} (hb : Joined b b') :
    SSet.π₀.mk (X := (A.obj (1 : ℕ)).core)
        ((PBordStrGamma.evalPoint b.proj b.basis A).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((PBordStrGamma.evalPoint b'.proj b'.basis A).app (op ⦋0⦌) Z) := by
  obtain ⟨σ, rfl, rfl⟩ := (extSing.exists_edge_iff_joined b b').2 hb
  have e := SSet.π₀.sound (SSet.Edge.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop
    (Bundle.OrthonormalFrameB n E)) σ (extSing_δ_one_edge σ) (extSing_δ_zero_edge σ))
  have h₁ := congrArg
    (SSet.mapπ₀ (PBordStrGamma.restrictFrames Z ≫ PBordFrGamma.evalPoint n A)) e
  have h₂ := ((SSet.mapπ₀_mk (PBordStrGamma.restrictFrames Z ≫ PBordFrGamma.evalPoint n A)
    _).symm.trans h₁).trans (SSet.mapπ₀_mk _ _)
  exact ((congrArg SSet.π₀.mk (PBordStrGamma.evalObj_restrictFrames Z _)).symm.trans h₂).trans
    (congrArg SSet.π₀.mk (PBordStrGamma.evalObj_restrictFrames Z _))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
  {Q : Type} [TopologicalSpace Q] [MulAction G Q] [ContinuousSMul G Q] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- For a classifying pair, the map from the field theories on bordisms with the structure to
the equivariant maps from the total space is a weak equivalence into every symmetric monoidal
complete target: it is restriction along the frames followed by an isomorphism. -/
theorem isWeakEquivalence_toHomotopyFixedPoints (hA : IsSymmetricMonoidalComplete A)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    IsWeakEquivalence (PBordStrGamma.toHomotopyFixedPoints (A := A) χ E hφ) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  have := isIso_restrictAlong χ ⟨φ, hφ.2.2.1⟩ hφ.2.2.2.2
    (symmMonoidalFun (PBordFrGamma n n) A).core hφ.1
    (Bundle.orthonormalFrameBundle n E).isPrincipalBundle hφ.2.2.2.1
  exact (isWeakEquivalence_evalFrames E hA).comp (@isWeakEquivalence_of_isIso _ _ _ this)

omit [T2Space X] [Topology.CWComplex (Set.univ : Set X)] [IsTopologicalGroup G]
  [ContinuousSMul G Q] in
/-- The total space of a classifying pair is path connected. -/
theorem joined_of_isClassifyingReduction
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (q q' : Q) : Joined q q' := by
  have h₀ : Subsingleton (HomotopyGroup.Pi 0 Q q) := hφ.2.1.2 0 q
  have h₁ : Subsingleton (ZerothHomotopy Q) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := Q) (x := q)).symm.subsingleton
  exact Quotient.exact (h₁.elim (Quotient.mk _ q) (Quotient.mk _ q'))

omit [T2Space X] [Topology.CWComplex (Set.univ : Set X)] in
/-- A field theory of a homotopy fixed point has, at the point framed by the image of any point
of the total space, a value in the path component of the value at the point of the underlying
framed field theory. -/
theorem π₀_mk_evalPoint_of_isTheoryOfFixedPoint
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌)
    (hZ : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h) (q : Q) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    SSet.π₀.mk (X := (A.obj (1 : ℕ)).core)
        ((PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ q)) (φ q).snd
          A).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨u, e⟩ := hZ
  let F := homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop G)
    (symmMonoidalFun (PBordFrGamma n n) A).core
  -- the point of `Q` underlying `u`
  let q₀ : Q := extSing.vertexEquiv Q ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u)
  have hu : (homotopyFixedPoints.forget (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)).app (op ⦋0⦌) u =
      ContinuousMap.const _ q₀ :=
    ((extSing.vertexEquiv Q).symm_apply_apply _).symm
  have hval : ∀ b : Bundle.OrthonormalFrameB n E,
      (PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
          ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ b)) =
        (PBordStrGamma.evalPoint b.proj b.basis A).app (op ⦋0⦌) Z :=
    fun b => PBordStrGamma.evalObj_restrictFrames Z b
  have hunder : F.app (op ⦋0⦌) ((homotopyFixedPoints.precomp u).app (op ⦋0⦌)
        ((PBordStrGamma.toHomotopyFixedPoints χ E hφ).app (op ⦋0⦌) Z)) =
      (PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ (φ q₀)) := by
    rw [homotopyFixedPoints.forget_precomp_app_zero, hu]
    have e₀ : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change (PBordStrGamma.restrictFramesMap E A).app (op ⦋0⦌)
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map (𝟙 _) Z,
          _) = (PBordStrGamma.restrictFramesMap E A).app (op ⦋0⦌)
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).core.map
          (⦋0⦌.const ⦋0⦌ 0).op Z, _)
    rw [e₀]
    rfl
  have e₁ := congrArg (SSet.mapπ₀ (F ≫ PBordFrGamma.evalPoint n A)) e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₁
  refine Eq.trans ?_ (Eq.trans (congrArg SSet.π₀.mk
    ((congrArg ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)) hunder).trans (hval (φ q₀)))).symm e₁)
  exact π₀_mk_evalPoint_eq_of_joined E Z
    ((joined_of_isClassifyingReduction E χ hφ q q₀).map hφ.2.2.1)

/-- **The field theory of a homotopy fixed point**: for a symmetric monoidal complete target,
with or without duals, every homotopy fixed point of the structure group on the framed field
theories has a field theory on the bordisms with the structure, and every object equivalent to
the value at the point of the fixed point is equivalent to the value of that field theory at
the point framed by the image of any point of the total space. -/
theorem exists_isTheoryOfFixedPoint_isEquivalentObj (hA : IsSymmetricMonoidalComplete A)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌)
    (x : (A.obj (1 : ℕ)).Obj)
    (hx : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
      IsEquivalentObj (A.obj (1 : ℕ))
        ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) x) :
    ∃ Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj,
      PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h ∧
        ∀ q : Q, IsEquivalentObj (A.obj (1 : ℕ))
          ((PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ q)) (φ q).snd
            A).app (op ⦋0⦌) Z) x := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  obtain ⟨u⟩ := nonempty_homotopyFixedPoints_extSing (G := G) hφ.2.1.1 hφ.2.1.2
  have hw := (isWeakEquivalence_toHomotopyFixedPoints (A := A) E χ hA hφ).comp
    (homotopyFixedPoints.isWeakEquivalence_precomp
      (Y := (symmMonoidalFun (PBordFrGamma n n) A).core)
      (CobordismLow.smulApp_extSing_injective hφ.1)
      (extSing.exists_boundary_filler hφ.2.1.1 hφ.2.1.2) u)
  obtain ⟨z, hz⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk h)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective z
  have hZ : PBordStrGamma.IsTheoryOfFixedPoint χ E hφ Z h :=
    ⟨u, (SSet.mapπ₀_mk _ _).symm.trans hz⟩
  refine ⟨Z, hZ, fun q => ?_⟩
  have hc := hA.2 (1 : ℕ)
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 ?_
  exact (π₀_mk_evalPoint_of_isTheoryOfFixedPoint E χ hφ Z h hZ q).trans
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hx)

end FusionFieldTheory

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

end FusionFieldTheory
