import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitComponents
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.EvaluationCaps
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.StructureTransfer

/-!
# Theories on the noncompact part of the oriented surfaces as counit lifts

Given a reduction `Q` of the frames to the rotations, caps over parameters comparable with the
round discs without tilt, and a lift of every cut of a round disc to the orbits of minima along
which counits are read as universal caps, evaluation at the round discs is a weak equivalence
onto the Calabi–Yau objects.

## Main definitions

* `CobordismProgram.Oriented.universalTheories`: the theories with a universal cap.
* `CobordismProgram.Oriented.noncompactToClasses E`: the comparison with classes of frames.

## Main results

* `CobordismProgram.Oriented.exists_equivalence_of_cutLifts`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Bundle Canon Canon.Bordism
open HigherCat HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Local (Index)
open CobordismLow.Slices (directionSimplices)
open CobordismGeneral.Values (revTarget isSymmetricMonoidalComplete_revTarget)
open CobordismProgram.Noncompact (upperSub LiftsTo)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]

/-- The orbits of minima and the reduced bundle, read backwards. -/
abbrev reversedMinima (Q : Type) [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] :
    Index 2 ⥤ SSet.{0} :=
  backIndex ⋙ PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q)

/-- The theories on the reversed orbits of minima with a universal cap at a point. -/
def universalTheories (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌)
    (q₀ : (extComplex Q) _⦋0⦌) :
    Set (SSet.π₀ (coherentNat (reversedMinima Q) (Functor.uncurry.obj C))) :=
  SSet.mapπ₀ (back _ (Functor.uncurry.obj C)) ⁻¹' (SSet.mapπ₀ (coherentNat.precomp
    (vertexPairs (extComplex SO₂) minimumSub.toDiagram q₀)
      (Functor.uncurry.obj ((revTarget (1 : Fin 2)).obj C))) ⁻¹'
        universalCapClasses (isSymmetricMonoidalComplete_revTarget (1 : Fin 2) hC) s)

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- The noncompact part as the reversed surfaces with classes of frames meeting their upper
cuts. -/
abbrev noncompactToClasses : Functor.uncurry.obj (ncPart E) ⟶
    backIndex ⋙ (upperSub (structureClassType 2 (OrthonormalFrameB 2 E))).toDiagram :=
  strNcToUpper (Homeomorph.refl (OrthonormalFrameB 2 E)) fun _ _ ↦ rfl

variable {E} [T2Space X] [Topology.CWComplex (univ : Set X)] {pr : Q → X}
  (φ : C(Q, OrthonormalFrameB 2 E))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)
  {P : SSet.{0}} [ModObj (extComplex SO₂) P] [IsModHom (extComplex SO₂) (𝟙 P)]
  (h : P ⟶ frameParams 2) [IsModHom (extComplex SO₂) h]
  [SSet.KanComplex (orbitSSet (extComplex SO₂) P)]
  (p : PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram P ⟶
    PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q))

/-- The caps over parameters, in the reversed orbits of minima of the reduced bundle. -/
abbrev movedCaps : (Functor.const (Ends × UnitalArrowShape)).obj (orbitSSet (extComplex SO₂) P) ⟶
    unitalCellIndex ⋙ reversedMinima Q :=
  pushFamily (orbitCapDiscs h) (Functor.whiskerLeft backIndex p)

/-- **Theories on the noncompact part are the counit lifts**, given the comparison of the round
discs with the caps and the lifts of their cuts. -/
theorem exists_equivalence_of_cutLifts (hC : IsSymmetricMonoidalComplete C)
    (s : directionSimplices _⦋0⦌) (hpr : IsPrincipalBundle SO₂ pr)
    (hproj : ∀ q, (φ q).proj = pr q) (hne : Nonempty Q)
    (hQ : ∀ (k : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi k Q q)) (q₀ : (extComplex Q) _⦋0⦌)
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (x : P.obj c), Function.Injective
      fun g : (extComplex SO₂).obj c ↦ smulApp (extComplex SO₂) P g x)
    (hp : ∀ d, HigherCat.IsWeakEquivalence (p.app d))
    {K₀ : SSet.{0}} {ι : K₀ ⟶ (roundDiscs E : SSet.{0})} (hι : HigherCat.IsWeakEquivalence ι)
    {a : K₀ ⟶ orbitSSet (extComplex SO₂) P} (ha : HigherCat.IsWeakEquivalence a)
    (hfac : (Functor.const (Ends × UnitalArrowShape)).map a ≫ pushFamily (movedCaps h p)
        (Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ)) =
      comparedFamily (roundDiscFaces E) (noncompactToClasses E) ι)
    (hlift : ∀ k T, IsCircleCut E k T → ∃ (L₀ L : SSet.{0}) (e : L₀ ⟶ L)
      (γ : L ⟶ (roundDiscs E : SSet.{0}))
      (dt : (Functor.const (Ends × UnitalArrowShape)).obj L ⟶ unitalCellIndex ⋙ reversedMinima Q)
      (k₀ : L₀ ⟶ K₀) (l : L _⦋0⦌) (T' : ((reversedMinima Q).obj (lowIndex.obj cutIndex)) _⦋0⦌),
      HigherCat.IsWeakEquivalence e ∧
        IsFamilyMap γ (Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ)) dt
          (pushFamily (roundDiscFaces E) (noncompactToClasses E)) ∧
        k₀ ≫ ι = e ≫ γ ∧
        (Functor.const (Ends × UnitalArrowShape)).map (k₀ ≫ a) ≫ movedCaps h p =
          (Functor.const _).map e ≫ dt ∧
        γ.app _ l = k ∧
        ((noncompactToClasses E).app (lowIndex.obj cutIndex)).app _ T =
          ((rotMinimumToClasses φ hφ).app (backIndex.obj (lowIndex.obj cutIndex))).app _ T' ∧
        ((reversedMinima Q).map (lowIndex.map cutToArrow)).app _ T' =
          ((familyFace dt 0).app ⟨(1, none), Or.inl rfl⟩).app _ l ∧
        ∀ Z, IsCounitCut dt C ((evalFamily dt (Functor.uncurry.obj C)).app _ Z) l T' ↔
          SSet.π₀.mk Z ∈ universalTheories hC s q₀)
    (hcut : ∃ k T, IsCircleCut E k T) :
    ∃ F : (symmMonoidalFun (ncPart E) C).core ⟶ (calabiYauSpace E C hC : SSet.{0}),
      F ≫ (calabiYauSpace E C hC).ι = evalDiscs E C hC ∧ HigherCat.IsWeakEquivalence F := by
  let G := Functor.uncurry.obj C
  have hG := (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  have hπ := OrthonormalFrameB.isPrincipalBundle_proj (n := 2) (E := E)
  let proj : C(OrthonormalFrameB 2 E, X) := ⟨_, hπ.continuous⟩
  have hlowp : HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft lowIndex (Functor.whiskerLeft backIndex p)) (lowIndex ⋙ G)) :=
    Bridge.isWeakEquivalence_precomp (fun _ ↦ hp _) fun _ ↦ hG _
  have heval : HigherCat.IsWeakEquivalence (evalFamily (movedCaps h p) G) := by
    have hcap := isWeakEquivalence_evalFamily_orbitCapDiscs h hfree hC
      (isWeakEquivalence_toUnit_zero hC.1)
    have hm := isWeakEquivalence_discMap (isFamilyMap_push (orbitCapDiscs h)
      (Functor.whiskerLeft backIndex p)) hG (isWeakEquivalence_of_isIso _) hlowp
    refine hm.of_comp_right ?_
    rw [← precomp_evalFamily_discMap]
    exact (Bridge.isWeakEquivalence_precomp
      (α := Functor.whiskerLeft backIndex p) (fun _ ↦ hp _) hG).comp hcap
  have hchain : FamilyChain (roundDiscFaces E) (movedCaps h p) G (noncompactToClasses E)
      (Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ)) ι a :=
    { kan := hG
      fac := hfac
      theories_s := Bridge.isWeakEquivalence_precomp
        (fun d ↦ isWeakEquivalence_strNcToUpper_app _ _ d) hG
      low_s := Bridge.isWeakEquivalence_precomp
        (α := Functor.whiskerLeft lowIndex (noncompactToClasses E))
        (fun d ↦ isWeakEquivalence_strNcToUpper_app _ _ _) fun _ ↦ hG _
      low_u := isWeakEquivalence_precomp_lowIndex_reversed_rotMinimumToClasses hC φ hφ
        (show IsPrincipalBundle O₂ ⇑proj from hπ) hpr hproj
      params_ι := hι
      params_a := ha
      eval := heval }
  let W := universalTheories hC s q₀
  have hW : LiftsTo W (coherentNat.precomp
      (Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ)) G) :=
    liftsTo_precomp_back _ hG (liftsTo_precomp_rotMinimumToClasses
      (isSymmetricMonoidalComplete_revTarget (1 : Fin 2) hC) s φ hφ
      (show IsPrincipalBundle O₂ ⇑proj from hπ) hpr hproj hne hQ q₀)
  refine exists_equivalence_calabiYauSpace E hC hG (hchain.liftsTo_evalFamily W hW) fun y ↦ ?_
  obtain ⟨y₁, yO, Z, h₁, hO, hZ, hmem⟩ := hchain.exists_theory W y
  have key : ∀ k T, IsCircleCut E k T →
      (IsCounitCut (F := Functor.uncurry.obj (ncPart E)) (roundDiscFaces E) C y k T ↔
        SSet.π₀.mk Z ∈ W) := fun k T hkT ↦ by
    obtain ⟨L₀, L, e, γ, dt, k₀, l, T', he, hγ, hk₀, hend, hl, hT, hT', hcrit⟩ := hlift k T hkT
    rw [← hl]
    refine (hchain.isCounitCut_iff hC h₁ hO hZ e he γ dt hγ k₀ hk₀ hend l ?_ hT' hT).trans (hcrit Z)
    refine Eq.trans ?_ ((congrArg _ hl).trans hkT.1.symm).symm
    have e₁ : (ncPart E).map (lowIndex.map cutToArrow).1 = 𝟙 _ := (ncPart E).map_id _
    rw [Functor.uncurry_obj_map, e₁, NatTrans.id_app]
    exact (NatTrans.comp_app_apply _ _ _ _).trans rfl
  obtain ⟨k, T, hkT⟩ := hcut
  exact ⟨fun hy ↦ hmem.2 ((key k T hkT).1 (hy k T hkT)),
    fun hy k' T' hkT' ↦ (key k' T' hkT').2 (hmem.1 hy)⟩

end CobordismProgram.Oriented

end
