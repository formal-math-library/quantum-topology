import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CornerBox
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CornerRoundDisc
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CornerTop
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutLifts
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutMiddle

/-!
# Every cut of a round disc lifts to the orbits of minima

A round disc has data along a point of the bundle, and a cut of its circle has a middle interval
between the critical values.  The corner of these data is in the component of the cap, so the
cut lifts with the path of tilted caps, and there counits are universal caps.

## Main results

* `CobordismProgram.Oriented.exists_roundCut_lift`: the lift of a cut of a round disc.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Bundle
open Canon Canon.Bordism HigherCat HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Local (Index part pairCorner)
open CobordismLow.Slices (directionSimplices)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells framedModObj isModHom_id_framedSpace
  isModHom_framedFst isModHom_framedSnd

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] {pr : Q → X}
  {φ : C(Q, OrthonormalFrameB 2 E)}
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)
  (hpr : IsPrincipalBundle SO₂ pr) (hproj : ∀ q, (φ q).proj = pr q)

omit [ContinuousSMul SO₂ Q] in
include hproj hpr in
/-- A disc has data along a point of the bundle. -/
theorem exists_discData_vertex (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    ∃ (q : (extComplex Q) _⦋0⦌) (v : StableTuple 2) (c : Fin 2 → ℝ), IsOrthonormalPair v ∧
      c 0 ^ 2 + c 1 ^ 2 ≤ 1 ∧
      ∀ s, IsDiscData k.1.1 s (φ ((show C(ExtSimplex 0, Q) from q) s)) v c := by
  obtain ⟨q, hq⟩ := exists_extSimplex_lift (fun b ↦
    let ⟨e, he, _⟩ := hpr b
    ⟨e, he⟩) (discBasePoints (p := k.1.1) k.2)
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨β, v, c, hd⟩ := exists_isDiscData (p := k.1.1) k.2 s₀
  obtain ⟨v', c', hd'⟩ := hd.exists_data (β' := φ (q s₀))
    ((hproj _).trans ((hq s₀).trans (hd.discBasePoints_eq k.2)))
  refine ⟨q, v', c', hd'.1, hd'.2.1, fun s ↦ ?_⟩
  obtain rfl : s = s₀ := Subsingleton.elim _ _
  exact hd'

include hφ in
/-- **Every cut of a round disc lifts to the orbits of minima**, and at the lift a theory is a
counit exactly when it has a universal cap. -/
theorem exists_roundCut_lift {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌)
    (hne : Nonempty Q) (hQ : ∀ (k : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi k Q q))
    (q₀ : (extComplex Q) _⦋0⦌) (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ ↦ ⦋2⦌)) _⦋0⦌) (h : IsCircleCut E k T) :
    ∃ (L₀ L : SSet.{0}) (e : L₀ ⟶ L) (γ : L ⟶ (roundDiscs E : SSet.{0}))
      (dt : (Functor.const (Ends × UnitalArrowShape)).obj L ⟶ unitalCellIndex ⋙ reversedMinima Q)
      (k₀ : L₀ ⟶ (untiltedDiscs E : SSet.{0})) (l : L _⦋0⦌)
      (T' : ((reversedMinima Q).obj (lowIndex.obj cutIndex)) _⦋0⦌),
      HigherCat.IsWeakEquivalence e ∧
        IsFamilyMap γ (Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ)) dt
          (pushFamily (roundDiscFaces E) (noncompactToClasses E)) ∧
        k₀ ≫ SSet.Subcomplex.homOfLE (untiltedDiscs_le E) = e ≫ γ ∧
        (Functor.const (Ends × UnitalArrowShape)).map (k₀ ≫ untiltedOrbits φ hφ hpr hproj) ≫
            movedCaps (snd (extComplex Q) (frameParams 2)) (forgetFrameMinimum Q) =
          (Functor.const _).map e ≫ dt ∧
        γ.app _ l = k ∧
        ((noncompactToClasses E).app (lowIndex.obj cutIndex)).app _ T =
          ((rotMinimumToClasses φ hφ).app (backIndex.obj (lowIndex.obj cutIndex))).app _ T' ∧
        ((reversedMinima Q).map (lowIndex.map cutToArrow)).app _ T' =
          ((familyFace dt 0).app ⟨(1, none), Or.inl rfl⟩).app _ l ∧
        ∀ Z, IsCounitCut dt C ((evalFamily dt (Functor.uncurry.obj C)).app _ Z) l T' ↔
          SSet.π₀.mk Z ∈ universalTheories hC s q₀ := by
  obtain ⟨q, v, c, hv, hc, hd⟩ := exists_discData_vertex hpr hproj k
  obtain ⟨lo, hi, hlt, hlo, hhi, hmid⟩ := exists_middle_roundCut h
    (β := φ ((show C(ExtSimplex 0, Q) from q) (ExtSimplex.vertex 0))) fun s ↦ by
      obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
      exact hd _
  let D : CornerData Unit :=
    { plane := ContinuousMap.const _ v, tilt := ContinuousMap.const _ c
      low := ContinuousMap.const _ lo, high := ContinuousMap.const _ hi
      coords := hv.choose
      indep := fun _ ↦ hv.linearIndependent
      eq_zero := fun _ j r ↦ hv.choose_spec.1 j r
      tilt_le := fun _ ↦ hc, low_lt_high := fun _ ↦ hlt, low_sq_le := fun _ ↦ hlo
      high_sq_le := fun _ ↦ hhi }
  exact exists_cutLift hφ hpr hproj hC s hne hQ q₀ k T hd hv hc (D.cornerAt ()) (D.cornerCut ())
    (fun G ↦ isHomotopic_precomp_cornerAt_cornerCap D () s G)
    (CornerData.map_boxIndexHom_discAtTop D () rfl rfl _ _ _) (D.map_topIndexHom_cornerCut ())
    (D.strNcToUpper_app_eq_cornerCut () φ hφ h q hd hmid)

end CobordismProgram.Oriented

end
