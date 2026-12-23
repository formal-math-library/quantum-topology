/-
The closed cell of the sphere under the theory of a selected fixed point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.UnitCell
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SpherePair
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SignReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.Pair
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.FixedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedSides
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.NonEmpty
import Canon.Lemmas.FusionFieldTheory.Stabilisation.TruncationPrecomp
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable

/-!
# The sphere is the unit

At the data of the selected point the moved oriented theory has, up to paths, the same value at
the square of the sphere as at a square without points. The stabilised theory of the selected
fixed point shares a component with it read through the signs of the frames, so it does not tell
the oriented sphere from nothing: the bimodule functor of the sphere is the identity of `Vect`.

## Main results

* `FusionFieldTheory.Normalisation.π₀_mk_evalAt_moved_sphereMember`: **the square of the sphere.**
* `FusionFieldTheory.Normalisation.nonempty_loopedTarget_iso_sphere`: **the sphere is the unit.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
open Canon.Bordism TensorCat CobordismLow
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap degenerateCell onesCells iteratedLooping
  loopIndex)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord fieldBordMap mapValue)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Extension (Signs sphereMember)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Stabilise
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Normalisation

section Value

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hD₃ : IsSymmetricMonoidalComplete D} {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : TwoDim.planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E₀ : FinTensorCat.{0, 0, 1} k}
  {T₀ : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E₀}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c₀ : FinBimodCat k (FinTensorCat.vect k) E₀}
  {x : (A.obj (1 : ℕ)).Obj}

/-- **The sphere has the value of nothing.** -/
theorem π₀_mk_evalAt_moved_sphereMember
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T₀ pp L h₁ h₂ c₀)
    (hcut : TwoDim.planeInclusion ≫ g = Functor.whiskerLeft forgetLast TwoDim.planeSlice ≫
      RotationSphere.forgetColour ≫ strictHom u)
    (hg : TwoDim.emptyPlane.ι ≫ g = toPoint TwoDim.emptyPlane.toDiagram ≫ π)
    (F : SelectedFixedPoint ι u π S.plane S.plane_restrict x)
    (y : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌)
    (hy : (y : StructuredFamily _ _ _ _).family.total = ∅) :
    SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1))
      (Local.Index.mk 1 (cellIndex 1 1)) sphereMember).app (op ⦋0⦌) F.moved) =
    SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj (D ⋙ truncation 2 1))
      (Local.Index.mk 1 (cellIndex 1 1)) y).app (op ⦋0⦌) F.moved) := by
  obtain ⟨hW, hWcap⟩ := Extension.π₀_mk_strictVertex_selectedCap_eq F.moved hD₃ hcut hg
    S.plane_regular S.plane_restrict F.moved_cuts F.moved_empty F.half_eq F.half_class S.plane_cap
  obtain ⟨k', hk', hcol, harr⟩ :=
    Extension.exists_selectedMinimum F.moved hD₃ hWcap S.square_image
  have hs := S.sphere F.moved F.moved_cuts F.moved_empty k' hk' hcol harr
  have hpt : ((strictHom F.moved).app _).app (op ⦋0⦌) y = pointCell π 1 1 := by
    have h := F.moved_empty
    rw [← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at h
    exact (congrArg (fun t => (t.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      (⟨y, hy⟩ : (orientedEmpty.toDiagram.obj _) _⦋0⦌)) (mapSpace.ofHom_injective h)).trans
      (congrArg ((π.app _).app (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
  have h := congrArg (SSet.mapπ₀ (Canon.InjectiveReplacement.counit
    (Functor.uncurry.obj (D ⋙ truncation 2 1)) (Local.Index.mk 1 (cellIndex 1 1))))
    (hs.trans (congrArg SSet.π₀.mk hpt.symm))
  refine (congrArg SSet.π₀.mk
    (TwoDim.counit_app_coherentNatIso (ofHom_strictHom _).symm _ sphereMember).symm).trans ?_
  refine ((SSet.mapπ₀_mk _ _).symm.trans (h.trans (SSet.mapπ₀_mk _ _))).trans ?_
  exact congrArg SSet.π₀.mk (TwoDim.counit_app_coherentNatIso (ofHom_strictHom _).symm _ y)

end Value

section Evaluation

variable {n : ℕ} {F B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {Y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (Ψ : Functor.uncurry.obj F ⟶ Y)

/-- A functor in the component of one read through a map of sources takes equal values, up to
paths, where the theory read has. -/
theorem π₀_mk_evalAt_eq_of_read (β : B ⟶ B')
    (m : (coherentNat Y (Functor.uncurry.obj B)) _⦋0⦌)
    (W : (symmMonoidalFun F B').Obj)
    (hW : SSet.π₀.mk (X := (symmMonoidalFun F B').core) (symmMonoidalFun.postcompObj β
        ((coherentNat.precomp (fst _ (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫ Ψ)
            _).app (op ⦋0⦌) m)) = SSet.π₀.mk W)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p q : ((F.obj (1 : ℕ)).obj K) _⦋0⦌)
    (h : SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
        ((Ψ.app (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) p)).app (op ⦋0⦌) m) =
      SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
        ((Ψ.app (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) q)).app (op ⦋0⦌) m)) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt B' K p).app (op ⦋0⦌) W) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B' K q).app (op ⦋0⦌) W) := by
  let M := (coherentNat.precomp (fst _ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫ Ψ)
    (Functor.uncurry.obj B)).app (op ⦋0⦌) m
  have key : ∀ y, SSet.π₀.mk (((β.app (1 : ℕ)).app K).app (op ⦋0⦌)
      ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
        ((Ψ.app (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) y)).app (op ⦋0⦌) m)) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B' K y).app (op ⦋0⦌) W) := fun y => by
    refine Eq.trans ?_ (π₀_mk_app_eq (symmMonoidalFun.evalAt B' K y) hW)
    refine congrArg SSet.π₀.mk (Eq.symm ?_)
    refine (congrArg (fun t => t.app (op ⦋0⦌) M) (coherentNat.postcomp_evalAt
      (Functor.uncurry.map β) (((1 : ℕ), K) : SegalGamma × _) _)).trans ?_
    exact congrArg _ (congrArg (fun t => t.app (op ⦋0⦌) m) (coherentNat.precomp_evalAt
      (fst _ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) ≫ Ψ)
      (((1 : ℕ), K) : SegalGamma × _) _))
  exact (key p).symm.trans ((π₀_mk_app_eq ((β.app (1 : ℕ)).app K) h).trans (key q))

/-- The value of a restricted functor at a cell. -/
theorem evalAt_truncationPrecomp {P' A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (T : F ⟶ P' ⋙ NUpleSimplicialSpace.truncation n 1) (Z : (symmMonoidalFun P' A).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (y : ((F.obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt (A ⋙ NUpleSimplicialSpace.truncation n 1) K y).app (op ⦋0⦌)
        ((Stabilise.truncationPrecomp T A).app (op ⦋0⦌) Z) =
      (symmMonoidalFun.evalAt A ((appendZeroFunctor n 1).op.obj K)
        (((T.app (1 : ℕ)).app K).app _ y)).app (op ⦋0⦌) Z :=
  congrArg (fun t => t.app (op ⦋0⦌) Z) (Stabilise.truncationPrecomp_evalAt T A K y)

end Evaluation

section Reading

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)
  {X' Q' : Type} [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] [ContinuousSMul (Matrix.rotationGroup 3) Q']
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ' : Q' → (Bundle.orthonormalFrameBundle 3 E').TotalSpace}
  {X Q : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [ContinuousSMul (Matrix.rotationGroup 2) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {pr : Q → X} {φ : Q → (Bundle.orthonormalFrameBundle 2 E).TotalSpace}

/-- **Values at stabilised squares.** -/
theorem π₀_mk_evalAt_stabiliseTruncated_eq
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    {pt : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
    {t : fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1)}
    {ht : (restrictFields _).app (op ⦋0⦌) ((Bridge.coherentNatIso _
        (Functor.uncurry.obj _)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
      (forgetColourTheory _).app (op ⦋0⦌) u}
    {x : (A.obj (1 : ℕ)).Obj} (S : SelectedFixedPoint ι u pt t ht x)
    (hA : IsSymmetricMonoidalComplete A)
    (hφ' : Bundle.IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
    (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
        ((targetFixedPoints ι).app (op ⦋0⦌) S.spatial))
    (hφ : Bundle.IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {Φ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
    (hΦ : IsStabilisingIso Φ) (v : C(Q, Q'))
    (hv : ∀ (g : Matrix.rotationGroup 2) q, v (g • q) = Stabilisation.rotationHom 2 g • v q)
    (hfr : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (v q)))
    (c : C(Bundle.OrthonormalFrameB 2 E, Signs 2))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) b, c (g • b) = g • c b)
    (hcq : ∀ q, c (φ q) = QuotientGroup.mk 1)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (p q : (((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2).obj (1 : ℕ)).obj K) _⦋0⦌)
    (h : SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
        (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
          (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) p)).app (op ⦋0⦌) S.moved) =
      SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _)
        (((strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
          (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) q)).app (op ⦋0⦌) S.moved)) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt A ((appendZeroFunctor 2 1).op.obj K)
        ((((stabiliseTruncated 2 2 Φ hΦ).app (1 : ℕ)).app K).app _ p)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A ((appendZeroFunctor 2 1).op.obj K)
        ((((stabiliseTruncated 2 2 Φ hΦ).app (1 : ℕ)).app K).app _ q)).app (op ⦋0⦌) Z) := by
  rw [← evalAt_truncationPrecomp (stabiliseTruncated 2 2 Φ hΦ) Z K p,
    ← evalAt_truncationPrecomp (stabiliseTruncated 2 2 Φ hΦ) Z K q]
  exact π₀_mk_evalAt_eq_of_read
    (strToFieldBord E ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc))
    (Functor.whiskerRight ι (truncation 2 1)) S.moved _
    (Stabilise.π₀_mk_truncationPrecomp_signPullback ι S hA hφ' hZ hφ hΦ v hv hfr c hc hcq) K p q h

/-- An equality of levels keeps equal values up to paths. -/
theorem π₀_mk_evalAt_map_eqToHom {n : ℕ} {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun B B').Obj) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (e : K = K')
    {p q : ((B.obj (1 : ℕ)).obj K) _⦋0⦌}
    (h : SSet.π₀.mk ((symmMonoidalFun.evalAt B' K p).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B' K q).app (op ⦋0⦌) Z)) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt B' K'
        (((B.obj (1 : ℕ)).map (eqToHom e)).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B' K'
        (((B.obj (1 : ℕ)).map (eqToHom e)).app (op ⦋0⦌) q)).app (op ⦋0⦌) Z) := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact h

omit [T2Space X] [Topology.CWComplex (Set.univ : Set X)] in
/-- A bordism without labels, with one label adjoined, has no points. -/
theorem total_strToFields_empty_eq_empty {k : Fin 2 → ℕ}
    (I : ∀ i, IntSimplex (k i) 0) :
    (strToFields (a := SimplexCategory.mk 0)
      (StableStrTuple.empty (EuclideanSpace ℝ (Fin 2)) E 2 1 I)).family.total = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hq
  obtain ⟨y, hy, -⟩ := hβ
  exact (hy : y ∈ (∅ : Set _))

omit [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The stabilisation of a square over no labels is over no labels. -/
theorem exists_stabiliseLevel_unit_eq
    {Φ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
    (hΦ : IsStabilisingIso Φ)
    (y : (((planar E).obj (0 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌) :
    ∃ z, (stabiliseLevel hΦ).app (op ⦋0⦌)
        ((((planar E).map (SegalGamma.unitHom (1 : ℕ))).app
          (op (loopIndex 2 (zeroIndex 0)))).app (op ⦋0⦌) y) =
      (((oriented E').map (SegalGamma.unitHom (1 : ℕ))).app (op surfaceLevel)).app (op ⦋0⦌) z := by
  refine ⟨(((oriented E').obj (0 : ℕ)).map (eqToHom (congrArg op appendZero_loopIndex))).app
    (op ⦋0⦌)
    ((((stabiliseTruncated 2 2 Φ hΦ).app (0 : ℕ)).app (op (loopIndex 2 (zeroIndex 0)))).app
      (op ⦋0⦌) y), ?_⟩
  refine (congrArg ((((oriented E').obj (1 : ℕ)).map
    (eqToHom (congrArg op appendZero_loopIndex))).app (op ⦋0⦌))
    (congrArg (fun t => (t.app (op (loopIndex 2 (zeroIndex 0)))).app (op ⦋0⦌) y)
      ((stabiliseTruncated 2 2 Φ hΦ).naturality (SegalGamma.unitHom (1 : ℕ))))).trans ?_
  exact (congrArg (fun t => t.app (op ⦋0⦌)
    ((((stabiliseTruncated 2 2 Φ hΦ).app (0 : ℕ)).app (op (loopIndex 2 (zeroIndex 0)))).app
      (op ⦋0⦌) y)) (((oriented E').map (SegalGamma.unitHom (1 : ℕ))).naturality
        (eqToHom (congrArg op appendZero_loopIndex)))).symm

omit [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- Equal values at stabilised squares give equal values at the level of surfaces. -/
theorem π₀_mk_evalAt_stabiliseLevel_eq
    {Φ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
    (hΦ : IsStabilisingIso Φ) {B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (Z : (symmMonoidalFun (oriented E') B').Obj)
    {K : (Fin 2 → SimplexCategory)ᵒᵖ} (eK : K = op (loopIndex 2 (zeroIndex 0)))
    {p q : (((planar E).obj (1 : ℕ)).obj K) _⦋0⦌}
    (h : SSet.π₀.mk ((symmMonoidalFun.evalAt B' ((appendZeroFunctor 2 1).op.obj K)
        ((((stabiliseTruncated 2 2 Φ hΦ).app (1 : ℕ)).app K).app _ p)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B' ((appendZeroFunctor 2 1).op.obj K)
        ((((stabiliseTruncated 2 2 Φ hΦ).app (1 : ℕ)).app K).app _ q)).app (op ⦋0⦌) Z)) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt B' (op surfaceLevel) ((stabiliseLevel hΦ).app (op ⦋0⦌)
        ((((planar E).obj (1 : ℕ)).map (eqToHom eK)).app (op ⦋0⦌) p))).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B' (op surfaceLevel) ((stabiliseLevel hΦ).app (op ⦋0⦌)
        ((((planar E).obj (1 : ℕ)).map (eqToHom eK)).app (op ⦋0⦌) q))).app (op ⦋0⦌) Z) := by
  subst eK
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact π₀_mk_evalAt_map_eqToHom Z (congrArg op appendZero_loopIndex) h

end Reading

section Cell

/-- The cell of the image of a closed cell is the image of its cell. -/
theorem toCell_objMap_ofCell {n j : ℕ} {B R : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + j)}
    (α : B ⟶ R) (s : ((B.obj (1 : ℕ)).obj (op (loopIndex j (zeroIndex n)))) _⦋0⦌)
    (hs : closedCells.HasUnitFaces j B (zeroIndex n) s) :
    (closedCells.toCell j R (zeroIndex n)).app (op ⦋0⦌)
        (objMap (closedCellsMap j α) (closedCells.ofCell j B (zeroIndex n) s hs)) =
      ((α.app (1 : ℕ)).app (op (loopIndex j (zeroIndex n)))).app (op ⦋0⦌) s :=
  (congrArg (fun t => t.app (op ⦋0⦌) (closedCells.ofCell j B (zeroIndex n) s hs))
    (closedCellsMap_app_toCell j α (zeroIndex n))).trans
    (congrArg ((α.app (1 : ℕ)).app (op (loopIndex j (zeroIndex n)))|>.app (op ⦋0⦌))
      (closedCells.toCell_ofCell j B (zeroIndex n) s hs))

/-- The cell of the image of the iterated identity of the unit is over no labels. -/
theorem exists_toCell_objMap_ofLoop_base {n j : ℕ}
    {B R : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + j)} (η : B ⟶ R) (e : (B.obj (0 : ℕ)).Obj) :
    ∃ w, (closedCells.toCell j R (zeroIndex n)).app (op ⦋0⦌)
        (objMap (closedCellsMap j η) (objMap (closedCells.ofLoop j B e)
          (iteratedLooping.base j (B.obj (1 : ℕ)) (gammaBase B e (1 : ℕ))))) =
      ((R.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex j (zeroIndex n)))).app (op ⦋0⦌)
        w := by
  let d := degenerateCell j (B.obj (0 : ℕ)) e
  let d₀ := (onesCells.toCell j (B.obj (0 : ℕ)) (zeroIndex n)).app (op ⦋0⦌) d
  refine ⟨((η.app (0 : ℕ)).app (op (loopIndex j (zeroIndex n)))).app (op ⦋0⦌) d₀, ?_⟩
  rw [closedCells.objMap_ofLoop_base]
  refine (congrArg (fun t => t.app (op ⦋0⦌) (objMap (closedCells.ofZero j B) d))
    (closedCellsMap_app_toCell j η (zeroIndex n))).trans ?_
  refine (congrArg ((η.app (1 : ℕ)).app (op (loopIndex j (zeroIndex n)))|>.app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌) d)
      (closedCells.ofZero_app_toCell j B (zeroIndex n)))).trans ?_
  exact congrArg (fun t => (t.app (op (loopIndex j (zeroIndex n)))).app (op ⦋0⦌) d₀)
    (η.naturality (SegalGamma.unitHom (1 : ℕ)))

/-- Values equal to those of cells over no labels are over no labels, up to paths. -/
theorem π₀_mk_strictify_eq_of_evalAt_eq {n : ℕ} {B A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun B A').Obj)
    (cA : ∀ M, HigherCat.IsWeakEquivalence (toUnit ((A'.obj (0 : ℕ)).obj M)))
    (L : (Fin n → SimplexCategory)ᵒᵖ) (s : ((B.obj (1 : ℕ)).obj L) _⦋0⦌)
    (z : ((B.obj (0 : ℕ)).obj L) _⦋0⦌)
    (h : SSet.π₀.mk ((symmMonoidalFun.evalAt A' L s).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A' L
        (((B.map (SegalGamma.unitHom (1 : ℕ))).app L).app (op ⦋0⦌) z)).app (op ⦋0⦌) Z))
    (w : (((symmMonoidalFun.resolution A').obj (0 : ℕ)).obj L) _⦋0⦌) :
    SSet.π₀.mk ((((symmMonoidalFun.strictify Z).app (1 : ℕ)).app L).app (op ⦋0⦌) s) =
      SSet.π₀.mk ((((symmMonoidalFun.resolution A').map (SegalGamma.unitHom (1 : ℕ))).app L).app
        (op ⦋0⦌) w) := by
  refine (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) L s).trans
    ((π₀_mk_app_eq (((symmMonoidalFun.resolutionUnit A').app (1 : ℕ)).app L) h).trans ?_)
  refine (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) L _).symm.trans ?_
  refine (congrArg SSet.π₀.mk (congrArg (fun t => (t.app L).app (op ⦋0⦌) z)
    ((symmMonoidalFun.strictify Z).naturality (SegalGamma.unitHom (1 : ℕ))))).trans ?_
  exact π₀_mk_app_eq (((symmMonoidalFun.resolution A').map (SegalGamma.unitHom (1 : ℕ))).app L)
    (π₀_mk_eq_of_isWeakEquivalence_toUnit
      (symmMonoidalFun.isWeakEquivalence_toUnit_resolution_obj_zero_obj A' cA L) _ w)

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)

/-- **A surface with the value of nothing has the functor of nothing.** -/
theorem nonempty_loopedTarget_iso_of_evalAt_eq
    {X' : Type} [TopologicalSpace X'] {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)]
    [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
    [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
    (Z : (symmMonoidalFun (oriented E') A).Obj)
    (s : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
    (hs : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) s)
    (z : (((oriented E').obj (0 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
    (h : SSet.π₀.mk ((symmMonoidalFun.evalAt A (op surfaceLevel) s).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A (op surfaceLevel)
        ((((oriented E').map (SegalGamma.unitHom (1 : ℕ))).app (op surfaceLevel)).app (op ⦋0⦌)
          z)).app (op ⦋0⦌) Z)) :
    Nonempty ((loopedTarget P hP).obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) ≅
      (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z))).obj
        (hoCat.mk (surfaceObj s hs))) := by
  rw [loopedTarget_obj_id]
  obtain ⟨w, hw⟩ := exists_toCell_objMap_ofLoop_base (n := 1) (j := 2) (B := A)
    (R := symmMonoidalFun.resolution (n := 1 + 2) A)
    (symmMonoidalFun.resolutionUnit (n := 1 + 2) A) e
  obtain ⟨i⟩ := nonempty_hoCat_iso_of_π₀_mk_eq (π₀_mk_closedCell_eq_of_toCell P e
    (objMap (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) (surfaceObj s hs))
    (((congrArg SSet.π₀.mk (toCell_objMap_ofCell (n := 1) (j := 2)
      (symmMonoidalFun.strictify Z) s hs)).trans
      (π₀_mk_strictify_eq_of_evalAt_eq Z P.monoidal.1.isWeakEquivalence_toUnit_obj_zero _ s z h
        w)).trans (congrArg SSet.π₀.mk hw).symm))
  exact ⟨i.symm⟩

end Cell

section Sphere

open scoped Manifold
open BordismB (ClosedOrientedManifold)

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hD₃ : IsSymmetricMonoidalComplete D} {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : TwoDim.planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E₀ : FinTensorCat.{0, 0, 1} k}
  {T₀ : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E₀}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c₀ : FinBimodCat k (FinTensorCat.vect k) E₀}
  {x : (A.obj (1 : ℕ)).Obj}
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] [ContinuousSMul (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace}

/-- **The sphere is the unit.** -/
theorem nonempty_loopedTarget_iso_sphere (hA : IsSymmetricMonoidalComplete A)
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T₀ pp L h₁ h₂ c₀)
    (hcut : TwoDim.planeInclusion ≫ g = Functor.whiskerLeft forgetLast TwoDim.planeSlice ≫
      RotationSphere.forgetColour ≫ strictHom u)
    (hg : TwoDim.emptyPlane.ι ≫ g = toPoint TwoDim.emptyPlane.toDiagram ≫ π)
    (F : SelectedFixedPoint ι u π S.plane S.plane_restrict x)
    (hφ : Bundle.IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj}
    (hZ : letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E hφ Z
        ((targetFixedPoints ι).app (op ⦋0⦌) F.spatial))
    {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌} {r : ℕ}
    {f : (ClosedOrientedManifold.sphere 2).carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (hp : IsSurface φ p (ClosedOrientedManifold.sphere 2).orientation f) :
    Nonempty ((loopedTarget P hP).obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) ≅
      (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z))).obj
        (hoCat.mk (surfaceObj p hp.hasUnitFaces))) := by
  obtain ⟨X₂, Q₂, _, _, _, _, _, _, E₂, _, _, _, _, _, _, pr₂, φ₂, f₂', v, Φ, hφ₂, -, hv, hΦ, -,
      hfr⟩ := Stabilisation.exists_classifyingPair_below hφ (Matrix.rotationGroup.inclusion 2)
    (Stabilisation.rotationHom 2) fun g => Stabilise.inclusion_rotationHom 2 g
  obtain ⟨c, hc, hcq⟩ := Stabilise.exists_signClasses hφ₂
  obtain ⟨p₀, p', hp', hsurf, hmem⟩ := exists_sphereVertex hφ₂ hΦ hfr c hc hcq
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op (cellIndex 1 1)
  have eK : K = op (loopIndex 2 (zeroIndex 0)) :=
    congrArg op (funext fun i => by fin_cases i <;> rfl)
  let z₀ : (((planar E₂).obj (0 : ℕ)).obj K) _⦋0⦌ :=
    StableStrTuple.empty (EuclideanSpace ℝ (Fin 2)) E₂ 2 0 p₀.1.1
  let q₀ : (((planar E₂).obj (1 : ℕ)).obj K) _⦋0⦌ :=
    (((planar E₂).map (SegalGamma.unitHom (1 : ℕ))).app K).app (op ⦋0⦌) z₀
  have hq₀ : q₀ = StableStrTuple.empty (EuclideanSpace ℝ (Fin 2)) E₂ 2 1 p₀.1.1 :=
    StableStrTuple.empty_gamma 2 _ _
  have hval := π₀_mk_evalAt_moved_sphereMember S hcut hg F
    (((strToFieldBord E₂ ≫ fieldBordMap (mapPoint c hc) (isAdmissible_mapPoint c hc)).app
      (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌) q₀)
    (by rw [hq₀]; exact total_strToFields_empty_eq_empty p₀.1.1)
  have hT := π₀_mk_evalAt_stabiliseTruncated_eq ι F hA hφ hZ hφ₂ hΦ v hv hfr c hc hcq K p₀ q₀
    ((congrArg (fun y => SSet.π₀.mk ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _) y).app
      (op ⦋0⦌) F.moved)) hmem).trans hval)
  have hT' := π₀_mk_evalAt_stabiliseLevel_eq hΦ Z eK hT
  have hs : (stabiliseLevel hΦ).app (op ⦋0⦌)
      ((((planar E₂).obj (1 : ℕ)).map (eqToHom eK)).app (op ⦋0⦌) p₀) =
      stabiliseTuple (k := surfaceSteps) Φ hΦ p' :=
    stabiliseLevel_app hΦ _ p'
      ((map_eqToHom_app_heq ((planar E₂).obj (1 : ℕ)) eK (L := op ⦋0⦌) p₀).trans hp')
  obtain ⟨z, hz⟩ := exists_stabiliseLevel_unit_eq hΦ
    ((((planar E₂).obj (0 : ℕ)).map (eqToHom eK)).app (op ⦋0⦌) z₀)
  have hq : (((planar E₂).obj (1 : ℕ)).map (eqToHom eK)).app (op ⦋0⦌) q₀ =
      (((planar E₂).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex 2 (zeroIndex 0)))).app (op ⦋0⦌)
          ((((planar E₂).obj (0 : ℕ)).map (eqToHom eK)).app (op ⦋0⦌) z₀) :=
    (congrArg (fun t => t.app (op ⦋0⦌) z₀)
      (((planar E₂).map (SegalGamma.unitHom (1 : ℕ))).naturality (eqToHom eK))).symm
  rw [hs, hq, hz] at hT'
  exact nonempty_loopedTarget_iso_of_preserves P hP (symmMonoidalFun.strictify Z) hφ hsurf hp
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    (nonempty_loopedTarget_iso_of_evalAt_eq P hP Z _ hsurf.hasUnitFaces z hT')

end Sphere

end FusionFieldTheory.Normalisation
