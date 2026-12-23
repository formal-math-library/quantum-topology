/-
The part with duals of a target, and framed theories and fixed points in it.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismGeneral.DualPart.Proofs.FramedPart
import Canon.CobordismGeneral.DualPart.Proofs.Reduction
import Canon.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.FixedPointMap
import Canon.HigherCat.SingularCompHom
import Canon.FusionFieldTheory.Proofs.Adjoints.Unique

/-!
# Framed theories in the part with duals

Every symmetric monoidal complete target `A` contains, as a union of path components, a part `D`
with duals that holds all values of framed theories. Composition with its inclusion identifies the
framed theories in `D` with those in `A`, commutes with evaluation at the point and with every
group acting through the framings. So a question about fixed points over a fully dualizable object
of `A` may be asked in a target with duals.

## Main results

* `FusionFieldTheory.TwoDim.isModHom_postcompTheories`: composition with a map of targets is
  equivariant.
* `FusionFieldTheory.TwoDim.exists_fixedPoint_of_postcompTheories`: it carries fixed points.
* `FusionFieldTheory.TwoDim.exists_dualPart`: the part with duals.
* `FusionFieldTheory.TwoDim.isAdjointPair_cells_of_map`,
  `FusionFieldTheory.TwoDim.isAdjointPair_deloopingSpace_of_map`: the inclusion of the part
  reflects adjunctions between cells and dualities of objects.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open HigherCat.AdmitsAdjoints (IsAdjointPair)

open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {n : ℕ} {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

variable (n) in
/-- Composition of framed theories with a map of targets. -/
def postcompTheories (ι : D ⟶ A) :
    (symmMonoidalFun (PBordFrGamma n n) D).core ⟶ (symmMonoidalFun (PBordFrGamma n n) A).core :=
  coherentNat.postcomp (Functor.uncurry.obj (PBordFrGamma n n) ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) (Functor.uncurry.map ι)

/-- The value at the point of a composed theory is the image of the value. -/
theorem postcompTheories_evalPoint (ι : D ⟶ A) :
    postcompTheories n ι ≫ PBordFrGamma.evalPoint n A =
      PBordFrGamma.evalPoint n D ≫ (ι.app (1 : ℕ)).app (op (zeroIndex n)) :=
  CobordismGeneral.DualPart.evalPoint_postcomp ι

/-- The action on framings touches the source only: composition with a map of targets commutes
with it. -/
theorem isModHom_postcompTheories (ι : D ⟶ A) {G : Type} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n D χ
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop G) (postcompTheories n ι) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n D χ
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  exact (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
    Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- A homotopy fixed point of theories in `D` with value `d` gives one of theories in `A` with
value the image of `d`, up to a path. -/
theorem exists_fixedPoint_of_postcompTheories (ι : D ⟶ A) {G : Type} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    (d : (D.obj (1 : ℕ)).Obj)
    (h : letI := PBordFrGamma.symmMonoidalFunModObj.compHom n D χ
      ∃ s : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
          (symmMonoidalFun (PBordFrGamma n n) D).core) _⦋0⦌,
        SSet.π₀.mk ((PBordFrGamma.evalPoint n D).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) s)) = SSet.π₀.mk d) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
    ∃ s : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌,
      SSet.π₀.mk ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) s)) =
        SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) := by
  let G' := ContinuousMap.yonedaPresheaf extSimplexTop G
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n D χ
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A χ
  have := isModHom_postcompTheories ι χ
  obtain ⟨s, hs⟩ := h
  let x : (equivariantHom G' (symmMonoidalFun (PBordFrGamma n n) D).core
      (symmMonoidalFun (PBordFrGamma n n) A).core).toSSet _⦋0⦌ :=
    ⟨_, (ofNatTrans_mem_equivariantHom_iff G' _ _ (postcompTheories n ι) _).2 inferInstance⟩
  refine ⟨(homotopyFixedPoints.map x).app (op ⦋0⦌) s, ?_⟩
  rw [homotopyFixedPoints.forget_map_app]
  refine (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌)
    ((homotopyFixedPoints.forget G' _).app (op ⦋0⦌) s)) (postcompTheories_evalPoint ι))).trans ?_
  exact (SSet.mapπ₀_mk ((ι.app (1 : ℕ)).app (op (zeroIndex n))) _).symm.trans
    ((congrArg (SSet.mapπ₀ ((ι.app (1 : ℕ)).app (op (zeroIndex n)))) hs).trans
      (SSet.mapπ₀_mk _ _))

/-- **The part with duals of a target.** It is a union of path components, complete with duals,
composition with its inclusion is an isomorphism of spaces of framed theories, and every fully
dualizable object of the target comes from one of its objects up to a path. -/
theorem exists_dualPart {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (hA : IsSymmetricMonoidalComplete A) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (ι : D ⟶ A),
      (∀ m K, IsComponentInclusion ((ι.app m).app K)) ∧
      IsSymmetricMonoidalComplete D ∧ HasDuals D ∧ IsIso (postcompTheories (n + 1) ι) ∧
      ∀ x, IsFullyDualizable A x → ∃ d : (D.obj (1 : ℕ)).Obj,
        SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) d) =
          SSet.π₀.mk x := by
  obtain ⟨D, ι, hι, hD, hd, hland⟩ := CobordismGeneral.DualPart.exists_framedPart A hA
  have hiso : IsIso (postcompTheories (n + 1) ι) := by
    refine CobordismLow.DimensionTwo.DualPart.isIso_postcomp (fun d ↦ hι d.1 d.2)
      fun Z d x ↦ ?_
    obtain ⟨m, K⟩ := d
    obtain ⟨p, ⟨c⟩⟩ := x
    obtain ⟨f, rfl⟩ := Quot.mk_surjective c
    obtain rfl : f = toZero K.unop := hom_zeroIndex_ext _ _
    exact hland Z m K p
  refine ⟨D, ι, hι, hD, hd, hiso, fun x hx ↦ ?_⟩
  obtain ⟨φ, hφ, hw⟩ :=
    ((cobordism_hypothesis_framed_proved (n + 1) A hA).1 n.succ_pos).2
  let z : (fullyDualizableCore A hA : SSet.{0}) _⦋0⦌ := ⟨x, fun v ↦ by
    obtain rfl : v = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    exact Eq.mpr (congrArg (IsFullyDualizable A)
      (congrArg (fun f => f x) ((A.obj (1 : ℕ)).core.map_id (op ⦋0⦌)))) hx⟩
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨Z, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨(PBordFrGamma.evalPoint (n + 1) D).app (op ⦋0⦌)
    ((inv (postcompTheories (n + 1) ι)).app (op ⦋0⦌) Z), ?_⟩
  have e : PBordFrGamma.evalPoint (n + 1) A =
      inv (postcompTheories (n + 1) ι) ≫ PBordFrGamma.evalPoint (n + 1) D ≫
        (ι.app (1 : ℕ)).app (op (zeroIndex (n + 1))) := by
    rw [← postcompTheories_evalPoint]
    exact (IsIso.inv_hom_id_assoc (postcompTheories (n + 1) ι) _).symm
  refine (congrArg SSet.π₀.mk
    (congrArg (fun t => t.app (op ⦋0⦌) Z) (e.symm.trans hφ.symm))).trans ?_
  exact (SSet.mapπ₀_mk (fullyDualizableCore A hA).ι _).symm.trans
    ((congrArg (SSet.mapπ₀ (fullyDualizableCore A hA).ι) hc).trans (SSet.mapπ₀_mk _ _))

/-- The inclusion of a part with adjoints reflects adjunctions between cells: two cells of the
part that are adjoint in the target are adjoint in the part. -/
theorem isAdjointPair_cells_of_map {N : ℕ} {X₀ X : NUpleSimplicialSpace.{0} N} (f : X₀ ⟶ X)
    (hf : ∀ K, IsComponentInclusion (f.app K)) (hX₀ : IsCompleteNFoldSegal X₀)
    (hX : IsCompleteNFoldSegal X) {j : ℕ} (hj₀ : 0 < j) (hj : j < N) (hd : AdmitsAdjoints j X₀)
    {l r : levelPoint (X₀.cells j) 1}
    (h : IsAdjointPair (X.cells j) (mapPoint (Bridge.cellsMap j f) l)
        (mapPoint (Bridge.cellsMap j f) r)) :
    IsAdjointPair (X₀.cells j) l r :=
  isAdjointPair_of_componentInclusion (hX.1.1.isSegalSpace_cells_row hj)
    (hX.1.1.isSegalSpace_cells_column hj₀ hj)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj (hX.2.2 _) _)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj (hX.2.2 _) _)
    (hX₀.1.1.isSegalSpace_cells_row hj)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hj (hX₀.2.2 _) _)
        (Bridge.cellsMap j f)
    (hf _) (hd l).2 h

/-- The inclusion of a part with duals reflects dualities: two objects of the part that are dual
in the target are dual in the part. -/
theorem isAdjointPair_deloopingSpace_of_map {n : ℕ}
    {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (ι : D ⟶ A)
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (hD : IsSymmetricMonoidalComplete D)
    (hA : IsSymmetricMonoidalComplete A) (hd : HasDuals D)
    {l r : levelPoint ((deloopingSpace D).cells 1) 1}
    (h : IsAdjointPair ((deloopingSpace A).cells 1)
      (mapPoint (Bridge.cellsMap 1 ((deloopingSpaceFunctor (n + 1)).map ι)) l)
      (mapPoint (Bridge.cellsMap 1 ((deloopingSpaceFunctor (n + 1)).map ι)) r)) :
    IsAdjointPair ((deloopingSpace D).cells 1) l r := by
  have hs : ∀ {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)},
      IsSymmetricMonoidalComplete B → ∀ a, IsCompleteSegalSpace
        (((deloopingSpace B).cells 1).obj a) := fun hB a =>
    CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
      (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
        fun m => (hB.2 m).2.2 0) a
  have kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K) := fun m K => (hA.2 m).2.1 K.unop
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K => (hD.2 m).2.1 K.unop
  exact isAdjointPair_of_componentInclusion
    ((hA.1.isNFoldSegal_deloopingSpace kA).1.isSegalSpace_cells_row (by omega))
    ((hA.1.isNFoldSegal_deloopingSpace kA).1.isSegalSpace_cells_column one_pos (by omega))
    (hs hA _) (hs hA _)
    ((hD.1.isNFoldSegal_deloopingSpace kD).1.isSegalSpace_cells_row (by omega)) (hs hD _)
    (Bridge.cellsMap 1 ((deloopingSpaceFunctor (n + 1)).map ι)) (hι _ _) (hd.1 l).2 h

end FusionFieldTheory.TwoDim
