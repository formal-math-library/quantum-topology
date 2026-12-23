/-
The classes of 1-morphisms generating the dualizable part.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LabelEdges

/-!
# Classes of adjoint bimodule categories

Among the semisimple bimodule categories between split separable tensor categories, those with a
partner that is both a left and a right adjoint give a set of classes of 1-morphisms with
adjoints in itself.

* `FusionFieldTheory.Dualizable.oneArr`: the 1-morphism of a bimodule category in the homotopy
  bicategory of the cells, with `π₀_pinnedι_oneArr`.
* `FusionFieldTheory.Dualizable.adjointEdges`, with `adjointEdges_subset` and
  `hasAdjointsIn_adjointEdges`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.Dualizable

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k}

/-- The 1-morphism of a bimodule category in the homotopy bicategory of the cells. -/
noncomputable def oneArr (M : FinBimodCat k C D) :
    pt P.complete (P.obj C) ⟶ pt P.complete (P.obj D) :=
  (arrFunctor P.complete (P.obj C) (P.obj D)).obj (hoCat.mk (P.one M))

/-- Under the pinning the 1-morphism of a bimodule category has the class of its label. -/
theorem π₀_pinnedι_oneArr (M : FinBimodCat k C D) :
    SSet.π₀.mk (mapPoint (pinnedι ((A.obj (1 : ℕ)).cells 1)) (oneArr P M).edge) =
      labelEdge P M := by
  let X := A.obj (1 : ℕ)
  refine (congrArg SSet.π₀.mk (mapPoint_pinnedι_arrFunctor P.complete (P.obj C) (P.obj D)
    (P.one M))).trans ?_
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (edgeLevelMap X))
    (arrowClass_homMk P.complete (P.one M))).trans (SSet.mapπ₀_mk _ _)).symm
  refine congrArg SSet.π₀.mk ?_
  let K : Fin 2 → SimplexCategory := (consFunctor 1).obj (⦋0⦌, zeroIndex 1)
  let e : (X.curry _⦋1⦌).Obj :=
    objMap (TCPresentation.homSpaceArrow X (P.obj C) (P.obj D)) (P.one M)
  have nat : (hoPullback.fst _ _).app (op ⦋0⦌)
        ((X.homSpace (P.obj C) (P.obj D)).objZero (P.one M)) =
      ((X.curry _⦋1⦌).map (toZero K).op).app (op ⦋0⦌) e :=
    congrArg (fun θ => θ.app (op ⦋0⦌) (P.one M))
      ((TCPresentation.homSpaceArrow X (P.obj C) (P.obj D)).naturality (toZero K).op)
  let u : (consFunctor 2).obj (⦋1⦌, K) ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
    (consFunctor 2).map ((𝟙 _, toZero K) : (⦋1⦌, K) ⟶ (⦋1⦌, zeroIndex 2))
  refine (congrArg (((placeInv X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) nat).trans ?_
  refine ((congrArg (fun θ => θ.app (op ⦋0⦌) e)
    (X.map_comp u.op (cellPlaceIso (n := 1) ⦋1⦌ ⦋0⦌).inv.op)).symm).trans ?_
  refine congrArg (fun θ : edgeIndex ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) =>
    (X.map θ.op).app (op ⦋0⦌) e) ?_
  exact hom_three_ext (Category.comp_id (𝟙 ⦋1⦌))
    (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

/-- The classes of semisimple bimodule categories between split separable tensor categories with a
semisimple partner that is both their left and their right adjoint. -/
def adjointEdges : Set (EdgeClasses A) :=
  {c | ∃ (C D : FinTensorCat.{0, 0, 1} k) (M : FinBimodCat k C D) (N : FinBimodCat k D C),
    IsSplitSeparable C ∧ IsSplitSeparable D ∧ IsSemisimple M.carrier ∧
      IsSemisimple N.carrier ∧ Nonempty (Bicategory.Adjunction (oneArr P M) (oneArr P N)) ∧
        Nonempty (Bicategory.Adjunction (oneArr P N) (oneArr P M)) ∧ labelEdge P M = c}

/-- They are classes of semisimple bimodule categories between split separable tensor categories. -/
theorem adjointEdges_subset : adjointEdges P ⊆ separableEdges P :=
  fun _ ⟨C, D, M, _, hC, hD, hM, _, _, _, h⟩ => ⟨C, D, M, hC, hD, hM, h⟩

/-- They have adjoints among themselves. -/
theorem hasAdjointsIn_adjointEdges :
    HasAdjointsIn ((A.obj (1 : ℕ)).cells 1) (adjointEdges P) := by
  let ι := pinnedι ((A.obj (1 : ℕ)).cells 1)
  have cell : ∀ {C D : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C D} {N : FinBimodCat k D C},
      Nonempty (Bicategory.Adjunction (oneArr P M) (oneArr P N)) →
      ∃ ω : levelPoint ((A.obj (1 : ℕ)).cells 1) 4,
        AdmitsAdjoints.IsAdjunctionCell ((A.obj (1 : ℕ)).cells 1) ω ∧
          SSet.π₀.mk (edgeOf _ ω 1 2) = labelEdge P M ∧
            SSet.π₀.mk (edgeOf _ ω 2 3) = labelEdge P N := by
    rintro C D M N ⟨adj⟩
    obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell adj
    refine ⟨mapPoint ι ω, UnitCounitCell.map ι hω, ?_, ?_⟩
    · rw [← π₀_pinnedι_oneArr P M, edgeOf_map ι ω 1 2]
      exact π₀_mk_app_eq ((ι.app (op ⦋1⦌)).app (op ⦋0⦌)) h₁
    · rw [← π₀_pinnedι_oneArr P N, edgeOf_map ι ω 2 3]
      exact π₀_mk_app_eq ((ι.app (op ⦋1⦌)).app (op ⦋0⦌)) h₂
  rintro _ ⟨C, D, M, N, hC, hD, hM, hN, h, h', rfl⟩
  have hmem : labelEdge P N ∈ adjointEdges P := ⟨D, C, N, M, hD, hC, hN, hM, h', h, rfl⟩
  obtain ⟨ω, hω, e₁, e₂⟩ := cell h
  obtain ⟨ω', hω', e₁', e₂'⟩ := cell h'
  exact ⟨⟨ω, hω, e₁, e₂ ▸ hmem⟩, ω', hω', e₂', e₁' ▸ hmem⟩

end FusionFieldTheory.Dualizable
