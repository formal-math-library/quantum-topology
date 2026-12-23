import Canon.CobordismProgram.UnitSourceArrows
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Main
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartReading
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularModule

/-!
# The regular module as a boundary condition among fully dualizable cells

In a presented 3-category of finite tensor categories the regular module of a separable tensor
category is, in the part with duals, a 1-morphism whose source is identified with the unit: the
datum that the cobordism hypothesis with free boundary asks for.

## Main results

* `HigherFusion.π₀_mk_eq_of_componentInclusion`: a component inclusion is injective on components.
* `HigherFusion.exists_vertex_unitFiberArrows_of_mem`: lifts of bimodule categories from `Vect`.
* `HigherFusion.exists_regularArrow_hasDuals`: the regular module in the part with duals.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink TensorCat CobordismProgram
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

/-- A component inclusion into a Kan complex is injective on path components. -/
theorem π₀_mk_eq_of_componentInclusion {D A : SSet.{0}} [SSet.KanComplex A] {i : D ⟶ A}
    (hi : IsComponentInclusion i) {x y : D _⦋0⦌}
    (h : SSet.π₀.mk (i.app (op ⦋0⦌) x) = SSet.π₀.mk (i.app (op ⦋0⦌) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq A h
  obtain ⟨a, ha⟩ := hi.mem_range e.edge (SimplexCategory.δ 1) ⟨x, e.src_eq.symm⟩
  refine SSet.π₀.sound (SSet.Edge.mk a (hi.injective _ ?_) (hi.injective _ ?_))
  · exact ((NatTrans.naturality_apply i _ a).trans (congrArg _ ha)).trans e.src_eq
  · exact ((NatTrans.naturality_apply i _ a).trans (congrArg _ ha)).trans e.tgt_eq

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The point of the level of 1-morphisms of `A⟨1⟩` labelled by a bimodule category. -/
def labelPoint {C E : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C E) :
    ((A.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌ :=
  objMap (TCPresentation.homSpaceArrow _ (P.obj C) (P.obj E)) (P.one M)

/-- Its class is that of the bimodule category. -/
theorem π₀_mk_labelPoint {C E : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C E) :
    SSet.π₀.mk ((edgeLevelMap (A.obj (1 : ℕ))).app (op ⦋0⦌) (labelPoint P M)) = labelEdge P M :=
  ((congrArg (SSet.mapπ₀ (edgeLevelMap _)) (arrowClass_homMk P.complete (P.one M))).trans
    (SSet.mapπ₀_mk _ _)).symm

/-- The source of a labelled point is the object of the source, up to a path. -/
theorem π₀_mk_sourceMap_labelPoint {C E : FinTensorCat.{0, 0, 1} k} (M : FinBimodCat k C E) :
    SSet.π₀.mk ((sourceMap (A.obj (1 : ℕ))).app (op ⦋0⦌) (labelPoint P M)) =
      SSet.π₀.mk (P.obj C) := by
  have h := endVertex_edgeClassOf P.complete (oneClass P M) 0
  rw [show edgeClassOf P.complete (oneClass P M) = _ from (π₀_mk_labelPoint P M).symm,
    SSet.mapπ₀_mk] at h
  refine Eq.trans ?_ h
  refine congrArg SSet.π₀.mk ?_
  refine (congrArg (fun φ : zeroIndex 3 ⟶ arrowIndex 2 =>
    ((A.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) (labelPoint P M))
    (?_ : sourceHom 2 = endVertex 0 ≫ columnIndex.hom.app ⦋1⦌)).trans ?_
  · exact hom_three_ext (SimplexCategory.eq_const_of_zero _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  · exact congrArg (fun t => t.app (op ⦋0⦌) (labelPoint P M))
      ((A.obj (1 : ℕ)).map_comp (columnIndex.hom.app ⦋1⦌).op (endVertex 0).op)

/-- A bimodule category from `Vect` whose class generates in a part is, in the part, a 1-morphism
with source identified with the unit. -/
theorem exists_vertex_unitFiberArrows_of_mem (hA : IsSymmetricMonoidalComplete A)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
    {F : Set (EdgeClasses A)} (hF : IsClosedEdges F) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
    {C : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k (FinTensorCat.vect k) C}
    (hM : labelEdge P M ∈ F) :
    ∃ (e : (D.obj (0 : ℕ)).Obj) (v : (unitFiberArrows D e) _⦋0⦌),
      ((ι.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌)
          ((unitFiberArrows.arrow D e).app (op ⦋0⦌) v) = labelPoint P M := by
  let X := A.obj (1 : ℕ)
  let w := (edgeLevelMap X).app (op ⦋0⦌) (labelPoint P M)
  have hw : SSet.π₀.mk w = labelEdge P M := π₀_mk_labelPoint P M
  obtain ⟨d, hd⟩ := ((hι (1 : ℕ) (op edgeIndex)).2 w).2 (hasEdgesIn_edge hF w fun β => by
    rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert),
      edgeClass, A.map_id, op_id, X.map_id]
    exact (congrArg (· ∈ F) hw).mpr hM)
  let f : ((D.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌ :=
    ((D.obj (1 : ℕ)).map (columnIndex.inv.app ⦋1⦌).op).app (op ⦋0⦌) d
  have hf : ((ι.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) f = labelPoint P M := by
    refine (hom_app_map_apply _ _).trans ((congrArg _ hd).trans ?_)
    refine (congrArg (fun t => t.app (op ⦋0⦌) (labelPoint P M))
      (X.map_comp (columnIndex.hom.app ⦋1⦌).op (columnIndex.inv.app ⦋1⦌).op)).symm.trans ?_
    refine (congrArg (fun φ => (X.map (Quiver.Hom.op φ)).app (op ⦋0⦌) (labelPoint P M))
      (columnIndex.inv_hom_id_app ⦋1⦌)).trans ?_
    exact congrArg (fun t => t.app (op ⦋0⦌) (labelPoint P M)) (X.map_id _)
  obtain ⟨-, e', he'⟩ := P.obj_vect
  obtain ⟨e, he⟩ := ((hι (0 : ℕ) (op (zeroIndex 3))).2 e').2 fun g v =>
    hF.mem_of_segalMorphism v e' (fun β => β.elim0) g
  have hK : ∀ K, SSet.KanComplex (X.obj K) := fun K => (hA.2 (1 : ℕ)).2.1 K.unop
  have hK' : ∀ K, SSet.KanComplex ((D.obj (1 : ℕ)).obj K) := fun K => (hD.2 (1 : ℕ)).2.1 K.unop
  have hu : ((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) (gammaBase D e (1 : ℕ)) =
      gammaBase A e' (1 : ℕ) :=
    (congrArg (fun t => (t.app (op (zeroIndex 3))).app (op ⦋0⦌) e)
      (ι.naturality (SegalGamma.unitHom (1 : ℕ)))).trans
      (congrArg (fun z => objMap (A.map (SegalGamma.unitHom (1 : ℕ))) z) he)
  have hs : SSet.π₀.mk ((sourceMap (D.obj (1 : ℕ))).app (op ⦋0⦌) f) =
      SSet.π₀.mk (gammaBase D e (1 : ℕ)) := by
    have := hK (op (zeroIndex 3))
    refine π₀_mk_eq_of_componentInclusion (hι (1 : ℕ) (op (zeroIndex 3))).1 ?_
    refine (congrArg SSet.π₀.mk ((hom_app_map_apply _ _).trans (congrArg _ hf))).trans ?_
    exact ((π₀_mk_sourceMap_labelPoint P M).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 he').symm).trans
        (congrArg SSet.π₀.mk hu.symm)
  have : SSet.KanComplex (D.obj (1 : ℕ)).core := hK' _
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq _ hs
  obtain ⟨p, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨E⟩
  let φ : Δ[0] ⟶ unitFiberArrows D e :=
    hoPullback.mk (SSet.const f) (𝟙 _) p
      ((SSet.const_comp _ _).trans h₀.symm) ((Category.id_comp _).trans h₁.symm)
  refine ⟨e, SSet.yonedaEquiv φ, Eq.trans ?_ hf⟩
  refine congrArg _ ((SSet.yonedaEquiv_comp φ (unitFiberArrows.arrow D e)).symm.trans ?_)
  exact (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans
    (SSet.yonedaEquiv_const _)

/-- **The regular module as a boundary condition.** Over an algebraically closed field a
separable tensor category has a part with duals in which its regular module is a 1-morphism with
source identified with the unit. -/
theorem exists_regularArrow_hasDuals [IsAlgClosed k] (hA : IsSymmetricMonoidalComplete A)
    {C : FinTensorCat.{0, 0, 1} k} (hC : IsSeparable k C.carrier) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ι : D ⟶ A)
      (_ : ∀ m K, IsComponentInclusion ((ι.app m).app K))
      (e : (D.obj (0 : ℕ)).Obj) (v : (unitFiberArrows D e) _⦋0⦌),
      IsSymmetricMonoidalComplete D ∧ HasDuals D ∧
        ((ι.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌)
          ((unitFiberArrows.arrow D e).app (op ⦋0⦌) v) = labelPoint P (regularFromVect C) := by
  have hs := IsSplitSeparable.of_isAlgClosed hC
  obtain ⟨D, ι, hι, hD, hd⟩ := exists_separablePart P hA
  have := hC.2.1.toIsSemisimple
  have : IsSemisimple (regularFromVect C).carrier := (isSemisimple_regular C).1
  obtain ⟨e, v, hv⟩ := exists_vertex_unitFiberArrows_of_mem P hA hD
    (isClosedEdges_generatedEdges (isClosedEdges_separableEdges P) (adjointEdges_subset P)) hι
    (C := C) (M := regularFromVect C)
    (.of (labelEdge_mem_adjointEdges_fromVect P hs _ fun S _ x =>
      exists_eq_smul_id_of_isAlgClosed S x))
  exact ⟨D, ι, fun m K => (hι m K).1, e, v, hD, hd, hv⟩

end HigherFusion
