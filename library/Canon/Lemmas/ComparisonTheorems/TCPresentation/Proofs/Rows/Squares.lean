/-
The Segal conditions of the cores of the maps to the rows of a bicategory.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.Squares
import Canon.Lemmas.ComparisonTheorems.TCPresentation.ChainRows.Invertible

/-!
# Cores of maps to the rows of a bicategory

* `ComparisonTheorems.TCPresentation.isHomotopyPullback_coreMap_chainNerve`: the Segal condition.
* `ComparisonTheorems.TCPresentation.isHomotopyPullback_diag_coreMap_const`: the constant chains form a
  homotopy monomorphism.
-/

open CategoryTheory Limits Simplicial SSet Opposite MonoidalCategory HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen Published2.DuskinNerve

universe w v u

namespace ComparisonTheorems.TCPresentation

variable (B : Type u) [Bicategory.{w, v} B]

instance (l : SimplexCategoryᵒᵖ) : Quasicategory ((chainNerve B).obj l) :=
  inferInstanceAs (Quasicategory (duskinNerve (Chains B l.unop)))

/-- A constant chain starts at its value. -/
theorem chainNerve_const_comp_start (q : ℕ) :
    (chainNerve B).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op ≫ (chainNerve B).map (start q).op =
      𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, ← CategoryTheory.Functor.map_id]
  exact congrArg (fun f => (chainNerve B).map (Quiver.Hom.op f))
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The start of chains of 2-cells is a fibration of the cores of maps. -/
theorem fibration_coreMap_start (q : ℕ) (K : SSet.{max u v w}) :
    Fibration (InfinityCat.coreMap ((ihom K).map ((chainNerve B).map (start q).op))) := by
  have := innerFibration_start B q
  refine InfinityCat.fibration_coreMap_ihom_map _ (fun x e hx he => ?_) K
  let D := (chainNerve B).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op
  refine ⟨D.app _ e, ?_,
    ConcreteCategory.congr_hom (NatTrans.congr_app (chainNerve_const_comp_start B q) _) e,
    isEquivalenceEdge_mk'_app he D⟩
  refine (SSet.δ_naturality_apply D 1 e).symm.trans ((congrArg (D.app _) hx).trans ?_)
  obtain ⟨x, rfl⟩ := exists_cellVertex_eq (B := Chains B ⦋q⦌) x
  exact (congrArg (D.app _) (chainNerve_map_cellVertex (B := B) (start q) x)).trans
    (chainNerve_map_cellVertex (B := B) _ _)

/-- The cores of the maps to the rows of a bicategory satisfy the Segal condition. -/
theorem isHomotopyPullback_coreMap_chainNerve (p q : ℕ) (K : SSet.{max u v w}) :
    IsHomotopyPullback
      (InfinityCat.coreMap ((ihom K).map ((chainNerve B).map (front p q).op)))
      (InfinityCat.coreMap ((ihom K).map ((chainNerve B).map (back p q).op)))
      (InfinityCat.coreMap ((ihom K).map ((chainNerve B).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op)))
      (InfinityCat.coreMap ((ihom K).map ((chainNerve B).map (start q).op))) := by
  have := fibration_coreMap_start B q K
  have := fun l => InfinityCat.kanComplex_core ((ihom K).obj ((chainNerve B).obj l))
  exact isHomotopyPullback_of_isPullback_of_fibration
    (InfinityCat.isPullback_coreMap ((isPullback_chainNerve B p q).map (ihom K)))

/-- The inclusion of the invertible part of a row is a fibration of the cores of maps. -/
theorem fibration_coreMap_invertibleRow (q : ℕ) (K : SSet.{max u v w}) :
    Fibration (InfinityCat.coreMap ((ihom K).map (invertibleRow B q).ι)) := by
  have := innerFibration_invertibleRow_ι B q
  refine InfinityCat.fibration_coreMap_ihom_map _ (fun x e hx he => ?_) K
  have he' := (InfinityCat.isInvertibleEdge_iff_isEquivalenceEdge _).2 he
  refine ⟨⟨e, edge_mem_invertibleRow_iff.2 (mem_invertibleEdges_of_isInvertibleEdge he')⟩,
    Subtype.ext hx, rfl, (InfinityCat.isInvertibleEdge_iff_isEquivalenceEdge _).1 ?_⟩
  exact InfinityCat.isInvertibleEdge_edgeSubcomplex _
    he' fun g hg => mem_invertibleEdges_of_isInvertibleEdge hg

/-- The constant chains of 2-cells consist of isomorphisms. -/
noncomputable def constantChains (q : ℕ) :
    (chainNerve B).obj (op ⦋0⦌) ⟶ (invertibleRow B q : SSet.{max u v w}) :=
  Subcomplex.lift ((chainNerve B).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op)
    (InfinityCat.range_le_edgeSubcomplex _ _ fun e => by
      obtain ⟨x, y, F, rfl⟩ : ∃ (x y : Chains B ⦋0⦌) (F : x ⟶ y), cellEdge F = e :=
        ⟨_, _, _, cellEdge_map e⟩
      refine (congrArg (· ∈ invertibleEdges B q) (chainNerve_map_cellEdge (B := B) _ F)).mpr
        (cellEdge_mem_invertibleEdges.2 fun i j f => ?_)
      exact inferInstanceAs (IsIso (CategoryTheory.Functor.map (C := Fin 1) F (𝟙 0))))

/-- The constant chains among all chains of 2-cells. -/
theorem constantChains_ι (q : ℕ) : constantChains B q ≫ (invertibleRow B q).ι =
    (chainNerve B).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op :=
  Subcomplex.lift_ι _ _

/-- The constant chains are an equivalence to the invertible part of a row. -/
theorem isWeakEquivalence_coreMap_constantChains (q : ℕ) (K : SSet.{max u v w}) :
    HigherCat.IsWeakEquivalence (InfinityCat.coreMap ((ihom K).map (constantChains B q))) := by
  let r := (invertibleRow B q).ι ≫ (chainNerve B).map (start q).op
  have hr : constantChains B q ≫ r = 𝟙 _ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (constantChains_ι B q)).trans (chainNerve_const_comp_start B q))
  refine HigherCat.IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_rlp_monomorphisms
    (InfinityCat.rlp_coreMap _ (Canon.rlp_monomorphisms_ihom_map (rlp_start B q) K))) ?_
  rw [← InfinityCat.coreMap_comp, ← Functor.map_comp, hr, CategoryTheory.Functor.map_id,
    InfinityCat.coreMap_id]
  exact isWeakEquivalence_id _

/-- The constant chains of 2-cells form a homotopy monomorphism of the cores of maps. -/
theorem isHomotopyPullback_diag_coreMap_const (q : ℕ) (K : SSet.{max u v w}) :
    let D := InfinityCat.coreMap ((ihom K).map
      ((chainNerve B).map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op))
    IsHomotopyPullback (𝟙 _) (𝟙 _) D D := by
  intro D
  have := fun (Q : SSet.{max u v w}) [Quasicategory Q] =>
    InfinityCat.kanComplex_core ((ihom K).obj Q)
  have := fibration_coreMap_invertibleRow B q K
  have : Mono (InfinityCat.coreMap ((ihom K).map (invertibleRow B q).ι)) :=
    mono_of_mono_fac (InfinityCat.coreMap_ι _)
  have h := Bridge.isHomotopyPullback_diag_comp
    (Bridge.isHomotopyPullback_diag_of_isWeakEquivalence
      (isWeakEquivalence_coreMap_constantChains B q K))
    (Bridge.isHomotopyPullback_diag_of_mono (InfinityCat.coreMap ((ihom K).map
      (invertibleRow B q).ι)))
  rwa [← InfinityCat.coreMap_comp, ← Functor.map_comp, constantChains_ι] at h

end ComparisonTheorems.TCPresentation
