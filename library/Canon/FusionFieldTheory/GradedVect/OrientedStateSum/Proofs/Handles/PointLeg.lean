/-
The contractible leg of a point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutValue
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.KanFibrewise

/-!
# The leg of a point

The points of the objects of a multisimplicial space with a path to a given one form a leg with
contractible levels over the objects, which is a Kan fibration.  So every point in the component
of the given one lies on it exactly, as do paths of points ending at one of its points, and cuts
at slices in that component can be read with constant paths.  A point of a space that receives
the 1-morphisms of a presentation by a weak equivalence is in the component of a bimodule
category, so it lies on such a leg.

## Main definitions

* `FusionFieldTheory.Handles.pointLeg`, `FusionFieldTheory.Handles.pointLegProj`,
  `FusionFieldTheory.Handles.pointLegBase`: the leg, its map and its point.

## Main results

* `FusionFieldTheory.Handles.isWeakEquivalence_toUnit_pointLeg`: it is contractible.
* `FusionFieldTheory.Handles.exists_path_pointLeg`: paths with the last point on it lift.
* `FusionFieldTheory.Handles.exists_one_component`: every point is in the component of a bimodule
  category.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

variable {n : ℕ} (W : NUpleSimplicialSpace.{w} (n + 1)) (z : W.Obj)

/-- The objects with a path to `z`. -/
def pointLeg : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w} :=
  hoPullbackFunctor (𝟙 (W.curry _⦋0⦌)) (W.objPoint z)

/-- The object under a point of the leg. -/
def pointLegProj : pointLeg W z ⟶ W.curry _⦋0⦌ :=
  hoPullbackFunctor.fst _ _

/-- The object `z` with the constant path. -/
def pointLegBase : (Functor.const _).obj Δ[0] ⟶ pointLeg W z :=
  hoPullbackFunctor.lift (a := W.objPoint z) (b := 𝟙 _) (f := 𝟙 (W.curry _⦋0⦌))
    (g := W.objPoint z) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The base point lies over `z`. -/
theorem pointLegBase_proj : pointLegBase W z ≫ pointLegProj W z = W.objPoint z := by
  ext K : 2
  exact hoPullback.lift_fst (congrArg (fun t => t.app K)
    ((Category.comp_id (W.objPoint z)).trans (Category.id_comp (W.objPoint z)).symm))

variable (kW : ∀ M, SSet.KanComplex (W.obj M)) (K : (Fin n → SimplexCategory)ᵒᵖ)

include kW in
/-- The levels of the leg are Kan complexes. -/
theorem kanComplex_pointLeg : SSet.KanComplex ((pointLeg W z).obj K) := by
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K) := kW _
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]).obj K) :=
    kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback ((𝟙 (W.curry _⦋0⦌) : W.curry _⦋0⦌ ⟶ _).app K) ((W.objPoint z).app K)

include kW in
/-- The levels of the leg are contractible. -/
theorem isWeakEquivalence_toUnit_pointLeg : IsWeakEquivalence (toUnit ((pointLeg W z).obj K)) := by
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K) := kW _
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]).obj K) :=
    kanComplex_stdSimplex_zero
  refine (isWeakEquivalence_toUnit_iff
    (isWeakEquivalence_hoPullback_snd_id ((W.objPoint z).app K))).2 ?_
  exact isWeakEquivalence_of_isIso
    (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).hom

include kW in
/-- The leg is a Kan fibration over the objects in every level. -/
theorem fibration_pointLegProj : Fibration ((pointLegProj W z).app K) := by
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K) := kW _
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]).obj K) :=
    kanComplex_stdSimplex_zero
  exact fibration_hoPullback_fst _ _

/-- A Kan fibration lifts an edge of the base whose end is the image of a given vertex to an edge
with that end. -/
theorem exists_edge_of_fibration_end {E B : SSet.{w}} (p : E ⟶ B) [Fibration p] (c : E _⦋0⦌)
    (w : B _⦋1⦌) (hw : B.δ 0 w = p.app _ c) : ∃ v : E _⦋1⦌, E.δ 0 v = c ∧ p.app _ v = w := by
  let f : ∀ (j : Fin 2) (_ : j ≠ 1), Δ[0] ⟶ E := fun _ _ => SSet.yonedaEquiv.symm c
  have hf : SSet.horn.IsCompatible f := trivial
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p (SSet.yonedaEquiv.symm w) (by
    intro j hj
    obtain rfl : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hw]
    exact (SSet.yonedaEquiv_symm_comp _ _))
  refine ⟨SSet.yonedaEquiv φ, ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ 0 (by decide)]
    exact Equiv.apply_symm_apply _ _
  · rw [← SSet.yonedaEquiv_comp, hφp, Equiv.apply_symm_apply]

include kW in
/-- **Paths on the leg.** A path of objects whose last point is under a point of the leg is under
a path of the leg to that point. -/
theorem exists_path_pointLeg (γ : ((W.curry _⦋0⦌).obj K) _⦋1⦌)
    (c : ((pointLeg W z).obj K) _⦋0⦌)
    (hc : ((W.curry _⦋0⦌).obj K).δ 0 γ = ((pointLegProj W z).app K).app (op ⦋0⦌) c) :
    ∃ ρ : ((pointLeg W z).obj K) _⦋1⦌, ((pointLeg W z).obj K).δ 0 ρ = c ∧
      ((pointLegProj W z).app K).app (op ⦋1⦌) ρ = γ :=
  have := fibration_pointLegProj W z kW K
  exists_edge_of_fibration_end _ c γ hc

include kW in
/-- An object in the component of `z` lies on the leg. -/
theorem exists_pointLeg_of_π₀_mk_eq (y : W.Obj) (h : SSet.π₀.mk y = SSet.π₀.mk z) :
    ∃ c : ((pointLeg W z).obj (op (zeroIndex n))) _⦋0⦌,
      ((pointLegProj W z).app (op (zeroIndex n))).app (op ⦋0⦌) c = W.objZero y := by
  have := kW (op (zeroIndex (n + 1)))
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj (op (zeroIndex n))) := kW _
  let F := W.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have hb : ((pointLegProj W z).app (op (zeroIndex n))).app (op ⦋0⦌)
      (((pointLegBase W z).app (op (zeroIndex n))).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) = W.objZero z := by
    refine (congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0)) (pointLegBase_proj W z)).trans ?_
    exact const_app_vertex _ _
  obtain ⟨ρ, hρ₀, hρ⟩ := exists_path_pointLeg W z kW (op (zeroIndex n)) (F.app (op ⦋1⦌) ε.edge)
    (((pointLegBase W z).app (op (zeroIndex n))).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0))
    ((SSet.δ_naturality_apply F _ _).symm.trans
      ((congrArg (F.app (op ⦋0⦌)) ε.tgt_eq).trans hb.symm))
  exact ⟨((pointLeg W z).obj (op (zeroIndex n))).δ 1 ρ,
    (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hρ).trans
      ((SSet.δ_naturality_apply F _ _).symm.trans (congrArg (F.app (op ⦋0⦌)) ε.src_eq)))⟩

/-- Every object of a space receiving the 1-morphisms between two tensor categories by a weak
equivalence is in the component of a bimodule category. -/
theorem exists_one_component {k : Type w} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A)
    {C D : FinTensorCat.{w, w, w + 1} k} {V : NUpleSimplicialSpace.{w} 2}
    (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ V)
    (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) (y : V.Obj) :
    ∃ Q : FinBimodCat k C D, SSet.π₀.mk y = SSet.π₀.mk (objMap Φ (P.one Q)) := by
  obtain ⟨q, hq⟩ := (hΦ (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective q
  obtain ⟨Q, hQ⟩ := P.one_essSurj x
  refine ⟨Q, ?_⟩
  rw [← hq, SSet.mapπ₀_mk]
  exact (congrArg (SSet.mapπ₀ (Φ.app (op (zeroIndex 2))))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_oneHom P C D) _ _).1
      hQ)).symm

end FusionFieldTheory.Handles
