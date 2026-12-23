import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers
import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerPowerRestriction
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# The total space of a right fibration with complete fibres

Over a complete fold base, the total space of a right fibration whose fibres at the vertex of the
first index are complete fold Segal spaces has fold Segal spaces as its values at each first
index, so it is inner constant; the last-vertex squares paste with the Segal squares of the base
to those of the total space, so it is an uple Segal space.

## Main results

* `HigherFusion.Condensation.IsRightFibration.isInnerConstant_source`
* `HigherFusion.Condensation.IsRightFibration.isNUpleSegal_source`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

section Line

variable {X B : SimplicialObject SSet.{u}} (p : X ⟶ B)

/-- A map of simplicial spaces over a Segal space whose last-vertex squares are homotopy
pullbacks has a Segal space as its source. -/
theorem isSegalSpace_of_lastVertexSquares (kX : ∀ a, SSet.KanComplex (X.obj a))
    (hB : HigherCat.IsSegalSpace B)
    (h : ∀ m, HigherCat.IsHomotopyPullback (p.app (op ⦋m⦌))
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) (p.app (op ⦋0⦌))) :
    HigherCat.IsSegalSpace X := by
  refine ⟨fun m => kX _, fun m l => ?_⟩
  have := fun a => kX a
  have := fun a : ℕ => hB.1 a
  let fr := (SimplexCategory.subinterval (n := m + l) 0 m (by omega)).op
  let bk := (SimplexCategory.subinterval (n := m + l) m l le_rfl).op
  let lm := (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
  let fl := (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op
  let ll := (SimplexCategory.const ⦋0⦌ ⦋l⦌ (Fin.last l)).op
  let lml := (SimplexCategory.const ⦋0⦌ ⦋m + l⦌ (Fin.last (m + l))).op
  have e₁ : bk ≫ ll = lml := by
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => Fin.ext ?_)))
    exact Nat.add_comm l m
  have e₂ : fr ≫ lm = bk ≫ fl := by
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => Fin.ext ?_)))
    exact Nat.add_comm m 0
  -- the square of the back face over the base
  have hT : HigherCat.IsHomotopyPullback (p.app (op ⦋m + l⦌)) (X.map bk) (B.map bk)
      (p.app (op ⦋l⦌)) := by
    refine ((h l).paste_iff (p.naturality bk).symm).1 ?_
    have h' := h (m + l)
    change HigherCat.IsHomotopyPullback _ (X.map lml) (B.map lml) _ at h'
    rwa [← e₁, X.map_comp, B.map_comp] at h'
  -- pasted with the Segal square of the base
  have hP : HigherCat.IsHomotopyPullback (X.map bk) (p.app (op ⦋m + l⦌) ≫ B.map fr)
      (p.app (op ⦋l⦌) ≫ B.map fl) (B.map lm) :=
    (((HigherCat.isHomotopyPullback_flip_iff _ _ _ _).1 (hB.2 m l)).paste_iff
      (p.naturality bk)).2 ((HigherCat.isHomotopyPullback_flip_iff _ _ _ _).1 hT)
  refine (HigherCat.isHomotopyPullback_flip_iff _ _ _ _).2 ?_
  have w : X.map bk ≫ X.map fl = X.map fr ≫ X.map lm := by
    rw [← X.map_comp, ← X.map_comp, e₂]
  refine (((HigherCat.isHomotopyPullback_flip_iff _ _ _ _).1 (h m)).paste_iff w).1 ?_
  have e₃ : p.app (op ⦋m + l⦌) ≫ B.map fr = X.map fr ≫ p.app (op ⦋m⦌) := (p.naturality fr).symm
  have e₄ : p.app (op ⦋l⦌) ≫ B.map fl = X.map fl ≫ p.app (op ⦋0⦌) := (p.naturality fl).symm
  rwa [e₃, e₄] at hP

end Line

variable {n : ℕ} {E B : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B}

/-- The last-vertex square of a right fibration, along any map equal to the last vertex, is a
homotopy pullback. -/
theorem IsRightFibration.isHomotopyPullback_lastVertex (hp : IsRightFibration p)
    (hB : IsInjectivelyFibrant B) {k r : MultiSimplex (n + 1)} (e : r = resetFirst k) (v : r ⟶ k)
    (hv : eqToHom e ≫ lastFirst k = v) :
    HigherCat.IsHomotopyPullback (p.app (op k)) (E.map v.op) (B.map v.op) (p.app (op r)) := by
  have hl := (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((isWeakEquivalence_levelComparison_iff_lift p k e v hv).1
      (hp.isWeakEquivalence_levelComparison k))
  have hE := hp.isInjectiveFibration.isInjectivelyFibrant hB
  have := hE.kanComplex_obj (op r)
  have := hB.kanComplex_obj (op r)
  have := hB.kanComplex_obj (op k)
  have := hp.isInjectiveFibration.fibration_app (op r)
  refine (HigherCat.isHomotopyPullback_flip_iff _ _ _ _).2
    (HigherCat.IsHomotopyPullback.of_isWeakEquivalence_lift (p.naturality v.op) ?_)
  have h := hl.comp (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback (p.app (op r)) (B.map v.op)))
  rw [HigherCat.hoPullback.comp_lift] at h
  exact Eq.mp (congrArg HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift_congr _
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))) h

/-- The lines in the first index of a right fibration over a Segal base are Segal spaces. -/
theorem IsRightFibration.isSegalSpace_slice_zero (hp : IsRightFibration p)
    (hB : IsInjectivelyFibrant B) (k : MultiSimplex (n + 1))
    (hS : HigherCat.IsSegalSpace (HigherCat.NUpleSimplicialSpace.slice (n := n + 1) B 0 k)) :
    HigherCat.IsSegalSpace (HigherCat.NUpleSimplicialSpace.slice (n := n + 1) E 0 k) := by
  let L := HigherCat.sliceFunctor (0 : Fin (n + 1)) k
  refine isSegalSpace_of_lastVertexSquares (Functor.whiskerLeft L.op p)
    (fun _ => (hp.isInjectiveFibration.isInjectivelyFibrant hB).kanComplex_obj _) hS fun m => ?_
  have e : L.obj ⦋0⦌ = resetFirst (L.obj ⦋m⦌) := funext fun j => by
    induction j using Fin.cases with
    | zero => simp [L, HigherCat.sliceFunctor]
    | succ i => simp [L, HigherCat.sliceFunctor]
  refine hp.isHomotopyPullback_lastVertex hB e
    (L.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))) (funext fun j => ?_)
  change (eqToHom e : _ ⟶ _) j ≫ lastFirst (L.obj ⦋m⦌) j = _
  rw [Functor.eqToHom_proj, lastFirst]
  induction j using Fin.cases with
  | zero => rw [dif_pos rfl]; rfl
  | succ i => rw [dif_neg (Fin.succ_ne_zero i), eqToHom_trans]; rfl

variable (hp : IsRightFibration p) (hB : IsInjectivelyFibrant B)
  (hBc : B.IsCompleteNFoldSegalSpace)
  (hfib : ∀ z, ((pullback p (constSection z)).slice.obj (op ⦋0⦌)).IsCompleteNFoldSegalSpace)

include hp hB hBc hfib

/-- The total space of a right fibration with complete fibres over a complete base is an uple
Segal space. -/
theorem IsRightFibration.isNUpleSegal_source : HigherCat.IsNUpleSegal (n := n + 1) E := by
  intro i k
  cases i using Fin.cases with
  | zero =>
    exact hp.isSegalSpace_slice_zero hB k
      (HigherCat.Bridge.isSegalSpace_of_canon (hBc.isSegal 0 k))
  | succ i =>
    exact HigherCat.Bridge.isSegalSpace_of_canon
      (hp.isCompleteSegalSpace_direction_succ hB hBc hfib i k).toIsSegalSpace

/-- The values at each first index of the total space of a right fibration with complete fibres
over a complete base are fold Segal spaces. -/
theorem IsRightFibration.isNFoldSegalSpace_slice (a : SimplexCategory) :
    (E.slice.obj (op a)).IsNFoldSegalSpace := by
  have hE : IsInjectivelyFibrant E := hp.isInjectiveFibration.isInjectivelyFibrant hB
  have hl : ∀ a (i : Fin n) v, ((E.slice.obj (op a)).direction i v).IsCompleteSegalSpace :=
    fun a i v => (isCompleteSegalSpace_direction_succ_iff hE i
      ((MultiSimplex.cons n).obj (a, v))).2
        (hp.isCompleteSegalSpace_direction_succ hB hBc hfib i _)
  obtain ⟨U, η, hη, hU, hUs, hUu⟩ := hp.exists_underlying hB
    (fun a => hBc.toIsNFoldSegalSpace.slice a)
    (fun a => ⟨fun _ => hE.kanComplex_obj _, fun i v => (hl a i v).toIsSegalSpace⟩)
    fun a i v _ => hl a i v
  -- the underlying fibration agrees on the fibres, so everywhere
  have hg₀ : ∀ k : MultiSimplex (n + 1), k 0 = ⦋0⦌ → IsWeakEquivalence (η.app (op k)) := by
    intro k hk
    obtain ⟨v, rfl⟩ : ∃ v, k = (vertexIndex n).obj v := ⟨Fin.tail k, by
      funext i
      induction i using Fin.cases with
      | zero => exact hk
      | succ j => rfl⟩
    refine isWeakEquivalence_app_of_fibres hB hBc.toIsNFoldSegalSpace hp.isInjectiveFibration
      hU.isInjectiveFibration rfl (fun z => ?_) v
    obtain ⟨fU, cU⟩ := isCompleteNFoldSegalSpace_vertexSlice_fibre hB hBc
      hU.isInjectiveFibration (hUs ⦋0⦌).2 (constSection z)
    let t := constSection z
    let m : pullback (η ≫ p) t ⟶ pullback p t :=
      pullback.map (η ≫ p) t p t η (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have sq : IsPullback (pullback.fst (η ≫ p) t) m η (pullback.fst p t) := by
      refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p t)
      rw [show m ≫ pullback.snd p t = pullback.snd (η ≫ p) t from
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)]
      exact IsPullback.of_hasPullback (η ≫ p) t
    have hpost : ∀ {T : MultiSimplicialSpace.{u} n}, T.IsNFoldSegalSpace →
        IsWeakEquivalence (mapSpace.postcomp T ((vertexSlice n).map m)) := fun {T} hT =>
      (mapSpace.isWeakEquivalence_postcomp_map_iff (innerConstAdjunction n) T _).2
        (isWeakEquivalence_postcomp_of_isPullback sq hη hE
          (hUu _ (isInnerConstant_innerConst hT)).1)
    exact mapSpace.isLevelwiseWeakEquivalence_of_postcomp _ fU
      (((hp.isInjectiveFibration.of_isPullback
        (IsPullback.of_hasPullback p t)).isInjectivelyFibrant
          isInjectivelyFibrant_pointDiagram).of_adjunction (innerConstAdjunction n))
      (hpost cU.toIsNFoldSegalSpace) (hpost (hfib z).toIsNFoldSegalSpace)
  have hw := hU.isLevelwiseWeakEquivalence_of_first_zero hp hB rfl hg₀
  exact (hUs a).1.isNFold.of_levelwise (F := sliceMap η a) (fun _ => hw _)
    fun _ => hE.kanComplex_obj _

/-- The total space of a right fibration with complete fibres over a complete base is inner
constant. -/
theorem IsRightFibration.isInnerConstant_source : IsInnerConstant E := fun a i v hv =>
  (hp.isNFoldSegalSpace_slice hB hBc hfib a).essentiallyConstant i v hv

end HigherFusion.Condensation
