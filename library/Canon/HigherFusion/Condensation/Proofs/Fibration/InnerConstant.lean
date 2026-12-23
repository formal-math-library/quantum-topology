import Canon.HigherFusion.Condensation.Proofs.Fibration.SliceFibration
import Canon.HigherFusion.Condensation.Proofs.Fibration.Underlying
import Canon.HigherFusion.Condensation.Proofs.FullSub.Completeness
import Canon.HigherFusion.Condensation.Proofs.Restriction.Part
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomNFold

/-!
# Slices and their parts are inner constant

A level of a slice is a fibre of a Kan fibration of levels of the base, so over a fold Segal
space the slice is constant above its vanishing inner entries. A full subobject consists of the
components with chosen objects, and collapsing an index meets every object, so full subobjects of
inner constant diagrams are inner constant, in particular the parts of slices.

## Main results

* `HigherFusion.Condensation.isInnerConstant_slice`
* `HigherFusion.Condensation.isInnerConstant_fullSub`
* `HigherFusion.Condensation.isInnerConstant_part_slice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace HigherCat

variable {n : ℕ}

/-- The new vertex over a first index and inner entries. -/
def topPoint (a : SimplexCategory) (v : MultiSimplex n) :
    (Canon.MultiSimplex.cons n).obj (⦋0⦌, v) ⟶
      shiftFirst.obj ((Canon.MultiSimplex.cons n).obj (a, v)) :=
  Fin.cases (SimplexCategory.const ⦋0⦌ ⦋a.len + 1⦌ (Fin.last _)) fun j => 𝟙 (v j)

/-- The top point is a monomorphism in every direction. -/
theorem mono_topPoint (a : SimplexCategory) (v : MultiSimplex n) (j : Fin (n + 1)) :
    Mono (topPoint a v j) := by
  induction j using Fin.cases with
  | zero => exact ⟨fun g g' _ => SimplexCategory.isTerminalZero.hom_ext g g'⟩
  | succ j => exact (inferInstance : Mono (𝟙 (v j)))

/-- **The slices of a fold Segal space are inner constant.** -/
theorem isInnerConstant_slice {T : MultiSimplicialSpace.{u} (n + 1)}
    (hT : IsInjectivelyFibrant T) (hS : IsNFoldSegal (n := n + 1) T)
    (t : (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌) : IsInnerConstant (slice T t) := by
  intro a i v hv
  have hN := HigherCat.Bridge.canon_isNFoldSegalSpace hS hT.kanComplex_obj
  let z := zeroAbove i v
  let φ := (Canon.MultiSimplex.cons n).map
    ((𝟙 a, toZeroAbove i v) : ((a, v) : SimplexCategory × MultiSimplex n) ⟶ (a, z))
  let ψ := (Canon.MultiSimplex.cons n).map
    ((𝟙 ⦋0⦌, toZeroAbove i v) : ((⦋0⦌, v) : SimplexCategory × MultiSimplex n) ⟶ (⦋0⦌, z))
  have e : topPoint a v ≫ shiftFirst.map φ = ψ ≫ topPoint a z := by
    funext j
    induction j using Fin.cases with
    | zero =>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        shiftTop_map_last (𝟙 a)))
    | succ j =>
      exact (Category.id_comp (toZeroAbove i v j)).trans
        (Category.comp_id (toZeroAbove i v j)).symm
  have hW : Canon.IsWeakEquivalence (T.map (shiftFirst.map φ).op) :=
    isWeakEquivalence_map_of_zero hN (i := i.succ) _ hv ((if_neg (lt_irrefl i)).trans hv)
      fun l hl => by
        cases l using Fin.cases with
        | zero => exact ⟨rfl, shiftTop.map_id a⟩
        | succ l =>
          have h : ¬ i < l := not_lt.2 (Fin.succ_le_succ_iff.1 hl)
          exact ⟨(if_neg h).symm, dif_neg h⟩
  have hψ : Canon.IsWeakEquivalence (T.map ψ.op) := hN.isWeakEquivalence_slice_toZeroAbove ⦋0⦌ hv
  have := fibration_map_of_mono hT (topPoint a v) (mono_topPoint a v)
  have := fibration_map_of_mono hT (topPoint a z) (mono_topPoint a z)
  have : ∀ c, SSet.KanComplex (T.obj c) := hT.kanComplex_obj
  have := kanComplex_stdSimplex_zero.{u}
  refine isWeakEquivalence_of_squares
    (isPullback_sliceLevel _ (topPoint a z) (fun _ => rfl) (fun j => 𝟙 (z j))
      fun j => Category.comp_id (𝟙 (z j)))
    (isPullback_sliceLevel _ (topPoint a v) (fun _ => rfl) (fun j => 𝟙 (v j))
      fun j => Category.comp_id (𝟙 (v j)))
    (a := T.map (shiftFirst.map φ).op) (b := 𝟙 _) (c := T.map ψ.op) rfl
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_ hW (.id _) hψ
  · rw [← T.map_comp, ← T.map_comp, ← op_comp, ← op_comp, e]
  · apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine Eq.trans (congrArg _ (SSet.yonedaEquiv_const _)) ?_
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (Category.id_comp _)).symm
    exact (degenerateAt_map T t ψ.op _).trans (SSet.yonedaEquiv_const _).symm

/-- A map of indices meeting every object carries the components of a full subobject to those of
the full subobject when it is a weak equivalence. -/
theorem isWeakEquivalence_fullSub_map {X : NUpleSimplicialSpace.{u} n}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (S : Set (SSet.π₀ (X.obj (op (zeroIndex n)))))
    {K K' : Fin n → SimplexCategory} (g : K' ⟶ K)
    (hg : ∀ v : zeroIndex n ⟶ K, ∃ w : zeroIndex n ⟶ K', w ≫ g = v)
    (h : Canon.IsWeakEquivalence (X.map g.op)) :
    Canon.IsWeakEquivalence ((fullSub X S).map g.op) := by
  have := kX (op K)
  have := kX (op K')
  let Q := fullSubComponents X S
  have hc (c : SSet.π₀ (X.obj (op K))) :
      c ∈ Q.carrier K ↔ SSet.mapπ₀ (X.map g.op) c ∈ Q.carrier K' := by
    refine ⟨fun hm _ w => ?_, fun hm _ v => ?_⟩
    · rw [← SSet.mapπ₀_comp_apply, ← X.map_comp, ← op_comp]
      exact hm PUnit.unit (w ≫ g)
    · obtain ⟨w, rfl⟩ := hg v
      rw [op_comp, X.map_comp, SSet.mapπ₀_comp_apply]
      exact hm PUnit.unit w
  have ha : Canon.IsWeakEquivalence (Q.space.map g.op) :=
    Canon.isWeakEquivalence_componentsLift h hc rfl
  have e : (fullSub X S).map g.op ≫ (toFullSubComponents X S).app (op K') =
      (toFullSubComponents X S).app (op K) ≫ Q.space.map g.op :=
    (toFullSubComponents X S).naturality g.op
  refine (IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_isIso ((toFullSubComponents X S).app (op K')))).1 ?_
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp ha

/-- The collapse above an entry meets every vertex. -/
theorem exists_comp_toZeroAbove (i : Fin n) (v : MultiSimplex n) (j : Fin n)
    (u : (⦋0⦌ : SimplexCategory) ⟶ zeroAbove i v j) :
    ∃ w : (⦋0⦌ : SimplexCategory) ⟶ v j, w ≫ toZeroAbove i v j = u := by
  by_cases h : i < j
  · refine ⟨SimplexCategory.const _ _ 0, ?_⟩
    refine (cancel_mono (eqToHom (show zeroAbove i v j = ⦋0⦌ from if_pos h))).1 ?_
    exact SimplexCategory.isTerminalZero.hom_ext _ _
  · have e : zeroAbove i v j = v j := if_neg h
    refine ⟨u ≫ eqToHom e, ?_⟩
    rw [show toZeroAbove i v j = eqToHom e.symm from dif_neg h, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]

/-- **Full subobjects of inner constant diagrams are inner constant.** -/
theorem isInnerConstant_fullSub {X : MultiSimplicialSpace.{u} (n + 1)}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (hX : IsInnerConstant X)
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1)))))) :
    IsInnerConstant (fullSub (n := n + 1) X S) := fun a i v hv =>
  isWeakEquivalence_fullSub_map (n := n + 1) kX S
    ((Canon.MultiSimplex.cons n).map
      ((𝟙 a, toZeroAbove i v) : ((a, v) : SimplexCategory × MultiSimplex n) ⟶ (a, zeroAbove i v)))
    (fun w => by
      choose u hu using fun j => exists_comp_toZeroAbove i v j (w j.succ)
      refine ⟨Fin.cases (w 0) u, funext fun j => ?_⟩
      induction j using Fin.cases with
      | zero => exact Category.comp_id (w 0)
      | succ j => exact hu j)
    (hX a i v hv)

/-- **The parts of slices of a fold Segal space are inner constant.** -/
theorem isInnerConstant_part_slice {T : MultiSimplicialSpace.{u} (n + 1)}
    (hT : IsInjectivelyFibrant T) (hS : IsNFoldSegal (n := n + 1) T)
    (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))) (t : (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌) :
    IsInnerConstant (part S (sliceOver T t)).left :=
  isInnerConstant_fullSub
    ((isInjectiveFibration_sliceProj T t hT).isInjectivelyFibrant hT).kanComplex_obj
    (isInnerConstant_slice hT hS t) _

end HigherFusion.Condensation
