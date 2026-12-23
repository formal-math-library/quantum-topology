import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerLines
import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeExponential
import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceHom
import Canon.Lemmas.HigherCat.Suspension

/-!
# The fibres of a slice are n-categories of morphisms

The fibre of the slice over `y` at an object `z` is, at first index zero, levelwise weakly
equivalent to the n-uple space of morphisms from `z` to `y`. So over a complete Segal space it is
complete, and it is condensation complete when the space is locally so.

## Main definitions

* `HigherFusion.Condensation.sliceFibre B z y`
* `HigherFusion.Condensation.sliceFibreToHomSpace`

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_sliceFibreToHomSpace`
* `HigherFusion.Condensation.isCompleteNFoldSegal_sliceFibre`
* `HigherFusion.Condensation.isCondensationComplete_sliceFibre`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ}

variable (B : MultiSimplicialSpace.{u} (n + 1))

/-- The fibre of the slice over `y` at `z`, at first index zero. -/
noncomputable abbrev sliceFibre (z y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌) :
    MultiSimplicialSpace.{u} n :=
  (pullback (sliceProj B y) (constSection z)).slice.obj (op ⦋0⦌)

/-- The index of an object, in both forms. -/
def vertexIndexIso (k : MultiSimplex n) :
    (HigherCat.consFunctor n).obj (⦋0⦌, k) ≅ (Canon.MultiSimplex.cons n).obj (⦋0⦌, k) :=
  Pi.isoMk (Fin.cases (Iso.refl ⦋0⦌) fun j => Iso.refl (k j))

variable {B} {z y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}

variable (z y) in
/-- The simplices of the fibre, in the level `(0, k)` of the slice. -/
noncomputable def sliceFibreToSlice :
    sliceFibre B z y ⟶ (NUpleSimplicialSpace.curry (n := n) (slice B y)).obj (op ⦋0⦌) where
  app k := (pullback.fst (sliceProj B y) (constSection z)).app
      (op ((Canon.MultiSimplex.cons n).obj (⦋0⦌, k.unop))) ≫
    (slice B y).map (vertexIndexIso k.unop).hom.op
  naturality k k' φ := by
    let g := (Canon.MultiSimplex.cons n).map
      ((𝟙 ⦋0⦌, φ.unop) : ((⦋0⦌, k'.unop) : SimplexCategory × MultiSimplex n) ⟶ (⦋0⦌, k.unop))
    let h := (HigherCat.consFunctor n).map
      ((𝟙 ⦋0⦌, φ.unop) : ((⦋0⦌, k'.unop) : SimplexCategory × MultiSimplex n) ⟶ (⦋0⦌, k.unop))
    have e : (vertexIndexIso k'.unop).hom ≫ g = h ≫ (vertexIndexIso k.unop).hom := by
      funext j
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (Category.id_comp (φ.unop j)).trans (Category.comp_id (φ.unop j)).symm
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((pullback.fst (sliceProj B y) (constSection z)).naturality g.op))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact ((slice B y).map_comp g.op (vertexIndexIso k'.unop).hom.op).symm.trans
      ((congrArg (fun t : (HigherCat.consFunctor n).obj (⦋0⦌, k'.unop) ⟶
        (Canon.MultiSimplex.cons n).obj (⦋0⦌, k.unop) => (slice B y).map t.op) e).trans
        ((slice B y).map_comp (vertexIndexIso k.unop).hom.op h.op))

/-- The fibre is the strict fibre of the level `(0, k)` of the projection. -/
theorem isPullback_sliceFibreToSlice (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback ((sliceFibreToSlice z y).app k) (SSet.stdSimplex.isTerminalObj₀.from _)
      (((NUpleSimplicialSpace.curryMap (n := n) (sliceProj B y)).app (op ⦋0⦌)).app k)
      ((NUpleSimplicialSpace.objPoint (n := n) B z).app k) := by
  let c := (Canon.MultiSimplex.cons n).obj (⦋0⦌, k.unop)
  refine ((IsPullback.of_hasPullback (sliceProj B y) (constSection z)).map
    ((evaluation _ _).obj (op c))).of_iso (Iso.refl _)
      ((slice B y).mapIso (vertexIndexIso k.unop).op) (Iso.refl _)
      (B.mapIso (vertexIndexIso k.unop).op)
      (Category.id_comp _).symm (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((sliceProj B y).naturality (vertexIndexIso k.unop).hom.op).symm ?_
  apply SSet.yonedaEquiv.injective
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (Category.id_comp _)).symm
  refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (B.map_comp (Canon.MultiSimplex.toZero c).op (vertexIndexIso k.unop).hom.op) _) z).symm.trans ?_
  exact congrArg (fun t => (B.map t).app _ z)
    (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))

/-- A simplex of the fibre, as an arrow, goes from `z` to `y`. -/
theorem sliceFibreToSlice_ends :
    (sliceFibreToSlice z y ≫ sliceInclusion B y) ≫
        lift
          ((NUpleSimplicialSpace.curry (n := n) B).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((NUpleSimplicialSpace.curry (n := n) B).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      ({ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
         naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ } :
          sliceFibre B z y ⟶ (Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{u})) ≫
        lift (NUpleSimplicialSpace.objPoint (n := n) B z)
          (NUpleSimplicialSpace.objPoint (n := n) B y) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
      sliceInclusion_source, Category.assoc, CartesianMonoidalCategory.lift_fst]
    exact NatTrans.ext (funext fun k => (isPullback_sliceFibreToSlice k).w)
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
      sliceInclusion_target, Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    exact NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable (z y) in
/-- The comparison of the fibre with the morphisms from `z` to `y`. -/
noncomputable def sliceFibreToHomSpace :
    sliceFibre B z y ⟶ NUpleSimplicialSpace.homSpace (n := n) B z y :=
  hoPullbackFunctor.lift sliceFibreToSlice_ends

/-- **The fibre of a slice is the n-uple space of morphisms.** -/
theorem isWeakEquivalence_sliceFibreToHomSpace (hB : IsInjectivelyFibrant B)
    (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((sliceFibreToHomSpace z y).app k) := by
  let B₀ := ((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋0⦌)).obj k
  have : SSet.KanComplex B₀ := hB.kanComplex_obj _
  have : SSet.KanComplex (((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋1⦌)).obj k) :=
    hB.kanComplex_obj _
  have := kanComplex_stdSimplex_zero.{u}
  have : Fibration (snd B₀ B₀) := fibration_snd _ _
  have : SSet.KanComplex (B₀ ⊗ B₀) := isFibrant_of_fibration (snd B₀ B₀)
  have hp := isInjectiveFibration_sliceProj B y hB
  have : SSet.KanComplex (((NUpleSimplicialSpace.curry (n := n) (slice B y)).obj (op ⦋0⦌)).obj k) :=
    (hp.isInjectivelyFibrant hB).kanComplex_obj _
  have : SSet.KanComplex (((Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{u})).obj k) :=
    kanComplex_stdSimplex_zero
  have hf : Fibration
      (((NUpleSimplicialSpace.curryMap (n := n) (sliceProj B y)).app (op ⦋0⦌)).app k) :=
    hp.fibration_app _
  have sq := isPullback_sliceFibreToSlice (z := z) (y := y) k
  have h₁ := IsHomotopyPullback.of_isWeakEquivalence_lift sq.w
    (@isWeakEquivalence_hoPullback_lift_of_fibration_fst _ _ _ _ _ _ _ _ hf sq)
  have h := (isHomotopyPullback_paste_iff (isHomotopyPullback_sliceInclusion y hB k) h₁.w).1 h₁
  have : SSet.KanComplex (((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋0⦌) ⊗
      (NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋0⦌)).obj k) :=
    (inferInstance : SSet.KanComplex (B₀ ⊗ B₀))
  refine IsHomotopyPullback.isWeakEquivalence_lift ?_
  refine Eq.mp (congrArg (IsHomotopyPullback _ _ _) ?_) h
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    exact (CartesianMonoidalCategory.lift_fst _ _).symm
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
    refine Eq.trans ?_ (CartesianMonoidalCategory.lift_snd _ _).symm
    exact (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp _)

/-- The fibres of the slices of an injectively fibrant presheaf are Kan complexes. -/
theorem kanComplex_sliceFibre (hB : IsInjectivelyFibrant B) (k : (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((sliceFibre B z y).obj k) :=
  (((isInjectiveFibration_sliceProj B y hB).of_isPullback
    (IsPullback.of_hasPullback (sliceProj B y) (constSection z))).isInjectivelyFibrant
      isInjectivelyFibrant_pointDiagram).kanComplex_obj _

/-- Over a complete Segal space the fibres of slices are complete. -/
theorem isCompleteNFoldSegal_sliceFibre (hB : IsInjectivelyFibrant B)
    (hBc : IsCompleteNFoldSegal (n := n + 1) B) :
    IsCompleteNFoldSegal (n := n) (sliceFibre B z y) :=
  have h := isCompleteNFoldSegal_homSpace hBc z y
  (isCompleteNFoldSegal_iff_of_levelwise (sliceFibreToHomSpace z y) (kanComplex_sliceFibre hB)
    (fun K => h.2.1 K.unop) (isWeakEquivalence_sliceFibreToHomSpace hB)).2 h

/-- **Over a locally condensation complete space the fibres of slices are condensation
complete.** -/
theorem isCondensationComplete_sliceFibre (hB : IsInjectivelyFibrant B)
    (hBc : IsCompleteNFoldSegal (n := n + 1) B) (hBl : IsLocallyCondensationComplete (n := n) B) :
    IsCondensationComplete (n := n) (sliceFibre B z y) :=
  (isCondensationComplete_iff_of_levelwise (sliceFibreToHomSpace z y)
    (isCompleteNFoldSegal_sliceFibre hB hBc) (isCompleteNFoldSegal_homSpace hBc z y)
    (isWeakEquivalence_sliceFibreToHomSpace hB)).2 (hBl z y)

end HigherFusion.Condensation
