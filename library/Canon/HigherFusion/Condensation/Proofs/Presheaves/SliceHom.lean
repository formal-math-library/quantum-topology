import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers
import Canon.HigherFusion.Condensation.Proofs.Fibration.SliceFibration
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceChains
import Canon.HigherFusion.Condensation.Proofs.Presheaves.Yoneda
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Maps of slices are arrows of the base

The level `(0, k)` of a slice consists of the arrows of the base at the index `k` which end at the
object of the slice.  So, by the Yoneda lemma, the maps over the base between two slices are, level
by level, the arrows of the base between their objects.

## Main definitions

* `HigherFusion.Condensation.sliceInclusion B y`: the level `(0, k)` of a slice among the arrows.
* `HigherFusion.Condensation.sliceArrow B x y`: the arrow of a map of slices.

## Main results

* `HigherFusion.Condensation.isHomotopyPullback_sliceInclusion`
* `HigherFusion.Condensation.isWeakEquivalence_sliceArrow`
* `HigherFusion.Condensation.isNFoldSegal_mapsAlongLevels_slice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} (B : MultiSimplicialSpace.{u} (n + 1))
  (x y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)

instance isIso_consShift (a : ℕ) (k : (MultiSimplex n)ᵒᵖ) : IsIso (consShift a k) :=
  (isIso_pi_iff _).2 fun j => by
    induction j using Fin.cases with
    | zero => exact inferInstanceAs (IsIso (𝟙 (⦋a + 1⦌ : SimplexCategory)))
    | succ j => exact inferInstanceAs (IsIso (𝟙 (k.unop j)))

/-- The level `(0, k)` of the slice, among the arrows of the base. -/
def sliceInclusion :
    (NUpleSimplicialSpace.curry (n := n) (slice B y)).obj (op ⦋0⦌) ⟶
      (NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋1⦌) where
  app k := (sliceLevel B y (op ((zeroFirst n).obj k.unop))).ι ≫ B.map (consShift 0 k).op
  naturality k k' φ := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => by
    refine (act_comp B _ _ _).trans (Eq.trans ?_ (act_comp B _ _ _).symm)
    refine congrArg (fun g => act B g _) (funext fun j => ?_)
    induction j using Fin.cases with
    | zero =>
      change 𝟙 (⦋1⦌ : SimplexCategory) ≫ shiftTop.map (𝟙 (⦋0⦌ : SimplexCategory)) =
        𝟙 (⦋1⦌ : SimplexCategory) ≫ 𝟙 _
      rw [shiftTop.map_id]
      rfl
    | succ j => exact (Category.id_comp (φ.unop j)).trans (Category.comp_id (φ.unop j)).symm

/-- At a vertex the degenerate simplex is the image of the object along the constant operator. -/
theorem degenerateAt_zero (c : (MultiSimplex (n + 1))ᵒᵖ) :
    degenerateAt B y c (op ⦋0⦌) =
      (B.map (toZero c.unop).op).app (op ⦋0⦌) y := by
  refine (congrArg (fun g => (B.obj c).map g _) (Quiver.Hom.unop_inj
    (Subsingleton.elim _ (𝟙 (⦋0⦌ : SimplexCategory))) : _ = (𝟙 (op ⦋0⦌)))).trans ?_
  exact (ConcreteCategory.congr_hom ((B.obj c).map_id _) _).trans
    (congrArg (fun g : c.unop ⟶ zeroIndex (n + 1) => (B.map g.op).app (op ⦋0⦌) y)
      (hom_zeroIndex_ext _ _))

/-- **The level `(0, k)` of the slice consists of the arrows ending at its object.** -/
theorem isPullback_sliceInclusion (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback ((sliceInclusion B y).app k) (sliceToPoint (op ((zeroFirst n).obj k.unop)))
      (((NUpleSimplicialSpace.curry (n := n) B).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k)
      ((objPoint (n := n) B y).app k) := by
  let c := consMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) k
  refine (isPullback_sliceLevel (B := B) (y := y) ((zeroFirst n).obj k.unop)
    (c ≫ consShift 0 k) (fun _ => rfl) (fun j => 𝟙 (k.unop j)) fun j => ?_).of_iso
    (Iso.refl _) (B.mapIso (asIso (consShift 0 k)).op) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_
  · change 𝟙 (k.unop j) ≫ 𝟙 (k.unop j) ≫ 𝟙 (k.unop j) = 𝟙 (k.unop j)
    simp
  · refine (Category.comp_id _).trans ?_
    refine (B.map_comp (consShift 0 k).op c.op).trans ?_
    refine congrArg (B.map (consShift 0 k).op ≫ ·) (congrArg
      (fun g : consIndex 0 k ⟶ consIndex 1 k => B.map g.op) ?_)
    funext j
    induction j using Fin.cases <;> rfl
  · refine (Category.comp_id _).trans ((congrArg SSet.const ?_).trans (Category.id_comp _).symm)
    exact degenerateAt_zero B y _

/-- The source of an arrow in the slice is its projection. -/
theorem sliceInclusion_source :
    sliceInclusion B y ≫ (NUpleSimplicialSpace.curry (n := n) B).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      (curryMap (n := n) (sliceProj B y)).app (op ⦋0⦌) := by
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun σ => ?_)
  refine (act_comp B _ _ _).trans (congrArg (fun g => act B g _) (funext fun j => ?_))
  induction j using Fin.cases with
  | zero =>
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  | succ j => exact Category.id_comp (𝟙 (k.unop j))

/-- The unit of the level `(0, k)` of the slice. -/
def sliceUnit :
    (NUpleSimplicialSpace.curry (n := n) (slice B y)).obj (op ⦋0⦌) ⟶
      (Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{u}) where
  app k := sliceToPoint (op ((zeroFirst n).obj k.unop))
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The target of an arrow in the slice is its object. -/
theorem sliceInclusion_target :
    sliceInclusion B y ≫ (NUpleSimplicialSpace.curry (n := n) B).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      sliceUnit B y ≫ objPoint (n := n) B y :=
  NatTrans.ext (funext fun k => (isPullback_sliceInclusion B y k).w)

/-- The ends of the arrow of a map of slices. -/
theorem pointEval_sliceInclusion_ends :
    (pointEval B x (sliceOver B y) ≫ sliceInclusion B y) ≫
        lift
          ((NUpleSimplicialSpace.curry (n := n) B).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((NUpleSimplicialSpace.curry (n := n) B).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      mapsAlongUnit (sliceOver B x) (sliceOver B y) ≫
        lift (objPoint (n := n) B x) (objPoint (n := n) B y) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
      sliceInclusion_source, Category.assoc, CartesianMonoidalCategory.lift_fst]
    exact pointEval_w (sliceOver B y)
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
      sliceInclusion_target, Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    exact NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The arrow of a map of slices: the image of the point of the slice. -/
noncomputable def sliceArrow :
    mapsAlongLevels (sliceOver B x) (sliceOver B y) ⟶ homSpace (n := n) B x y :=
  hoPullbackFunctor.lift (a := pointEval B x (sliceOver B y) ≫ sliceInclusion B y)
    (b := mapsAlongUnit (sliceOver B x) (sliceOver B y)) (pointEval_sliceInclusion_ends B x y)

variable {B} (hB : IsInjectivelyFibrant B)

include hB

/-- The level `(0, k)` of the slice is a homotopy pullback of the ends of arrows. -/
theorem isHomotopyPullback_sliceInclusion (k : (MultiSimplex n)ᵒᵖ) :
    IsHomotopyPullback ((sliceInclusion B y).app k)
      (((curryMap (n := n) (sliceProj B y)).app (op ⦋0⦌)).app k)
      (lift (((NUpleSimplicialSpace.curry (n := n) B).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
        (((NUpleSimplicialSpace.curry (n := n) B).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k))
      (lift (𝟙 _)
        (SSet.stdSimplex.isTerminalObj₀.from _ ≫ (objPoint (n := n) B y).app k)) := by
  let B₀ := ((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋0⦌)).obj k
  let B₁ := ((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋1⦌)).obj k
  have : SSet.KanComplex B₀ := hB.kanComplex_obj _
  have : SSet.KanComplex B₁ := hB.kanComplex_obj _
  have := kanComplex_stdSimplex_zero.{u}
  have : Fibration (snd B₀ B₀) := fibration_snd _ _
  have : SSet.KanComplex (B₀ ⊗ B₀) := isFibrant_of_fibration (snd B₀ B₀)
  let pt : Δ[0] ⟶ B₀ := (objPoint (n := n) B y).app k
  have sq : IsPullback (lift (𝟙 B₀) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ pt))
      (SSet.stdSimplex.isTerminalObj₀.from B₀) (snd B₀ B₀) pt := by
    refine IsPullback.of_forall_isPullback_app fun m => (Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun a b h => congrArg Prod.fst h.1, fun p z h =>
        ⟨p.1, Prod.ext rfl (Eq.trans ?_ h.symm), SSet.stdSimplex.objEquiv.injective
          (Subsingleton.elim _ _)⟩⟩
    exact congrArg (pt.app m) (SSet.stdSimplex.objEquiv.injective
      (Subsingleton.elim _ _) : (SSet.stdSimplex.isTerminalObj₀.from B₀).app m p.1 = z)
  have hY := IsHomotopyPullback.of_isWeakEquivalence_lift sq.w
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq)
  let cv : consIndex 0 k ⟶ consIndex 1 k :=
    (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 k.unop) :
      ((⦋0⦌, k.unop) : SimplexCategory × MultiSimplex n) ⟶ (⦋1⦌, k.unop))
  have : Fibration (((NUpleSimplicialSpace.curry (n := n) B).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k) :=
    fibration_map_of_mono hB cv fun j => by
      induction j using Fin.cases with
      | zero => exact ⟨fun g g' _ => SimplexCategory.isTerminalZero.hom_ext g g'⟩
      | succ j => exact (inferInstance : Mono (𝟙 (k.unop j)))
  have hs := isPullback_sliceInclusion B y k
  have ho := IsHomotopyPullback.of_isWeakEquivalence_lift hs.w
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst hs)
  refine (IsHomotopyPullback.paste_iff hY ?_).1 ?_
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.comp_id]
      exact NatTrans.congr_app (sliceInclusion_source B y) k
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.lift_snd, ← Category.assoc]
      exact hs.w.trans (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  · rw [CartesianMonoidalCategory.lift_snd]
    exact Eq.mp (congrArg (fun t => IsHomotopyPullback ((sliceInclusion B y).app k) t _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) ho

variable (hS : IsNUpleSegal (n := n + 1) B)

include hS

/-- **The maps of slices are the arrows of the base.** -/
theorem isWeakEquivalence_sliceArrow (k : (MultiSimplex n)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((sliceArrow B x y).app k) := by
  let B₀ := ((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋0⦌)).obj k
  have : SSet.KanComplex B₀ := hB.kanComplex_obj _
  have : SSet.KanComplex (((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋1⦌)).obj k) :=
    hB.kanComplex_obj _
  have := kanComplex_stdSimplex_zero.{u}
  have : Fibration (snd B₀ B₀) := fibration_snd _ _
  have : SSet.KanComplex (B₀ ⊗ B₀) := isFibrant_of_fibration (snd B₀ B₀)
  have h₁ := isHomotopyPullback_pointEval (y := x) (E := sliceOver B y)
    (isRightFibration_sliceProj B y hB hS) hB k
  have h := (isHomotopyPullback_paste_iff (isHomotopyPullback_sliceInclusion y hB k) h₁.w).1 h₁
  have : SSet.KanComplex (((Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{u})).obj k) :=
    kanComplex_stdSimplex_zero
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

/-- The maps of slices of a fold Segal space form fold Segal spaces. -/
theorem isNFoldSegal_mapsAlongLevels_slice (hF : IsNFoldSegal (n := n + 1) B) :
    IsNFoldSegal (mapsAlongLevels (sliceOver B x) (sliceOver B y)) :=
  (isNFoldSegal_iff_of_levelwise (sliceArrow B x y)
    (kanComplex_mapsAlongLevels_obj (x := sliceOver B x)
      (isInjectiveFibration_sliceProj B y hB) hB)
    (kanComplex_homSpace_obj (fun K => hB.kanComplex_obj K) x y)
    (isWeakEquivalence_sliceArrow x y hB hS)).2 (hF.homSpace x y)

end HigherFusion.Condensation
