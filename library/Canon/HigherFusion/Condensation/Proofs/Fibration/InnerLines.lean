import Canon.HigherFusion.Condensation.Proofs.Fibration.Underlying
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Lines in the inner directions of right fibrations

Over a base whose levels with first index zero are equivalent to the objects, a right fibration is
a complete Segal space along every line in a direction other than the first as soon as the base is
and the fibres over the constant sections are, at first index zero. Exponentials and their fibre
products keep complete lines, which is how fibres of dependent products have them.

## Main results

* `HigherFusion.Condensation.isCompleteSegalSpace_direction_exponential`
* `HigherFusion.Condensation.isCompleteSegalSpace_direction_of_isPullback`
* `HigherFusion.Condensation.IsRightFibration.isCompleteSegalSpace_direction`
* `HigherFusion.Condensation.IsRightFibration.slice_lines`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace Canon.SimplicialSpace Canon.MultiSimplex

section Fibres

variable {X B : SimplicialSpace.{u}} {p : X ⟶ B}

/-- Over a base in which every string lies in the component of a constant one, relative
restriction along a map into a simplex is a trivial fibration when restriction is one in the
fibres over points meeting every component of the objects. -/
theorem rlp_relativeRestriction_of_fibres (hp : SimplicialSpace.IsDiscreteFibration p)
    (hB : B.IsDiscretelyFibrant) {K : SSet.{u}} {N : SimplexCategory}
    (c : K ⟶ SSet.stdSimplex.obj N) [Mono c]
    (hN : ∀ z : (B.obj (op N)) _⦋0⦌, ∃ (P : SimplicialSpace.{u}) (q : P ⟶ X)
      (r : P ⟶ SimplicialSpace.point) (b : SimplicialSpace.point ⟶ B), IsPullback q r p b ∧
        SSet.π₀.mk ((b.app (op N)).app (op ⦋0⦌) PUnit.unit) = SSet.π₀.mk z ∧
        P.restrictionEquivalences c) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (SimplicialSpace.relativeRestriction p c) := by
  have := hp c inferInstance
  have := hp.fibration_discretePostcomp K
  have := fibration_pullback_fst (mapSpace.precomp (discreteSpaceMap c) B)
    (SimplicialSpace.discretePostcomp p K)
  have := hB.kanComplex_mapSpace (SSet.stdSimplex.{u}.obj N)
  refine rlp_of_rlp_fibres fun x => ?_
  let hT := fun M : SSet.{u} => isTerminalMapSpace (discreteSpace M)
    SimplicialSpace.isTerminalPoint
  obtain ⟨P, q, r, b, sq, hb, hP⟩ := hN ((SimplicialSpace.evalStd N B).hom.app _
    (SSet.yonedaEquiv (x ≫ pullback.fst _ _)))
  let z : (Δ[0] : SSet.{u}) ⟶ mapSpace (discreteSpace (SSet.stdSimplex.{u}.obj N)) B :=
    (hT _).from _ ≫ SimplicialSpace.discretePostcomp b _
  obtain ⟨e⟩ : Nonempty (SSet.Edge (SSet.yonedaEquiv z)
      (SSet.yonedaEquiv (x ≫ pullback.fst _ _))) := by
    refine nonempty_edge_of_π₀_mk_eq ((mapπ₀_bijective_of_rlp (SimplicialSpace.evalStd N B).hom
      (MorphismProperty.of_isIso _ _)).1 ?_)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact hb
  obtain ⟨y, hy, hy'⟩ := exists_lift_edgeHom (pullback.fst (mapSpace.precomp (discreteSpaceMap c) B)
    (SimplicialSpace.discretePostcomp p K)) x 0 (SSet.yonedaEquiv.symm e.edge) (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      exact (congrArg SSet.yonedaEquiv.symm e.tgt_eq).trans (Equiv.symm_apply_apply _ _))
  refine rlp_fibre_congr hy (rlp_fibre_of_edge y ?_)
  obtain ⟨g, hg, hg₁, hg₂⟩ := SimplicialSpace.exists_isPullback_fibreRestriction sq c
  let x₀ := SSet.stdSimplex.δ (1 : Fin 2) ≫ y
  have hx : x₀ ≫ pullback.fst _ _ = z := by
    rw [Category.assoc, hy', SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact (congrArg SSet.yonedaEquiv.symm e.src_eq).trans (Equiv.symm_apply_apply _ z)
  let l := (SimplicialSpace.isPullback_discretePostcomp sq K).lift (x₀ ≫ pullback.snd _ _)
    ((hT K).from _) (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hx, Category.assoc,
        SimplicialSpace.discretePostcomp_precomp, ← Category.assoc]
      exact congrArg (· ≫ _) ((hT K).hom_ext _ _))
  have hl : l ≫ g = x₀ := pullback.hom_ext
    (by
      rw [Category.assoc, hg₁, hx, ← Category.assoc]
      exact congrArg (· ≫ _) ((hT _).hom_ext _ _))
    (by rw [Category.assoc, hg₂, IsPullback.lift_fst])
  refine rlp_fibre_congr hl (MorphismProperty.of_isPullback (IsPullback.of_right
    (h₁₁ := hg.lift (pullback.fst (SimplicialSpace.relativeRestriction p c) (l ≫ g))
      (pullback.snd _ _ ≫ l) (pullback.condition.trans (Category.assoc _ _ _).symm))
    (by rw [IsPullback.lift_fst]; exact IsPullback.of_hasPullback _ _)
    (IsPullback.lift_snd _ _ _ _) hg) hP)

/-- Over a complete base with every level equivalent to its objects, a discrete fibration is a
complete Segal space when its fibres over points meeting every component of the objects are. -/
theorem isCompleteSegalSpace_of_fibres_constant (hp : SimplicialSpace.IsDiscreteFibration p)
    (hB : B.IsDiscretelyFibrant) (cB : B.IsCompleteSegalSpace)
    (hBc : ∀ a, IsWeakEquivalence (B.map (SimplexCategory.const a ⦋0⦌ 0).op))
    (h : ∀ w : (B _⦋0⦌) _⦋0⦌, ∃ (P : SimplicialSpace.{u}) (q : P ⟶ X)
      (r : P ⟶ SimplicialSpace.point) (b : SimplicialSpace.point ⟶ B), IsPullback q r p b ∧
        SSet.π₀.mk (SimplicialSpace.pointVertex b) = SSet.π₀.mk w ∧ P.IsCompleteSegalSpace) :
    X.IsCompleteSegalSpace := by
  have hX := hp.isDiscretelyFibrant hB
  have hK : ∀ a, SSet.KanComplex (X.obj a) := fun a => by
    have := hX.kanComplex_mapSpace (SSet.stdSimplex.{u}.obj a.unop)
    exact isFibrant_of_fibration (SimplicialSpace.evalStd a.unop X).inv
  refine hp.isCompleteSegalSpace_of_fibres hB ⟨hK, fun m l =>
    (hX.isHomotopyPullback_iff hK m l).2 ?_⟩ cB h
  obtain ⟨e⟩ := SimplicialSpace.nonempty_arrowIso_spineMap X m l
  refine (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1 ?_
  let c := (pairShape (frontIncl m l) (backIncl m l)).ι
  refine (SimplicialSpace.restrictionEquivalences_iff_rlp_relativeRestriction hp hB c
    (restrictionEquivalences_of_innerAnodyne hB cB.toIsSegalSpace (innerAnodyne_spine m l))).2 ?_
  refine rlp_relativeRestriction_of_fibres hp hB c fun z => ?_
  obtain ⟨w', hw⟩ := (hBc ⦋m + l⦌).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨w, rfl⟩ := w'.mk_surjective
  obtain ⟨P, q, r, b, sq, hb, cP⟩ := h w
  refine ⟨P, q, r, b, sq, ?_, restrictionEquivalences_of_innerAnodyne
    ((hp.of_isPullback sq).isDiscretelyFibrant SimplicialSpace.isDiscretelyFibrant_point)
    cP.toIsSegalSpace (innerAnodyne_spine m l)⟩
  rw [← hw, ← hb, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (b.naturality (SimplexCategory.const ⦋m + l⦌ ⦋0⦌ 0).op) (op ⦋0⦌))
    PUnit.unit)

end Fibres

variable {n : ℕ}

/-- The exponential of an injectively fibrant diagram with complete lines in a direction has
complete lines there. -/
theorem isCompleteSegalSpace_direction_exponential {Z : MultiSimplicialSpace.{u} n} {i : Fin n}
    (hZ : IsInjectivelyFibrant Z) (h : ∀ k, (Z.direction i k).IsCompleteSegalSpace)
    (W : MultiSimplicialSpace.{u} n) (k : MultiSimplex n) :
    (MultiSimplicialSpace.direction (diagramExp W Z) i k).IsCompleteSegalSpace := by
  have hd := fun l => isDiscretelyFibrant_direction hZ i l
  have hE := isDiscretelyFibrant_direction (isInjectivelyFibrant_diagramExp W hZ) i k
  have hK : ∀ a, SSet.KanComplex ((MultiSimplicialSpace.direction (diagramExp W Z) i k).obj a) :=
    fun a => (isInjectivelyFibrant_diagramExp W hZ).kanComplex_obj _
  refine (hE.isCompleteSegalSpace_iff ⟨hK, fun m l => (hE.isHomotopyPullback_iff hK m l).2 ?_⟩).2
    (restrictionEquivalences_direction_diagramExp i hZ _
      (fun j => (hd j).restrictionEquivalences_vertex_tensor (h j) _) W k)
  obtain ⟨e⟩ := SimplicialSpace.nonempty_arrowIso_spineMap
    (MultiSimplicialSpace.direction (diagramExp W Z) i k) m l
  refine (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1 ?_
  exact restrictionEquivalences_direction_diagramExp i hZ _ (fun j =>
    restrictionEquivalences_of_innerAnodyne (hd j) (h j).toIsSegalSpace
      ((innerAnodyne_spine m l).whiskerLeft _)) W k

/-- A fibre product along an injective fibration has complete lines where the corners do. -/
theorem isCompleteSegalSpace_direction_of_isPullback {P A B C : MultiSimplicialSpace.{u} n}
    {p₁ : P ⟶ A} {p₂ : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (sq : IsPullback p₁ p₂ f g)
    (hf : IsInjectiveFibration f) (hB : IsInjectivelyFibrant B) (hC : IsInjectivelyFibrant C)
    {i : Fin n} {k : MultiSimplex n} (cA : (A.direction i k).IsCompleteSegalSpace)
    (cB : (B.direction i k).IsCompleteSegalSpace) (cC : (C.direction i k).IsCompleteSegalSpace) :
    (P.direction i k).IsCompleteSegalSpace :=
  SimplicialSpace.IsCompleteSegalSpace.of_isPullback
    (sq.map ((Functor.whiskeringLeft _ _ _).obj (directionFunctor i k).op))
    (.of_isInjectiveFibration (isInjectiveFibration_direction hf i k))
    (isDiscretelyFibrant_direction hB i k) (isDiscretelyFibrant_direction hC i k) cA cB cC

/-- The diagram constant at the point. -/
abbrev pointDiagram (n : ℕ) : MultiSimplicialSpace.{u} n :=
  (Functor.const _).obj Δ[0]

/-- The constant section at an object. -/
def constSection {T : MultiSimplicialSpace.{u} n}
    (y : (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌) : pointDiagram n ⟶ T where
  app c := SSet.yonedaEquiv.symm
    ((T.map (toZero c.unop).op).app (op ⦋0⦌) y)
  naturality c c' f := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    refine (congrArg SSet.yonedaEquiv (Category.id_comp _)).trans ?_
    rw [Equiv.apply_symm_apply, show toZero c'.unop = f.unop ≫ toZero c.unop from
      funext fun _ => Subsingleton.elim _ _, op_comp, T.map_comp]
    rfl)

/-- The constant point is injectively fibrant. -/
theorem isInjectivelyFibrant_pointDiagram : IsInjectivelyFibrant (pointDiagram.{u} n) :=
  fun _ _ _ _ _ _ => ⟨
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ },
    NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- The lines of the constant point are complete Segal spaces. -/
theorem isCompleteSegalSpace_direction_pointDiagram (i : Fin n) (k : MultiSimplex n) :
    ((pointDiagram.{u} n).direction i k).IsCompleteSegalSpace :=
  (isCompleteSegalSpace_const (Δ[0] : SSet.{u}) kanComplex_point).of_levelwise
    (F := (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl :
      (Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u}) ≅
        (pointDiagram.{u} n).direction i k).hom)
    (fun _ => IsWeakEquivalence.id _) fun _ => kanComplex_point

namespace IsRightFibration

variable {R T : MultiSimplicialSpace.{u} (n + 1)} {p : R ⟶ T}

/-- At first index zero, a right fibration has complete lines in a direction when its fibres over
constant sections do. -/
theorem isCompleteSegalSpace_direction_zero (hp : IsInjectiveFibration p)
    (hT : IsInjectivelyFibrant T) {i : Fin n} {k : MultiSimplex (n + 1)} (hk : k 0 = ⦋0⦌)
    (hTl : (T.direction i.succ k).IsCompleteSegalSpace)
    (hT₀ : ∀ l : MultiSimplex (n + 1), l 0 = ⦋0⦌ → IsWeakEquivalence (T.map (toZero l).op))
    (h : ∀ y, ((pullback p (constSection y)).direction i.succ k).IsCompleteSegalSpace) :
    (R.direction i.succ k).IsCompleteSegalSpace := by
  let L := directionFunctor i.succ k
  have hL : ∀ a, L.obj a 0 = ⦋0⦌ := fun a =>
    (directionFunctor_obj_of_ne (Fin.succ_ne_zero i).symm a).trans hk
  refine isCompleteSegalSpace_of_fibres_constant
    (p := Functor.whiskerLeft L.op p)
    (.of_isInjectiveFibration (isInjectiveFibration_direction hp _ _))
    (isDiscretelyFibrant_direction hT _ _) hTl (fun a => ?_) fun w => ?_
  · refine (IsWeakEquivalence.comp_iff_right (hT₀ _ (hL ⦋0⦌))).1 ?_
    change IsWeakEquivalence (T.map (toZero (L.obj ⦋0⦌)).op ≫
      T.map (L.map (SimplexCategory.const a ⦋0⦌ 0)).op)
    rw [← T.map_comp, ← op_comp,
      show L.map (SimplexCategory.const a ⦋0⦌ 0) ≫ toZero (L.obj ⦋0⦌) = toZero (L.obj a) from
        funext fun _ => Subsingleton.elim _ _]
    exact hT₀ _ (hL a)
  · obtain ⟨y', hy⟩ := (hT₀ _ (hL ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk w)
    obtain ⟨y, rfl⟩ := y'.mk_surjective
    let O : SimplicialSpace.{u} := (pointDiagram.{u} (n + 1)).direction i.succ k
    have hO : IsTerminal O := IsTerminal.ofUniqueHom
      (fun S => { app := fun a => SSet.stdSimplex.isTerminalObj₀.from _
                  naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ })
      fun _ _ => NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    let e : SimplicialSpace.point ≅ O := SimplicialSpace.isTerminalPoint.uniqueUpToIso hO
    have sq := (IsPullback.of_hasPullback p (constSection y)).map
      ((Functor.whiskeringLeft _ _ _).obj L.op)
    refine ⟨_, _, _, e.hom ≫ Functor.whiskerLeft L.op (constSection y),
      sq.of_iso (e₁ := Iso.refl _) (e₂ := Iso.refl _) (e₃ := e.symm) (e₄ := Iso.refl _)
        (fst' := Functor.whiskerLeft L.op (pullback.fst p (constSection y)))
        (snd' := Functor.whiskerLeft L.op (pullback.snd p (constSection y)) ≫ e.inv)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Iso.inv_hom_id_assoc e _).symm), ?_, h y⟩
    rw [← hy, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk ?_
    change ((constSection y).app (op (L.obj ⦋0⦌))).app (op ⦋0⦌)
      (((e.hom.app (op ⦋0⦌)).app (op ⦋0⦌)) PUnit.unit) = _
    have : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) := SSet.stdSimplex.objEquiv.subsingleton
    rw [Subsingleton.elim (α := (Δ[0] : SSet.{u}) _⦋0⦌)
      ((e.hom.app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))]
    exact SSet.yonedaEquiv.apply_symm_apply _

/-- Over a base with complete lines, a right fibration has complete lines in the inner directions
when its fibres over constant sections have them at first index zero. -/
theorem isCompleteSegalSpace_direction (hp : IsRightFibration p) (hT : IsInjectivelyFibrant T)
    (i : Fin n) (hTl : ∀ k, (T.direction i.succ k).IsCompleteSegalSpace)
    (hT₀ : ∀ l : MultiSimplex (n + 1), l 0 = ⦋0⦌ → IsWeakEquivalence (T.map (toZero l).op))
    (h : ∀ y k, k 0 = ⦋0⦌ →
      ((pullback p (constSection y)).direction i.succ k).IsCompleteSegalSpace)
    (a : SimplexCategory) (v : MultiSimplex n) :
    ((R.slice.obj (op a)).direction i v).IsCompleteSegalSpace := by
  have hR : IsInjectivelyFibrant R := hp.isInjectiveFibration.isInjectivelyFibrant hT
  have hc : ∀ {X : MultiSimplicialSpace.{u} (n + 1)}, IsInjectivelyFibrant X → ∀ b,
      (X.direction i.succ ((MultiSimplex.consFunctor b).obj v)).IsCompleteSegalSpace →
        ((X.slice.obj (op b)).direction i v).IsCompleteSegalSpace := fun {X} hX b hl =>
    hl.of_levelwise (F := (sliceDirectionIso X b i v).inv)
      (fun x => IsWeakEquivalence.of_isIso ((sliceDirectionIso X b i v).inv.app x))
      fun _ => hX.kanComplex_obj _
  have hf := isInjectiveFibration_sliceMap hp.isInjectiveFibration ⦋0⦌
  have sq := IsPullback.of_hasPullback (sliceMap p ⦋0⦌) (lastSlice T a)
  have hP := isCompleteSegalSpace_direction_of_isPullback sq hf (isInjectivelyFibrant_slice hT a)
    (isInjectivelyFibrant_slice hT ⦋0⦌)
    (hc hR ⦋0⦌ (isCompleteSegalSpace_direction_zero hp.isInjectiveFibration hT rfl (hTl _) hT₀
      fun y => h y _ rfl))
    (hc hT a (hTl _)) (hc hT ⦋0⦌ (hTl _))
  exact hP.of_levelwise_target
    (F := Functor.whiskerLeft (directionFunctor i v).op (sliceComparison p a))
    (fun _ => hp.isLevelwiseWeakEquivalence_sliceComparison _ a _)
    fun _ => (isInjectivelyFibrant_slice hR a).kanComplex_obj _

/-- The hypotheses on values at first indices in `exists_underlying`. -/
theorem slice_lines (hp : IsRightFibration p) (hT : IsInjectivelyFibrant T)
    (hTl : ∀ (i : Fin n) k, (T.direction i.succ k).IsCompleteSegalSpace)
    (hT₀ : ∀ l : MultiSimplex (n + 1), l 0 = ⦋0⦌ → IsWeakEquivalence (T.map (toZero l).op))
    (h : ∀ (i : Fin n) y k, k 0 = ⦋0⦌ →
      ((pullback p (constSection y)).direction i.succ k).IsCompleteSegalSpace)
    (a : SimplexCategory) :
    (R.slice.obj (op a)).IsNUpleSegalSpace ∧
      ∀ (i : Fin n) k, ((R.slice.obj (op a)).direction i k).IsCompleteSegalSpace :=
  have hl := fun i => hp.isCompleteSegalSpace_direction hT i (hTl i) hT₀ (h i) a
  ⟨⟨fun _ => (isInjectivelyFibrant_slice
      (hp.isInjectiveFibration.isInjectivelyFibrant hT) a).kanComplex_obj _,
    fun i k => (hl i k).toIsSegalSpace⟩, hl⟩

end IsRightFibration

end HigherFusion.Condensation
