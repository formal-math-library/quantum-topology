import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.Bridge.Proofs.HigherCat.Loops.Cast
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.HigherCat.NFoldLooping
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.UnderlyingHom
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SourceTarget

/-!
# Loops of the underlying fold Segal space

Replacing an (n+1)-uple Segal space by its underlying (n+1)-fold Segal space does not change the
n-fold loops in the first n directions.  For a space whose arrows have their ends in a Kan
fibration, the space of arrows of the underlying fold Segal space at an object is the underlying
fold Segal space of the strict arrows, compatibly with the projections.  Every space is levelwise
equivalent to such a one, and the loops at joined base objects are equivalent, so the claim follows
by induction on the number of loopings.

## Main results

* `HigherBord.isWeakEquivalence_nFoldLoopGammaMap_underlyingSegalCounit`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace Checks.MoritaMapping

noncomputable section

namespace HigherBord

variable {n k : ℕ}

/-- A map induces levelwise weak equivalences of iterated loopings at all base objects. -/
def IsLoopEquivalence (k : ℕ) {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) : Prop :=
  ∀ (x : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ),
    IsWeakEquivalence ((iteratedLoopingMap k f (rfl : objMap f x = _)).app K)

/-- The equivalences of loopings, with the images of the base objects given names. -/
theorem IsLoopEquivalence.app {X Y : NUpleSimplicialSpace.{u} (n + k)} {f : X ⟶ Y}
    (h : IsLoopEquivalence k f) {x : X.Obj} {y : Y.Obj} (hx : objMap f x = y)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((iteratedLoopingMap k f hx).app K) := by
  subst hx
  exact h x K

/-- The equivalences of loopings, from those of the spaces of arrows. -/
theorem isWeakEquivalence_iteratedLoopingMap_succ {X Y : NUpleSimplicialSpace.{u} (n + k + 1)}
    {f : X ⟶ Y} {x : X.Obj} {y : Y.Obj} (hx : objMap f x = y)
    (h : IsLoopEquivalence k (homSpaceMapOfEq f hx hx)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((iteratedLoopingMap (n := n) (k + 1) f (rfl : objMap f x = _)).app K) := by
  subst hx
  exact h.app (objMap_homSpaceMapOfEq_idHom f rfl) K

section Invariance

variable {X Y X' Y' : NUpleSimplicialSpace.{u} (n + k)} {f : X ⟶ Y} {f' : X' ⟶ Y'}

/-- Two maps joined by levelwise weak equivalences induce equivalences of loopings at corresponding
base objects together. -/
theorem isWeakEquivalence_iteratedLoopingMap_iff (a : X ⟶ X') (b : Y ⟶ Y') (w : a ≫ f' = f ≫ b)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (kX' : ∀ M, SSet.KanComplex (X'.obj M)) (kY' : ∀ M, SSet.KanComplex (Y'.obj M))
    (ha : ∀ M, IsWeakEquivalence (a.app M)) (hb : ∀ M, IsWeakEquivalence (b.app M))
    {x : X.Obj} {x' : X'.Obj} (hx : objMap a x = x') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((iteratedLoopingMap k f (rfl : objMap f x = _)).app K) ↔
      IsWeakEquivalence ((iteratedLoopingMap k f' (rfl : objMap f' x' = _)).app K) := by
  subst hx
  have hy : objMap b (objMap f x) = objMap f' (objMap a x) :=
    (congrArg (fun t => objMap t x) w).symm
  have e := (iteratedLoopingMap_comp k a f' (x := x) rfl rfl rfl).symm.trans
    ((iteratedLoopingMap_congr k w rfl hy).trans (iteratedLoopingMap_comp k f b rfl hy hy))
  have e' := congrArg (fun t => NatTrans.app t K) e
  have hA := isWeakEquivalence_iteratedLoopingMap_app k a (x := x) rfl kX kX' ha K
  have hB := isWeakEquivalence_iteratedLoopingMap_app k b hy kY kY' hb K
  constructor
  · intro h
    refine IsWeakEquivalence.of_comp_left hA ?_
    exact (congrArg IsWeakEquivalence e').mpr (h.comp hB)
  · intro h
    refine IsWeakEquivalence.of_comp_right hB ?_
    exact (congrArg IsWeakEquivalence e').mp (hA.comp h)

/-- Whether a map induces equivalences of loopings at an object depends only on its component. -/
theorem isWeakEquivalence_iteratedLoopingMap_of_π₀_eq (f : X ⟶ Y)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    {x x' : X.Obj} (hx : SSet.π₀.mk x = SSet.π₀.mk x') (K : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsWeakEquivalence ((iteratedLoopingMap k f (rfl : objMap f x = _)).app K)) :
    IsWeakEquivalence ((iteratedLoopingMap k f (rfl : objMap f x' = _)).app K) := by
  have := kX (op (zeroIndex (n + k)))
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge x x').2 (nonempty_edge_of_π₀_mk_eq _ hx)
  have hc : ∀ z : X.Obj,
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        z := fun z => by
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change (X.obj (op (zeroIndex (n + k)))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [hid]
    simp
  let ev (Z : NUpleSimplicialSpace.{u} (n + k)) (i : Fin 2) : Z ⋙ ihom Δ[1] ⟶ Z :=
    { app := fun M => pathSpace.ev (Z.obj M) i
      naturality := fun _ _ φ => pathSpace.map_ev (Z.map φ) i }
  have kP : ∀ Z : NUpleSimplicialSpace.{u} (n + k), (∀ M, SSet.KanComplex (Z.obj M)) →
      ∀ M, SSet.KanComplex ((Z ⋙ ihom Δ[1]).obj M) := fun Z kZ M =>
    have := kZ M
    kanComplex_pathSpace (Z.obj M)
  have key := fun (i : Fin 2) (x₀ : X.Obj) (γ : NUpleSimplicialSpace.Obj (X ⋙ ihom Δ[1]))
      (hγ : objMap (ev X i) γ = x₀) =>
    isWeakEquivalence_iteratedLoopingMap_iff (f := Functor.whiskerRight f (ihom Δ[1])) (f' := f)
      (ev X i) (ev Y i) (NatTrans.ext (funext fun M => (pathSpace.map_ev (f.app M) i).symm))
      (kP X kX) (kP Y kY) kX kY (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) i)
      (fun M => isWeakEquivalence_pathSpace_ev (Y.obj M) i) hγ K
  let γ : NUpleSimplicialSpace.Obj (X ⋙ ihom Δ[1]) :=
    c.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine (key 1 x' γ ?_).1 ((key 0 x γ ?_).2 h)
  · exact (congrArg (fun φ : Δ[0] ⟶ X.obj (op (zeroIndex (n + k))) =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₁).trans (hc x')
  · exact (congrArg (fun φ : Δ[0] ⟶ X.obj (op (zeroIndex (n + k))) =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₀).trans (hc x)

/-- A map joined by levelwise weak equivalences to one that induces equivalences of loopings induces
such equivalences. -/
theorem IsLoopEquivalence.of_square (h : IsLoopEquivalence k f) (a : X ⟶ X') (b : Y ⟶ Y')
    (w : a ≫ f' = f ≫ b)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (kX' : ∀ M, SSet.KanComplex (X'.obj M)) (kY' : ∀ M, SSet.KanComplex (Y'.obj M))
    (ha : ∀ M, IsWeakEquivalence (a.app M)) (hb : ∀ M, IsWeakEquivalence (b.app M)) :
    IsLoopEquivalence k f' := fun x' K => by
  obtain ⟨c, hc⟩ := (ha (op (zeroIndex (n + k)))).bijective_mapπ₀.2 (SSet.π₀.mk x')
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact isWeakEquivalence_iteratedLoopingMap_of_π₀_eq f' kX' kY'
    ((SSet.mapπ₀_mk _ _).symm.trans hc) K
    ((isWeakEquivalence_iteratedLoopingMap_iff a b w kX kY kX' kY' ha hb rfl K).1 (h x K))

end Invariance

/-- In an injectively fibrant space the two ends of the arrows form a Kan fibration. -/
theorem fibration_endsAt_of_isInjectivelyFibrant {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : Canon.IsInjectivelyFibrant X) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Fibration (endsAt X.curry k) := by
  have e₀ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
  have e₁ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have h := Canon.MultiSimplicialSpace.fibration_source_target hX k.unop
  rw [Canon.MultiSimplicialSpace.sourceMap, Canon.MultiSimplicialSpace.targetMap, e₀, e₁] at h
  -- the two ways of prefixing an index agree
  let c (a : SimplexCategory) :
      (consFunctor n).obj (a, k.unop) ≅ (Canon.MultiSimplex.cons n).obj (a, k.unop) :=
    { hom := Fin.cases (𝟙 a) fun j => 𝟙 (k.unop j)
      inv := Fin.cases (𝟙 a) fun j => 𝟙 (k.unop j)
      hom_inv_id := funext (Fin.cases (Category.comp_id (𝟙 a))
        fun j => Category.comp_id (𝟙 (k.unop j)))
      inv_hom_id := funext (Fin.cases (Category.comp_id (𝟙 a))
        fun j => Category.comp_id (𝟙 (k.unop j))) }
  let i (a : SimplexCategory) : X.obj (op ((Canon.MultiSimplex.cons n).obj (a, k.unop))) ≅
      X.obj (op ((consFunctor n).obj (a, k.unop))) :=
    X.mapIso (c a).op
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  refine (J.rlp.arrow_mk_iso_iff (Arrow.isoMk (i ⦋1⦌) (i ⦋0⦌ ⊗ᵢ i ⦋0⦌) ?_)).1 h
  have key : ∀ v : Fin 2, (i ⦋1⦌).hom ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k =
      ((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k ≫
        (i ⦋0⦌).hom := fun v =>
    (X.map_comp _ _).symm.trans ((congrArg (fun t => X.map (Quiver.Hom.op t))
      (funext (Fin.cases ((Category.comp_id (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).trans
        (Category.id_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).symm) fun j =>
        (Category.comp_id (𝟙 (k.unop j))).trans
          (Category.id_comp (𝟙 (k.unop j))).symm))).trans (X.map_comp _ _))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ((key 0).trans (by
      rw [Category.assoc]
      erw [tensorHom_fst, lift_fst_assoc]
      rfl)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ((key 1).trans (by
      rw [Category.assoc]
      erw [tensorHom_snd, lift_snd_assoc]
      rfl)))

/-- The arrows with given ends in the step are those with the images of these ends, compatibly with
the projection. -/
theorem exists_isPullback_restrictObjects_ι {S : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    {F : NUpleSimplicialSpace.{u} n} {e : F ⟶ S _⦋1⦌} {p : pointLevels.{u} n ⟶ S _⦋0⦌}
    (h : IsPullback e (toTerminal F) (endsMap S) (lift p p))
    {c : pointLevels.{u} n ⟶ ((restrictObjects n).obj S) _⦋0⦌}
    (hc : c ≫ ((restrictObjectsι n).app S).app (op ⦋0⦌) = p) :
    ∃ ε : F ⟶ ((restrictObjects n).obj S) _⦋1⦌,
      ε ≫ ((restrictObjectsι n).app S).app (op ⦋1⦌) = e ∧
      IsPullback ε (toTerminal F) (endsMap ((restrictObjects n).obj S)) (lift c c) := by
  have sq : IsPullback (((restrictObjectsι n).app S).app (op ⦋1⦌))
      (endsMap ((restrictObjects n).obj S)) (endsMap S)
      (((restrictObjectsι n).app S).app (op ⦋0⦌) ⊗ₘ ((restrictObjectsι n).app S).app (op ⦋0⦌)) :=
    .of_forall_isPullback_app fun k => isPullback_restrictObjects_ends S k
  have hp : lift c c ≫ (((restrictObjectsι n).app S).app (op ⦋0⦌) ⊗ₘ
      ((restrictObjectsι n).app S).app (op ⦋0⦌)) = lift p p := by
    rw [lift_map, hc]
  refine ⟨sq.lift e (toTerminal F ≫ lift c c) (by rw [Category.assoc, hp, h.w]),
    sq.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
  rw [sq.lift_fst, hp]
  exact h

/-- A homotopy pullback over the ends of the arrows moves along an isomorphism of simplicial
objects. -/
theorem isHomotopyPullback_ends_of_iso {V W : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (E : W ≅ V) {T : NUpleSimplicialSpace.{u} n} {t : T ⟶ V _⦋1⦌}
    {p : pointLevels.{u} n ⟶ V _⦋0⦌} {q : pointLevels.{u} n ⟶ W _⦋0⦌}
    (hp : p ≫ E.inv.app (op ⦋0⦌) = q) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsHomotopyPullback (t.app k) ((toTerminal T).app k) (endsAt V k)
      (lift (p.app k) (p.app k))) :
    IsHomotopyPullback ((t ≫ E.inv.app (op ⦋1⦌)).app k) ((toTerminal T).app k)
      (endsAt W k) (lift (q.app k) (q.app k)) := by
  let i := (E.inv.app (op ⦋0⦌)).app k
  have hv : ∀ v : Fin 2, vertexAt V (op ⦋1⦌) k v ≫ i =
      (E.inv.app (op ⦋1⦌)).app k ≫ vertexAt W (op ⦋1⦌) k v := fun v =>
    congrArg (fun t => t.app k) (E.inv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)
  have hf : endsAt V k ≫ (i ⊗ₘ i) = (E.inv.app (op ⦋1⦌)).app k ≫ endsAt W k := by
    rw [lift_map, comp_lift, hv, hv]
  have hg : lift (p.app k) (p.app k) ≫ (i ⊗ₘ i) = lift (q.app k) (q.app k) := by
    rw [lift_map, ← hp]
    rfl
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_of_isIso ((E.inv.app (op ⦋1⦌)).app k)) (isWeakEquivalence_id _)
    (isWeakEquivalence_of_isIso (i ⊗ₘ i)) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm) hf
    (hg.trans (Category.id_comp _).symm) h.w ?_).1 h
  refine (Category.assoc _ _ _).trans ?_
  rw [← hf, ← hg, ← Category.assoc, h.w, Category.assoc]

/-- Let the levels of `U` in the first direction be the underlying fold Segal spaces of those of the
step for `Y`, compatibly with a map `f : U ⟶ Y`, and let the ends of the arrows of `Y` form a Kan
fibration.  Then, after moving the object, the map of spaces of arrows induced by `f` is the
projection of an underlying fold Segal space, up to levelwise weak equivalence. -/
theorem exists_homSpace_square {U Y : NUpleSimplicialSpace.{u} (n + 1)} {f : U ⟶ Y}
    (kU : ∀ k, SSet.KanComplex (U.obj k)) (kY : ∀ k, SSet.KanComplex (Y.obj k))
    (h : ∃ E : (splitFirst n).obj U ≅ (restrictObjects n).obj ((splitFirst n).obj Y) ⋙
        underlyingSegal n, (splitFirst n).map f = E.hom ≫ Functor.whiskerLeft _
          (underlyingSegalCounit n) ≫ (restrictObjectsι n).app ((splitFirst n).obj Y))
    (hY : ∀ k, Fibration (endsAt Y.curry k)) (s : U.Obj) :
    ∃ (s' : U.Obj) (hs : objMap f s' = objMap f s) (F : NUpleSimplicialSpace.{u} n)
      (φ : (underlyingSegal n).obj F ⟶ U.homSpace s' s')
      (ψ : F ⟶ Y.homSpace (objMap f s) (objMap f s)),
      φ ≫ homSpaceMapOfEq f hs hs = (underlyingSegalCounit n).app F ≫ ψ ∧
        (∀ k, SSet.KanComplex (F.obj k)) ∧ (∀ k, IsWeakEquivalence (φ.app k)) ∧
        ∀ k, IsWeakEquivalence (ψ.app k) := by
  obtain ⟨E, hE⟩ : ∃ E : U.curry ≅ (restrictObjects n).obj Y.curry ⋙ underlyingSegal n,
      ∀ i, (curryMap f).app i = E.hom.app i ≫ (underlyingSegalCounit n).app _ ≫
        ((restrictObjectsι n).app Y.curry).app i := by
    obtain ⟨E, hE⟩ := h
    exact ⟨E, fun i => congrArg (fun t => NatTrans.app t i) hE⟩
  let R := (restrictObjects n).obj Y.curry
  let y := objMap f s
  let F : NUpleSimplicialSpace.{u} n :=
    pullback (endsMap Y.curry) (lift (Y.objPoint y) (Y.objPoint y))
  let e : F ⟶ Y.curry _⦋1⦌ := pullback.fst _ _
  have he : IsPullback e (toTerminal F) (endsMap Y.curry)
      (lift (Y.objPoint y) (Y.objPoint y)) := by
    have := IsPullback.of_hasPullback (endsMap Y.curry) (lift (Y.objPoint y) (Y.objPoint y))
    rwa [hom_const_point_ext (pullback.snd _ _) (toTerminal F)] at this
  -- the object as a point of the step
  let c : pointLevels.{u} n ⟶ R _⦋0⦌ :=
    U.objPoint s ≫ E.hom.app (op ⦋0⦌) ≫ (underlyingSegalCounit n).app (R _⦋0⦌)
  have hc : c ≫ ((restrictObjectsι n).app Y.curry).app (op ⦋0⦌) = Y.objPoint y := by
    rw [← objPoint_comp_curryMap, hE]
    simp only [c, Category.assoc]
    rfl
  obtain ⟨ε, hεe, hε⟩ := exists_isPullback_restrictObjects_ι he hc
  have hR : ∀ k, Fibration (endsAt R k) := fun k =>
    have := hY k
    fibration_of_isPullback (isPullback_restrictObjects_ends Y.curry k)
  have kR : ∀ i k, SSet.KanComplex ((R.obj i).obj k) := kanComplex_restrictObjects_obj_obj _
    fun i k => kY (op ((consFunctor n).obj (i.unop, k.unop)))
  obtain ⟨s', hs'⟩ := objPoint_surjective U (segalPoint c ≫ E.inv.app (op ⦋0⦌))
  have hs : objMap f s' = objMap f s := objPoint_injective Y (by
    rw [← objPoint_comp_curryMap, hs', hE, Category.assoc, Iso.inv_hom_id_app_assoc, ← hc]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (segalPoint_comp_counit c)))
  have hU := fun k => isHomotopyPullback_ends_of_iso E hs'.symm k
    (isHomotopyPullback_underlyingSegal_ends kR hR hε k)
  have wU : ((underlyingSegal n).map ε ≫ E.inv.app (op ⦋1⦌)) ≫ endsMap U.curry =
      toTerminal _ ≫ lift (U.objPoint s') (U.objPoint s') :=
    NatTrans.ext (funext fun k => (hU k).w)
  have kU' : ∀ i k, SSet.KanComplex ((U.curry.obj i).obj k) := fun i k =>
    kU (op ((consFunctor n).obj (i.unop, k.unop)))
  refine ⟨s', hs, F, hoPullbackFunctor.lift wU, hoPullbackFunctor.lift he.w, ?_, fun k => ?_,
    fun k => ?_, fun k => ?_⟩
  · refine hoPullbackFunctor.lift_comp_map wU _ _ _ _ _ _ he.w ?_ (hom_const_point_ext _ _)
    rw [hE, Category.assoc, Iso.inv_hom_id_app_assoc, ← hεe]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((underlyingSegalCounit n).naturality ε)).trans (Category.assoc _ _ _))
  · have : Fibration ((endsMap Y.curry).app k) := hY k
    have : Fibration ((toTerminal F).app k) := fibration_of_isPullback (he.app k)
    have : SSet.KanComplex ((pointLevels.{u} n).obj k) := kanComplex_stdSimplex_zero
    exact isFibrant_of_fibration ((toTerminal F).app k)
  · have : SSet.KanComplex ((pointLevels.{u} n).obj k) := kanComplex_stdSimplex_zero
    have := kanComplex_tensor ((U.curry _⦋0⦌).obj k) ((U.curry _⦋0⦌).obj k)
    exact (hU k).isWeakEquivalence_lift
  · have : Fibration ((endsMap Y.curry).app k) := hY k
    exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (he.app k)

/-- The projection from the underlying fold Segal space, split in the first direction, when another
direction remains. -/
theorem exists_iso_splitFirst_counit : ∀ {n : ℕ} (_ : 0 < n)
    (Y : NUpleSimplicialSpace.{u} (n + 1)),
    ∃ E : (splitFirst n).obj ((underlyingSegal (n + 1)).obj Y) ≅
      (restrictObjects n).obj ((splitFirst n).obj Y) ⋙ underlyingSegal n,
      (splitFirst n).map ((underlyingSegalCounit (n + 1)).app Y) = E.hom ≫ Functor.whiskerLeft _
        (underlyingSegalCounit n) ≫ (restrictObjectsι n).app ((splitFirst n).obj Y)
  | 0, h, _ => absurd h (lt_irrefl 0)
  | n + 1, _, Y => exists_iso_splitFirst_map_underlyingSegalCounit n Y

/-- The underlying fold Segal space has the same loops in all directions but the last. -/
theorem isLoopEquivalence_underlyingSegalCounit : ∀ (k : ℕ) (Y : NUpleSimplicialSpace.{u} (1 + k)),
    (∀ K, SSet.KanComplex (Y.obj K)) →
      IsLoopEquivalence k ((underlyingSegalCounit (1 + k)).app Y)
  | 0, _, _ => fun _ _ => isWeakEquivalence_id _
  | k + 1, Y, kY => by
    obtain ⟨Z, η, -, hZ, hη⟩ := Canon.InjectiveReplacement.exists_replacement (Y := Y) kY
    have hη' : ∀ K, IsWeakEquivalence (η.app K) := fun K => (isWeakEquivalence_iff _).1 (hη K)
    have kZ : ∀ K, SSet.KanComplex (Z.obj K) := hZ.kanComplex_obj
    have kU := kanComplex_underlyingSegal_obj (1 + k + 1) Z kZ
    have key : IsLoopEquivalence (k + 1) ((underlyingSegalCounit (1 + k + 1)).app Z) := by
      intro s K
      obtain ⟨s', hs, F, φ, ψ, w, kF, hφ, hψ⟩ := exists_homSpace_square kU kZ
        (exists_iso_splitFirst_counit (n := 1 + k) (by omega) Z)
        (fibration_endsAt_of_isInjectivelyFibrant hZ) s
      have hπ : SSet.π₀.mk s' = SSet.π₀.mk s :=
        (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex
          (1 + k + 1) Z kZ).bijective_mapπ₀.1
          ((SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk hs).trans (SSet.mapπ₀_mk _ _).symm))
      refine isWeakEquivalence_iteratedLoopingMap_of_π₀_eq (n := 1) (k := k + 1) _ kU kZ hπ K ?_
      have hl := (isLoopEquivalence_underlyingSegalCounit k F kF).of_square φ ψ w
        (kanComplex_underlyingSegal_obj _ F kF) kF (kanComplex_homSpace_obj kU s' s')
        (kanComplex_homSpace_obj kZ _ _) hφ hψ
      exact isWeakEquivalence_iteratedLoopingMap_succ hs hl K
    intro x K
    exact (isWeakEquivalence_iteratedLoopingMap_iff (n := 1) (k := k + 1)
      ((underlyingSegal (1 + k + 1)).map η) η ((underlyingSegalCounit (1 + k + 1)).naturality η)
      (kanComplex_underlyingSegal_obj _ Y kY) kY kU kZ
      (isWeakEquivalence_underlyingSegal_map_app _ _ _ η kY kZ hη') hη' rfl K).2 (key _ K)

/-- The same for a space whose directions are renumbered. -/
theorem isLoopEquivalence_castIndex_underlyingSegalCounit {m : ℕ} (h : m = 1 + k)
    (Y : NUpleSimplicialSpace.{u} m) (kY : ∀ K, SSet.KanComplex (Y.obj K)) :
    IsLoopEquivalence k ((castIndex h).map ((underlyingSegalCounit m).app Y)) := by
  subst h
  exact isLoopEquivalence_underlyingSegalCounit k Y kY

/-- **Loops of the underlying fold Segal space.**  Replacing an (n+1)-uple Segal space by the
(n+1)-fold Segal space that underlies it does not change the n-fold loops in the first n directions. -/
theorem isWeakEquivalence_nFoldLoopGammaMap_underlyingSegalCounit {n : ℕ}
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (hY : ∀ m, IsNUpleSegal (Y.obj m))
    (e : ((Y ⋙ underlyingSegal (n + 1)).obj (0 : ℕ)).Obj) (m : SegalGamma)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((nFoldLoopGammaMap n
      (Functor.whiskerLeft Y (underlyingSegalCounit (n + 1))) (e := e) rfl).app m).app K) := by
  have h := isLoopEquivalence_castIndex_underlyingSegalCounit (Nat.add_comm n 1) (Y.obj m)
    (fun K => (hY m).kanComplex_obj 0 K.unop)
    (gammaBase ((Y ⋙ underlyingSegal (n + 1)) ⋙ renumberFunctor n) e m) K
  have hb := objMap_app_gammaBase_of_eq (Functor.whiskerRight
    (Functor.whiskerLeft Y (underlyingSegalCounit (n + 1))) (renumberFunctor n)) (e := e) rfl m
  change IsWeakEquivalence ((iteratedLoopingMap n _ hb).app K)
  generalize gammaBase _ _ m = y at hb
  subst hb
  exact h

end HigherBord

end
