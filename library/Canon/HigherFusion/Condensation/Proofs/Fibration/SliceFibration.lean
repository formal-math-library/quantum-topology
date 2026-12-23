import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.HigherCat.NFold
import Canon.HigherFusion.Condensation.Proofs.Fibration.Levels
import Canon.HigherFusion.Condensation.Proofs.Fibration.SliceProjection
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Slices of Segal spaces are right fibrations

The level of a slice at an index is the fibre, over the object, of the level one step up in the
first index. Over a Segal space the last-vertex square of the slice is a base change of a Segal
square of the space, so the projection of the slice is a right fibration.

## Main results

* `HigherFusion.Condensation.isPullback_sliceLevel`
* `HigherFusion.Condensation.isRightFibration_sliceProj`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)}
  {y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}

/-- A weak equivalence over a Kan complex between Kan fibrations is one on fibres. -/
theorem isWeakEquivalence_fibre_map {W P T F F' : SSet.{u}} [SSet.KanComplex T] {w : W ⟶ P}
    (hw : HigherCat.IsWeakEquivalence w) {a : W ⟶ T} {b : P ⟶ T} [Fibration a] [Fibration b]
    (e : w ≫ b = a) {c : Δ[0] ⟶ T} {i : F ⟶ W} {s : F ⟶ Δ[0]} (sq : IsPullback i s a c)
    {i' : F' ⟶ P} {s' : F' ⟶ Δ[0]} (sq' : IsPullback i' s' b c) {φ : F ⟶ F'}
    (hφ : φ ≫ i' = i ≫ w) : HigherCat.IsWeakEquivalence φ := by
  have := kanComplex_stdSimplex_zero.{u}
  have := isFibrant_of_fibration a
  have := isFibrant_of_fibration b
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq') (g := hoPullback.lift sq'.w) ?_
  have h : φ ≫ hoPullback.lift sq'.w = hoPullback.lift sq.w ≫
      hoPullback.map w (𝟙 _) (𝟙 T) (by simp [e]) (by simp) := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ hφ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [h]
  exact (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).comp
    (isWeakEquivalence_hoPullback_map hw (HigherCat.isWeakEquivalence_id _) _ _)

/-- An injectively fibrant diagram sends monomorphisms of indices to Kan fibrations. -/
theorem fibration_map_of_mono (hB : IsInjectivelyFibrant B) {l k : MultiSimplex (n + 1)}
    (v : l ⟶ k) (hv : ∀ j, Mono (v j)) : Fibration (B.map v.op) := by
  have hi : ∀ b, Mono ((mapSpace.uliftCorepMap.{u} v.op).app b) := fun b => by
    have : ∀ m, Mono (((mapSpace.uliftCorepMap.{u} v.op).app b).app m) := fun m =>
      (mono_iff_injective _).2 fun g g' e => ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j =>
        (cancel_mono (v j)).1 (congrFun (congrArg Quiver.Hom.unop (congrArg ULift.down e)) j)))
    exact NatTrans.mono_of_mono_app _
  have : Mono (mapSpace.uliftCorepMap.{u} v.op) := NatTrans.mono_of_mono_app _
  have := mapSpace.fibration_precomp (mapSpace.uliftCorepMap.{u} v.op) hB
  rw [show B.map v.op = (mapSpace.evalUliftCorep (op k) B).inv ≫
      mapSpace.precomp (mapSpace.uliftCorepMap v.op) B ≫
        (mapSpace.evalUliftCorep (op l) B).hom from by
    rw [Iso.eq_inv_comp, mapSpace.precomp_uliftCorepMap]]
  infer_instance

/-- The last vertex is a monomorphism in every direction. -/
theorem mono_lastFirst (k : MultiSimplex (n + 1)) (j : Fin (n + 1)) : Mono (lastFirst k j) := by
  induction j using Fin.cases with
  | zero => exact ⟨fun g g' _ => SimplexCategory.isTerminalZero.hom_ext g g'⟩
  | succ j => exact (inferInstance : Mono (𝟙 (k j.succ)))

/-- The last vertex of a shifted multi-simplex lands on top. -/
theorem landsOnTop_lastFirst (k : MultiSimplex (n + 1)) :
    LandsOnTop (lastFirst (shiftFirst.obj k)) := fun _ => rfl

/-- The new vertex, over the reset index. -/
def topEdge (k : MultiSimplex (n + 1)) :
    resetFirst (shiftFirst.obj k) ⟶ shiftFirst.obj (resetFirst k) :=
  Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) fun j => 𝟙 (k j.succ)

/-- The top edge followed by the shifted last vertex is the last vertex. -/
theorem topEdge_comp (k : MultiSimplex (n + 1)) :
    topEdge k ≫ shiftFirst.map (lastFirst k) = lastFirst (shiftFirst.obj k) := by
  funext j
  induction j using Fin.cases with
  | zero =>
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      shiftTop_map_last (lastFirst k 0)))
  | succ j => exact Category.comp_id (𝟙 (k j.succ))

/-- The vertices of a level of the slice: a level one step up in the first index, restricted to
the object at the new vertex. -/
def sliceToPoint (k : (MultiSimplex (n + 1))ᵒᵖ) : (sliceLevel B y k : SSet.{u}) ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from _

/-- **A level of the slice is a fibre.** -/
theorem isPullback_sliceLevel (k : MultiSimplex (n + 1)) {c : MultiSimplex (n + 1)}
    (v : c ⟶ shiftFirst.obj k) (hv : LandsOnTop v) (r : ∀ j : Fin n, k j.succ ⟶ c j.succ)
    (hr : ∀ j, r j ≫ v j.succ = 𝟙 _) :
    IsPullback (sliceLevel B y (op k)).ι (sliceToPoint (op k)) (B.map v.op)
      (SSet.const (degenerateAt B y (op c) (op ⦋0⦌))) := by
  have hc : ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{u}).obj m),
      (SSet.const (degenerateAt B y (op c) (op ⦋0⦌))).app m x = degenerateAt B y (op c) m :=
    fun m _ => degenerateAt_simplexMap B y (op c) (SimplexCategory.const m.unop ⦋0⦌ 0).op
  have w : (sliceLevel B y (op k)).ι ≫ B.map v.op =
      sliceToPoint (op k) ≫ SSet.const (degenerateAt B y (op c) (op ⦋0⦌)) := by
    ext m σ
    exact (σ.2 c v hv).trans (hc m ((sliceToPoint (op k)).app m σ)).symm
  have mem : ∀ {K : SSet.{u}} (a : K ⟶ B.obj (shiftFirst.op.obj (op k))) (b : K ⟶ Δ[0]),
      a ≫ B.map v.op = b ≫ SSet.const (degenerateAt B y (op c) (op ⦋0⦌)) →
      ∀ m x, a.app m x ∈ (sliceLevel B y (op k)).obj m := fun a b e m x d g hg => by
    let g' : d ⟶ c := Fin.cases (SimplexCategory.const _ _ 0) fun j => g j.succ ≫ r j
    have hg' : g' ≫ v = g := by
      funext j
      induction j using Fin.cases with
      | zero =>
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
          (hv _).trans (hg i).symm))
      | succ j =>
        exact (Category.assoc (g j.succ) (r j) (v j.succ)).trans
          ((congrArg (g j.succ ≫ ·) (hr j)).trans (Category.comp_id _))
    rw [← hg', op_comp, B.map_comp]
    change (B.map g'.op).app m ((B.map v.op).app m (a.app m x)) = _
    refine (congrArg ((B.map g'.op).app m) ((ConcreteCategory.congr_hom
      (NatTrans.congr_app e m) x).trans (hc m (b.app m x)))).trans ?_
    exact degenerateAt_map B y g'.op m
  exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s =>
      { app := fun m => ↾fun x => ⟨s.fst.app m x, mem s.fst s.snd s.condition m x⟩
        naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x =>
          Subtype.ext (NatTrans.naturality_apply s.fst θ x) })
    (fun _ => rfl) (fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun s q h _ => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x)⟩⟩

/-- The Segal square of an index: the old vertices and the new edge. -/
theorem isHomotopyPullback_shiftFirst (hS : IsNUpleSegal (n := n + 1) B)
    (k : MultiSimplex (n + 1)) :
    IsHomotopyPullback (B.map (frontFirst k).op) (B.map (shiftFirst.map (lastFirst k)).op)
      (B.map (lastFirst k).op) (B.map (frontFirst (resetFirst k)).op) := by
  let a := (k 0).len
  let S := sliceFunctor (0 : Fin (n + 1)) k
  let eW : shiftFirst.obj k ≅ S.obj ⦋a + 1⦌ :=
    Pi.isoMk (Fin.cases (Iso.refl ⦋a + 1⦌) fun j => Iso.refl (k j.succ))
  let eX : k ≅ S.obj ⦋a⦌ := Pi.isoMk (Fin.cases (Iso.refl ⦋a⦌) fun j => Iso.refl (k j.succ))
  let eY : shiftFirst.obj (resetFirst k) ≅ S.obj ⦋1⦌ :=
    Pi.isoMk (Fin.cases (Iso.refl ⦋1⦌) fun j => Iso.refl (k j.succ))
  let eZ : resetFirst k ≅ S.obj ⦋0⦌ :=
    Pi.isoMk (Fin.cases (Iso.refl ⦋0⦌) fun j => Iso.refl (k j.succ))
  have key : ∀ {p q : MultiSimplex (n + 1)} {P Q : SimplexCategory} (ep : p ≅ S.obj P)
      (eq : q ≅ S.obj Q) (f : P ⟶ Q) (g : p ⟶ q), ep.hom ≫ S.map f = g ≫ eq.hom →
      B.map (S.map f).op ≫ (B.mapIso ep.op).hom = (B.mapIso eq.op).hom ≫ B.map g.op :=
    fun ep eq f g h => by
      change B.map (S.map f).op ≫ B.map ep.hom.op = B.map eq.hom.op ≫ _
      rw [← B.map_comp, ← B.map_comp, ← op_comp, ← op_comp, h]
  have h₀ : IsHomotopyPullback
      (B.map (S.map (SimplexCategory.subinterval (n := a + 1) 0 a (by omega))).op)
      (B.map (S.map (SimplexCategory.subinterval (n := a + 1) a 1 le_rfl)).op)
      (B.map (S.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a))).op)
      (B.map (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) := (hS 0 k).2 a 1
  refine h₀.of_isIso (B.mapIso eW.op).hom (B.mapIso eX.op).hom
    (B.mapIso eY.op).hom (B.mapIso eZ.op).hom (key eX eW _ _ ?_) (key eY eW _ _ ?_)
    (key eZ eX _ _ ?_) (key eZ eY _ _ ?_) <;> funext j <;> induction j using Fin.cases
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    exact Eq.refl i.val
  · rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    refine Eq.trans ?_ (congrArg Fin.val (Eq.refl
      ((shiftFirst.map (lastFirst k) 0).toOrderHom i)))
    induction i using Fin.lastCases with
    | last =>
      refine Eq.trans ?_ (congrArg Fin.val (shiftTop_map_last (lastFirst k 0))).symm
      exact Nat.add_comm 1 a
    | cast i =>
      refine Eq.trans ?_ (congrArg Fin.val (shiftTop_map_castSucc (lastFirst k 0) i)).symm
      obtain rfl : i = (⟨0, Nat.zero_lt_one⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) i _
      exact Nat.zero_add a
  · rfl
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl))
  · rfl
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
  · rfl

variable (B y)

/-- **The projection of a slice of a Segal space is a right fibration.** -/
theorem isRightFibration_sliceProj (hB : IsInjectivelyFibrant B)
    (hS : IsNUpleSegal (n := n + 1) B) : IsRightFibration (sliceProj B y) := by
  refine IsRightFibration.of_levels (isInjectiveFibration_sliceProj B y hB) hB fun k => ?_
  let f := B.map (lastFirst k).op
  let g := B.map (frontFirst (resetFirst k)).op
  let t := B.map (topEdge k).op
  let ι' := (sliceLevel B y (op (resetFirst k))).ι
  have : ∀ c, SSet.KanComplex (B.obj c) := hB.kanComplex_obj
  have : Fibration f := fibration_map_of_mono hB _ (mono_lastFirst k)
  have : Fibration t := fibration_map_of_mono hB _ fun j => by
    induction j using Fin.cases with
    | zero => exact ⟨fun g g' _ => SimplexCategory.isTerminalZero.hom_ext g g'⟩
    | succ j => exact (inferInstance : Mono (𝟙 (k j.succ)))
  have : Fibration (B.map (lastFirst (shiftFirst.obj k)).op) :=
    fibration_map_of_mono hB _ (mono_lastFirst _)
  have := fibration_pullback_fst g f
  let a' := B.map (frontFirst k).op
  let b' := B.map (shiftFirst.map (lastFirst k)).op
  have hP := isHomotopyPullback_shiftFirst hS k
  let w : B.obj (op (shiftFirst.obj k)) ⟶ pullback g f := pullback.lift b' a' hP.w.symm
  have hw : HigherCat.IsWeakEquivalence w := by
    have sq := (IsPullback.of_hasPullback g f).flip
    refine HigherCat.IsWeakEquivalence.of_comp_right (g := hoPullback.lift sq.w)
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq) ?_
    rw [hoPullback.comp_lift]
    exact Eq.mp (congrArg HigherCat.IsWeakEquivalence (hoPullback.lift_congr _
      (pullback.lift_snd _ _ _).symm (pullback.lift_fst _ _ _).symm)) hP.isWeakEquivalence_lift
  let p' := (sliceProj B y).app (op (resetFirst k))
  let κ : pullback p' f ⟶ pullback g f :=
    pullback.lift (pullback.fst _ _ ≫ ι') (pullback.snd _ _) (by
      exact (Category.assoc _ _ _).trans pullback.condition)
  have sq₂ : IsPullback (sliceToPoint (op (resetFirst k))) ι'
      (SSet.const (degenerateAt B y (op (resetFirst (shiftFirst.obj k))) (op ⦋0⦌))) t :=
    (isPullback_sliceLevel (resetFirst k) (topEdge k) (fun _ => rfl)
      (fun j => 𝟙 (k j.succ)) fun j => Category.comp_id (𝟙 (k j.succ))).flip
  have sq₁ : IsPullback (pullback.fst p' f) κ ι' (pullback.fst g f) := by
    refine (IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback g f).flip).flip
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback p' f).flip
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_fibre_map hw (b := pullback.fst g f ≫ t) ?_
      (isPullback_sliceLevel k _ (landsOnTop_lastFirst k) (fun j => 𝟙 (k j.succ))
        fun j => Category.comp_id (𝟙 (k j.succ)))
      (sq₁.paste_horiz sq₂).flip ?_)
  · rw [← Category.assoc, pullback.lift_fst]
    refine (B.map_comp _ _).symm.trans ?_
    rw [← op_comp, topEdge_comp]
  · refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (levelComparison _ k ≫ ·)
        (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι')
        (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      rfl
    · refine (Category.assoc _ _ _).trans ((congrArg (levelComparison _ k ≫ ·)
        (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
      rfl

end HigherFusion.Condensation
