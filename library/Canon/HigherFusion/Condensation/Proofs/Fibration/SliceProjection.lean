import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.HigherFusion.Condensation.Proofs.Fibration.SliceCone
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherFusion.Condensation.SigmaSpace
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The projection of a slice is an injective fibration

Maps into a slice are maps out of a cone sending the new vertex to the object. The cone preserves
monomorphisms which are levelwise weak equivalences, so the projection of the slice of an
injectively fibrant diagram is an injective fibration.

## Main results

* `HigherFusion.Condensation.isInjectiveFibration_sliceProj`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ} {X X' B : MultiSimplicialSpace.{u} (n + 1)}
  {y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}

/-- The cut before the new vertex. -/
def topCut (b : MultiSimplex (n + 1)) : (shiftFirst.obj b) 0 ⟶ ⦋1⦌ :=
  extendTop ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- The top cut comes after every vertex below the top. -/
theorem topCut_castSucc (b : MultiSimplex (n + 1)) (i : Fin ((b 0).len + 1)) :
    (topCut b).toOrderHom i.castSucc = 0 :=
  extendTop_castSucc _ i

/-- The top cut has a front. -/
theorem hasFront_topCut (b : MultiSimplex (n + 1)) : HasFront (topCut b) :=
  topCut_castSucc b 0

/-- The top lies after the top cut. -/
theorem topCut_last (b : MultiSimplex (n + 1)) :
    (topCut b).toOrderHom (Fin.last ((b 0).len + 1)) = 1 :=
  extendTop_last _

/-- The top cuts are natural in the shifted operators. -/
theorem shift_comp_topCut {b b' : MultiSimplex (n + 1)} (f : b' ⟶ b) :
    shiftTop.map (f 0) ≫ topCut b = topCut b' := by
  refine hom_ext_top ?_ fun i => ?_
  · exact (congrArg (topCut b).toOrderHom (shiftTop_map_last (f 0))).trans
      ((topCut_last b).trans (topCut_last b').symm)
  · exact (congrArg (topCut b).toOrderHom (shiftTop_map_castSucc (f 0) i)).trans
      ((topCut_castSucc b _).trans (topCut_castSucc b' i).symm)

/-- On the front the top cut is constant. -/
theorem frontFirst_comp_topCut (b : MultiSimplex (n + 1)) :
    frontFirst b 0 ≫ topCut b = SimplexCategory.const _ _ 0 :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => topCut_castSucc b i))

/-- The clamp of the top cut is the collapse of the top followed by the front. -/
theorem clampFirst_topCut (b : MultiSimplex (n + 1)) :
    clampFirst (topCut b) (hasFront_topCut b) = collapseTop b ≫ frontFirst b := by
  funext j
  induction j using Fin.cases with
  | zero =>
    refine hom_ext_top ?_ fun i => ?_
    · have hne : ¬ (topCut b).toOrderHom (Fin.last ((b 0).len + 1)) = 0 := by
        rw [topCut_last]; exact Fin.zero_ne_one.symm
      refine ((if_neg hne :) : (clampTop _ _).toOrderHom _ = _).trans ?_
      refine Eq.trans ?_ (congrArg (shiftTopFront.app (b 0)).toOrderHom
        (extendTop_last OrderHom.id)).symm
      refine le_antisymm ?_ (le_lastFront _ _ (topCut_castSucc b _))
      change lastFront (topCut b) _ ≤ (Fin.last (b 0).len).castSucc
      by_contra hlt
      have e : lastFront (topCut b) (hasFront_topCut b) = Fin.last ((b 0).len + 1) :=
        Fin.last_le_iff.1 (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hlt) :)
      exact hne (e ▸ toOrderHom_lastFront (topCut b) (hasFront_topCut b))
    · exact (clampTop_of_zero (topCut_castSucc b i)).trans
        (congrArg (shiftTopFront.app (b 0)).toOrderHom (extendTop_castSucc OrderHom.id i)).symm
  | succ j => exact (Category.comp_id (𝟙 (b j.succ))).symm

/-- The top cut is a section of the shifted collapse of the top. -/
theorem cutFirst_topCut (b : MultiSimplex (n + 1)) :
    cutFirst (topCut b) ≫ shiftFirst.map (collapseTop b) = 𝟙 (shiftFirst.obj b) := by
  funext j
  induction j using Fin.cases with
  | zero =>
    refine hom_ext_top ?_ fun i => ?_
    · refine (congrArg (shiftTop.map (collapseTop b 0)).toOrderHom
        ((cutFirst_zero_apply (topCut b) _).trans (if_neg fun h => ?_))).trans
          (shiftTop_map_last _)
      exact Fin.zero_ne_one (h.symm.trans (topCut_last b))
    · refine (congrArg (shiftTop.map (collapseTop b 0)).toOrderHom
        ((cutFirst_zero_apply (topCut b) _).trans (if_pos (topCut_castSucc b i)))).trans ?_
      exact (shiftTop_map_castSucc _ _).trans
        (congrArg Fin.castSucc (extendTop_castSucc OrderHom.id i))
  | succ j =>
    change (𝟙 (b j.succ) ≫ 𝟙 (b j.succ)) ≫ 𝟙 (b j.succ) = 𝟙 (b j.succ)
    simp

/-- A simplex extended to the new vertex, in the cone. -/
def coneTop {b : (MultiSimplex (n + 1))ᵒᵖ} {m : SimplexCategoryᵒᵖ} (x : (X.obj b).obj m) :
    ((cone X).obj (shiftFirst.op.obj b)).obj m where
  cut := topCut b.unop
  front _ := act X (collapseTop b.unop) x
  degenerate h := by
    refine (act_comp X _ _ _).trans (congrArg (fun t => act X t x) ?_)
    refine (congrArg (· ≫ collapseTop b.unop) (clampFirst_topCut b.unop)).trans ?_
    rw [Category.assoc, frontFirst_collapseTop, Category.comp_id]

/-- The top of the cone is natural in the operators. -/
theorem coneTop_map {b b' : (MultiSimplex (n + 1))ᵒᵖ} (f : b ⟶ b') {m : SimplexCategoryᵒᵖ}
    (x : (X.obj b).obj m) : ((cone X).map (shiftFirst.op.map f)).app m (coneTop x) =
      coneTop ((X.map f).app m x) := by
  refine ConeSimplex.ext' (shift_comp_topCut f.unop) fun h => ?_
  have key : ∀ (c : (shiftFirst.obj b'.unop) 0 ⟶ ⦋1⦌) (_ : c = topCut b'.unop) (h₁ : HasFront c),
      act X (clampFirst c h₁ ≫ shiftFirst.map f.unop) (act X (collapseTop b.unop) x) =
        act X (collapseTop b'.unop) (act X f.unop x) := by
    rintro c rfl h₁
    rw [act_comp, act_comp]
    refine congrArg (fun t => act X t x) ?_
    have hfront : (frontFirst b'.unop ≫ shiftFirst.map f.unop) ≫ collapseTop b.unop = f.unop := by
      rw [← frontFirst_naturality, Category.assoc, frontFirst_collapseTop, Category.comp_id]
    refine Eq.trans ?_ (congrArg (collapseTop b'.unop ≫ ·) hfront)
    simp only [← Category.assoc]
    exact congrArg (fun t => (t ≫ shiftFirst.map f.unop) ≫ collapseTop b.unop)
      (clampFirst_topCut b'.unop)
  exact key _ (shift_comp_topCut f.unop) h

/-- The map into a slice given by a map out of a cone sending the new vertex to the object. -/
def coneLift (w : cone X ⟶ B) (hw : ∀ b m (s : ((cone X).obj b).obj m), ¬ HasFront s.cut →
    (w.app b).app m s = degenerateAt B y b m) : X ⟶ slice B y where
  app b :=
    { app := fun m => ↾fun x => ⟨(w.app _).app m (coneTop x), fun c g hg => by
        refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (w.naturality g.op) m)
          (coneTop x)).symm (hw _ _ _ fun h => ?_)
        refine Fin.zero_ne_one (h.symm.trans ?_)
        change (topCut b.unop).toOrderHom ((g 0).toOrderHom 0) = 1
        exact (congrArg _ (hg 0)).trans (topCut_last b.unop)⟩
      naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
        refine Eq.trans (congrArg ((w.app _).app m') ?_)
          (NatTrans.naturality_apply (w.app _) ψ (coneTop x))
        refine ConeSimplex.ext' ?_ fun h => ?_
        · rfl
        · exact act_simplexMap X _ ψ x }
  naturality b b' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    (congrArg ((w.app _).app m) (coneTop_map f x)).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (w.naturality (shiftFirst.op.map f)) m)
        (coneTop x))

/-- The lift of a map out of the cone lies over its restriction to the base. -/
theorem coneLift_sliceProj (w : cone X ⟶ B) (hw) :
    coneLift (y := y) w hw ≫ sliceProj B y = coneBase X ≫ w := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun x => ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (w.naturality (frontFirst b.unop).op) m) (coneTop x)).symm.trans ?_
  refine congrArg ((w.app b).app m) (ConeSimplex.ext' (frontFirst_comp_topCut b.unop) fun h => ?_)
  have key : ∀ (c : b.unop 0 ⟶ ⦋1⦌) (_ : c = SimplexCategory.const _ _ 0) (h₁ : HasFront c),
      act X (clampFirst c h₁ ≫ frontFirst b.unop) (act X (collapseTop b.unop) x) = x := by
    rintro c rfl h₁
    rw [clampFirst_const, Category.id_comp, act_comp, frontFirst_collapseTop, act_id]
  exact key _ (frontFirst_comp_topCut b.unop) h

/-- The map out of a cone sends the top of a simplex to the simplex of the slice. -/
theorem coneDesc_coneTop (u : X ⟶ slice B y) {b : (MultiSimplex (n + 1))ᵒᵖ}
    {m : SimplexCategoryᵒᵖ} (x : (X.obj b).obj m) :
    ((coneDesc u).app _).app m (coneTop x) = ((u.app b).app m x).1 := by
  change (if h : HasFront (topCut b.unop) then
      act B (cutFirst (topCut b.unop))
        ((u.app (shiftFirst.op.obj b)).app m (act X (collapseTop b.unop) x)).1
    else degenerateAt B y (shiftFirst.op.obj b) m) = _
  rw [dif_pos (hasFront_topCut b.unop)]
  refine (congrArg (fun t => act B (cutFirst (topCut b.unop)) (Subtype.val t))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality (collapseTop b.unop).op) m) x)
      ).trans ?_
  refine (act_comp B _ _ _).trans ?_
  exact (congrArg (fun t => act B t ((u.app b).app m x).1) (cutFirst_topCut b.unop)).trans
    (act_id B _)

/-- The map of cones of a monomorphism is injective. -/
theorem coneMap_injective (i : X ⟶ X') [Mono i] (b : (MultiSimplex (n + 1))ᵒᵖ)
    (m : SimplexCategoryᵒᵖ) : Function.Injective (((coneMap i).app b).app m) := by
  intro s t e
  have hc : s.cut = t.cut := (congrArg ConeSimplex.cut e :)
  refine ConeSimplex.ext' hc fun h => ?_
  exact (mono_iff_injective ((i.app b).app m)).1 inferInstance
    (ConeSimplex.front_congr e h)

/-- The inclusion of the base in the cone is injective. -/
theorem coneBase_injective (b : (MultiSimplex (n + 1))ᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    Function.Injective (((coneBase X).app b).app m) :=
  fun _ _ e => ConeSimplex.front_congr e rfl

/-- The simplices of a cone with a given cut, not required to be degenerate after it. -/
def frontMaps (X : MultiSimplicialSpace.{u} (n + 1)) (b : (MultiSimplex (n + 1))ᵒᵖ)
    (θ : b.unop 0 ⟶ ⦋1⦌) : SSet.{u} where
  obj m := HasFront θ → (X.obj b).obj m
  map ψ := ↾fun x h => (X.obj b).map ψ (x h)
  map_id m := ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    ConcreteCategory.congr_hom ((X.obj b).map_id m) _
  map_comp ψ ψ' := ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    ConcreteCategory.congr_hom ((X.obj b).map_comp ψ ψ') _

/-- A map of diagrams on them. -/
def frontMapsMap (i : X ⟶ X') (b : (MultiSimplex (n + 1))ᵒᵖ) (θ : b.unop 0 ⟶ ⦋1⦌) :
    frontMaps X b θ ⟶ frontMaps X' b θ where
  app m := ↾fun x h => (i.app b).app m (x h)
  naturality _ _ ψ := ConcreteCategory.hom_ext _ _ fun x => funext fun h =>
    NatTrans.naturality_apply (i.app b) ψ (x h)

/-- The maps of fronts of a levelwise weak equivalence are weak equivalences. -/
theorem isWeakEquivalence_frontMapsMap {i : X ⟶ X'} (hi : IsLevelwiseWeakEquivalence i)
    (b : (MultiSimplex (n + 1))ᵒᵖ) (θ : b.unop 0 ⟶ ⦋1⦌) :
    IsWeakEquivalence (frontMapsMap i b θ) := by
  by_cases h : HasFront θ
  · let ev : ∀ Y : MultiSimplicialSpace.{u} (n + 1), frontMaps Y b θ ≅ Y.obj b := fun Y =>
      { hom := { app := fun _ => ↾fun x => x h, naturality := fun _ _ _ => rfl }
        inv := { app := fun _ => ↾fun x _ => x, naturality := fun _ _ _ => rfl } }

    have e : frontMapsMap i b θ = (ev X).hom ≫ i.app b ≫ (ev X').inv := rfl
    rw [e]
    have := (ev X).isIso_hom
    have := (ev X').isIso_inv
    exact (IsWeakEquivalence.of_isIso _).comp ((hi b).comp (IsWeakEquivalence.of_isIso _))
  · have : IsIso (frontMapsMap i b θ) :=
      ⟨{ app := fun _ => ↾fun _ h' => absurd h' h
         naturality := fun _ _ _ => by ext x; exact funext fun h' => absurd h' h },
        by ext m x; exact funext fun h' => absurd h' h,
        by ext m x; exact funext fun h' => absurd h' h⟩
    exact IsWeakEquivalence.of_isIso _

/-- **Cones preserve levelwise weak equivalences.** -/
theorem isLevelwiseWeakEquivalence_coneMap {i : X ⟶ X'} (hi : IsLevelwiseWeakEquivalence i) :
    IsLevelwiseWeakEquivalence (coneMap i) := by
  intro b
  let toSigma : ∀ Y : MultiSimplicialSpace.{u} (n + 1), (cone Y).obj b ⟶
      sigmaSpace (fun θ : ULift.{u} (b.unop 0 ⟶ ⦋1⦌) => frontMaps Y b θ.down) := fun Y =>
    { app := fun m => ↾fun s => ⟨⟨s.cut⟩, s.front⟩
      naturality := fun _ _ _ => rfl }
  let fromSigma : ∀ Y : MultiSimplicialSpace.{u} (n + 1),
      sigmaSpace (fun θ : ULift.{u} (b.unop 0 ⟶ ⦋1⦌) => frontMaps Y b θ.down) ⟶ (cone Y).obj b :=
    fun Y =>
    { app := fun m => ↾fun x => ⟨x.1.down, fun h => act Y (clampFirst x.1.down h) (x.2 h), fun h =>
        (act_comp Y _ _ _).trans (congrArg (fun t => act Y t _) (clampFirst_idem _ h))⟩
      naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun x => by
        refine ConeSimplex.ext' ?_ fun h => ?_
        · rfl
        · exact act_simplexMap Y _ ψ _ }
  have retract : ∀ Y, toSigma Y ≫ fromSigma Y = 𝟙 _ := fun Y =>
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => by
      refine ConeSimplex.ext' ?_ fun h => ?_
      · rfl
      · exact s.degenerate h
  let M := sigmaSpace.map fun θ : ULift.{u} (b.unop 0 ⟶ ⦋1⦌) => frontMapsMap i b θ.down
  have hM : HigherCat.IsWeakEquivalence M := sigmaSpace.isWeakEquivalence_map fun θ =>
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_frontMapsMap hi b θ.down)
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.IsWeakEquivalence.of_retractArrow (f := (coneMap i).app b) (f' := M) ?_ hM)
  exact
    { i := Arrow.homMk (u := toSigma X) (v := toSigma X') rfl
      r := Arrow.homMk (u := fromSigma X) (v := fromSigma X') (by
        refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
        refine ConeSimplex.ext' ?_ fun h => ?_
        · rfl
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (i.naturality (clampFirst x.1.down h).op) m) _)
      retract := Arrow.hom_ext _ _ (retract X) (retract X') }

/-- The inclusion of a cone's base and sub-cone into the cone is a monomorphism. -/
theorem mono_pushoutDesc_coneMap (i : X ⟶ X') [Mono i] :
    Mono (pushout.desc (coneMap i) (coneBase X') (coneBase_naturality i)) := by
  let j := pushout.desc (coneMap i) (coneBase X') (coneBase_naturality i)
  have : ∀ b, Mono (j.app b) := fun b => by
    have : ∀ m, Mono ((j.app b).app m) := fun m => (mono_iff_injective _).2 fun p q e => by
      let ev := (evaluation _ SSet.{u}).obj b ⋙ (evaluation _ (Type u)).obj m
      have sq := (IsPushout.of_hasPushout (coneBase X) i).map ev
      have hl : ∀ s, (j.app b).app m (((pushout.inl (coneBase X) i).app b).app m s) =
          ((coneMap i).app b).app m s := fun s =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          (pushout.inl_desc (coneMap i) (coneBase X') (coneBase_naturality i)) b) m) s
      have hr : ∀ x, (j.app b).app m (((pushout.inr (coneBase X) i).app b).app m x) =
          ((coneBase X').app b).app m x := fun x =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          (pushout.inr_desc (coneMap i) (coneBase X') (coneBase_naturality i)) b) m) x
      have mixed : ∀ (s : ((cone X).obj b).obj m) (x : (X'.obj b).obj m),
          ((coneMap i).app b).app m s = ((coneBase X').app b).app m x →
          ((pushout.inl (coneBase X) i).app b).app m s =
            ((pushout.inr (coneBase X) i).app b).app m x := fun s x e => by
        have hcut : s.cut = SimplexCategory.const _ _ 0 := congrArg ConeSimplex.cut e
        have h : HasFront s.cut := by rw [hcut]; rfl
        have hs : s = ((coneBase X).app b).app m (s.front h) :=
          ConeSimplex.ext' hcut fun _ => rfl
        have hx : (i.app b).app m (s.front h) = x := ConeSimplex.front_congr e h
        rw [hs, ← hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          (pushout.condition (f := coneBase X) (g := i)) b) m) (s.front h)
      obtain ⟨s, rfl⟩ | ⟨x, rfl⟩ := Types.eq_or_eq_of_isPushout sq p <;>
        obtain ⟨t, rfl⟩ | ⟨z, rfl⟩ := Types.eq_or_eq_of_isPushout sq q
      · exact congrArg _ (coneMap_injective i b m ((hl s).symm.trans (e.trans (hl t))))
      · exact mixed s z ((hl s).symm.trans (e.trans (hr z)))
      · exact (mixed t x ((hl t).symm.trans (e.symm.trans (hr x)))).symm
      · exact congrArg _ (coneBase_injective b m ((hr x).symm.trans (e.trans (hr z))))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

variable (B y)

/-- **The projection of a slice of an injectively fibrant diagram is an injective fibration.** -/
theorem isInjectiveFibration_sliceProj (hB : IsInjectivelyFibrant B) :
    IsInjectiveFibration (sliceProj B y) := by
  intro A A' i hi hw
  have := hi
  refine ⟨fun {u v} sq => ?_⟩
  let j := pushout.desc (coneMap i) (coneBase A') (coneBase_naturality i)
  let q : pushout (coneBase A) i ⟶ B :=
    pushout.desc (coneDesc u) v ((coneBase_coneDesc u).trans sq.w)
  have hjw : IsLevelwiseWeakEquivalence j := fun b => by
    have h₁ : IsWeakEquivalence ((pushout.inl (coneBase A) i).app b) :=
      IsWeakEquivalence.of_isPushout
        ((IsPushout.of_hasPushout (coneBase A) i).map ((evaluation _ _).obj b)) (hw b)
    refine (IsWeakEquivalence.comp_iff_right h₁).1 ?_
    change IsWeakEquivalence ((pushout.inl (coneBase A) i ≫ j).app b)
    rw [pushout.inl_desc]
    exact isLevelwiseWeakEquivalence_coneMap hw b
  obtain ⟨r, hr⟩ := hB j (mono_pushoutDesc_coneMap i) hjw q
  have hl : coneMap i ≫ r = coneDesc u := by
    rw [← pushout.inl_desc (coneMap i) (coneBase A') (coneBase_naturality i), Category.assoc]
    exact (congrArg (pushout.inl _ _ ≫ ·) hr).trans (pushout.inl_desc _ _ _)
  have hR : coneBase A' ≫ r = v := by
    rw [← pushout.inr_desc (coneMap i) (coneBase A') (coneBase_naturality i), Category.assoc]
    exact (congrArg (pushout.inr _ _ ≫ ·) hr).trans (pushout.inr_desc _ _ _)
  have he : ∀ b m s, (r.app b).app m (((coneMap i).app b).app m s) =
      ((coneDesc u).app b).app m s := fun b m s =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hl b) m) s
  refine CommSq.HasLift.mk' ⟨coneLift r fun b m s hs => ?_, ?_, ?_⟩
  · let s₀ : ((cone A).obj b).obj m := ⟨s.cut, fun h => absurd h hs, fun h => absurd h hs⟩
    have e : s = ((coneMap i).app b).app m s₀ := ConeSimplex.ext' rfl fun h => absurd h hs
    rw [e, he]
    exact dif_neg hs
  · refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext ?_)
    refine Eq.trans (congrArg ((r.app _).app m) ?_)
      ((he _ m (coneTop x)).trans (coneDesc_coneTop u x))
    refine ConeSimplex.ext' ?_ fun h => ?_
    · rfl
    · exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (i.naturality (collapseTop b.unop).op) m) x).symm
  · rw [coneLift_sliceProj, hR]

end HigherFusion.Condensation
