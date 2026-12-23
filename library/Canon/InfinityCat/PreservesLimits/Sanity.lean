import Canon.AlgebraicTopology.Quasicategory.Presentable.Tensor
import Canon.InfinityCat.PreservesLimits
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.Limits.NerveFunctor
import Canon.Lemmas.InfinityCat.Limits.UnderSlice
import Canon.Lemmas.InfinityCat.Monadicity.PreservedCones
import Canon.Lemmas.Quasicategory.LeftExactCone
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ENat.Lattice
import Mathlib.SetTheory.Ordinal.Family

/-!
# Tests for preservation of small limits

Between ∞-categories a map preserves small limits when it preserves the limit of each small diagram
that has one.  Its opposite then carries small colimit cocones to colimit cocones, which is the
sense of `SSet.PreservesSmallLimits`.  Right adjoints preserve small limits, and so do the
projection from the objects under an object and the evaluation of maps at a vertex.

A functor between ordinary categories preserves small limits exactly when its nerve does.  The legs
of the cones matter: the total degree of pairs of natural numbers is a functor between categories
with one object, so the apexes are no condition, and it does not preserve pullbacks.

A map between nerves of preorders preserves small limits exactly when it keeps the greatest lower
bounds of small sets.  So the map from `ℕ∞` to the truth values that recognises `⊤` preserves them,
and the constant map at `0` of `ℕ∞` does not, the greatest element being the limit of the empty
diagram.  Small matters: the map that recognises a point adjoined below the ordinals with reversed
order preserves the limits small in the first universe and not those small in the second.
-/

namespace InfinityCat.PreservesLimitsSanity

universe w u

open CategoryTheory Simplicial Opposite SSet SSet.LeftExactCone SSet.NerveLimit

variable {C D E : SSet.{u}}

/-- Characterisation: preserving small limits is carrying each small limit cone to a limit
cone. -/
theorem preservesSmallLimits_iff_mapsToLimit (F : C ⟶ D) :
    PreservesSmallLimits.{w} F ↔ ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
      (c : (coneSpace p) _⦋0⦌), IsLimitCone c → MapsToLimit F c :=
  Iff.rfl

/-- Between ∞-categories the notion is that of the source: the map preserves the limit of each
small diagram that has one.  There the limits of one diagram are equivalent, so it is enough that
one limit cone over the diagram is carried to a limit cone. -/
theorem preservesSmallLimits_iff_exists_mapsToLimit [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) :
    PreservesSmallLimits.{w} F ↔ ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C),
      (∃ c, IsLimitOfDiagram p c) → ∃ c, IsLimitOfDiagram p c ∧ MapsToLimit F c := by
  constructor
  · rintro H K hK p ⟨c, hc⟩
    exact ⟨c, hc, H K hK p c hc⟩
  · intro H K hK p c hc
    obtain ⟨c', hc', hF⟩ := H K hK p ⟨c, hc⟩
    exact mapsToLimit_of_mapsToLimit hc' hF hc

/-- The notion agrees with preservation of colimits by the opposite map. -/
theorem preservesSmallLimits_iff_opposite (F : C ⟶ D) :
    PreservesSmallLimits.{w} F ↔ SSet.PreservesSmallLimits.{w} F := by
  constructor
  · intro H K' hK' p' c' hc'
    obtain ⟨K, hK, p, h, hp⟩ : ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
        (h : K.op = K'), opFunctor.map p = eqToHom h ≫ p' := by
      refine ⟨K'.op, fun n => hK' _, opFunctor.map p' ≫ eqToHom (op_op C), op_op K', ?_⟩
      rw [Functor.map_comp, opFunctor_map_opFunctor_map, eqToHom_map, Category.assoc,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    subst h
    obtain rfl : opFunctor.map p = p' := by rw [hp, eqToHom_refl, Category.id_comp]
    obtain ⟨c, rfl⟩ : ∃ c : (coneSpace p) _⦋0⦌,
        (coneOpIso K p).hom.app _ (opObjEquiv.symm c) = c' :=
      ⟨opObjEquiv ((coneOpIso K p).inv.app _ c'), by
        rw [Equiv.symm_apply_apply, Iso.inv_hom_id_app_apply]⟩
    have h1 := (mapsToLimit_iff_isLimitCone_coneSpaceMap F c).1
      (H K hK p c ((isLimitCone_iff_isColimitCocone_coneOpIso K p c).2 hc'))
    have h2 := (isLimitCone_iff_isColimitCocone_coneOpIso K (p ≫ F) _).1 h1
    obtain ⟨d', ha, hl, hd⟩ := exists_cocone_of_eq K.op (opFunctor.map_comp p F)
      ((coneOpIso K (p ≫ F)).hom.app _ (opObjEquiv.symm ((coneSpaceMap F p).app _ c)))
    exact ⟨d', ha.trans (coconeApex_coneOpIso_coneSpaceMap F K p c),
      hl.trans (coconeLegs_coneOpIso_coneSpaceMap F K p c), hd h2⟩
  · intro H K hK p c hc
    refine (mapsToLimit_iff_isLimitCone_coneSpaceMap F c).2 ?_
    obtain ⟨c', ha, hl, hc'⟩ := H K.op (fun n => hK _) (opFunctor.map p) _
      ((isLimitCone_iff_isColimitCocone_coneOpIso K p c).1 hc)
    rw [isLimitCone_iff_isColimitCocone_coneOpIso K (p ≫ F)]
    exact isColimitCocone_of_eq K.op (opFunctor.map_comp p F)
      ((coconeApex_coneOpIso_coneSpaceMap F K p c).trans ha.symm)
      ((coconeLegs_coneOpIso_coneSpaceMap F K p c).trans hl.symm) hc'

/-- The identity preserves small limits. -/
theorem preservesSmallLimits_id (C : SSet.{u}) : PreservesSmallLimits.{w} (𝟙 C) :=
  fun K hK p c hc => by
    rw [Category.comp_id]
    exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩

/-- A composite of maps that preserve small limits preserves small limits. -/
theorem preservesSmallLimits_comp {F : C ⟶ D} {G : D ⟶ E} (hF : PreservesSmallLimits.{w} F)
    (hG : PreservesSmallLimits.{w} G) : PreservesSmallLimits.{w} (F ≫ G) := fun K hK p c hc => by
  obtain ⟨c₁, a₁, l₁, h₁⟩ := hF K hK p c hc
  obtain ⟨c₂, a₂, l₂, h₂⟩ := hG K hK _ c₁ h₁
  rw [← Category.assoc]
  exact ⟨c₂, by rw [a₂, a₁]; rfl,
    by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- Right adjoints preserve small limits, as their opposites are left adjoints. -/
theorem preservesSmallLimits_of_adjunction {A B : SSet.QCat.{u}} {F : A ⟶ B} {G : B ⟶ A}
    (adj : Adjunction F G) : PreservesSmallLimits.{w} G.hom := by
  obtain ⟨adj'⟩ := nonempty_adjunction_qcatOpMap_iff.2 ⟨adj⟩
  have : Quasicategory A.obj.op := (qcatOp A).property
  have : Quasicategory B.obj.op := (qcatOp B).property
  refine (preservesSmallLimits_iff_opposite _).2 fun _ _ _ c hc => ?_
  have h := isColimitCocone_of_sset hc
  exact (mapsToColimit_iff_isColimitCocone _ c).2 (adj'.isColimitCocone_comp h)

/-- The example of the source, for limits: if an ∞-category has small limits, the projection to it
from the objects under one of its objects preserves small limits. -/
theorem preservesSmallLimits_altSlice_forget [Quasicategory C] (hC : HasSmallLimits.{w} C)
    (x : C _⦋0⦌) :
    PreservesSmallLimits.{w} (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) :=
  fun K hK _ _ hc => altSlice.mapsToLimit_forget x hc (hC K hK _)

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor in
/-- Example of the source: if an ∞-category has small limits, evaluation of the maps from a
simplicial set to it at a vertex preserves small limits. -/
theorem preservesSmallLimits_evalAt [Quasicategory C] (hC : HasSmallLimits.{w} C) {K : SSet.{u}}
    (k : K _⦋0⦌) : PreservesSmallLimits.{w} (SSet.evalAt C k) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory ((ihom K).obj C).op := JoyalHorn.quasicategory_op
  refine (preservesSmallLimits_iff_opposite _).2
    (show PreservesSmallColimits.{w} (opFunctor.map (SSet.evalAt C k)) from ?_)
  let g : ((ihom K).obj C).op ⟶ (ihom K.op).obj C.op := (expComparison opFunctor K).natTrans.app C
  have : IsIso g := inferInstanceAs (IsIso ((expComparison opFunctor K).natTrans.app C))
  have e : opFunctor.map (SSet.evalAt C k) = g ≫ SSet.evalAt C.op (opObjEquiv.symm k) :=
    opFunctor_map_lift_const_ev K C k
  rw [e]
  refine (preservesSmallColimits_into_functors_iff (fun L hL p => ?_) g).1
    (fun _ _ _ _ => mapsToColimit_of_isIso g) _
  obtain ⟨c, hc⟩ := hC L.op (fun n => hL _) (LeftExactCone.unopMap p)
  obtain ⟨d, -, hd⟩ := LeftExactCone.exists_cocone_opMap _ c
  have e : LeftExactCone.opMap (LeftExactCone.unopMap p) = p := by
    rw [LeftExactCone.opMap, LeftExactCone.opFunctor_map_unopMap, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
  exact ⟨coconeCylinder d, coconeApex d, (ι₀_coconeCylinder d).trans e,
    isColimitCocone_of_sset (hd.2 hc)⟩

/-! ### Nerves of categories -/

section Categories

universe v

/-- For ordinary categories the notion is the usual one: a functor preserves small limits exactly
when its nerve does. -/
theorem preservesSmallLimits_nerveMap_iff {A B : Type (max u v)} [Category.{v} A] [Category.{v} B]
    (F : A ⥤ B) : PreservesSmallLimits.{v} (nerveMap F) ↔ Limits.PreservesLimits F :=
  (preservesSmallLimits_iff_opposite _).trans (preservesSmallColimits_opFunctor_map_nerveMap_iff F)

/-- Example: the functor from groups to their underlying sets preserves small limits. -/
theorem preservesSmallLimits_forget_grpCat :
    PreservesSmallLimits.{v} (nerveMap (CategoryTheory.forget GrpCat.{v})) :=
  (preservesSmallLimits_nerveMap_iff.{v + 1} _).2 inferInstance

/-- The total degree, as a functor between categories with one object. -/
def totalDegree : SingleObj (Multiplicative (ℕ × ℕ)) ⥤ SingleObj (Multiplicative ℕ) :=
  (AddMonoidHom.toMultiplicative ((AddMonoidHom.id ℕ).coprod (AddMonoidHom.id ℕ))).toFunctor

/-- Non-example, and the legs matter: in a category with one object every cone has the same apex,
but the total degree does not carry the pullback of `(1, 0)` and `(0, 1)` to a pullback. -/
theorem not_preservesSmallLimits_totalDegree :
    ¬ PreservesSmallLimits.{0} (nerveMap totalDegree) := fun h => by
  have := (preservesSmallLimits_nerveMap_iff totalDegree).1 h
  let X := SingleObj.star (Multiplicative (ℕ × ℕ))
  let a : X ⟶ X := Multiplicative.ofAdd (1, 0)
  let b : X ⟶ X := Multiplicative.ofAdd (0, 1)
  have key : ∀ x y : ℕ × ℕ, (1, 0) + x = (0, 1) + y →
      (0, 1) + (x.1, y.2) = x ∧ (1, 0) + (x.1, y.2) = y := by
    simp only [Prod.forall, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  have key' : ∀ x y m : ℕ × ℕ, (0, 1) + m = x → (1, 0) + m = y → m = (x.1, y.2) := by
    simp only [Prod.forall, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  have hp : IsPullback b a a b :=
    ⟨⟨rfl⟩, ⟨Limits.PullbackCone.IsLimit.mk _
      (fun s => Multiplicative.ofAdd ((s.fst : ℕ × ℕ).1, (s.snd : ℕ × ℕ).2))
      (fun s => (key s.fst s.snd s.condition).1) (fun s => (key s.fst s.snd s.condition).2)
      fun s => key' s.fst s.snd⟩⟩
  obtain ⟨l, hl, -⟩ := (hp.map totalDegree).exists_lift (𝟙 _) (𝟙 _) rfl
  exact (by omega : ∀ n : ℕ, 1 + n ≠ 0) l hl

end Categories

/-! ### Nerves of preorders -/

/-- Characterisation for nerves of preorders: a map preserves small limits exactly when it keeps
the greatest lower bound of every small set that has one. -/
theorem preservesSmallLimits_nerve_iff {P Q : Type u} [Preorder P] [Preorder Q]
    (F : nerve P ⟶ nerve Q) :
    PreservesSmallLimits.{w} F ↔ ∀ (s : Set P) (a : P), Small.{w} s → IsGLB s a →
      IsGLB (NerveCube.value F '' s) (NerveCube.value F a) := by
  rw [preservesSmallLimits_iff_mapsToLimit]
  constructor
  · intro H s a hs ha
    obtain ⟨q, hq⟩ : ∃ q : LeftExactCone.discrete s ⟶ nerve P,
        ∀ k : (LeftExactCone.discrete s) _⦋0⦌, nerveEquiv (q.app _ k) = (k : s).1 :=
      ⟨discreteDesc fun t => nerveEquiv.symm t.1, fun k =>
        (congrArg nerveEquiv (discreteDesc_app _ k)).trans (Equiv.apply_symm_apply _ _)⟩
    have hr : (Set.range fun k : (LeftExactCone.discrete s) _⦋0⦌ => nerveEquiv (q.app _ k)) = s :=
      (congrArg Set.range (funext hq)).trans Subtype.range_coe
    obtain ⟨c, hc⟩ := (exists_coneApex_eq_iff q (nerveEquiv.symm a)).2 fun k => by
      rw [Equiv.apply_symm_apply, hq]
      exact ha.1 (k : s).2
    have hlim : IsLimitCone c := by
      rw [isLimitCone_iff_isGLB, hr, hc, Equiv.apply_symm_apply]
      exact ha
    have h := (mapsToLimit_nerve_iff F q c).1 (H _ (fun _ => hs) q c hlim)
    rwa [hc, Equiv.apply_symm_apply, hr] at h
  · intro H K hK q c hc
    rw [mapsToLimit_nerve_iff]
    have := hK (op ⦋0⦌)
    exact H _ _ (small_range _) ((isLimitCone_iff_isGLB q c).1 hc)

/-- The map from `ℕ∞` to the truth values that recognises `⊤`. -/
noncomputable def isTop : nerve ℕ∞ ⟶ nerve Prop :=
  nerveMap (Monotone.functor (f := fun x : ℕ∞ => x = ⊤) fun _ _ hxy hx => top_unique (hx ▸ hxy))

/-- Example: the map that recognises `⊤` preserves small limits, a greatest lower bound being
`⊤` exactly when every element is. -/
theorem preservesSmallLimits_isTop : PreservesSmallLimits.{w} isTop := by
  refine (preservesSmallLimits_nerve_iff _).2 fun s a _ ha => ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ (h : a = ⊤)
    exact top_unique (h ▸ ha.1 hx)
  · intro hb'
    exact top_unique (ha.2 fun x hx => (show x = ⊤ from hb ⟨x, hx, rfl⟩ hb').ge)

/-- The endomap of the nerve of `ℕ∞` constant at `0`. -/
noncomputable def constZero : nerve ℕ∞ ⟶ nerve ℕ∞ :=
  nerveMap (Monotone.functor (f := fun _ : ℕ∞ => (0 : ℕ∞)) monotone_const)

/-- Non-example: the constant map at `0` does not keep the greatest element. -/
theorem not_preservesSmallLimits_constZero : ¬ PreservesSmallLimits.{0} constZero := fun h => by
  have h' := (preservesSmallLimits_nerve_iff constZero).1 h ∅ ⊤ inferInstance
    (isGLB_empty (α := ℕ∞))
  rw [Set.image_empty, isGLB_empty_iff] at h'
  exact absurd (show (⊤ : ℕ∞) ≤ 0 from h' ⊤) (by simp)

/-- The ordinals of the first universe with a point adjoined above, in the reversed order. -/
abbrev BelowOrdinals : Type 1 :=
  (WithTop Ordinal.{0})ᵒᵈ

/-- The map that recognises the adjoined point. -/
noncomputable def isAdjoined : nerve BelowOrdinals ⟶ nerve (ULift.{1} Prop)ᵒᵈ :=
  nerveMap (Monotone.functor
    (f := fun x : BelowOrdinals => OrderDual.toDual (ULift.up.{1} (OrderDual.ofDual x = ⊤)))
    fun x y hxy (hy : OrderDual.ofDual y = ⊤) =>
      (top_unique (hy ▸ (show OrderDual.ofDual y ≤ OrderDual.ofDual x from hxy))))

/-- The map preserves the limits of the diagrams that are small in the first universe. -/
def PreservesFirstUniverseLimits {C D : SSet.{1}} (F : C ⟶ D) : Prop :=
  PreservesSmallLimits.{0} F

/-- The map preserves the limits of the diagrams that are small in the second universe. -/
def PreservesSecondUniverseLimits {C D : SSet.{1}} (F : C ⟶ D) : Prop :=
  PreservesSmallLimits.{1} F

/-- Small matters: the map that recognises the adjoined point preserves the limits of the small
diagrams, a small set of ordinals being bounded, and not those of all diagrams of its own
universe, the adjoined point being the limit of all the ordinals. -/
theorem preservesSmallLimits_isAdjoined :
    PreservesFirstUniverseLimits isAdjoined ∧ ¬ PreservesSecondUniverseLimits isAdjoined := by
  constructor
  · refine (preservesSmallLimits_nerve_iff _).2 fun s a hs ha => ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ (h : OrderDual.ofDual x = ⊤)
      exact top_unique (h ▸ (show OrderDual.ofDual x ≤ OrderDual.ofDual a from ha.1 hx))
    · intro (ha' : OrderDual.ofDual a = ⊤)
      by_contra hb'
      have hfin : ∀ x : s, ∃ o : Ordinal.{0}, OrderDual.ofDual x.1 = o := fun x => by
        rcases WithTop.ne_top_iff_exists.1
          (fun h : OrderDual.ofDual x.1 = ⊤ => hb' (hb ⟨x.1, x.2, rfl⟩ h)) with ⟨o, ho⟩
        exact ⟨o, ho.symm⟩
      choose o ho using hfin
      obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range o)
      have : OrderDual.toDual (B : WithTop Ordinal.{0}) ≤ a := ha.2 fun x hx =>
        show OrderDual.ofDual x ≤ (B : WithTop Ordinal.{0}) from
          (ho ⟨x, hx⟩).le.trans (WithTop.coe_le_coe.2 (hB ⟨⟨x, hx⟩, rfl⟩))
      exact WithTop.coe_ne_top (top_unique (ha' ▸ this : (⊤ : WithTop Ordinal.{0}) ≤ B))
  · intro h
    let s : Set BelowOrdinals := Set.range fun o : Ordinal.{0} =>
      OrderDual.toDual (o : WithTop Ordinal.{0})
    have hglb : IsGLB s (OrderDual.toDual ⊤) := by
      refine ⟨fun x _ => show OrderDual.ofDual x ≤ ⊤ from le_top, fun b hb => ?_⟩
      show ⊤ ≤ OrderDual.ofDual b
      refine le_of_eq (Eq.symm ?_)
      by_contra hne
      obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.1 hne
      have h2 : ((Order.succ o : Ordinal.{0}) : WithTop Ordinal.{0}) ≤ OrderDual.ofDual b :=
        hb ⟨Order.succ o, rfl⟩
      exact (not_le.2 (Order.lt_succ o)) (WithTop.coe_le_coe.1 (ho.symm ▸ h2))
    have h' := ((preservesSmallLimits_nerve_iff isAdjoined).1 h s _ inferInstance hglb).2
      (show OrderDual.toDual (ULift.up.{1} False) ∈ lowerBounds _ from by
        rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
        exact fun e => WithTop.coe_ne_top e)
    exact h' rfl

end InfinityCat.PreservesLimitsSanity
