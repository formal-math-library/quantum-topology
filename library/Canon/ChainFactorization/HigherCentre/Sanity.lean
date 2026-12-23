import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.ChainFactorization.SelfCentre
import Canon.Lemmas.ChainFactorization.CountingCentre
import Canon.Lemmas.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.ChainFactorization.SmashInert
import Canon.Models.FurtherTheory.SetCentres.CentresExist

/-!
# Tests for actions on an algebra and its centre

Functors of two variables symmetric monoidal in each are those symmetric monoidal in each variable
separately, give back the symmetric monoidal functors of one variable, and are only some of the
functors that send pairs of inert edges to inert edges.
In a join-semilattice every algebra is its own centre, and the unit is its centre only for the
trivial algebra.  In the natural numbers under addition the centre of every algebra has the value
zero, so it differs from the algebra where that is not zero.  In sets the centre of a set with a
point is the monoid of all maps of the set to itself.  Two centres of an algebra are equivalent
actions.
-/

namespace ChainFactorization

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

/-! ### Smash products and functors of two variables -/

/-- The smash product of the structure maps, on objects and on edges. -/
theorem smashProj_moduleEnvelope_app {E : SSet.{u}} (p : E ⟶ NFin.{u}) (X : ModuleFamily.{u})
    (s : E _⦋0⦌) :
    (((smashProj moduleEnvelope p).app (op ⦋0⦌)
        ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌), s) :
          ComposableArrows FinPtd.{u} 0).obj 0).card =
      X.card * (baseSet p s).card :=
  rfl

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {E : SSet.{u}} {p : E ⟶ NFin.{u}}
  (B : (FunTensor p (JoinFam.proj L) : SSet.{u}) _⦋0⦌)

/-- The action of `B` on itself and that of the unit are functors of two variables that are
symmetric monoidal in each, and they restrict to `B` at the module colour. -/
theorem selfAction_mem_and_unitAction_mem :
    (selfAction B).1 ∈ (FunBitensor moduleEnvelope p (JoinFam.proj L)).obj _ ∧
      (unitAction B).1 ∈ (FunBitensor moduleEnvelope p (JoinFam.proj L)).obj _ ∧
      moduleInclusion E ≫ actionMap (selfAction B) = algebraFunctor B ∧
      moduleInclusion E ≫ actionMap (unitAction B) = algebraFunctor B :=
  ⟨(selfAction B).2.1, (unitAction B).2.1, moduleInclusion_comp_actionMap _,
    moduleInclusion_comp_actionMap _⟩

omit [SemilatticeSup L] [OrderBot L] B in
/-- An action is a functor of two variables symmetric monoidal in each that is the algebra at the
module colour. -/
theorem mem_of_action {V : SSet.{u}} (q : V ⟶ NFin.{u}) (B' : (FunTensor p q : SSet.{u}) _⦋0⦌)
    (v : (algebraActions p q B' : SSet.{u}) _⦋0⦌) :
    v.1 ∈ (FunBitensor moduleEnvelope p q).obj _ ∧
      moduleInclusion E ≫ (homVertexEquiv _ V).symm v.1 = (homVertexEquiv E V).symm B'.1 :=
  ⟨v.2.1, congrArg (homVertexEquiv E V).symm ((vertex_mem_fibre_iff _ _ _).1 v.2.2)⟩

omit [SemilatticeSup L] [OrderBot L] B in
/-- A functor symmetric monoidal in each variable sends pairs of coCartesian edges to
coCartesian edges. -/
theorem coCartesian_of_mem_funBitensor {C D V : SSet.{u}} (r : C ⟶ NFin.{u}) (p' : D ⟶ NFin.{u})
    (q : V ⟶ NFin.{u}) (G : C ⊗ D ⟶ V)
    (hG : homVertexEquiv _ V G ∈ (FunBitensor r p' q).obj _) (e : C _⦋1⦌) (e' : D _⦋1⦌)
    (he : IsCoCartesianEdge r e) (he' : IsCoCartesianEdge p' e') :
    IsCoCartesianEdge q (G.app _ (e, e')) := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 hG.2 e e' he he'
  rwa [Equiv.symm_apply_apply] at h

/-- An action of `B` is no action of another algebra. -/
theorem eq_of_mem_algebraActions (B' : (FunTensor p (JoinFam.proj L) : SSet.{u}) _⦋0⦌)
    (h : (selfAction B).1 ∈ (algebraActions p (JoinFam.proj L) B').obj _) : B' = B :=
  Subtype.ext (((vertex_mem_fibre_iff _ _ _).1 h.2).symm.trans
    ((vertex_mem_fibre_iff _ _ _).1 (selfAction B).2.2))

/-- The value of `B` in every member, points or none. -/
def everywhereMap : nerve ModuleFamily.{u} ⊗ E ⟶ nerve (JoinFam L) :=
  ((nerve ModuleFamily.{u}) ◁ algebraFunctor B) ≫
    { app := fun _ => ↾fun y =>
        Functor.prod' y.1 y.2 ⋙ weightTensor (fun _ _ => True) fun _ _ _ _ _ => trivial
      naturality := fun _ _ _ => rfl }

/-- It lies over the smash product and is `B` at the module colour, but it is no functor
symmetric monoidal in the first variable: the unit would have to go to the unit. -/
theorem everywhereMap_not_mem (hp : InnerFibration p) (s : E _⦋0⦌)
    (a : Fin (baseSet p s).card) (ha : algebraValue B s a ≠ ⊥) :
    everywhereMap B ≫ JoinFam.proj L = smashProj moduleEnvelope p ∧
      ¬ homVertexEquiv _ _ (everywhereMap B) ∈
        (algebraActions p (JoinFam.proj L) B).obj _ := by
  refine ⟨?_, fun h => ha ?_⟩
  · conv_rhs => rw [← (isSymMonFunctor_algebraFunctor B).1]
    rfl
  let v : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌ := ⟨_, h⟩
  have hv : actionValue v s ModuleFamily.unit (0 : Fin 1) a ≤ ⊥ :=
    actionValue_le v s hp _ _ a ⊥ fun ⟨i, _⟩ => i.elim0
  refine le_bot_iff.1 (le_trans (le_of_eq ?_) hv)
  unfold actionValue algebraValue
  rw [show actionMap v = everywhereMap B from (homVertexEquiv _ _).symm_apply_apply _]
  let U : JoinFam L := JoinFam.vertexFam ((algebraFunctor B).app _ s)
  have hU : U.card = (baseSet p s).card :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) s) (isSymMonFunctor_algebraFunctor B).1)
  have gen : ∀ (m : ℕ) (hm : U.card = m) (a : Fin m), JoinFam.memOr U ⊥ a =
      JoinFam.memOr ((weightTensor (fun _ _ => True) fun _ _ _ _ _ => trivial).obj
        (ModuleFamily.unit.{u}, U)) ⊥ (finProdFinEquiv ((0 : Fin 1), a)) := by
    rintro m rfl a
    refine Eq.symm ((dif_pos (finProdFinEquiv ((0 : Fin 1), a)).2).trans ?_)
    rw [show JoinFam.memOr U ⊥ a = U.mem a from dif_pos a.2]
    refine (if_pos trivial).trans ?_
    exact congrArg U.mem (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
  exact gen _ hU a

/-! ### The conditions on functors of two variables -/

/-- Into the nerve of a category over pointed finite sets it is enough to send coCartesian edges
in each variable separately to coCartesian edges. -/
theorem mem_funBitensor_of_each {C D : SSet.{u}} (r : C ⟶ NFin.{u}) (p' : D ⟶ NFin.{u})
    {X : Type u} [Category.{0} X] (P : X ⥤ FinPtd.{u}) (G : C ⊗ D ⟶ nerve X)
    (hG : G ≫ nerveMap P = smashProj r p')
    (h₁ : ∀ (e : C _⦋1⦌) (y : D _⦋0⦌), IsCoCartesianEdge r e →
      IsCoCartesianEdge (nerveMap P) (G.app _ (e, D.σ 0 y)))
    (h₂ : ∀ (x : C _⦋0⦌) (e' : D _⦋1⦌), IsCoCartesianEdge p' e' →
      IsCoCartesianEdge (nerveMap P) (G.app _ (C.σ 0 x, e'))) :
    homVertexEquiv _ _ G ∈ (FunBitensor r p' (nerveMap P)).obj _ := by
  refine ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) hG),
    (vertex_mem_fullSubcomplex_iff _).2 fun e e' he he' => ?_⟩
  rw [Equiv.symm_apply_apply]
  let t : (C ⊗ D) _⦋2⦌ := (C.σ 1 e, D.σ 0 e')
  have t₂ : (C ⊗ D).δ 2 t = (e, D.σ 0 (D.δ 1 e')) :=
    Prod.ext (δ_comp_σ_succ_apply (S := C) 1 e)
      (δ_comp_σ_of_gt_apply (S := D) (i := (1 : Fin 2)) (j := 0) (by decide) e')
  have t₁ : (C ⊗ D).δ 1 t = (e, e') :=
    Prod.ext (δ_comp_σ_self_apply (S := C) 1 e) (δ_comp_σ_succ_apply (S := D) 0 e')
  have t₀ : (C ⊗ D).δ 0 t = (C.σ 0 (C.δ 0 e), e') :=
    Prod.ext (δ_comp_σ_of_le_apply (S := C) (i := (0 : Fin 2)) (j := 0) (by decide) e)
      (δ_comp_σ_self_apply (S := D) 0 e')
  obtain ⟨a, b, c, f, g, hfg⟩ := ComposableArrows.mk₂_surjective (G.app _ t)
  have hf : IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) := by
    rw [← nerve.δ₂_mk₂_eq f g, ← hfg, ← δ_naturality_apply, t₂]
    exact h₁ e _ he
  have hg : IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ g) := by
    rw [← nerve.δ₀_mk₂_eq f g, ← hfg, ← δ_naturality_apply, t₀]
    exact h₂ _ e' he'
  rw [← t₁, δ_naturality_apply, hfg, nerve.δ₁_mk₂_eq]
  refine (isCoCartesianEdge_nerveMap_mk₁_iff P (f ≫ g)).2 fun z k w hw => ?_
  rw [P.map_comp, Category.assoc] at hw
  obtain ⟨k', ⟨hk, hk'⟩, huk⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff P f).1 hf k _ hw
  obtain ⟨l, ⟨hl, hl'⟩, hul⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff P g).1 hg k' w hk.symm
  refine ⟨l, ⟨hl, by rw [Category.assoc, hl', hk']⟩, fun m hm => hul m ⟨hm.1, huk _ ⟨?_, ?_⟩⟩⟩
  · rw [P.map_comp, hm.1]
  · rw [← Category.assoc, hm.2]

/-- The one vertex over `⟨1⟩`. -/
def onePoint : nerve (Fin 1) ⟶ NFin.{0} :=
  nerveMap ((Functor.const (Fin 1)).obj (FinPtd.of 1))

/-- The inclusion of the second variable at the one vertex over `⟨1⟩`. -/
def onePointInclusion (D : SSet.{0}) : D ⟶ nerve (Fin 1) ⊗ D :=
  lift (SSet.const (nerveEquiv.symm 0)) (𝟙 D)

/-- With one vertex over `⟨1⟩` in the first variable the functors symmetric monoidal in each
variable are the symmetric monoidal functors. -/
theorem mem_funBitensor_onePoint_iff {D V : SSet.{0}} (p' : D ⟶ NFin.{0}) (q : V ⟶ NFin.{0})
    (G : nerve (Fin 1) ⊗ D ⟶ V) :
    homVertexEquiv _ V G ∈ (FunBitensor onePoint p' q).obj _ ↔
      IsSymMonFunctor p' q (onePointInclusion D ≫ G) := by
  have hsub : ∀ {Δ : SimplexCategoryᵒᵖ} (c c' : (nerve (Fin 1)).obj Δ), c = c' := fun c c' =>
    CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _
  have hc : ∀ e : (nerve (Fin 1)) _⦋1⦌, IsCoCartesianEdge onePoint e := fun e => by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (isCoCartesianEdge_nerveMap_mk₁_iff
      ((Functor.const (Fin 1)).obj (FinPtd.of.{0} 1)) f).2 fun z g w hw => ?_
    exact ⟨eqToHom (Subsingleton.elim b z), ⟨hw.symm, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  have hp : onePointInclusion D ≫ smashProj onePoint p' = p' := by
    ext Δ x
    change Functor.prod' ((Functor.const _).obj (FinPtd.of.{0} 1))
      (p'.app Δ x : ComposableArrows FinPtd.{0} Δ.unop.len) ⋙ FinPtd.smash = p'.app Δ x
    let α : ComposableArrows FinPtd.{0} Δ.unop.len := p'.app Δ x
    refine CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (one_mul (α.obj i).card))
      fun i j h => ?_
    exact FinPtd.smash_map_one (α.map h)
  have hG : ∀ {Δ : SimplexCategoryᵒᵖ} (c : (nerve (Fin 1)).obj Δ) (x : D.obj Δ),
      G.app Δ (c, x) = (onePointInclusion D ≫ G).app Δ x := fun c x =>
    congrArg (G.app _) (Prod.ext (hsub _ _) rfl)
  refine ⟨fun h => ⟨?_, fun e' he' => ?_⟩, fun h => ⟨(vertex_mem_fibre_iff _ _ _).2
    (congrArg (homVertexEquiv (nerve (Fin 1) ⊗ D) NFin.{0})
      (show G ≫ q = smashProj onePoint p' from ?_)),
    (vertex_mem_fullSubcomplex_iff _).2 fun e e' he he' => ?_⟩⟩
  · rw [Category.assoc, show G ≫ q = smashProj onePoint p' from
      (homVertexEquiv _ _).injective ((vertex_mem_fibre_iff _ _ _).1 h.1), hp]
  · exact coCartesian_of_mem_funBitensor onePoint p' q G h _ e' (hc _) he'
  · ext Δ ⟨c, x⟩
    change q.app Δ (G.app Δ (c, x)) = _
    rw [hG c x]
    change ((onePointInclusion D ≫ G) ≫ q).app Δ x = _
    rw [h.1]
    exact (congrArg (fun φ : D ⟶ NFin.{0} => φ.app Δ x) hp).symm.trans
      (congrArg ((smashProj onePoint p').app Δ) (Prod.ext (hsub _ _) rfl))
  · rw [Equiv.symm_apply_apply, hG e e']
    exact h.2 e' he'

/-- A functor symmetric monoidal in each variable sends pairs of inert edges to inert edges, as a
bifunctor of ∞-operads does. -/
theorem isInertEdgeOver_of_mem_funBitensor {C D V : SSet.{u}} (r : C ⟶ NFin.{u})
    (p' : D ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (G : C ⊗ D ⟶ V)
    (hG : homVertexEquiv _ V G ∈ (FunBitensor r p' q).obj _) (e : C _⦋1⦌) (e' : D _⦋1⦌)
    (he : IsInertEdgeOver r e) (he' : IsInertEdgeOver p' e') :
    IsInertEdgeOver q (G.app _ (e, e')) := by
  refine ⟨?_, coCartesian_of_mem_funBitensor r p' q G hG e e' he.2 he'.2⟩
  have h : G ≫ q = smashProj r p' :=
    (homVertexEquiv _ _).injective ((vertex_mem_fibre_iff _ _ _).1 hG.1)
  change NFin.IsInertEdge ((G ≫ q).app _ (e, e'))
  rw [h]
  exact isInertEdge_smashProj r p' he.1 he'.1

/-- The second variable in every member. -/
def secondVariable : nerve ModuleFamily.{u} ⊗ nerve (JoinFam L) ⟶ nerve (JoinFam L) where
  app _ := ↾fun y => Functor.prod' y.1 y.2 ⋙ weightTensor (fun _ _ => True) fun _ _ _ _ _ => trivial
  naturality _ _ _ := rfl

omit B in
/-- The second variable in every member keeps inert pairs inert, and does not send the unit to
the unit: bifunctors need not be symmetric monoidal in each variable. -/
theorem exists_inertPreserving_not_mem :
    ∃ G : nerve ModuleFamily.{u} ⊗ nerve (JoinFam (ULift.{u} Bool)) ⟶
        nerve (JoinFam (ULift.{u} Bool)),
      G ≫ JoinFam.proj _ = smashProj moduleEnvelope (JoinFam.proj _) ∧
      (∀ e e', IsInertEdgeOver moduleEnvelope e → IsInertEdgeOver (JoinFam.proj _) e' →
        IsInertEdgeOver (JoinFam.proj _) (G.app _ (e, e'))) ∧
      homVertexEquiv _ _ G ∉
        (FunBitensor moduleEnvelope (JoinFam.proj _) (JoinFam.proj _)).obj _ := by
  refine ⟨secondVariable, rfl, fun e e' he he' => ⟨?_, ?_⟩, fun hm => ?_⟩
  · exact isInertEdge_smashProj moduleEnvelope _ he.1 he'.1
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨U, W, g, rfl⟩ := ComposableArrows.mk₁_surjective e'
    have hval : secondVariable.app (op ⦋1⦌) ((ComposableArrows.mk₁ f : (nerve ModuleFamily.{u}) _⦋1⦌),
        (ComposableArrows.mk₁ g : (nerve (JoinFam (ULift.{u} Bool))) _⦋1⦌)) =
        ComposableArrows.mk₁ ((weightTensor (fun _ _ => True) fun _ _ _ _ _ => trivial).map
          ((f, g) : (X, U) ⟶ (Y, W))) :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [hval]
    refine JoinFam.isCoCartesianEdge_of_le_sup _ fun z => ?_
    obtain ⟨a, ha, -⟩ := (show FinPtd.IsInert (ModuleFamily.indexFunctor.map f) from he.1)
      (finProdFinEquiv.symm z).1
    refine le_of_eq_of_le (if_pos trivial) ((JoinFam.le_push_of_isCoCartesianEdge g he'.2 _).trans
      (JoinFam.push_le _ _ fun b hb => ?_))
    refine le_of_eq_of_le ?_ (JoinFam.le_push _ _ (a := finProdFinEquiv (a, b)) ?_)
    · exact ((if_pos trivial).trans
        (congrArg U.mem (congrArg Prod.snd (Equiv.symm_apply_apply _ (a, b))))).symm
    · change (FinPtd.smash.{u}.map _ : Fin _ → Option (Fin _)) _ = _
      refine Option.bind_eq_some_iff.2 ⟨(finProdFinEquiv.symm z).1, ?_, ?_⟩
      · exact (congrArg f.1.2 (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv (a, b)))).trans
          ha
      · exact Option.map_eq_some_iff.2 ⟨_, (congrArg g.1 (congrArg Prod.snd
          (Equiv.symm_apply_apply finProdFinEquiv (a, b)))).trans hb, Equiv.apply_symm_apply _ z⟩
  let X : ModuleFamily.{u} := ⟨0, leftModuleOperad.Pair.mk 0 ∅, fun i => i.elim0⟩
  let Z : JoinFam (ULift.{u} Bool) := ⟨1, fun _ => ⊤⟩
  have hZ : IsCoCartesianEdge (JoinFam.proj (ULift.{u} Bool)) (ComposableArrows.mk₁ (𝟙 Z)) :=
    JoinFam.isCoCartesianEdge_of_le_sup _ fun b => JoinFam.le_push _ _ rfl
  have hc := coCartesian_of_mem_funBitensor moduleEnvelope _ _ secondVariable hm _ _
    (ModuleFamily.isCoCartesianEdge_regroup X (k := 1) fun a => a.elim0) hZ
  have hval : secondVariable.app (op ⦋1⦌)
      ((ComposableArrows.mk₁ (ModuleFamily.regroup X (k := 1) fun a => a.elim0) :
        (nerve ModuleFamily.{u}) _⦋1⦌),
      (ComposableArrows.mk₁ (𝟙 Z) : (nerve (JoinFam (ULift.{u} Bool))) _⦋1⦌)) =
      ComposableArrows.mk₁ ((weightTensor (fun _ _ => True) fun _ _ _ _ _ => trivial).map
        ((ModuleFamily.regroup X (k := 1) fun a => a.elim0, 𝟙 Z) :
          (X, Z) ⟶ (ModuleFamily.regroupped X (k := 1) fun a => a.elim0, Z))) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [hval] at hc
  have hle := (JoinFam.le_push_of_isCoCartesianEdge _ hc ⟨0, Nat.one_pos⟩).trans
    (JoinFam.push_le (b := ⟨0, Nat.one_pos⟩) _ _ (y := ⊥) fun a =>
      (Fin.cast (Nat.zero_mul 1) a).elim0)
  exact Bool.false_ne_true (congrArg ULift.down
    (le_bot_iff.1 ((le_of_eq (if_pos trivial).symm).trans hle))).symm

/-! ### Centres -/

/-- In a join-semilattice every algebra is its own centre. -/
theorem isCentre_self (hp : InnerFibration p) : IsCentre p (JoinFam.proj L) B (selfAction B) :=
  isCentre_selfAction B hp

/-- The unit, with its trivial action, is an action that is no centre of a nontrivial algebra;
so a centre is final and not initial. -/
theorem unit_not_isCentre (s : E _⦋0⦌) (a : Fin (baseSet p s).card)
    (ha : algebraValue B s a ≠ ⊥) : ¬ IsCentre p (JoinFam.proj L) B (unitAction B) :=
  not_isCentre_unitAction B s a ha

/-- A centre has the values of `B` at the algebra colour. -/
theorem value_of_isCentre (hp : InnerFibration p)
    (Z : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌)
    (hZ : IsCentre p (JoinFam.proj L) B Z) (s : E _⦋0⦌) (a : Fin (baseSet p s).card) :
    actionValue Z s ModuleFamily.algebra (0 : Fin 1) a = algebraValue B s a := by
  refine le_antisymm (actionValue_le Z s hp _ _ a _ fun _ => le_rfl) ?_
  refine le_of_eq_of_le ?_
    ((isCentre_iff B Z).1 hZ (selfAction B) s ModuleFamily.algebra (0 : Fin 1) a)
  exact ((actionValue_weightedAction s isSelection_univ ModuleFamily.algebra (0 : Fin 1) a).trans
    (if_pos ⟨(0 : Fin 1), Set.mem_univ _, rfl⟩)).symm

omit [SemilatticeSup L] [OrderBot L] B in
/-- In the natural numbers under addition the centre of an algebra counts marked points: it has
the value zero at the algebra colour, whatever the algebra is. -/
theorem isCentre_countAction_and_values {E : SSet.{0}} {p : E ⟶ NFin.{0}}
    (B : (FunTensor p (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌) (hp : InnerFibration p) (s : E _⦋0⦌)
    (a : Fin (baseSet p s).card) :
    IsCentre p (SumFam.proj ℕ) B (countAction B) ∧
      countValue (countAction B) s ModuleFamily.algebra (0 : Fin 1) a = 0 ∧
      countValue (countAction B) s ModuleFamily.module (0 : Fin 1) a =
        sumValue ((countFunctor B).app _ s) a :=
  ⟨isCentre_countAction B hp, countValue_algebra _ s hp a, countValue_module _ s a⟩

/-- The algebra given by the identity of the families of natural numbers. -/
def identityAlgebra : (FunTensor (SumFam.proj ℕ) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (𝟙 _),
    (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) (Category.id_comp _)),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsSymMonFunctor _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact ⟨Category.id_comp _, fun _ he => he⟩)⟩

omit [SemilatticeSup L] [OrderBot L] B in
/-- A centre need not be the algebra: at the family of the number `1` the centre of the identity
algebra has the value zero at the algebra colour and one at the module colour. -/
theorem centre_ne_algebra :
    let s : (nerve (SumFam ℕ)) _⦋0⦌ := ComposableArrows.mk₀ ⟨1, fun _ => 1⟩
    IsCentre (SumFam.proj ℕ) (SumFam.proj ℕ) identityAlgebra (countAction identityAlgebra) ∧
      ∀ a, countValue (countAction identityAlgebra) s ModuleFamily.algebra (0 : Fin 1) a = 0 ∧
        countValue (countAction identityAlgebra) s ModuleFamily.module (0 : Fin 1) a = 1 := by
  intro s
  have hp : InnerFibration (SumFam.proj ℕ) := (SumFam.isCoCartesianFibration_proj (L := ℕ)).1
  refine ⟨isCentre_countAction _ hp, fun a => ⟨countValue_algebra _ s hp a, ?_⟩⟩
  refine (countValue_module _ s a).trans ?_
  unfold countFunctor identityAlgebra
  rw [Equiv.symm_apply_apply]
  exact dif_pos a.2

omit [SemilatticeSup L] [OrderBot L] B in
open FactorizationHomology FurtherTheory.SetCentres in
/-- An algebra over the little `0`-cubes in sets is a set with a point.  It has a centre, and an
action on it is a centre exactly when every map of the set to itself is the action of exactly one
element of the algebra that acts: the centre is the monoid of all maps. -/
theorem exists_isCentre_and_iff_existsUnique
    (B : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌) :
    (∃ F, IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B F) ∧
      ∀ F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌,
        let A := colours (pairing F) FurtherTheory.SetCentres.onePoint ⋙ total
        IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B F ↔
          ∀ α : A.obj ModuleFamily.module → A.obj ModuleFamily.module,
            ∃! a : A.obj ModuleFamily.algebra, ∀ z : A.obj ModuleFamily.actingPair,
              A.map ModuleFamily.toAlgebra z = a → A.map actPair z = α (A.map toModule z) :=
  ⟨exists_isCentre B, fun F => ⟨actsByAll_of_isCentre, isCentre_of_actsByAll F⟩⟩

omit [SemilatticeSup L] [OrderBot L] B in
/-- Over an inner fibration the actions on an algebra form an ∞-category. -/
theorem quasicategory_algebraActions {V : SSet.{u}} (q : V ⟶ NFin.{u}) [InnerFibration q]
    (B : (FunTensor p q : SSet.{u}) _⦋0⦌) :
    Quasicategory (algebraActions p q B : SSet.{u}) := by
  have h := quasicategory_fibre_inf_fibre_pre (moduleInclusion E) (moduleInclusion E) q
    (homVertexEquiv _ _ (smashProj moduleEnvelope p)) B.1 B.1
  rw [inf_assoc, inf_idem] at h
  unfold algebraActions FunBitensor
  rw [inf_right_comm]
  exact quasicategory_inf_fullSubcomplex _ _

omit [SemilatticeSup L] [OrderBot L] B in
open SSet.Truncated in
/-- A centre is unique up to equivalence: two centres of an algebra are joined by an invertible
edge of the ∞-category of actions on it. -/
theorem exists_invertibleEdge_of_isCentre {V : SSet.{u}} (q : V ⟶ NFin.{u}) [InnerFibration q]
    (B : (FunTensor p q : SSet.{u}) _⦋0⦌) {Z Z' : (algebraActions p q B : SSet.{u}) _⦋0⦌}
    (hZ : IsCentre p q B Z) (hZ' : IsCentre p q B Z') :
    ∃ e : SSet.Edge Z Z', InfinityCat.IsInvertibleEdge e := by
  have := quasicategory_algebraActions q B
  have := SSet.quasicategory₂_truncation (E := (algebraActions p q B : SSet.{u}))
  have hom : ∀ {x y : (algebraActions p q B : SSet.{u}) _⦋0⦌}, IsCentre p q B y →
      Nonempty (SSet.Edge x y) := fun {x y} hy =>
    (nonempty_hom_of_trivialFibrations_toUnit (hy x)).elim fun v =>
      nonempty_edge_of_homSpace _ _ _ v
  have hid : ∀ {x : (algebraActions p q B : SSet.{u}) _⦋0⦌}, IsCentre p q B x →
      ∀ e : SSet.Edge x x, HomotopyCategory.homMk e.toTruncated = 𝟙 _ := fun {x} hx e => by
    obtain ⟨D, ⟨c⟩, ⟨c'⟩⟩ :=
      exists_compStruct_of_trivialFibrations_toUnit_homSpace (hx x) e (SSet.Edge.id x)
    have h := HomotopyCategory.homMk_comp_homMk c.toTruncated
    have h' := HomotopyCategory.homMk_comp_homMk c'.toTruncated
    have hi := HomotopyCategory.homMk_id (V := (truncation 2).obj
      (algebraActions p q B : SSet.{u})) x
    exact ((Category.comp_id _).symm.trans (((congrArg (_ ≫ ·) hi).symm.trans h').trans
      (h.symm.trans ((congrArg₂ (· ≫ ·) hi hi).trans (Category.comp_id _)))))
  obtain ⟨f⟩ := hom hZ' (x := Z)
  obtain ⟨g⟩ := hom hZ (x := Z')
  have comp : ∀ {x y z : (algebraActions p q B : SSet.{u}) _⦋0⦌} (a : SSet.Edge x y)
      (b : SSet.Edge y z), ∃ e : SSet.Edge x z, HomotopyCategory.homMk a.toTruncated ≫
        HomotopyCategory.homMk b.toTruncated = HomotopyCategory.homMk e.toTruncated :=
    fun a b => by
      obtain ⟨⟨e, c⟩⟩ := Truncated.Quasicategory₂.fill21 a.toTruncated b.toTruncated
      exact ⟨SSet.Edge.ofTruncated e, HomotopyCategory.homMk_comp_homMk c⟩
  obtain ⟨e, he⟩ := comp f g
  obtain ⟨e', he'⟩ := comp g f
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk f
    ⟨HomotopyCategory.homMk g.toTruncated, he.trans (hid hZ e), he'.trans (hid hZ' e')⟩
  exact ⟨f, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end

end ChainFactorization
