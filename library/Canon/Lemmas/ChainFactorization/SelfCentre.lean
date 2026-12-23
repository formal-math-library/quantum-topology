import Canon.Lemmas.ChainFactorization.CentralActions

/-!
# An algebra in a join-semilattice is its own centre

Every action on an algebra `B` has values at most those of the action of `B` on itself: a
member with points takes at most the value of `B` and a member without points the least element.
So the action of `B` on itself is the centre and the action of the unit is not one.

## Main results

* `ChainFactorization.actionValue_le`: the bound on the values of actions.
* `ChainFactorization.isCentre_selfAction`, `ChainFactorization.not_isCentre_unitAction`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

namespace ModuleFamily

/-- The colour of a point: the module colour for a marked point and the algebra colour for any
other. -/
def colourPair (x : leftModuleOperad.Pair) (i : Fin x.1) : leftModuleOperad.Pair :=
  leftModuleOperad.Pair.mk 1 {_j | i ∈ x.2}

open Classical in
/-- Keeping one point is a morphism. -/
theorem isHom_keep (x : leftModuleOperad.Pair) (i : Fin x.1) :
    leftModuleOperad.Pair.IsHom x (colourPair x i)
      ((fun k => if k = i then some (0 : Fin 1) else none),
          (fun _ => [i] : Fin 1 → List (Fin x.1))) := by
  refine ⟨fun _ => List.nodup_singleton _, fun k j => ?_, fun k hk j hj => ?_,
    fun j hj => ⟨[], i, rfl, ?_, fun _ h => absurd h List.not_mem_nil⟩⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    by_cases h : k = i <;> simp [h]
  · dsimp only at hj
    split_ifs at hj with h
    exact h ▸ hk
  · exact hj

/-- The family of the points of `X`, one member for each. -/
abbrev singles (X : ModuleFamily.{u}) : ModuleFamily.{u} :=
  ⟨X.points.1, X.points, id⟩

/-- The family of the colour of one point. -/
abbrev colour (X : ModuleFamily.{u}) (i : Fin X.points.1) : ModuleFamily.{u} :=
  ⟨1, colourPair X.points i, fun _ => 0⟩

open Classical in
/-- The projection of the singles to the colour of one point. -/
def keep (X : ModuleFamily.{u}) (i : Fin X.points.1) : singles X ⟶ colour X i :=
  ⟨(⟨_, isHom_keep X.points i⟩, fun k => if k = i then some (0 : Fin 1) else none), fun k => by
    change (if k = i then some (0 : Fin 1) else none) = (if k = i then some _ else none).map _
    by_cases h : k = i
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      rfl⟩

/-- The colour of a point is the module colour or the algebra colour. -/
theorem colour_eq_or (X : ModuleFamily.{u}) (i : Fin X.points.1) :
    colour X i = module ∨ colour X i = algebra := by
  by_cases h : i ∈ X.points.2
  · refine Or.inl ?_
    unfold colour colourPair
    rw [show {_j : Fin 1 | i ∈ X.points.2} = Set.univ from Set.eq_univ_of_forall fun _ => h]
    rfl
  · refine Or.inr ?_
    unfold colour colourPair
    rw [show {_j : Fin 1 | i ∈ X.points.2} = ∅ from Set.eq_empty_of_forall_notMem fun _ => h]
    rfl

end ModuleFamily

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {E : SSet.{u}} {p : E ⟶ NFin.{u}}
  {B : (FunTensor p (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
  (v : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌)

/-- The map of an action. -/
abbrev actionMap : nerve ModuleFamily.{u} ⊗ E ⟶ nerve (JoinFam L) :=
  (homVertexEquiv _ _).symm v.1

omit [OrderBot L] in
/-- An action lies over the smash product. -/
theorem actionMap_comp_proj : actionMap v ≫ JoinFam.proj L = smashProj moduleEnvelope p :=
  JoinFam.symm_comp_proj (Q := algebraActions p (JoinFam.proj L) B)
    (inf_le_left.trans inf_le_left) v

omit [OrderBot L] in
/-- An action sends pairs of coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_actionMap (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌)
    (he : IsCoCartesianEdge moduleEnvelope e) (he' : IsCoCartesianEdge p e') :
    IsCoCartesianEdge (JoinFam.proj L) ((actionMap v).app _ (e, e')) :=
  (vertex_mem_fullSubcomplex_iff _).1 v.2.1.2 e e' he he'

omit [OrderBot L] in
/-- An action is `B` at the module colour. -/
theorem moduleInclusion_comp_actionMap : moduleInclusion E ≫ actionMap v = algebraFunctor B := by
  exact congrArg (homVertexEquiv E _).symm ((vertex_mem_fibre_iff _ _ _).1 v.2.2)

variable (s : E _⦋0⦌)

/-- The pointed finite set under a point of `E`. -/
abbrev baseSet (p : E ⟶ NFin.{u}) (s : E _⦋0⦌) : FinPtd.{u} :=
  (p.app _ s : ComposableArrows FinPtd.{u} 0).obj 0

/-- The value of an action at a family and a point of `E`, in a member of the pair. -/
def actionValue (X : ModuleFamily.{u}) (c : Fin X.card) (a : Fin (baseSet p s).card) : L :=
  JoinFam.memOr (JoinFam.vertexFam ((actionMap v).app (op ⦋0⦌)
    ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌), s))) ⊥ (finProdFinEquiv (c, a))

/-- The edge of an action over a morphism of families and a point of `E`: values increase along
it, and where the morphism is coCartesian the target is the push-forward. -/
theorem exists_edge {X Y : ModuleFamily.{u}} (f : X ⟶ Y) :
    (∀ c b, f.1.2 c = some b → ∀ a, actionValue v s X c a ≤ actionValue v s Y b a) ∧
      (InnerFibration p → IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f) →
        ∀ b a (l : L), (∀ c, f.1.2 c = some b → actionValue v s X c a ≤ l) →
          actionValue v s Y b a ≤ l) := by
  let e : (nerve ModuleFamily.{u} ⊗ E) _⦋1⦌ := (ComposableArrows.mk₁ f, E.σ 0 s)
  have h1 : (nerve ModuleFamily.{u} ⊗ E).δ 1 e =
      ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌), s) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_succ_apply (i := 0) s)
  have h0 : (nerve ModuleFamily.{u} ⊗ E).δ 0 e =
      ((ComposableArrows.mk₀ Y : (nerve ModuleFamily.{u}) _⦋0⦌), s) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_self_apply (i := 0) s)
  have hp : (p.app _ (E.σ 0 s) : ComposableArrows FinPtd.{u} 1) =
      ComposableArrows.mk₁ (𝟙 (baseSet p s)) := by
    rw [σ_naturality_apply]
    exact (congrArg ((NFin.{u}).σ 0) ((ComposableArrows.ext₀ rfl :
      (p.app _ s : ComposableArrows FinPtd.{u} 0) = ComposableArrows.mk₀ (baseSet p s)))).trans
        (nerve.σ₀_mk₀_eq _)
  have hidx : (smashProj moduleEnvelope p).app _ e = ComposableArrows.mk₁
      (FinPtd.smash.{u}.map ((f.1.2, 𝟙 (baseSet p s)) :
        (FinPtd.of.{u} X.card, baseSet p s) ⟶ (FinPtd.of.{u} Y.card, baseSet p s))) := by
    change Functor.prod' (ComposableArrows.mk₁ f ⋙ ModuleFamily.indexFunctor)
      (p.app _ (E.σ 0 s)) ⋙ FinPtd.smash = _
    rw [hp]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hco : InnerFibration p → IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f) →
      IsCoCartesianEdge (JoinFam.proj L) ((actionMap v).app _ e) := fun h he =>
    isCoCartesianEdge_actionMap v _ _ he (isCoCartesianEdge_σ_zero h s)
  unfold actionValue
  obtain ⟨h₁, h₂⟩ := JoinFam.memOr_edge (actionMap v) (actionMap_comp_proj v) e _ hidx
  rw [h1, h0] at h₁ h₂
  have hmap : ∀ (c : Fin X.card) (a : Fin (baseSet p s).card),
      (FinPtd.smash.{u}.map ((f.1.2, 𝟙 (baseSet p s)) :
        (FinPtd.of.{u} X.card, baseSet p s) ⟶ (FinPtd.of.{u} Y.card, baseSet p s)) :
          Fin _ → Option (Fin _)) (finProdFinEquiv (c, a)) =
        (f.1.2 c).map fun b => finProdFinEquiv (b, a) := fun c a => by
    change (f.1.2 (finProdFinEquiv.symm (finProdFinEquiv (c, a))).1).bind _ = _
    rw [Equiv.symm_apply_apply]
    cases f.1.2 c <;> rfl
  refine ⟨fun c b hcb a => h₁ _ _ ?_, fun hq he b a l hl => h₂ (hco hq he) _ l fun x hx => ?_⟩
  · rw [hmap, hcb]
    rfl
  · obtain ⟨⟨c, a'⟩, rfl⟩ := finProdFinEquiv.surjective x
    rw [hmap] at hx
    obtain ⟨b', hb', he'⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective he')
    exact hl c hb'

/-- The value of `B` at a point of `E`, in a member. -/
def algebraValue (B : (FunTensor p (JoinFam.proj L) : SSet.{u}) _⦋0⦌) (s : E _⦋0⦌) (n : ℕ) : L :=
  JoinFam.memOr (JoinFam.vertexFam ((algebraFunctor B).app _ s)) ⊥ n

/-- At the module colour an action takes the values of `B`. -/
theorem actionValue_module (a : Fin (baseSet p s).card) :
    actionValue v s ModuleFamily.module (0 : Fin 1) a = algebraValue B s a := by
  unfold actionValue algebraValue
  rw [← moduleInclusion_comp_actionMap v]
  refine congrArg₂ (fun (z : (nerve ModuleFamily.{u} ⊗ E) _⦋0⦌) (n : ℕ) =>
    JoinFam.memOr (JoinFam.vertexFam ((actionMap v).app _ z)) ⊥ n) ?_ ?_
  · exact Prod.ext (ComposableArrows.ext₀ rfl) rfl
  · simp [finProdFinEquiv]

variable (hp : InnerFibration p)
include hp

/-- A member with points takes at most the value of `B`, a member without points the least
element. -/
theorem actionValue_le (X : ModuleFamily.{u}) (c : Fin X.card) (a : Fin (baseSet p s).card)
    (l : L) (hl : (∃ i, X.index i = c) → algebraValue B s a ≤ l) : actionValue v s X c a ≤ l := by
  refine (exists_edge v s (ModuleFamily.regroup (ModuleFamily.singles X) X.index)).2 hp
    (ModuleFamily.isCoCartesianEdge_regroup _ _) c a l fun i hi => ?_
  have hc : ∃ k, X.index k = c := ⟨i, Option.some_injective _ hi⟩
  refine le_trans ?_ (hl hc)
  refine ((exists_edge v s (ModuleFamily.keep X i)).1 i (0 : Fin 1) (if_pos rfl) a).trans ?_
  rw [← actionValue_module v s a]
  have alg : actionValue v s ModuleFamily.algebra (0 : Fin 1) a ≤
      actionValue v s ModuleFamily.module (0 : Fin 1) a := by
    refine (exists_edge v s ModuleFamily.toAlgebra).2 hp
      ModuleFamily.isCoCartesianEdge_toAlgebra (0 : Fin 1) a _ fun (k : Fin 2) hk => ?_
    exact ((exists_edge v s (ModuleFamily.regroup ModuleFamily.actingPair fun _ => (0 : Fin 1))).1
      k (0 : Fin 1) rfl a).trans
          ((exists_edge v s ModuleFamily.act).1 (0 : Fin 1) (0 : Fin 1) rfl a)
  rcases ModuleFamily.colour_eq_or X i with h | h
  · exact le_of_eq (by congr 1)
  · exact (le_of_eq (by congr 1)).trans alg

omit hp

open Classical in
/-- The values of a weighted action. -/
theorem actionValue_weightedAction {S : ∀ X : ModuleFamily.{u}, Set (Fin X.points.1)}
    (hS : IsSelection S) (X : ModuleFamily.{u}) (c : Fin X.card) (a : Fin (baseSet p s).card) :
    actionValue (weightedAction B hS) s X c a =
      if hasPoint S X c then algebraValue B s a else ⊥ := by
  unfold actionValue algebraValue
  rw [show actionMap (weightedAction B hS) = weightedMap B hS from
    (homVertexEquiv _ _).symm_apply_apply _]
  let U : JoinFam L := JoinFam.vertexFam ((algebraFunctor B).app _ s)
  have hU : U.card = (baseSet p s).card :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) s) (isSymMonFunctor_algebraFunctor B).1)
  change JoinFam.memOr ((weightTensor (hasPoint S) (hasPoint_map hS)).obj (X, U)) ⊥ _ =
    if _ then JoinFam.memOr U ⊥ a else ⊥
  have gen : ∀ (m : ℕ) (hm : U.card = m) (a : Fin m),
      JoinFam.memOr ((weightTensor (hasPoint S) (hasPoint_map hS)).obj (X, U)) ⊥
        (finProdFinEquiv (c, a)) = if hasPoint S X c then JoinFam.memOr U ⊥ a else ⊥ := by
    rintro m rfl a
    refine (dif_pos (finProdFinEquiv (c, a)).2).trans ?_
    rw [show JoinFam.memOr U ⊥ a = U.mem a from dif_pos a.2]
    change (if hasPoint S X (finProdFinEquiv.symm (finProdFinEquiv (c, a))).1 then
      U.mem (finProdFinEquiv.symm (finProdFinEquiv (c, a))).2 else ⊥) = _
    rw [Equiv.symm_apply_apply]
  exact gen _ hU a

variable (B)

omit [OrderBot L] in
/-- The simplices of maps over the smash product all of whose vertices are actions on `B` are
simplices of actions on `B`. -/
theorem mem_algebraActions {Δ : SimplexCategoryᵒᵖ}
    (x : ((ihom (nerve ModuleFamily.{u} ⊗ E)).obj (nerve (JoinFam L))).obj Δ)
    (hx : x ∈ (fibre ((ihom (nerve ModuleFamily.{u} ⊗ E)).map (JoinFam.proj L))
      (homVertexEquiv _ NFin.{u} (smashProj moduleEnvelope p))).obj Δ)
    (hv : ∀ v : ⦋0⦌ ⟶ Δ.unop,
      ((ihom (nerve ModuleFamily.{u} ⊗ E)).obj (nerve (JoinFam L))).map v.op x ∈
      (algebraActions p (JoinFam.proj L) B).obj _) :
    x ∈ (algebraActions p (JoinFam.proj L) B).obj Δ := by
  exact ⟨⟨hx, fun v => (vertex_mem_fullSubcomplex_iff _).1 (hv v).1.2⟩,
    NerveOver.mem_fibre_pre_of_forall (JoinFam.index L) _ _ x hx fun v => (hv v).2⟩

/-- Finality among the actions is maximality of the values. -/
theorem isCentre_iff (Z : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌) :
    IsCentre p (JoinFam.proj L) B Z ↔
      ∀ (v : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌) (s : E _⦋0⦌)
        (X : ModuleFamily.{u}) c a, actionValue v s X c a ≤ actionValue Z s X c a := by
  refine (JoinFam.isHomTerminal_iff_forall_le (inf_le_left.trans inf_le_left)
    (mem_algebraActions B) ⊥ Z).trans ⟨fun h v s X c a => ?_, fun h v => ?_⟩
  · refine h v _ _ (lt_of_lt_of_eq (finProdFinEquiv (c, a)).2 ?_)
    exact (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌)
        ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌), s))
        (actionMap_comp_proj v))).symm
  · rintro ⟨x, s⟩ m hm
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    have hm' : m < X.card * (baseSet p s).card := lt_of_lt_of_eq hm
      (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
        (congrArg (fun φ => φ.app (op ⦋0⦌)
          ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌), s))
          (actionMap_comp_proj v)))
    obtain ⟨⟨c, a⟩, hca⟩ := finProdFinEquiv.surjective ⟨m, hm'⟩
    have := h v s X c a
    unfold actionValue at this
    rw [congrArg Fin.val hca] at this
    exact this

/-- The action of `B` on itself is a centre. -/
theorem isCentre_selfAction (hp : InnerFibration p) :
    IsCentre p (JoinFam.proj L) B (selfAction B) := by
  refine (isCentre_iff B _).2 fun v s X c a => actionValue_le v s hp X c a _ fun ⟨i, hi⟩ => ?_
  have hc : hasPoint (fun _ => Set.univ) X c := ⟨i, Set.mem_univ i, congrArg Fin.val hi⟩
  exact le_of_eq ((actionValue_weightedAction s isSelection_univ X c a).trans (if_pos hc)).symm

/-- The action of the unit is not a centre, unless the values of `B` are least. -/
theorem not_isCentre_unitAction (s : E _⦋0⦌) (a : Fin (baseSet p s).card)
    (ha : algebraValue B s a ≠ ⊥) : ¬ IsCentre p (JoinFam.proj L) B (unitAction B) := fun h => by
  have := (isCentre_iff B _).1 h (selfAction B) s ModuleFamily.algebra (0 : Fin 1) a
  have h1 : hasPoint (fun _ => Set.univ) ModuleFamily.algebra.{u} 0 :=
    ⟨(0 : Fin 1), Set.mem_univ _, rfl⟩
  have h0 : ¬ hasPoint (fun X => X.points.2) ModuleFamily.algebra.{u} 0 := fun ⟨_, hi, _⟩ => hi
  exact ha (le_bot_iff.1 (le_of_eq_of_le
    ((actionValue_weightedAction s isSelection_univ ModuleFamily.algebra (0 : Fin 1) a).trans
      (if_pos h1)).symm
    (le_of_le_of_eq this
      ((actionValue_weightedAction s isSelection_marked ModuleFamily.algebra (0 : Fin 1) a).trans
        (if_neg h0)))))

end ChainFactorization
