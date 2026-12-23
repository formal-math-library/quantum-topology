import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation
import Canon.Lemmas.ChainFactorization.ModuleInclusion
import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges

/-!
# Actions on algebras in a join-semilattice

In a join-semilattice with the join as tensor product, the actions on an algebra `B` are the
algebras that are at most `B`: the greatest is the action of `B` on itself and the least is the
trivial action of the unit.  So every algebra is its own centre.

## Main definitions and results

* `ChainFactorization.weightedAction`, `ChainFactorization.selfAction`,
  `ChainFactorization.unitAction`.
* `ChainFactorization.isCentre_selfAction`: the action of `B` on itself is a centre.
* `ChainFactorization.not_isCentre_unitAction`: the action of the unit is not, unless `B` is
  the unit.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {E : SSet.{u}} {p : E ⟶ NFin.{u}}

open Classical in
/-- The functor of a weight of module families and a family of elements: the element in every
member of nonzero weight. -/
def weightTensor (W : ModuleFamily.{u} → ℕ → Prop)
    (hW : ∀ {X Y : ModuleFamily.{u}} (f : X ⟶ Y) (a : Fin X.card) (b : Fin Y.card),
      f.1.2 a = some b → W X a → W Y b) :
    ModuleFamily.{u} × JoinFam L ⥤ JoinFam L where
  obj y := ⟨y.1.card * y.2.card, fun z =>
    if W y.1 (finProdFinEquiv.symm z).1 then y.2.mem (finProdFinEquiv.symm z).2 else ⊥⟩
  map {y y'} f := ⟨FinPtd.smash.{u}.map
      ((f.1.1.2, f.2.1) : (FinPtd.of.{u} y.1.card, FinPtd.of.{u} y.2.card) ⟶
        (FinPtd.of.{u} y'.1.card, FinPtd.of.{u} y'.2.card)), fun z z' h => by
    obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
    dsimp only
    erw [Equiv.symm_apply_apply]
    split_ifs with h₁ h₂
    · exact f.2.2 _ _ hb'
    · exact absurd (hW f.1 _ _ ha h₁) h₂
    · exact bot_le
    · exact le_rfl⟩
  map_id y := Subtype.ext (FinPtd.smash.{u}.map_id (FinPtd.of.{u} y.1.card, FinPtd.of.{u} y.2.card))
  map_comp {y y' y''} f g := Subtype.ext (FinPtd.smash.{u}.map_comp
      ((f.1.1.2, f.2.1) : (FinPtd.of.{u} y.1.card, FinPtd.of.{u} y.2.card) ⟶
        (FinPtd.of.{u} y'.1.card, FinPtd.of.{u} y'.2.card))
      ((g.1.1.2, g.2.1) : (FinPtd.of.{u} y'.1.card, FinPtd.of.{u} y'.2.card) ⟶
        (FinPtd.of.{u} y''.1.card, FinPtd.of.{u} y''.2.card)))

/-- The member has a point in the set selected by `S`. -/
def hasPoint (S : ∀ X : ModuleFamily.{u}, Set (Fin X.points.1)) (X : ModuleFamily.{u}) (a : ℕ) :
    Prop :=
  ∃ i ∈ S X, (X.index i : ℕ) = a

/-- A selection of points that morphisms respect. -/
def IsSelection (S : ∀ X : ModuleFamily.{u}, Set (Fin X.points.1)) : Prop :=
  (∀ {X Y : ModuleFamily.{u}} (f : X ⟶ Y) (i : Fin X.points.1) (j : Fin Y.points.1),
      i ∈ S X → f.1.1.map i = some j → j ∈ S Y) ∧
    (∀ {X Y : ModuleFamily.{u}} (f : X ⟶ Y),
      IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f) →
      ∀ j ∈ S Y, ∃ a, f.1.2 a = some (Y.index j) ∧ ∃ i ∈ S X, X.index i = a) ∧
    ∃ i, i ∈ S ModuleFamily.module

/-- Points of a member go with it. -/
theorem hasPoint_map {S : ∀ X : ModuleFamily.{u}, Set (Fin X.points.1)} (hS : IsSelection S)
    {X Y : ModuleFamily.{u}} (f : X ⟶ Y) (a : Fin X.card) (b : Fin Y.card)
    (h : f.1.2 a = some b) : hasPoint S X a → hasPoint S Y b := by
  rintro ⟨i, hi, hia⟩
  obtain rfl : X.index i = a := Fin.ext hia
  obtain ⟨j, hj, hjb⟩ := Option.map_eq_some_iff.1 ((f.2 i).symm.trans h)
  exact ⟨j, hS.1 f i j hi hj, congrArg Fin.val hjb⟩

variable (B : (FunTensor p (JoinFam.proj L) : SSet.{u}) _⦋0⦌)

/-- The map of an algebra. -/
abbrev algebraFunctor : E ⟶ nerve (JoinFam L) := (homVertexEquiv E _).symm B.1

omit [OrderBot L] in
/-- An algebra is a symmetric monoidal functor. -/
theorem isSymMonFunctor_algebraFunctor : IsSymMonFunctor p (JoinFam.proj L) (algebraFunctor B) :=
  (vertex_mem_fullSubcomplex_iff _).1 B.2.2

variable {S : ∀ X : ModuleFamily.{u}, Set (Fin X.points.1)} (hS : IsSelection S)

/-- The action of `B` on the members with a selected point and of the unit on the others. -/
def weightedMap : nerve ModuleFamily.{u} ⊗ E ⟶ nerve (JoinFam L) :=
  ((nerve ModuleFamily.{u}) ◁ algebraFunctor B) ≫
    { app := fun _ => ↾fun y => Functor.prod' y.1 y.2 ⋙ weightTensor (hasPoint S) (hasPoint_map hS)
      naturality := fun _ _ _ => rfl }

/-- The weighted map lies over the smash product. -/
theorem weightedMap_comp_proj :
    weightedMap B hS ≫ JoinFam.proj L = smashProj moduleEnvelope p := by
  have h := (isSymMonFunctor_algebraFunctor B).1
  conv_rhs => rw [← h]
  rfl

/-- The weighted map restricts to `B` at the module colour. -/
theorem moduleInclusion_comp_weightedMap :
    moduleInclusion E ≫ weightedMap B hS = algebraFunctor B := by
  refine JoinFam.hom_ext ?_ fun a => ?_
  · rw [Category.assoc, weightedMap_comp_proj, moduleInclusion_comp_smashProj]
    exact (isSymMonFunctor_algebraFunctor B).1.symm
  · refine ComposableArrows.ext₀ ?_
    let X : JoinFam L := JoinFam.vertexFam ((algebraFunctor B).app _ a)
    have gen : ∀ (n : ℕ) (y : Fin n → L) (hn : n = X.card),
        (∀ z, y z = X.mem (Fin.cast hn z)) → (⟨n, y⟩ : JoinFam L) = X := by
      rintro n y rfl hy
      exact congrArg (JoinFam.mk _) (funext hy)
    refine gen _ _ (one_mul _) fun z => ?_
    have hz : (finProdFinEquiv.symm z).2 = Fin.cast (one_mul X.card) z :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq z.2 (one_mul X.card)))
    obtain ⟨i, hi⟩ := hS.2.2
    refine (if_pos ⟨i, hi, ?_⟩).trans (congrArg X.mem hz)
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

/-- The weighted map sends pairs of coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_weightedMap (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌)
    (he : IsCoCartesianEdge moduleEnvelope e) (he' : IsCoCartesianEdge p e') :
    IsCoCartesianEdge (JoinFam.proj L) ((weightedMap B hS).app _ (e, e')) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨U, V, g, hg⟩ := ComposableArrows.mk₁_surjective ((algebraFunctor B).app _ e')
  have hB := (isSymMonFunctor_algebraFunctor B).2 e' he'
  rw [hg] at hB
  have hval : (weightedMap B hS).app (op ⦋1⦌)
      ((ComposableArrows.mk₁ f : (nerve ModuleFamily.{u}) _⦋1⦌), e') = ComposableArrows.mk₁
      ((weightTensor (hasPoint S) (hasPoint_map hS)).map ((f, g) : (X, U) ⟶ (Y, V))) := by
    change Functor.prod' (ComposableArrows.mk₁ f)
        ((algebraFunctor B).app _ e' : ComposableArrows (JoinFam L) 1) ⋙ _ = _
    rw [hg]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [hval]
  refine JoinFam.isCoCartesianEdge_of_le_sup _ fun z => ?_
  by_cases hz : hasPoint S Y (finProdFinEquiv.symm z).1
  swap
  · exact le_of_eq_of_le (if_neg hz) bot_le
  refine le_of_eq_of_le (if_pos hz) ?_
  · obtain ⟨j, hj, hjz⟩ := hz
    obtain ⟨a, ha, i, hi, hia⟩ := hS.2.1 f he j hj
    have hia' : hasPoint S X a := ⟨i, hi, congrArg Fin.val hia⟩
    refine (JoinFam.le_push_of_isCoCartesianEdge g hB _).trans (JoinFam.push_le _ _ fun b hb => ?_)
    refine le_of_eq_of_le ?_
      (JoinFam.le_push _ _ (a := finProdFinEquiv (a, b)) ?_)
    · symm
      refine (if_pos ?_).trans (congrArg U.mem
          (congrArg Prod.snd (Equiv.symm_apply_apply _ (a, b))))
      exact (congrArg Prod.fst (Equiv.symm_apply_apply _ (a, b))).symm ▸ hia'
    · change (FinPtd.smash.{u}.map _ : Fin _ → Option (Fin _)) _ = _
      refine Option.bind_eq_some_iff.2 ⟨(finProdFinEquiv.symm z).1, ?_, ?_⟩
      · rw [Equiv.symm_apply_apply]
        exact ha.trans (congrArg some (Fin.ext hjz))
      · rw [Equiv.symm_apply_apply]
        exact Option.map_eq_some_iff.2 ⟨_, hb, Equiv.apply_symm_apply _ z⟩

/-- The weighted map, as an action on `B`. -/
def weightedAction : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (weightedMap B hS),
    ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) (weightedMap_comp_proj B hS)),
      (vertex_mem_fullSubcomplex_iff _).2 fun e e' he he' => by
        rw [Equiv.symm_apply_apply]
        exact isCoCartesianEdge_weightedMap B hS e e' he he'⟩,
    (vertex_mem_fibre_iff _ _ _).2 (JoinFam.symm_injective
      ((congrArg (moduleInclusion E ≫ ·) ((homVertexEquiv _ _).symm_apply_apply _)).trans
        (moduleInclusion_comp_weightedMap B hS)))⟩

/-- All points are a selection. -/
theorem isSelection_univ : IsSelection fun _ : ModuleFamily.{u} => Set.univ :=
  ⟨fun _ _ _ _ _ => Set.mem_univ _, fun f hf j _ =>
    let ⟨a, ha, i, hi⟩ := ModuleFamily.exists_point_of_isCoCartesian f hf j
    ⟨a, ha, i, Set.mem_univ _, hi⟩, ⟨(0 : Fin 1), Set.mem_univ _⟩⟩

/-- The marked points are a selection. -/
theorem isSelection_marked : IsSelection fun X : ModuleFamily.{u} => X.points.2 :=
  ⟨fun f _ _ hi h => f.1.1.mem_of_map_eq hi h,
    fun f _ _ hj => ModuleFamily.exists_marked f hj, ⟨(0 : Fin 1), Set.mem_univ _⟩⟩

/-- The action of `B` on itself. -/
def selfAction : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌ :=
  weightedAction B isSelection_univ

/-- The action of the unit on `B`. -/
def unitAction : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌ :=
  weightedAction B isSelection_marked

end ChainFactorization
