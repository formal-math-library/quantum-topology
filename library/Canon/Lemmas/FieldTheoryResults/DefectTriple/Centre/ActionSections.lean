/-
Sections on the shapes of actions, and their comparisons with a unit action.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionShapes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport

/-!
# Sections on the shapes of actions

For a map `q` to pointed finite sets, a set of algebra vertices and a vertex `b` we describe the
actions on `b` without the pushforward, the pairs of a projection to `b` and a pushforward, and
the comparisons of actions with a fixed one, all as relative sections on nerves of finite partial
orders (Lurie, *Higher algebra*, 5.3.1).

## Main definitions

* `FieldTheoryResults.DefectTriple.partActions`: the actions without the pushforward.
* `FieldTheoryResults.DefectTriple.IsUnitAction`: the action of the unit.
* `FieldTheoryResults.DefectTriple.comparisons`: the diagrams under a fixed action.
* `FieldTheoryResults.DefectTriple.Comparison`: the shape of a diagram under an action.
* `FieldTheoryResults.DefectTriple.actionPairs`, with `actionPairs.tensor`: the pairs and their
  pushforwards.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The edge of the nerve of two comparable places. -/
abbrev edgeOfLE {X : Type u} [Preorder X] {x y : X} (h : x ≤ y) : (nerve X) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE h)

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (Alg : Set (V _⦋0⦌)) (b : V _⦋0⦌)

/-- The pushforwards of a vertex along the inert map keeping the first member are algebra
vertices. -/
def PushesInto (x : V _⦋0⦌) : Prop :=
  ∀ e : V _⦋1⦌, V.δ 1 e = x → q.app _ e = (NFin.rho 2 0).edge → IsCoCartesianEdge q e →
    V.δ 0 e ∈ Alg

namespace ActionNode

/-- The place is one of the module colour. -/
def IsModule (a : ActionNode) : Prop :=
  a ≠ some ActionSlot.pair ∧ a ≠ some ActionSlot.pushed

namespace Part

/-- The inclusion among the places of an action. -/
def ι : Part →o ActionNode where
  toFun := Subtype.val
  monotone' _ _ h := h

/-- The module colour as a place. -/
def colour : Part := ⟨none, nofun⟩

/-- The pair, as a place. -/
def pair : Part := ⟨some ActionSlot.pair, nofun⟩

/-- The end of the projection, as a place. -/
def projected : Part := ⟨some ActionSlot.projected, nofun⟩

/-- The pair projects. -/
theorem pair_le_projected : pair ≤ projected :=
  WithBot.coe_le_coe.2 (Or.inr (Or.inl rfl))

end Part

/-- The chains of places of the module colour. -/
abbrev moduleChains : (nerve ActionNode.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | (nerveEquiv x).IsModule}

/-- The index of a place, on nerves. -/
abbrev indexNerve : nerve ActionNode.{u} ⟶ NFin.{u} :=
  orderNerveMap index

end ActionNode

/-- A diagram of an action is the action of the unit when it is `b` at the module colour and its
edges are coCartesian. -/
structure IsUnitAction (F : nerve ActionNode.{u} ⟶ V) : Prop where
  /-- It lies over the index. -/
  over : F ≫ q = ActionNode.indexNerve
  /-- It is the given vertex on the module colour. -/
  module : ActionNode.moduleChains.ι ≫ F = SSet.const b
  /-- Every edge is coCartesian, so that the pair is pushed from the module colour and the
  pushforward and the projection from the pair. -/
  coCartesian : ∀ e, IsCoCartesianEdge q (F.app _ e)

/-- The places of a diagram under an action: two copies of the places over the module colour,
the given one first. -/
abbrev Comparison : Type u :=
  WithBot (Bool × ActionSlot.{u})

namespace Comparison

instance : Fintype Comparison.{u} :=
  inferInstanceAs (Fintype (Option (Bool × ActionSlot.{u})))

/-- The place in the shape of an action. -/
def forget : Comparison.{u} →o ActionNode.{u} where
  toFun := WithBot.map Prod.snd
  monotone' := Monotone.withBot_map fun _ _ h => h.2

/-- A place of an action other than the pushforward, in the second copy. -/
def ofPart : ActionNode.Part.{u} →o Comparison.{u} where
  toFun a := WithBot.map (Prod.mk true) a.1
  monotone' _ _ h := Monotone.withBot_map (f := Prod.mk true)
    (fun _ _ h' => Prod.mk_le_mk.2 ⟨le_refl true, h'⟩) h

/-- A place in the second copy, over the module colour. -/
abbrev second (s : ActionSlot.{u}) : Comparison.{u} := some (true, s)

/-- The pair projects. -/
theorem pair_le_projected : second.{u} .pair ≤ second .projected :=
  WithBot.coe_le_coe.2 ⟨le_refl true, Or.inr (Or.inl rfl)⟩

/-- The pair pushes forward. -/
theorem pair_le_pushed : second.{u} .pair ≤ second .pushed :=
  WithBot.coe_le_coe.2 ⟨le_refl true, Or.inr (Or.inl rfl)⟩

/-- The chains on which a diagram under an action is given: those of the first copy and those of
places of the module colour. -/
abbrev fixedChains : (nerve Comparison.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | ∀ s, nerveEquiv x ≠ second s} ⊔
    InfinityCat.fullSubcomplex _ {x | (forget (nerveEquiv x)).IsModule}

/-- The index of a place, on nerves. -/
abbrev index : nerve Comparison.{u} ⟶ NFin.{u} :=
  nerveMap forget.monotone.functor ≫ ActionNode.indexNerve

end Comparison

/-- A diagram on the places other than the pushforward is an action when the projection is
coCartesian and the pair pushes forward to algebra vertices. -/
def IsPartAction (f : nerve ActionNode.Part.{u} ⟶ V) : Prop :=
  IsCoCartesianEdge q (f.app _ (edgeOfLE ActionNode.Part.pair_le_projected)) ∧
    PushesInto q Alg (f.app _ (nerveEquiv.symm ActionNode.Part.pair))

/-- The chains of places of the module colour, other than the pushforward. -/
abbrev partModules : (nerve ActionNode.Part.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | (nerveEquiv x).1.IsModule}

/-- The index of a place other than the pushforward. -/
abbrev partIndex : nerve ActionNode.Part.{u} ⟶ NFin.{u} :=
  nerveMap ActionNode.Part.ι.{u}.monotone.functor ≫ orderNerveMap ActionNode.index.{u}

/-- The actions on `b` without the pushforward. -/
abbrev partActions : ((ihom (nerve ActionNode.Part.{u})).obj V).Subcomplex :=
  relativeSections q partIndex (IsPartAction q Alg) partModules.ι (SSet.const b)

/-- A diagram under an action is one of actions when the projection and the pushforward of the
second pair are coCartesian and it pushes forward to algebra vertices. -/
def IsComparison (f : nerve Comparison.{u} ⟶ V) : Prop :=
  IsCoCartesianEdge q (f.app _ (edgeOfLE Comparison.pair_le_projected)) ∧
    IsCoCartesianEdge q (f.app _ (edgeOfLE Comparison.pair_le_pushed)) ∧
      PushesInto q Alg (f.app _ (nerveEquiv.symm (Comparison.second .pair)))

/-- The actions on `b` under the action `F₀`. -/
abbrev comparisons (F₀ : nerve ActionNode.{u} ⟶ V) :
    ((ihom (nerve Comparison.{u})).obj V).Subcomplex :=
  relativeSections q Comparison.index (IsComparison q Alg) Comparison.fixedChains.ι
    (Comparison.fixedChains.ι ≫ nerveMap Comparison.forget.monotone.functor ≫ F₀)

/-- The pair with its projection and pushforward. -/
abbrev ActionLeg : Type u :=
  {s : ActionSlot.{u} // s ≠ ActionSlot.acted}

namespace ActionLeg

/-- A leg as a place of an action. -/
def toNode : ActionLeg.{u} →o ActionNode.{u} where
  toFun s := some s.1
  monotone' _ _ h := WithBot.coe_le_coe.2 h

/-- The pair. -/
abbrev pair : ActionLeg.{u} := ⟨.pair, nofun⟩

/-- The end of the projection. -/
abbrev projected : ActionLeg.{u} := ⟨.projected, nofun⟩

/-- The pushforward. -/
abbrev pushed : ActionLeg.{u} := ⟨.pushed, nofun⟩

/-- The pair projects. -/
theorem pair_le_projected : pair.{u} ≤ projected :=
  Or.inr (Or.inl rfl)

/-- The pair pushes forward. -/
theorem pair_le_pushed : pair.{u} ≤ pushed :=
  Or.inr (Or.inl rfl)

/-- The index of a leg, on nerves. -/
abbrev index : nerve ActionLeg.{u} ⟶ NFin.{u} :=
  nerveMap toNode.monotone.functor ≫ ActionNode.indexNerve

end ActionLeg

/-- A pair has coCartesian legs and pushes forward to algebra vertices. -/
def IsActionPair (f : nerve ActionLeg.{u} ⟶ V) : Prop :=
  IsCoCartesianEdge q (f.app _ (edgeOfLE ActionLeg.pair_le_projected)) ∧
    IsCoCartesianEdge q (f.app _ (edgeOfLE ActionLeg.pair_le_pushed)) ∧
      PushesInto q Alg (f.app _ (nerveEquiv.symm ActionLeg.pair))

/-- The pairs projecting to `b`. -/
abbrev actionPairs : ((ihom (nerve ActionLeg.{u})).obj V).Subcomplex :=
  relativeSections q ActionLeg.index (IsActionPair q Alg)
    (SSet.const (nerveEquiv.symm ActionLeg.projected) : Δ[0] ⟶ nerve ActionLeg.{u}) (SSet.const b)

/-- The pushforward of a pair: the tensor product with `b`. -/
def actionPairs.tensor :
    (actionPairs q Alg b : SSet.{u}) ⟶ (InfinityCat.fibre q (NFin.pt 1) : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const (nerveEquiv.symm ActionLeg.pushed)) (𝟙 _) ≫
      uncurry (actionPairs q Alg b).ι)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, uncurry_relativeSections_comp, lift_fst_assoc]
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))

end FieldTheoryResults.DefectTriple

end
