/-
Cobordisms without graph as coloured G-graphs.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring

/-!
# Cobordisms as coloured `G`-graphs

A cobordism with a map to the target is a coloured `G`-graph whose ribbon graph is empty, and a
`G`-graph without its ribbon graph and its homotopy class of maps is a cobordism over a point.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.ofXCobordism`: a cobordism as a coloured `G`-graph.
* `FurtherTheory.GraphHQFT.GGraph.bare`: the manifold of a `G`-graph.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright`: all arcs run down from coupon to coupon.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The graph is upright: every arc leads from an input of a coupon to an output of a coupon, so
that all signs are `+`, and every coupon has as many inputs as outputs, at least one. -/
def RibbonGraph.IsUpright {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : Prop :=
  (∀ r e, ∃ c, (r, e) ∈ Γ.legs c !e) ∧
    ∀ c, (Γ.legs c true).length = (Γ.legs c false).length ∧ 0 < (Γ.legs c false).length

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The manifold of a `G`-graph, as a cobordism over a point. -/
def GGraph.bare (P : GGraph X x) : XCobordism.{0} PUnit.{1} PUnit.unit 2 where
  toCobordism := P.space
  charMap := ContinuousMap.const _ PUnit.unit
  charMap_basepoint₀ _ _ := rfl
  charMap_basepoint₁ _ _ := rfl

/-- The ribbon graph without strata. -/
def RibbonGraph.empty (W : HQFT.Cobordism.{0} 2) : RibbonGraph W where
  arcs := 0
  coupons := 0
  legs c := c.elim0
  arc r := r.elim0
  coupon c := c.elim0
  isThick_arc r := r.elim0
  isThick_coupon c := c.elim0
  arc_eq_coupon c := c.elim0
  coupon_disjoint c := c.elim0
  arc_disjoint r := r.elim0
  arc_coupon r := r.elim0
  end_notMem r := r.elim0

theorem RibbonGraph.support_empty (W : HQFT.Cobordism.{0} 2) :
    (RibbonGraph.empty W).support = ∅ := by
  have h : ∀ i : Fin (RibbonGraph.empty W).arcs, False := fun i => i.elim0
  have h' : ∀ i : Fin (RibbonGraph.empty W).coupons, False := fun i => i.elim0
  refine eq_empty_of_forall_notMem fun w => ?_
  rintro (hw | hw) <;> simp only [mem_iUnion] at hw <;> obtain ⟨i, -⟩ := hw
  exacts [h' i, h i]

/-- An X-cobordism as a `G`-graph with no strata. -/
def GGraph.ofXCobordism (W : XCobordism.{0} X x 2) : GGraph X x where
  space := W.toCobordism
  graph := .empty _
  points := ∅
  point_mem _ h := h.elim
  existsUnique_point w hw := (RibbonGraph.support_empty W.toCobordism ▸ hw : w ∈ (∅ : Set _)).elim
  mapClass := .mk ⟨W.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩, by
    rintro ⟨p, hp'⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp)
    exacts [W.charMap_basepoint₀ m hm, W.charMap_basepoint₁ m hm, hp.elim]⟩

/-- An **X-cobordism as a coloured `G`-graph**: the ribbon graph has no strata, so a colouring has
nothing to say.

See more: turaev-virelizier-3-dimensional-homotopy p.25
Convention: smooth cobordisms with a map to any pointed space, not their classes up to diffeomorphism and homotopy. -/
def ColouredXGraph.ofXCobordism (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    (W : XCobordism.{0} X x 2) : ColouredXGraph S φ where
  toXGraph := .ofXCobordism W
  colouring :=
    { colour := fun {_ r} _ => r.elim0
      colour_mem := fun {_ r} _ => r.elim0
      iso := fun {_ _ r} _ _ _ _ _ _ => r.elim0
      iso_refl := fun {_ r} _ => r.elim0
      iso_trans := fun {_ _ _ r} _ _ _ _ _ _ _ => r.elim0
      hom := fun {_ c} _ => c.elim0
      hom_natural := fun {_ _ c} _ => c.elim0 }

end FurtherTheory.GraphHQFT
