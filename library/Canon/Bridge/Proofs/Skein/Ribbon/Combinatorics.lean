import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# The abstract ribbon graph of a graph given by curves and squares

The strands of a closed graph given by framed curves and squares are the ribbons of an abstract
ribbon graph: the circles are its annuli, every arc is directed from its bottom base to its top
base, and the bases at the places of a coupon are the legs of that coupon.

## Main definitions

* `RibbonSkein.OtherBridge.graphOf`: the abstract graph.
* `RibbonSkein.OtherBridge.colouringOf`: its colouring.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour TangleEnd)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M)

/-- The number of the strand `e` as a ribbon. -/
def ribbonIndex : T.1.Strand ≃ Fin (T.1.numLoops + T.1.numEdges) :=
  finSumFinEquiv

/-- The base of a ribbon at the place `p` of the coupon `c`. -/
def legBase (c : Fin T.1.numCoupons) (p : (T.1.label c).Port) :
    Fin (T.1.numLoops + T.1.numEdges) × Bool :=
  (ribbonIndex T (Sum.inr (T.1.endpoint.symm (Sum.inl ⟨c, p⟩)).1),
    decide ((T.1.endpoint.symm (Sum.inl ⟨c, p⟩)).2 = 1))

theorem legBase_injective :
    Function.Injective fun x : Σ c, (T.1.label c).Port => legBase T x.1 x.2 := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have h₁' := (ribbonIndex T).injective h₁
  have h₂' : (T.1.endpoint.symm (Sum.inl x)).2 = (T.1.endpoint.symm (Sum.inl y)).2 := by
    have key : ∀ a b : Fin 2, decide (a = 1) = decide (b = 1) → a = b := by decide
    exact key _ _ h₂
  exact Sum.inl_injective (T.1.endpoint.symm.injective (Prod.ext (Sum.inr_injective h₁') h₂'))

/-- The bases at the places on one side of a coupon, from left to right. -/
def legsAt (c : Fin T.1.numCoupons) : Bool → List (Fin (T.1.numLoops + T.1.numEdges) × Bool)
  | false => List.ofFn fun j => legBase T c (Sum.inl j)
  | true => List.ofFn fun j => legBase T c (Sum.inr j)

theorem mem_legsAt_iff {c : Fin T.1.numCoupons} {top : Bool}
    {b : Fin (T.1.numLoops + T.1.numEdges) × Bool} :
    b ∈ legsAt T c top ↔ ∃ p : (T.1.label c).Port, p.isRight = top ∧ legBase T c p = b := by
  cases top <;> simp [legsAt, List.mem_ofFn]

/-- The abstract ribbon graph of the closed graph `T`. -/
def graphOf : RibbonGraphB where
  ribbons := T.1.numLoops + T.1.numEdges
  coupons := T.1.numCoupons
  dir _ := true
  annular r := ((ribbonIndex T).symm r).isLeft
  legs c top := legsAt T c top
  legs_nodup c top := by
    cases top
    · exact List.nodup_ofFn.2 fun i j h =>
        Sum.inl_injective (eq_of_heq (Sigma.mk.inj (legBase_injective T
          (a₁ := ⟨c, Sum.inl i⟩) (a₂ := ⟨c, Sum.inl j⟩) h)).2)
    · exact List.nodup_ofFn.2 fun i j h =>
        Sum.inr_injective (eq_of_heq (Sigma.mk.inj (legBase_injective T
          (a₁ := ⟨c, Sum.inr i⟩) (a₂ := ⟨c, Sum.inr j⟩) h)).2)
  legs_disjoint c top c' top' hne b hb hb' := by
    obtain ⟨p, rfl, rfl⟩ := (mem_legsAt_iff T).1 hb
    obtain ⟨q, rfl, hq⟩ := (mem_legsAt_iff T).1 hb'
    have h := legBase_injective T (a₁ := ⟨c', q⟩) (a₂ := ⟨c, p⟩) hq
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    exact hne (by rw [eq_of_heq h])
  annular_not_leg r e c top hr hmem := by
    obtain ⟨p, -, hp⟩ := (mem_legsAt_iff T).1 hmem
    obtain rfl := (Prod.mk.inj hp).1
    simp at hr

theorem graphOf_annular (e : T.1.Strand) :
    (graphOf T).annular (ribbonIndex T e) = e.isLeft :=
  congrArg Sum.isLeft ((ribbonIndex T).symm_apply_apply e)

/-- Every end of an arc of a closed graph is a leg at the place where it lies. -/
theorem exists_legBase_eq (i : Fin T.1.numEdges) (b : Fin 2) :
    ∃ c p, T.1.endpoint (i, b) = Sum.inl ⟨c, p⟩ ∧
      legBase T c p = (ribbonIndex T (Sum.inr i), decide (b = 1)) := by
  cases h : T.1.endpoint (i, b) with
  | inl x => exact ⟨x.1, x.2, rfl, by simp [legBase, ← h]⟩
  | inr e => exact Fin.elim0 (Fin.cast T.2 e)

/-- A closed graph has no free base. -/
theorem not_isFree_graphOf (b : Fin (graphOf T).ribbons × Bool) : ¬ (graphOf T).IsFree b := by
  rintro ⟨hann, hleg⟩
  obtain ⟨r, e⟩ := b
  obtain ⟨s, rfl⟩ : ∃ s, ribbonIndex T s = r := (ribbonIndex T).surjective r
  rw [graphOf_annular] at hann
  rcases s with i | i
  · simp at hann
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, decide (j = 1) = e := by
    cases e
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  obtain ⟨c, p, -, hp⟩ := exists_legBase_eq T i j
  exact hleg c p.isRight ((mem_legsAt_iff T).2 ⟨p, rfl, hp⟩)

/-- The colours of the ribbons. -/
def ribbonColour (r : Fin (T.1.numLoops + T.1.numEdges)) : V :=
  T.1.strandColour ((ribbonIndex T).symm r)

theorem ribbonColour_ribbonIndex (e : T.1.Strand) :
    ribbonColour T (ribbonIndex T e) = T.1.strandColour e :=
  congrArg T.1.strandColour ((ribbonIndex T).symm_apply_apply e)

/-- A leg contributes the object of its end. -/
theorem legColour_legBase (c : Fin T.1.numCoupons) (p : (T.1.label c).Port) :
    (graphOf T).legColour (ribbonColour T) (!p.isRight) (legBase T c p) =
      RibbonDiagramB.signedObj ((T.1.label c).portEnd p) := by
  obtain ⟨i, b, hib⟩ : ∃ i b, T.1.endpoint.symm (Sum.inl ⟨c, p⟩) = (i, b) := ⟨_, _, rfl⟩
  obtain ⟨hcol, hdir, -⟩ := T.1.attached i b c p ((Equiv.symm_apply_eq _).1 hib).symm
  have hb : legBase T c p = (ribbonIndex T (Sum.inr i), decide (b = 1)) := by
    simp [legBase, hib]
  rw [hb, hdir]
  simp only [RibbonGraphB.legColour]
  have hc : ribbonColour T (ribbonIndex T (Sum.inr i)) = ((T.1.label c).portEnd p).1 :=
    (ribbonColour_ribbonIndex T _).trans hcol
  rw [hc]
  rcases p with j | j <;>
    rcases hj : (T.1.label c).portEnd _ with ⟨X, _ | _⟩ <;>
    simp_all [RibbonGraphB.upward, graphOf, Canon.CouponLabel.arrives,
      Canon.CouponLabel.portEnd, RibbonDiagramB.signedObj]

theorem baseColour_false (c : Fin T.1.numCoupons) :
    (graphOf T).baseColour (ribbonColour T) c false = lineObj (T.1.label c).bottom := by
  refine congrArg RibbonGraphB.tensorList ?_
  refine ((List.map_ofFn).trans ?_).trans
    (congrArg (List.map _) (List.ofFn_get (T.1.label c).bottom))
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => legColour_legBase T c (Sum.inl j))

theorem baseColour_true (c : Fin T.1.numCoupons) :
    (graphOf T).baseColour (ribbonColour T) c true = lineObj (T.1.label c).top := by
  refine congrArg RibbonGraphB.tensorList ?_
  refine ((List.map_ofFn).trans ?_).trans
    (congrArg (List.map _) (List.ofFn_get (T.1.label c).top))
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => legColour_legBase T c (Sum.inr j))

/-- The colouring of the abstract graph of `T`. -/
def colouringOf : (graphOf T).Colouring V where
  ribbon := ribbonColour T
  coupon c :=
    eqToHom (baseColour_false T c) ≫ labelColour (T.1.label c) ≫
      eqToHom (baseColour_true T c).symm

omit [MonoidalCategory V] [RightRigidCategory V] in
theorem arrow_mk_eqToHom_comp {a b c d : V} (h : a = b) (f : b ⟶ c) (h' : c = d) :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h h'
  simp

/-- The colour of a coupon is that of its label. -/
theorem arrow_colouringOf (c : Fin T.1.numCoupons) :
    Arrow.mk ((colouringOf T).coupon c) = labelArrow (T.1.label c) :=
  arrow_mk_eqToHom_comp _ _ _

end RibbonSkein.OtherBridge
