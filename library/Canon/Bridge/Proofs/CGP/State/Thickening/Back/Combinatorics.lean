/-
The abstract ribbon graph of an embedded ribbon graph with free ends.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Bridge.Proofs.CGP.SlicedValue
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# The abstract ribbon graph of an embedded ribbon graph with free ends

The strands of an embedded ribbon graph, whose ends may be free, are the ribbons of an abstract
ribbon graph, directed by their parameters; the ends at the places of a coupon are its legs and
the free ends its free bases.  Colours and labels in the weight modules of the other part of the library come
from a colouring by the weight modules of this library.

## Main definitions

* `Canon.EmbeddedRibbonGraph.openGraph`: the abstract graph.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_end_of_isFree`: its free bases are the free ends.
* `CGP.Bridge.exists_openColouring`: the colouring.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph κ Coupon I M)

/-- The numbers of the strands as ribbons. -/
def ribbonEquiv : T.Strand ≃ Fin (T.numLoops + T.numEdges) :=
  finSumFinEquiv

/-- The base of a ribbon at a place of a coupon. -/
def portBase (x : Σ c, (T.label c).Port) : Fin (T.numLoops + T.numEdges) × Bool :=
  (T.ribbonEquiv (Sum.inr (T.endpoint.symm (Sum.inl x)).1),
    decide ((T.endpoint.symm (Sum.inl x)).2 = 1))

/-- The base at an attached end. -/
theorem portBase_of_endpoint {i : Fin T.numEdges} {b : Fin 2} {x : Σ c, (T.label c).Port}
    (h : T.endpoint (i, b) = Sum.inl x) :
    T.portBase x = (T.ribbonEquiv (Sum.inr i), decide (b = 1)) := by
  simp [portBase, ← h]

/-- Different places have different bases. -/
theorem portBase_injective : Function.Injective T.portBase := fun x y h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have key : ∀ a b : Fin 2, decide (a = 1) = decide (b = 1) → a = b := by decide
  exact Sum.inl_injective (T.endpoint.symm.injective
    (Prod.ext (Sum.inr_injective (T.ribbonEquiv.injective h₁)) (key _ _ h₂)))

/-- The bases at the places of one side of a coupon, from left to right. -/
def portBases (c : Fin T.numCoupons) : Bool → List (Fin (T.numLoops + T.numEdges) × Bool)
  | false => List.ofFn fun j => T.portBase ⟨c, Sum.inl j⟩
  | true => List.ofFn fun j => T.portBase ⟨c, Sum.inr j⟩

/-- The members of the lists of bases. -/
theorem mem_portBases {c : Fin T.numCoupons} {top : Bool}
    {b : Fin (T.numLoops + T.numEdges) × Bool} :
    b ∈ T.portBases c top ↔
      ∃ p : (T.label c).Port, p.isRight = top ∧ T.portBase ⟨c, p⟩ = b := by
  cases top <;> simp [portBases, List.mem_ofFn]

/-- **The abstract ribbon graph**: every ribbon runs with its parameter. -/
def openGraph : RibbonGraphB where
  ribbons := T.numLoops + T.numEdges
  coupons := T.numCoupons
  dir _ := true
  annular ρ := (T.ribbonEquiv.symm ρ).isLeft
  legs c top := T.portBases c top
  legs_nodup c top := by
    cases top
    · exact List.nodup_ofFn.2 fun i j h =>
        Sum.inl_injective (eq_of_heq (Sigma.mk.inj (T.portBase_injective h)).2)
    · exact List.nodup_ofFn.2 fun i j h =>
        Sum.inr_injective (eq_of_heq (Sigma.mk.inj (T.portBase_injective h)).2)
  legs_disjoint c top c' top' hne b hb hb' := by
    obtain ⟨p, rfl, rfl⟩ := T.mem_portBases.1 hb
    obtain ⟨q, rfl, hq⟩ := T.mem_portBases.1 hb'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (T.portBase_injective hq)
    exact hne (by rw [eq_of_heq h])
  annular_not_leg ρ e c top hρ hmem := by
    obtain ⟨p, -, hp⟩ := T.mem_portBases.1 hmem
    obtain rfl := (Prod.mk.inj hp).1
    simp at hρ

/-- The annuli are the closed strands. -/
theorem annular_openGraph (e : T.Strand) : T.openGraph.annular (T.ribbonEquiv e) = e.isLeft :=
  congrArg Sum.isLeft (T.ribbonEquiv.symm_apply_apply e)

/-- A free end is a free base. -/
theorem isFree_openGraph {i : Fin T.numEdges} {b : Fin 2} {k : Fin T.numEnds}
    (h : T.endpoint (i, b) = Sum.inr k) :
    T.openGraph.IsFree (T.ribbonEquiv (Sum.inr i), decide (b = 1)) := by
  refine ⟨(T.annular_openGraph _).trans rfl, fun c top hmem => ?_⟩
  obtain ⟨p, -, hp⟩ := T.mem_portBases.1 hmem
  obtain ⟨⟨j, b'⟩, hj⟩ := T.endpoint.surjective (Sum.inl ⟨c, p⟩)
  rw [T.portBase_of_endpoint hj] at hp
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hp
  obtain rfl : j = i := Sum.inr_injective (T.ribbonEquiv.injective h₁)
  obtain rfl : b' = b := by revert h₂; fin_cases b <;> fin_cases b' <;> simp
  exact Sum.inl_ne_inr (hj.symm.trans h)

/-- **A free base is a free end.** -/
theorem exists_end_of_isFree {p : Fin (T.numLoops + T.numEdges) × Bool}
    (hp : T.openGraph.IsFree p) :
    ∃ (i : Fin T.numEdges) (b : Fin 2) (k : Fin T.numEnds),
      p = (T.ribbonEquiv (Sum.inr i), decide (b = 1)) ∧ T.endpoint (i, b) = Sum.inr k := by
  obtain ⟨ρ, e⟩ := p
  obtain ⟨s, rfl⟩ := T.ribbonEquiv.surjective ρ
  rcases s with i | i
  · exact absurd ((T.annular_openGraph (Sum.inl i)).symm.trans hp.1) (by simp)
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, decide (b = 1) = e := by
    cases e
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  cases h : T.endpoint (i, b) with
  | inl x =>
    exact absurd (T.mem_portBases.2 ⟨x.2, rfl, T.portBase_of_endpoint h⟩)
      (hp.2 x.1 x.2.isRight)
  | inr k => exact ⟨i, b, k, rfl, h⟩

/-- The ends that the legs bring to a coupon are those of its label. -/
theorem map_portBases {κ' : Type*} (col : κ → κ') (c : Fin T.numCoupons) (top : Bool) :
    (T.openGraph.baseEnds (fun ρ => col (T.strandColour (T.ribbonEquiv.symm ρ))) c top) =
      (bif top then (T.label c).top else (T.label c).bottom).map (Prod.map col id) := by
  have key : ∀ (p : (T.label c).Port),
      (col (T.strandColour (T.ribbonEquiv.symm (T.portBase ⟨c, p⟩).1)),
        T.openGraph.upward (T.portBase ⟨c, p⟩) !p.isRight) =
        Prod.map col id ((T.label c).portEnd p) := by
    intro p
    obtain ⟨⟨i, b⟩, hib⟩ := T.endpoint.surjective (Sum.inl ⟨c, p⟩)
    obtain ⟨hcol, hdir, -⟩ := T.attached i b c p hib
    rw [T.portBase_of_endpoint hib]
    refine Prod.ext ?_ ?_
    · show col (T.strandColour (T.ribbonEquiv.symm (T.ribbonEquiv (Sum.inr i)))) = _
      rw [Equiv.symm_apply_apply]
      exact congrArg col hcol
    · show ((decide (b = 1) == true) == !p.isRight) = _
      rw [hdir]
      rcases p with j | j
      · cases h : ((T.label c).bottom.get j).2 <;>
          simp_all [CouponLabel.arrives, CouponLabel.portEnd]
      · cases h : ((T.label c).top.get j).2 <;>
          simp_all [CouponLabel.arrives, CouponLabel.portEnd]
  cases top
  · refine ((List.map_ofFn).trans ?_).trans
      (congrArg (List.map _) (List.ofFn_get (T.label c).bottom))
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => key (Sum.inl j))
  · refine ((List.map_ofFn).trans ?_).trans
      (congrArg (List.map _) (List.ofFn_get (T.label c).top))
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => key (Sum.inr j))

end Canon.EmbeddedRibbonGraph

namespace CGP.Bridge

open Canon (EmbeddedRibbonGraph UnrolledWeightModule CouponColour endObject)
open QuantumGroup.UnrolledSl2

attribute [local instance] weightRibbon

variable {r : ℕ} [r.AtLeastTwo] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M)

/-- **The colouring of the abstract graph**: its colours and labels translate to those of the
graph. -/
theorem exists_openColouring :
    ∃ K : T.openGraph.Colouring (WeightModuleB r),
      (∀ e, K.ribbon (T.ribbonEquiv e) = ofOtherObj (T.strandColour e)) ∧
      ∀ c, ((transfer r).labelling K).lab c = T.label c := by
  let col : Fin T.openGraph.ribbons → WeightModuleB r := fun ρ =>
    ofOtherObj (T.strandColour (T.ribbonEquiv.symm ρ))
  have key : ∀ c, ∃ f : T.openGraph.baseColour col c false ⟶ T.openGraph.baseColour col c true,
      (transfer r).boxLabel (T.openGraph.baseEnds col c false) (T.openGraph.baseEnds col c true)
        (T.openGraph.baseColour_eq col c false) (T.openGraph.baseColour_eq col c true) f =
          T.label c := by
    intro c
    have hs : ∀ top, (T.openGraph.baseEnds col c top).map
        (Prod.map (toOtherModule r).obj id) =
          bif top then (T.label c).top else (T.label c).bottom := fun top => by
      rw [T.map_portBases ofOtherObj c top, List.map_map]
      refine (List.map_congr_left fun a _ => ?_).trans (List.map_id _)
      exact Prod.ext (toOtherObj_ofOtherObj a.1) rfl
    obtain ⟨f₀, hf₀⟩ := (transfer r).translateCoupon_surjective
      (cast (congrArg₂ (CouponColour (UnrolledWeightModule r)) (hs false).symm (hs true).symm)
        (T.label c).box)
    refine ⟨eqToHom (T.openGraph.baseColour_eq col c false) ≫
      (RibbonGraphB.endsTensorIso _).hom ≫ f₀ ≫ (RibbonGraphB.endsTensorIso _).inv ≫
        eqToHom (T.openGraph.baseColour_eq col c true).symm, ?_⟩
    refine Canon.CouponLabel.ext (hs false) (hs true) ?_
    show HEq ((transfer r).translateCoupon ((RibbonGraphB.endsTensorIso _).inv ≫ _)) _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [hf₀]
    exact cast_heq _ _
  choose f hf using key
  exact ⟨⟨col, f⟩, fun e => congrArg (fun x => ofOtherObj (T.strandColour x))
    (T.ribbonEquiv.symm_apply_apply e), hf⟩

end CGP.Bridge

end
