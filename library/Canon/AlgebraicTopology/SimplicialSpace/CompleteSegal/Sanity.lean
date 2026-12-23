import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal
import Canon.Lemmas.HigherCat.DiscreteComplete
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

universe u v

section IteratedFibre

/-! ### The mapping space as an iterated homotopy fibre product -/

open CategoryTheory Opposite Simplicial unitInterval

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u}) (x y : X _⦋0⦌)

/-- The homotopy fibre product `{x} ×ʰ_{X₀} X₁` of the point `x` and the source map
`d₁ : X₁ → X₀`: a point of it is an edge `f` with a path in `X₀` from `x` to the source of
`f`. -/
abbrev SourceFibre : Type u :=
  ContinuousMap.HomotopyPullback (ContinuousMap.const PUnit.{u + 1} x) (X.δ 1).hom

/-- The edge of a point of `{x} ×ʰ_{X₀} X₁`. -/
def SourceFibre.edge : C(X.SourceFibre x, X _⦋1⦌) :=
  ⟨fun w => w.1.2.2, continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- The iterated homotopy fibre product `{x} ×ʰ_{X₀} X₁ ×ʰ_{X₀} {y}`, the homotopy fibre
product of `{x} ×ʰ_{X₀} X₁`, mapped to `X₀` by the target `d₀` of its edge, and the point `y`:
a point of it is an edge `f` with a path in `X₀` from `x` to the source of `f` and a path in
`X₀` from the target of `f` to `y`. -/
abbrev IteratedFibre : Type u :=
  ContinuousMap.HomotopyPullback ((X.δ 0).hom.comp (SourceFibre.edge X x))
    (ContinuousMap.const PUnit.{u + 1} y)

/-- The mapping space from `x` to `y` is homeomorphic to the iterated homotopy fibre product
`{x} ×ʰ_{X₀} X₁ ×ʰ_{X₀} {y}`: a point of the mapping space, an edge `f` with a path in
`X₀ × X₀` from `(source of f, target of f)` to `(x, y)`, goes to `f` with the reverse of the
first component of the path and with its second component. -/
def mappingSpaceHomeomorphIteratedFibre : X.MappingSpace x y ≃ₜ X.IteratedFibre x y where
  toFun w := ⟨(ContinuousMap.snd.comp w.1.1,
    (⟨((ContinuousMap.fst.comp w.1.1).comp ⟨σ, continuous_symm⟩, (PUnit.unit, w.1.2.1)),
      by simpa using congrArg _root_.Prod.fst w.2.2, by simpa using congrArg _root_.Prod.fst w.2.1⟩,
      PUnit.unit)), congrArg _root_.Prod.snd w.2.1, congrArg _root_.Prod.snd w.2.2⟩
  invFun v := ⟨((v.1.2.1.1.1.comp ⟨σ, continuous_symm⟩).prodMk v.1.1,
      (v.1.2.1.1.2.2, PUnit.unit)),
    Prod.ext (by simpa using v.1.2.1.2.2) v.2.1, Prod.ext (by simpa using v.1.2.1.2.1) v.2.2⟩
  left_inv w := Subtype.ext (Prod.ext (ContinuousMap.ext fun t => by simp) rfl)
  right_inv v := Subtype.ext (Prod.ext rfl (Prod.ext
    (Subtype.ext (Prod.ext (ContinuousMap.ext fun t => by simp) rfl)) rfl))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk
      ((ContinuousMap.continuous_postcomp ContinuousMap.snd).comp
        (continuous_fst.comp continuous_subtype_val))
      (Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk
        ((ContinuousMap.continuous_precomp _).comp
          ((ContinuousMap.continuous_postcomp ContinuousMap.fst).comp
            (continuous_fst.comp continuous_subtype_val)))
        (continuous_const.prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))) _)
        continuous_const)) _
  continuous_invFun := by
    have h₁ : Continuous fun v : X.IteratedFibre x y => v.1.2.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    have h₂ : Continuous fun v : X.IteratedFibre x y => v.1.1 :=
      continuous_fst.comp continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.prodMk
        (continuous_eval.comp ((h₁.comp continuous_fst).prodMk
          (continuous_symm.comp continuous_snd)))
        (continuous_eval.comp ((h₂.comp continuous_fst).prodMk continuous_snd))))
      (Continuous.prodMk ((SourceFibre.edge X x).continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) continuous_const)) _

/-- The homeomorphism from the mapping space to the iterated homotopy fibre product carries the
point given by an edge `f` from `x` to `y`, the edge with the constant path, to the image of
`f` under the two canonical maps from fibre products to homotopy fibre products. -/
theorem mappingSpaceHomeomorphIteratedFibre_toHomotopyPullback (f : X _⦋1⦌) (h₁ : x = X.δ 1 f)
    (h₀ : X.δ 0 f = y) :
    X.mappingSpaceHomeomorphIteratedFibre x y
        (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
          (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), _root_.Prod.ext h₁.symm h₀⟩) =
      ContinuousMap.toHomotopyPullback ((X.δ 0).hom.comp (SourceFibre.edge X x))
        (ContinuousMap.const PUnit y)
        ⟨(ContinuousMap.toHomotopyPullback (ContinuousMap.const PUnit x) (X.δ 1).hom
          ⟨(PUnit.unit, f), h₁⟩, PUnit.unit), h₀⟩ := by
  subst h₁ h₀
  rfl

end CategoryTheory.SimplicialObject

end IteratedFibre

section DiscreteLevels

/-! ### Mapping spaces of simplicial spaces with discrete levels -/

open CategoryTheory Opposite Simplicial unitInterval

namespace SSet

variable {Y : SSet.{u}} {x y z : Y _⦋0⦌}

instance discreteTopology_comp_discrete (n : SimplexCategoryᵒᵖ) :
    DiscreteTopology ((Y ⋙ TopCat.discrete).obj n) :=
  ⟨rfl⟩

/-- A path in a discrete space is constant. -/
theorem _root_.ContinuousMap.eq_of_discreteTopology {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] (γ : C(I, D)) (s t : I) : γ s = γ t :=
  PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous

/-- The path of a point of a mapping space of a simplicial space with discrete levels is
constant at the pair of end points. -/
theorem mappingSpace_path_eq (w : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y)
    (t : I) : w.1.1 t = (x, y) :=
  (w.1.1.eq_of_discreteTopology t 1).trans w.2.2

/-- The edge of a point of a mapping space of a simplicial space with discrete levels runs
between the two end points. -/
def mappingSpaceEdge (w : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y) :
    Y.Edge x y :=
  Edge.mk w.1.2.1
    (congrArg Prod.fst (w.2.1.symm.trans (mappingSpace_path_eq w 0)))
    (congrArg Prod.snd (w.2.1.symm.trans (mappingSpace_path_eq w 0)))

/-- The point of the mapping space given by an edge: the edge with the constant path. -/
def edgeMappingPoint (e : Y.Edge x y) : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y :=
  ContinuousMap.toHomotopyPullback
    ((SimplicialObject.δ (Y ⋙ TopCat.discrete) 1).hom.prodMk
      (SimplicialObject.δ (Y ⋙ TopCat.discrete) 0).hom)
    (ContinuousMap.const PUnit.{u + 1}
      ((x, y) : (Y ⋙ TopCat.discrete).obj (op ⦋0⦌) × (Y ⋙ TopCat.discrete).obj (op ⦋0⦌)))
    ⟨(e.edge, PUnit.unit), Prod.ext e.src_eq e.tgt_eq⟩

@[simp]
theorem mappingSpaceEdge_edgeMappingPoint (e : Y.Edge x y) :
    mappingSpaceEdge (edgeMappingPoint e) = e :=
  Edge.ext rfl

/-- Two points of a mapping space of a simplicial space with discrete levels with the same
edge are equal. -/
theorem mappingSpace_ext {w w' : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y}
    (h : w.1.2.1 = w'.1.2.1) : w = w' :=
  Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => (mappingSpace_path_eq w t).trans (mappingSpace_path_eq w' t).symm)
    (Prod.ext h (Subsingleton.elim _ _)))

@[simp]
theorem edgeMappingPoint_mappingSpaceEdge
    (w : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y) :
    edgeMappingPoint (mappingSpaceEdge w) = w :=
  mappingSpace_ext rfl

/-- Two points of a mapping space of a simplicial space with discrete levels have the same
class exactly when they have the same edge. -/
theorem mk_mappingSpace_eq_iff {w w' : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y} :
    ZerothHomotopy.mk w = ZerothHomotopy.mk w' ↔ w.1.2.1 = w'.1.2.1 := by
  refine ⟨fun h => ?_, fun h => congrArg _ (mappingSpace_ext h)⟩
  obtain ⟨γ⟩ := (Quotient.exact h : Joined w w')
  have hc : Continuous fun v : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y =>
      v.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  simpa using ContinuousMap.eq_of_discreteTopology ⟨_, hc.comp γ.continuous⟩ 0 1

/-- The classes of the points of the mapping space from `x` to `y` of the simplicial space with
discrete levels of a simplicial set `Y` are the edges of `Y` from `x` to `y`. -/
def mappingClassesEquivEdge (x y : Y _⦋0⦌) :
    ZerothHomotopy (SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y) ≃ Y.Edge x y where
  toFun := Quotient.lift mappingSpaceEdge fun _ _ h =>
    Edge.ext (mk_mappingSpace_eq_iff.1 (Quotient.sound h))
  invFun e := ZerothHomotopy.mk (edgeMappingPoint e)
  left_inv a := Quotient.inductionOn a fun w => congrArg _ (edgeMappingPoint_mappingSpaceEdge w)
  right_inv e := mappingSpaceEdge_edgeMappingPoint e

@[simp]
theorem mappingClassesEquivEdge_mk (w : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y) :
    mappingClassesEquivEdge x y (ZerothHomotopy.mk w) = mappingSpaceEdge w :=
  rfl

/-- In a simplicial space with discrete levels, a class of the mapping space from `x` to `y` is
the class of an edge `f` exactly when `f` is the edge of that class. -/
theorem isClassOf_comp_discrete_iff (f : Y _⦋1⦌)
    (a : SimplicialObject.MappingClasses (Y ⋙ TopCat.discrete) x y) :
    SimplicialObject.IsClassOf (Y ⋙ TopCat.discrete) f a ↔
      (mappingClassesEquivEdge x y a).edge = f := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · induction a using Quotient.inductionOn with | _ w
    rintro rfl
    exact ⟨w.2.1.symm.trans (mappingSpace_path_eq w 0), mk_mappingSpace_eq_iff.2 rfl⟩

/-- In a simplicial space with discrete levels, a class is a composite of two classes exactly
when some `2`-simplex has the edges of the three classes as its faces. -/
theorem composes_comp_discrete_iff
    (a : SimplicialObject.MappingClasses (Y ⋙ TopCat.discrete) x y)
    (b : SimplicialObject.MappingClasses (Y ⋙ TopCat.discrete) y z)
    (c : SimplicialObject.MappingClasses (Y ⋙ TopCat.discrete) x z) :
    SimplicialObject.Composes (Y ⋙ TopCat.discrete) a b c ↔
      Nonempty (Edge.CompStruct (mappingClassesEquivEdge x y a) (mappingClassesEquivEdge y z b)
        (mappingClassesEquivEdge x z c)) := by
  constructor
  · rintro ⟨s, p, q, r, hp, hq, hr, -, rfl, rfl, rfl⟩
    exact ⟨Edge.CompStruct.mk s hp.symm hq.symm hr.symm⟩
  · induction a using Quotient.inductionOn with | _ p
    induction b using Quotient.inductionOn with | _ q
    induction c using Quotient.inductionOn with | _ r
    rintro ⟨h⟩
    refine ⟨h.simplex, p, q, r, h.d₂.symm, h.d₀.symm, h.d₁.symm, fun t => ?_, rfl, rfl, rfl⟩
    rw [mappingSpace_path_eq p t, mappingSpace_path_eq q t, mappingSpace_path_eq r t]
    exact ⟨rfl, rfl, rfl⟩

/-- In the simplicial space with discrete levels of a simplicial set, an edge `e` from `x` to
`y` is invertible exactly when some edge `g` from `y` to `x` composes with it, through
`2`-simplices, to the degenerate edge of `x` on one side and to the degenerate edge of `y` on
the other. -/
theorem isInvertible_comp_discrete_iff (e : Y.Edge x y) :
    SimplicialObject.IsInvertible (Y ⋙ TopCat.discrete) e.edge ↔
      ∃ g : Y.Edge y x, Nonempty (Edge.CompStruct e g (Edge.id x)) ∧
        Nonempty (Edge.CompStruct g e (Edge.id y)) := by
  constructor
  · rintro ⟨x', y', a, b, ex, ey, ha, hx, hy, hab, hba⟩
    obtain ⟨h, -⟩ := id ha
    obtain rfl : x' = x := (congrArg Prod.fst h).symm.trans e.src_eq
    obtain rfl : y' = y := (congrArg Prod.snd h).symm.trans e.tgt_eq
    have ea : mappingClassesEquivEdge x' y' a = e :=
      Edge.ext ((isClassOf_comp_discrete_iff _ _).1 ha)
    have ex' : mappingClassesEquivEdge x' x' ex = Edge.id x' :=
      Edge.ext ((isClassOf_comp_discrete_iff _ _).1 hx)
    have ey' : mappingClassesEquivEdge y' y' ey = Edge.id y' :=
      Edge.ext ((isClassOf_comp_discrete_iff _ _).1 hy)
    refine ⟨mappingClassesEquivEdge y' x' b, ?_, ?_⟩
    · rw [← ea, ← ex']
      exact (composes_comp_discrete_iff a b ex).1 hab
    · rw [← ea, ← ey']
      exact (composes_comp_discrete_iff b a ey).1 hba
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨x, y, (mappingClassesEquivEdge x y).symm e, (mappingClassesEquivEdge y x).symm g,
      (mappingClassesEquivEdge x x).symm (Edge.id x),
      (mappingClassesEquivEdge y y).symm (Edge.id y),
      (isClassOf_comp_discrete_iff _ _).2 (by rw [Equiv.apply_symm_apply]),
      (isClassOf_comp_discrete_iff _ _).2 (by rw [Equiv.apply_symm_apply]; rfl),
      (isClassOf_comp_discrete_iff _ _).2 (by rw [Equiv.apply_symm_apply]; rfl),
      (composes_comp_discrete_iff _ _ _).2 ?_, (composes_comp_discrete_iff _ _ _).2 ?_⟩
    · simpa only [Equiv.apply_symm_apply] using h₁
    · simpa only [Equiv.apply_symm_apply] using h₂

end SSet

namespace CategoryTheory.nerve

variable {C : Type u} [SmallCategory C]

/-- In the nerve of a category, taken as a simplicial space with discrete levels, the edge of a
morphism `f` is invertible exactly when `f` is an isomorphism. -/
theorem isInvertible_comp_discrete_iff {a b : C} (f : a ⟶ b) :
    SimplicialObject.IsInvertible (nerve C ⋙ TopCat.discrete) (ComposableArrows.mk₁ f) ↔
      IsIso f := by
  refine (SSet.isInvertible_comp_discrete_iff (nerve.edgeMk f)).trans ⟨?_, fun hf => ?_⟩
  · rintro ⟨g, h₁, h₂⟩
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    rw [← nerve.edgeMk_id] at h₁ h₂
    exact ⟨g, (nerve.nonempty_compStruct_iff f g (𝟙 a)).1 h₁,
      (nerve.nonempty_compStruct_iff g f (𝟙 b)).1 h₂⟩
  · refine ⟨nerve.edgeMk (inv f), ?_, ?_⟩
    · rw [← nerve.edgeMk_id]
      exact (nerve.nonempty_compStruct_iff f (inv f) (𝟙 a)).2 (IsIso.hom_inv_id f)
    · rw [← nerve.edgeMk_id]
      exact (nerve.nonempty_compStruct_iff (inv f) f (𝟙 b)).2 (IsIso.inv_hom_id f)

end CategoryTheory.nerve

end DiscreteLevels

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology

namespace CompleteSegalSanity

/-- Pointwise `rfl` for maps out of `Fin n`. -/
macro "fin_rfl" : tactic => `(tactic| (apply funext; intro i; fin_cases i <;> rfl))

/-- Points joined in `A` have equal images in a discrete space. -/
theorem eq_of_mk_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    {a a' : A} (h : ZerothHomotopy.mk a = ZerothHomotopy.mk a') (g : A → B) (hg : Continuous g) :
    g a = g a' := by
  obtain ⟨γ⟩ := (Quotient.exact h : Joined a a').map hg
  simpa using PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
    (x := 0) (y := 1)

/-- The class `[f] ∈ π₀ Map(x, y)` of an edge with endpoints `(x, y)`. -/
def cls (X : SimplicialObject TopCat.{u}) (f : X _⦋1⦌) {x y : X _⦋0⦌}
    (h : (X.δ 1 f, X.δ 0 f) = (x, y)) : ZerothHomotopy (X.MappingSpace x y) :=
  ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), h⟩)

/-- The nerve of the free-living isomorphism on `T` (codiscrete groupoid), discrete. -/
abbrev codiscrete (T : Type) : SimplicialObject TopCat.{0} :=
  ({ obj := fun n => Fin (n.unop.len + 1) → T
     map := fun f => TypeCat.ofHom fun v => v ∘ f.unop.toOrderHom
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl } : SimplexCategoryᵒᵖ ⥤ Type) ⋙ TopCat.discrete

/-- The nerve of the poset `[1] = {0 < 1}`, discrete. -/
abbrev interval : SimplicialObject TopCat.{0} :=
  ({ obj := fun n => Fin (n.unop.len + 1) →o Fin 2
     map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl } : SimplexCategoryᵒᵖ ⥤ Type) ⋙ TopCat.discrete

/-- Simplices of the nerve of the monoid `End ℕ` (multiplication is composition). -/
abbrev EndSimplex (n : ℕ) : Type :=
  {F : ∀ i j : Fin (n + 1), i ≤ j → Function.End ℕ // (∀ i, F i i le_rfl = 1) ∧
    ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), F i k (hij.trans hjk) = F j k hjk * F i j hij}

/-- The nerve of the monoid `End ℕ`, discrete. -/
abbrev endNerve : SimplicialObject TopCat.{0} :=
  ({ obj := fun n => EndSimplex n.unop.len
     map := fun f => TypeCat.ofHom fun F => ⟨fun _ _ h => F.1 _ _ (f.unop.toOrderHom.monotone h),
       fun _ => F.2.1 _, fun _ _ _ _ _ => F.2.2 _ _ _ _ _⟩
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl } : SimplexCategoryᵒᵖ ⥤ Type) ⋙ TopCat.discrete

/-- The edge `succ` of the nerve of `End ℕ`: a split mono (left inverse `pred`), not split epi. -/
def succEdge : endNerve _⦋1⦌ :=
  (⟨fun i j _ => if i = j then 1 else Nat.succ, fun _ => if_pos rfl, by
    intro i j k h₁ h₂
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      ((try rfl); (try exact absurd h₁ (by decide));
        (try exact absurd h₂ (by decide)))⟩ : EndSimplex 1)

/-- Vertices and edges of the free-living isomorphism. -/
def v₀ : (codiscrete Bool) _⦋0⦌ := (![false] : Fin 1 → Bool)
/-- The second vertex. -/
def v₁ : (codiscrete Bool) _⦋0⦌ := (![true] : Fin 1 → Bool)
/-- The edge `0 → 1`. -/
def e₀₁ : (codiscrete Bool) _⦋1⦌ := (![false, true] : Fin 2 → Bool)
/-- The edge `1 → 0`. -/
def e₁₀ : (codiscrete Bool) _⦋1⦌ := (![true, false] : Fin 2 → Bool)

/-- A nonunital one-object category: the semigroup `(ℕ+, +)`. -/
inductive PNatCat : Type
/-- The object. -/
| star

/-- Composition is addition of positive naturals: a nonunital category with no identity
(`pnatCat_no_identity`). -/
instance pnatCatNonUnitalCategory : NonUnitalCategory.{0} PNatCat where
  Hom _ _ := ℕ+
  comp f g := f + g
  assoc f g h := by simp [add_assoc]

section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Characterisation: the path of the image of `(y, z)` is constant at the common value
`p y = q z` (in particular at `q z`, the end it must reach). -/
theorem toHomotopyPullback_path (p : C(Y, X)) (q : C(Z, X)) (x : {x : Y × Z // p x.1 = q x.2})
    (t : I) : (ContinuousMap.toHomotopyPullback p q x).1.1 t = q x.1.2 :=
  x.2

/-- Characterisation: the canonical map is injective (it remembers the point `(y, z)`). -/
theorem toHomotopyPullback_injective (p : C(Y, X)) (q : C(Z, X)) :
    Function.Injective (ContinuousMap.toHomotopyPullback p q) := fun _ _ h =>
  Subtype.ext (congrArg (fun w => w.1.2) h)

/-- Characterisation: the canonical map keeps the point: the image of `(y, z)` lies over
`(y, z)`, with `y` first. -/
theorem toHomotopyPullback_point (p : C(Y, X)) (q : C(Z, X)) (x : {x : Y × Z // p x.1 = q x.2}) :
    (ContinuousMap.toHomotopyPullback p q x).1.2 = x.1 :=
  rfl

/-- Value: for the two constant maps `Bool → Unit`, whose fibre product is all of `Bool × Bool`,
the image of `(true, false)` lies over `(true, false)`, in this order. -/
theorem toHomotopyPullback_point_bool :
    (ContinuousMap.toHomotopyPullback (ContinuousMap.const Bool ()) (ContinuousMap.const Bool ())
      ⟨(true, false), rfl⟩).1.2 = (true, false) :=
  rfl

/-- Characterisation: the image of the canonical map is the set of triples `(y, z, γ)` whose
path `γ` is constant. -/
theorem range_toHomotopyPullback (p : C(Y, X)) (q : C(Z, X)) :
    Set.range (ContinuousMap.toHomotopyPullback p q) = {w | ∀ t, w.1.1 t = w.1.1 0} := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩ t
    rfl
  · intro hw
    refine ⟨⟨w.1.2, (w.2.1.symm.trans (hw 1).symm).trans w.2.2⟩, ?_⟩
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl)
    exact w.2.1.symm.trans (hw t).symm

end

/-- Characterisation: every 2-simplex `s` witnesses `[d₀ s] ∘ [d₂ s] = [d₁ s]` in `hX`. -/
theorem composes_of_faces (X : SimplicialObject TopCat.{u}) (s : X _⦋2⦌) {x y z : X _⦋0⦌}
    {a : ZerothHomotopy (X.MappingSpace x y)} {b : ZerothHomotopy (X.MappingSpace y z)}
    {c : ZerothHomotopy (X.MappingSpace x z)} (ha : X.IsClassOf (X.δ 2 s) a)
    (hb : X.IsClassOf (X.δ 0 s) b) (hc : X.IsClassOf (X.δ 1 s) c) : X.Composes a b c := by
  obtain ⟨h₁, rfl⟩ := ha
  obtain ⟨h₂, rfl⟩ := hb
  obtain ⟨h₃, rfl⟩ := hc
  exact ⟨s, ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 2 s, PUnit.unit), h₁⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 0 s, PUnit.unit), h₂⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 1 s, PUnit.unit), h₃⟩, rfl, rfl, rfl,
    fun _ => ⟨(congrArg Prod.fst h₁).trans (congrArg Prod.fst h₃).symm,
      (congrArg Prod.snd h₁).trans (congrArg Prod.fst h₂).symm,
      (congrArg Prod.snd h₂).trans (congrArg Prod.snd h₃).symm⟩, rfl, rfl, rfl⟩

/-- Characterisation: identities `s₀ x` are invertible, in every simplicial space. -/
theorem isInvertible_σ (X : SimplicialObject TopCat.{u}) (x : X _⦋0⦌) :
    X.IsInvertible (X.σ 0 x) := by
  have h₀ : X.δ 0 (X.σ 0 x) = x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have h₁ : X.δ 1 (X.σ 0 x) = x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 0) (i := 0)) x
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₀ : X.δ 0 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 1) (i := 0)) (X.σ 0 x)
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₁ : X.δ 1 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom (X.δ_comp_σ_succ (n := 1) (i := 0)) (X.σ 0 x)
    rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have k₂ : X.δ 2 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom
      (X.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) (X.σ 0 x)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁] at this
    exact this
  have hx : (X.δ 1 (X.σ 0 x), X.δ 0 (X.σ 0 x)) = (x, x) := Prod.ext h₁ h₀
  have ha : X.IsClassOf (X.σ 0 x) (cls X _ hx) := ⟨hx, rfl⟩
  have hc : X.Composes (cls X _ hx) (cls X _ hx) (cls X _ hx) :=
    composes_of_faces X _ (by rw [k₂]; exact ha) (by rw [k₀]; exact ha) (by rw [k₁]; exact ha)
  exact ⟨x, x, _, _, _, _, ha, ha, ha, hc, hc⟩

/-- In the nerve of the free-living isomorphism `0 ≅ 1` (`codiscrete Bool`), the edge `0 → 1` is
invertible (its inverse is `1 → 0`; the 2-simplices `(0, 1, 0)` and `(1, 0, 1)` witness the
composites). -/
theorem isInvertible_codiscrete : (codiscrete Bool).IsInvertible e₀₁ := by
  have hf : ((codiscrete Bool).δ 1 e₀₁, (codiscrete Bool).δ 0 e₀₁) = (v₀, v₁) :=
    Prod.ext (by fin_rfl) (by fin_rfl)
  have hg : ((codiscrete Bool).δ 1 e₁₀, (codiscrete Bool).δ 0 e₁₀) = (v₁, v₀) :=
    Prod.ext (by fin_rfl) (by fin_rfl)
  have hx : ((codiscrete Bool).δ 1 ((codiscrete Bool).σ 0 v₀),
      (codiscrete Bool).δ 0 ((codiscrete Bool).σ 0 v₀)) = (v₀, v₀) :=
    Prod.ext (by fin_rfl) (by fin_rfl)
  have hy : ((codiscrete Bool).δ 1 ((codiscrete Bool).σ 0 v₁),
      (codiscrete Bool).δ 0 ((codiscrete Bool).σ 0 v₁)) = (v₁, v₁) :=
    Prod.ext (by fin_rfl) (by fin_rfl)
  let s : (codiscrete Bool) _⦋2⦌ := (![false, true, false] : Fin 3 → Bool)
  let t : (codiscrete Bool) _⦋2⦌ := (![true, false, true] : Fin 3 → Bool)
  refine ⟨v₀, v₁, cls _ _ hf, cls _ _ hg, cls _ _ hx, cls _ _ hy, ⟨hf, rfl⟩, ⟨hx, rfl⟩, ⟨hy, rfl⟩,
    composes_of_faces _ s ?_ ?_ ?_, composes_of_faces _ t ?_ ?_ ?_⟩
  · rw [show (codiscrete Bool).δ 2 s = e₀₁ by fin_rfl]; exact ⟨hf, rfl⟩
  · rw [show (codiscrete Bool).δ 0 s = e₁₀ by fin_rfl]; exact ⟨hg, rfl⟩
  · rw [show (codiscrete Bool).δ 1 s = (codiscrete Bool).σ 0 v₀ by fin_rfl]; exact ⟨hx, rfl⟩
  · rw [show (codiscrete Bool).δ 2 t = e₁₀ by fin_rfl]; exact ⟨hg, rfl⟩
  · rw [show (codiscrete Bool).δ 0 t = e₀₁ by fin_rfl]; exact ⟨hf, rfl⟩
  · rw [show (codiscrete Bool).δ 1 t = (codiscrete Bool).σ 0 v₁ by fin_rfl]; exact ⟨hy, rfl⟩

/-- Non-instance: in the nerve of the monoid `End ℕ`, `succ` has a left inverse (`pred`) but no
right inverse, so it is not invertible: a one-sided inverse does not suffice. -/
theorem not_isInvertible_succ : ¬ endNerve.IsInvertible succEdge := by
  rintro ⟨x, y, a, b, ex, ey, ⟨hf, rfl⟩, -, ⟨hy, rfl⟩, -, s, p, q, r, -, hq, hr, -, -, hqa, hre⟩
  have : DiscreteTopology (endNerve _⦋1⦌) := ⟨rfl⟩
  have e₀ : endNerve.δ 0 s = succEdge := hq.symm.trans (eq_of_mk_eq hqa (fun w => w.1.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  have e₁ : endNerve.δ 1 s = endNerve.σ 0 y := hr.symm.trans (eq_of_mk_eq hre (fun w => w.1.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  have h₁₂ : (s : EndSimplex 2).1 1 2 (by decide) = Nat.succ :=
    congrArg (fun w : endNerve _⦋1⦌ => (w : EndSimplex 1).1 0 1 (by decide)) e₀
  have hy₁ : ∀ (i j : Fin 1) (h : i ≤ j), (y : EndSimplex 0).1 i j h = 1 := by
    intro i j h
    obtain rfl : i = j := Subsingleton.elim i j
    exact (y : EndSimplex 0).2.1 i
  have h₀₂ : (s : EndSimplex 2).1 0 2 (by decide) = 1 :=
    (congrArg (fun w : endNerve _⦋1⦌ => (w : EndSimplex 1).1 0 1 (by decide)) e₁).trans
      (hy₁ _ _ _)
  have key := (s : EndSimplex 2).2.2 0 1 2 (by decide) (by decide)
  rw [h₀₂, h₁₂] at key
  exact Nat.succ_ne_zero _ (congrFun key 0).symm

/-- Non-instance: the edge `0 → 1` of the nerve of `[1]` is not in `Z` (there is no point of
`Map(1, 0)`), so `Z` is not all of `X₁`. -/
theorem not_mem_invertibles_interval :
    (OrderHom.id : Fin 2 →o Fin 2) ∉ interval.invertibles := by
  rintro ⟨x, y, a, b, ex, ey, ⟨hf, -⟩, -, -, -, s, p, q, r, -⟩
  have : DiscreteTopology (interval _⦋0⦌) := ⟨rfl⟩
  have hc : p.1.1 0 = p.1.1 1 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) p.1.1.continuous
  rw [p.2.1, p.2.2] at hc
  have hs : interval.δ 1 p.1.2.1 = interval.δ 0 (OrderHom.id : Fin 2 →o Fin 2) :=
    (congrArg Prod.fst hc).trans (congrArg Prod.snd hf).symm
  have ht : interval.δ 0 p.1.2.1 = interval.δ 1 (OrderHom.id : Fin 2 →o Fin 2) :=
    (congrArg Prod.snd hc).trans (congrArg Prod.fst hf).symm
  have e₀ : (show Fin 2 →o Fin 2 from p.1.2.1) 0 = 1 :=
    congrArg (fun w : interval _⦋0⦌ => (show Fin 1 →o Fin 2 from w) 0) hs
  have e₁ : (show Fin 2 →o Fin 2 from p.1.2.1) 1 = 0 :=
    congrArg (fun w : interval _⦋0⦌ => (show Fin 1 →o Fin 2 from w) 0) ht
  have hm := (show Fin 2 →o Fin 2 from p.1.2.1).monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [e₀, e₁] at hm
  exact absurd hm (by decide)

/-- Characterisation: every identity `s₀ x` lies in `Z`. -/
theorem σ_mem_invertibles (X : SimplicialObject TopCat.{u}) (x : X _⦋0⦌) :
    X.σ 0 x ∈ X.invertibles :=
  isInvertible_σ X x

/-- The test spaces `ℝⁿ` of the Delta-generated topology. -/
abbrev D : ℕ → Type := fun n => Fin n → ℝ

/-- An isomorphism of Delta-generated spaces is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_of_isIso {A B : DeltaGenerated.{u}} (f : A ⟶ B) [IsIso f] :
    DeltaGenerated.weakHomotopyEquivalences f := by
  set g := inv f
  have gf : ∀ a, g.hom.hom (f.hom.hom a) = a := fun a =>
    congrArg (fun k : A ⟶ A => k.hom.hom a) (IsIso.hom_inv_id f)
  have fg : ∀ b, f.hom.hom (g.hom.hom b) = b := fun b =>
    congrArg (fun k : B ⟶ B => k.hom.hom b) (IsIso.inv_hom_id f)
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => induction b with | mk b =>
    obtain ⟨γ⟩ := (Quotient.exact h : Joined (f.hom.hom a) (f.hom.hom b)).map g.hom.hom.continuous
    rw [gf, gf] at γ
    exact ZerothHomotopy.sound γ
  · induction b with | mk b => exact ⟨ZerothHomotopy.mk (g.hom.hom b), by
      show ZerothHomotopy.mk (f.hom.hom (g.hom.hom b)) = _; rw [fg]⟩
  · induction a using Quotient.inductionOn with | h p => induction b using Quotient.inductionOn with
    | h q =>
    obtain ⟨H⟩ := Quotient.exact h
    have H' := H.compContinuousMap g.hom.hom
    have ep : g.hom.hom.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun _ => gf _
    have eq : g.hom.hom.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun _ => gf _
    exact Quotient.sound ⟨ep ▸ eq ▸ H'⟩
  · induction b using Quotient.inductionOn with | h γ =>
    refine ⟨Quotient.mk _ ⟨g.hom.hom.comp γ.1, fun t ht => ?_⟩, ?_⟩
    · show g.hom.hom (γ.1 t) = x
      rw [γ.2 t ht, gf]
    · exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => fg _))

/-- A bijection of discrete spaces is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_of_bijective {A B : TopCat.{u}} [DiscreteTopology A]
    [DiscreteTopology B] (f : A ⟶ B) (hf : Function.Bijective f) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map f) := by
  let e : A ≃ₜ B := { Equiv.ofBijective f hf with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
  have : IsIso f := (TopCat.isoOfHomeo e).isIso_hom
  exact weakHomotopyEquivalences_of_isIso _

/-- Paths in a discrete space are constant, so `C(I, D)` is discrete. -/
instance {D : Type*} [TopologicalSpace D] [DiscreteTopology D] : DiscreteTopology C(I, D) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun f => ?_
  have hf : ∀ t, f t = f 0 := fun t =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) f.continuous
  convert ContinuousMap.isOpen_setOfPred_mapsTo (X := I) isCompact_univ
    (isOpen_discrete {f 0}) using 1
  ext g
  refine ⟨fun h t _ => ?_, fun h => ContinuousMap.ext fun t => ?_⟩
  · rw [Set.mem_singleton_iff.1 h]; exact hf t
  · rw [hf, show g t = f 0 from h (Set.mem_univ t)]

/-- `d₀ s₀ = id` on `X₀` (so `s₀ : X₀ → X₁` is injective). -/
theorem δ_zero_σ_zero (X : SimplicialObject TopCat.{u}) (x : X _⦋0⦌) : X.δ 0 (X.σ 0 x) = x := by
  have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 0) (i := 0)) x
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this

/-- A discrete simplicial space whose Segal maps are bijections is a Segal space. -/
theorem isSegalSpace_of_bijective (X : SimplicialObject TopCat.{u})
    [∀ n, DiscreteTopology (X.obj n)] (h : ∀ n, Function.Bijective (X.homotopySegalMap n)) :
    X.IsSegalSpace := fun n =>
  weakHomotopyEquivalences_of_bijective _ (h n)

/-- The discrete nerve of a category is a Segal space. -/
theorem isSegalSpace_nerve (C : Type u) [SmallCategory C] :
    SimplicialObject.IsSegalSpace (nerve C ⋙ TopCat.discrete) := by
  have : ∀ n, DiscreteTopology ((nerve C ⋙ TopCat.discrete).obj n) := fun _ => ⟨rfl⟩
  refine isSegalSpace_of_bijective _ fun n => ⟨fun s t hst => ?_, fun e => ?_⟩
  · refine (Nerve.strictSegal C).spineInjective (SSet.Path.ext' fun i => ?_)
    exact congrArg (fun w => w.1.1 i) hst
  · obtain ⟨⟨E, P⟩, hE⟩ := e
    have hc : ∀ i t, P i t = P i 0 := fun i t =>
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) (P i).continuous
    have hm : ∀ i : Fin n, (nerve C).δ 0 (E i.castSucc) = (nerve C).δ 1 (E i.succ) := fun i =>
      (hE i).1.symm.trans ((hc i 1).symm.trans (hE i).2)
    let E' : Fin (n + 1) → (nerve C) _⦋1⦌ := E
    let v : Fin (n + 2) → (nerve C) _⦋0⦌ :=
      Fin.lastCases ((nerve C).δ 0 (E' (Fin.last n))) fun j => (nerve C).δ 1 (E' j)
    let p : (nerve C).Path (n + 1) :=
      { vertex := v
        arrow := E'
        arrow_src := fun i => by
          show (nerve C).δ 1 (E' i) = v i.castSucc
          simp only [v, Fin.lastCases_castSucc]
        arrow_tgt := fun i => by
          show (nerve C).δ 0 (E' i) = v i.succ
          induction i using Fin.lastCases with
          | last =>
            simp only [v, Fin.succ_last, Fin.lastCases_last]
          | cast m =>
            refine (hm m).trans ?_
            show _ = v (m.castSucc.succ)
            rw [Fin.succ_castSucc]
            simp only [v, Fin.lastCases_castSucc]; rfl }
    refine ⟨(Nerve.strictSegal C).spineToSimplex p, Subtype.ext (Prod.ext ?_ ?_)⟩
    · funext i
      exact (Nerve.strictSegal C).spineToSimplex_arrow i p
    · funext i
      refine ContinuousMap.ext fun t => ?_
      show (nerve C).δ 0 ((nerve C).map (mkOfSucc i.castSucc).op
        ((Nerve.strictSegal C).spineToSimplex p)) = P i t
      rw [(Nerve.strictSegal C).spineToSimplex_arrow, hc, (hE i).1]
      rfl

/-- The constant simplicial space at a point, discrete. -/
abbrev point : SimplicialObject TopCat.{0} := (Functor.const _).obj PUnit ⋙ TopCat.discrete

/-- The point is a Segal space. -/
theorem isSegalSpace_point : point.IsSegalSpace := by
  have : ∀ n, DiscreteTopology (point.obj n) := fun _ => ⟨rfl⟩
  refine isSegalSpace_of_bijective _ fun n =>
    ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _, fun e => ?_⟩
  exact ⟨PUnit.unit, Subtype.ext (Prod.ext (funext fun _ => Subsingleton.elim (α := PUnit) _ _)
    (funext fun _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _))⟩

/-- The hollow triangle `∂Δ[2]`, discrete. -/
abbrev hollow : SimplicialObject TopCat.{0} := (∂Δ[2] : SSet.{0}) ⋙ TopCat.discrete

/-- Every 1-simplex of `Δ[2]` lies in `∂Δ[2]` (`Fin 2 → Fin 3` is not onto). -/
def hollowEdge (e : Δ[2] _⦋1⦌) : hollow _⦋1⦌ :=
  (⟨e, fun h => absurd (Fintype.card_le_of_surjective _ h) (by decide)⟩ :
    (∂Δ[2] : SSet.{0}) _⦋1⦌)

/-- The vertex `1` of the hollow triangle. -/
def hollowVertex : hollow _⦋0⦌ :=
  (⟨SSet.stdSimplex.objMk ⟨fun _ => 1, fun _ _ _ => le_rfl⟩,
    fun h => absurd (Fintype.card_le_of_surjective _ h) (by decide)⟩ : (∂Δ[2] : SSet.{0}) _⦋0⦌)

/-- The hollow triangle `∂Δ[2]` is not a Segal space: the spine `0 → 1 → 2` has no
filler, so `X₂ → X₁ ×ʰ_{X₀} X₁` misses a path component. -/
theorem not_isSegalSpace_hollow : ¬ hollow.IsSegalSpace := by
  intro h
  have : ∀ n, DiscreteTopology (hollow.obj n) := fun _ => ⟨rfl⟩
  have hw := h 1
  unfold DeltaGenerated.weakHomotopyEquivalences at hw
  let e : {e : (Fin (1 + 1) → hollow _⦋1⦌) × (Fin 1 → C(I, hollow _⦋0⦌)) //
      ∀ i : Fin 1, e.2 i 0 = hollow.δ 0 (e.1 i.castSucc) ∧ e.2 i 1 = hollow.δ 1 (e.1 i.succ)} :=
    ⟨(![hollowEdge (SSet.stdSimplex.edge 2 0 1 (by decide)),
      hollowEdge (SSet.stdSimplex.edge 2 1 2 (by decide))],
      fun _ => ContinuousMap.const I hollowVertex),
      fun i => by
        fin_cases i
        exact ⟨Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl),
          Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)⟩⟩
  obtain ⟨c, hc⟩ := hw.1.2 (ZerothHomotopy.mk ((WithGeneratedByTopology.equiv (X := D)).symm e))
  induction c with
  | mk w =>
  let s : hollow _⦋2⦌ := WithGeneratedByTopology.equiv (X := D) w
  have key : (hollow.homotopySegalMap 1 s).1.1 = e.1.1 :=
    eq_of_mk_eq hc (fun z => (WithGeneratedByTopology.equiv (X := D) z).1.1)
      (continuous_fst.comp (continuous_subtype_val.comp
        (WithGeneratedByTopology.continuous_equiv (X := D))))
  have h₀ : (s : (∂Δ[2] : SSet.{0}) _⦋2⦌).1 0 = 0 :=
    congrArg (fun z => ((z 0 : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 0)) key
  have h₁ : (s : (∂Δ[2] : SSet.{0}) _⦋2⦌).1 1 = 1 :=
    congrArg (fun z => ((z 1 : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 0)) key
  have h₂ : (s : (∂Δ[2] : SSet.{0}) _⦋2⦌).1 2 = 2 :=
    congrArg (fun z => ((z 1 : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 1)) key
  refine (s : (∂Δ[2] : SSet.{0}) _⦋2⦌).2 fun j => ?_
  fin_cases j
  exacts [⟨0, h₀⟩, ⟨1, h₁⟩, ⟨2, h₂⟩]

/-- The nerve of the free-living isomorphism, `codiscrete Bool`, is not complete (its isomorphism
`0 ≅ 1` is not an identity; `δ : X₀ → Z` misses `0 → 1` on `π₀`). -/
theorem not_isComplete_codiscrete : ¬ (codiscrete Bool).IsComplete := by
  rintro ⟨h, hw⟩
  unfold DeltaGenerated.weakHomotopyEquivalences at hw
  obtain ⟨c, hc⟩ := hw.1.2 (ZerothHomotopy.mk
    ((WithGeneratedByTopology.equiv (X := D)).symm
    (⟨e₀₁, isInvertible_codiscrete⟩ : (codiscrete Bool).invertibles)))
  induction c with
  | mk w =>
  have : DiscreteTopology ((codiscrete Bool) _⦋1⦌) := ⟨rfl⟩
  have key : (codiscrete Bool).σ 0 (WithGeneratedByTopology.equiv (X := D) w) = e₀₁ :=
    eq_of_mk_eq hc (fun z => Subtype.val (WithGeneratedByTopology.equiv (X := D) z))
      (continuous_subtype_val.comp
        (WithGeneratedByTopology.continuous_equiv (X := D)))
  have h₀ := congrArg (fun u : (codiscrete Bool) _⦋1⦌ => (show Fin 2 → Bool from u) 0) key
  have h₁ := congrArg (fun u : (codiscrete Bool) _⦋1⦌ => (show Fin 2 → Bool from u) 1) key
  exact absurd (h₀.symm.trans h₁) (by decide)

/-- The nerve of the free-living isomorphism, `codiscrete Bool`, is not a complete Segal space. -/
theorem not_isCompleteSegalSpace_codiscrete : ¬ (codiscrete Bool).IsCompleteSegalSpace :=
  fun h => not_isComplete_codiscrete h.2

/-- An invertible edge `f : x → y` of a simplicial space with discrete `X₀` has a reverse edge
`y → x` (a point of `Map(y, x)` is an edge with a path to `(y, x)`, and paths are constant). -/
theorem exists_reverse_of_isInvertible (X : SimplicialObject TopCat.{u})
    [DiscreteTopology (X _⦋0⦌)] {f : X _⦋1⦌} (hf : X.IsInvertible f) :
    ∃ g : X _⦋1⦌, X.δ 1 g = X.δ 0 f ∧ X.δ 0 g = X.δ 1 f := by
  obtain ⟨x, y, a, b, ex, ey, ⟨hf, -⟩, -, -, -, s, p, q, r, -⟩ := hf
  have hc : p.1.1 0 = p.1.1 1 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) p.1.1.continuous
  rw [p.2.1, p.2.2] at hc
  exact ⟨p.1.2.1, (congrArg Prod.fst hc).trans (congrArg Prod.snd hf).symm,
    (congrArg Prod.snd hc).trans (congrArg Prod.fst hf).symm⟩

/-- A simplicial space with discrete `X₀`, `X₁` whose invertible edges are all degenerate is
complete (`X₀ → Z` is then a bijection of discrete spaces). -/
theorem isComplete_of_forall (X : SimplicialObject TopCat.{u}) [DiscreteTopology (X _⦋0⦌)]
    [DiscreteTopology (X _⦋1⦌)] (h : ∀ f, X.IsInvertible f → ∃ x, X.σ 0 x = f) :
    X.IsComplete :=
  ⟨σ_mem_invertibles X, weakHomotopyEquivalences_of_bijective _
    ⟨fun x y hxy => (δ_zero_σ_zero X x).symm.trans ((congrArg (fun w => X.δ 0 (Subtype.val w))
      hxy).trans (δ_zero_σ_zero X y)), fun ⟨f, hf⟩ => (h f hf).imp fun _ hx => Subtype.ext hx⟩⟩

/-- The nerve of `[1]` is complete. Its only isomorphisms are identities; `X₀ → Z` is a
bijection, while `X₀ → X₁` misses `0 → 1`. -/
theorem isComplete_interval : interval.IsComplete := by
  have : DiscreteTopology (interval _⦋0⦌) := ⟨rfl⟩
  have : DiscreteTopology (interval _⦋1⦌) := ⟨rfl⟩
  refine ⟨σ_mem_invertibles _, weakHomotopyEquivalences_of_bijective _ ⟨fun x y hxy => ?_,
    fun ⟨f, hf⟩ => ?_⟩⟩
  · exact (δ_zero_σ_zero _ x).symm.trans ((congrArg (fun w => interval.δ 0 (Subtype.val w))
      hxy).trans (δ_zero_σ_zero _ y))
  obtain ⟨g, h₁, h₀⟩ := exists_reverse_of_isInvertible _ hf
  have e₁ : (show Fin 2 →o Fin 2 from g) 0 = (show Fin 2 →o Fin 2 from f) 1 :=
    congrArg (fun w : interval _⦋0⦌ => (show Fin 1 →o Fin 2 from w) 0) h₁
  have e₀ : (show Fin 2 →o Fin 2 from g) 1 = (show Fin 2 →o Fin 2 from f) 0 :=
    congrArg (fun w : interval _⦋0⦌ => (show Fin 1 →o Fin 2 from w) 0) h₀
  have hg := (show Fin 2 →o Fin 2 from g).monotone (show (0 : Fin 2) ≤ 1 by decide)
  have hf' := (show Fin 2 →o Fin 2 from f).monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [e₁, e₀] at hg
  refine ⟨interval.δ 1 f, Subtype.ext (OrderHom.ext _ _ (funext fun i => ?_))⟩
  fin_cases i
  exacts [rfl, le_antisymm hf' hg]

/-- The point is complete. -/
theorem isComplete_point : point.IsComplete := by
  have : DiscreteTopology (point _⦋0⦌) := ⟨rfl⟩
  have : DiscreteTopology (point _⦋1⦌) := ⟨rfl⟩
  exact isComplete_of_forall _ fun _ _ => ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩

/-- The point is a complete Segal space. -/
theorem isCompleteSegalSpace_point : point.IsCompleteSegalSpace :=
  ⟨isSegalSpace_point, isComplete_point⟩

/-- The hollow triangle is complete (its only invertible edges are identities). -/
theorem isComplete_hollow : hollow.IsComplete := by
  have : DiscreteTopology (hollow _⦋0⦌) := ⟨rfl⟩
  have : DiscreteTopology (hollow _⦋1⦌) := ⟨rfl⟩
  refine isComplete_of_forall _ fun f hf => ?_
  obtain ⟨g, h₁, h₀⟩ := exists_reverse_of_isInvertible _ hf
  have e₁ : (g : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 0 = (f : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 1 :=
    congrArg (fun w : hollow _⦋0⦌ => (w : (∂Δ[2] : SSet.{0}) _⦋0⦌).1 0) h₁
  have e₀ : (g : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 1 = (f : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 0 :=
    congrArg (fun w : hollow _⦋0⦌ => (w : (∂Δ[2] : SSet.{0}) _⦋0⦌).1 0) h₀
  have hg : (g : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 0 ≤ (g : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 1 :=
    SSet.stdSimplex.monotone_apply _ (show (0 : Fin 2) ≤ 1 by decide)
  have hf' : (f : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 0 ≤ (f : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 1 :=
    SSet.stdSimplex.monotone_apply _ (show (0 : Fin 2) ≤ 1 by decide)
  rw [e₁, e₀] at hg
  refine ⟨hollow.δ 1 f, Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)⟩
  fin_cases i
  exacts [rfl, le_antisymm hf' hg]

/-- Non-instance: the hollow triangle is complete but not Segal, so not a complete Segal
space. -/
theorem not_isCompleteSegalSpace_hollow : ¬ hollow.IsCompleteSegalSpace :=
  fun h => not_isSegalSpace_hollow h.1

/-- `(ℕ+, +)` is a one-object nonunital category with no identity morphism. -/
theorem pnatCat_no_identity : ¬ ∃ e : PNatCat.star ⟶ PNatCat.star,
    ∀ f : PNatCat.star ⟶ PNatCat.star, NonUnitalCategory.comp e f = f := by
  rintro ⟨e, he⟩
  have h := congrArg (fun z : ℕ+ => (z : ℕ)) (he (1 : ℕ+))
  change (((show ℕ+ from e) + 1 : ℕ+) : ℕ) = ((1 : ℕ+) : ℕ) at h
  rw [PNat.add_coe, PNat.one_coe] at h
  have := (show ℕ+ from e).pos
  omega

/-- Characterisation: composites of four composable arrows do not depend on the bracketing. -/
theorem comp_assoc₄ {C : Type u} [NonUnitalCategory.{v} C] {W X Y Z V : C} (f : W ⟶ X)
    (g : X ⟶ Y) (h : Y ⟶ Z) (k : Z ⟶ V) :
    NonUnitalCategory.comp (NonUnitalCategory.comp (NonUnitalCategory.comp f g) h) k =
      NonUnitalCategory.comp f
        (NonUnitalCategory.comp g (NonUnitalCategory.comp h k)) := by
  rw [NonUnitalCategory.assoc, NonUnitalCategory.assoc]

/-- Degenerate: every object is a 0-simplex of the nerve, with no identity morphism needed. -/
theorem nerve_vertex {C : Type u} [NonUnitalCategory.{v} C] (x : C) :
    ∃ s : (NonUnitalCategory.nerve C).obj (op ⦋0⦌ₛ),
      (s : NonUnitalCategory.ComposableChain C 0).obj 0 = x :=
  ⟨(⟨fun _ => x,
    fun i j h => absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl j),
    fun i j _ h _ => absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl j)⟩ :
      NonUnitalCategory.ComposableChain C 0), rfl⟩

/-- Characterisation: the inner face `d₁ : N(C)₂ → N(C)₁` sends `x₀ → x₁ → x₂` to the composite
`x₀ → x₂` (a 2-simplex is a commuting triangle). -/
theorem nerve_inner_face {C : Type u} [NonUnitalCategory.{v} C]
    (s : NonUnitalCategory.ComposableChain C 2) :
    ((NonUnitalCategory.nerve C).map (SemiSimplexCategory.homEquiv.symm
        (OrderEmbedding.ofStrictMono ![(0 : Fin 3), 2] (by decide)) : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ).op s :
        NonUnitalCategory.ComposableChain C 1).map 0 1 (by decide) =
      NonUnitalCategory.comp (s.map 0 1 (by decide)) (s.map 1 2 (by decide)) :=
  (s.map_comp 0 1 2 (by decide) (by decide)).symm

/-- A completion of a Segal space with no objects has no objects (essential surjectivity). -/
theorem completion_isEmpty_obj_zero {X : SimplicialObject TopCat.{u}} {hX : X.IsSegalSpace}
    (C : X.Completion hX) [IsEmpty (X _⦋0⦌)] : IsEmpty (C.obj _⦋0⦌) :=
  ⟨fun y => by obtain ⟨x, -⟩ := C.isDwyerKanEquivalence.2 y; exact isEmptyElim x⟩

/-- The identity of a Delta-generated space is a weak homotopy equivalence. -/
lemma weakHomotopyEquivalences_id (Z : DeltaGenerated.{u}) :
    DeltaGenerated.weakHomotopyEquivalences (𝟙 Z) := by
  refine ⟨?_, fun n x => ?_⟩
  · convert Function.bijective_id
    funext q
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  · refine ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩
    · induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact h
    · induction b using Quotient.inductionOn
      rfl

/-- Equal points are joined by the constant path. -/
theorem joined_of_eq {A : Type*} [TopologicalSpace A] {a b : A} (h : a = b) : Joined a b :=
  h ▸ Joined.refl a

/-- Mathlib's `Joined a b` agrees with the notion of path used in the docstring of
`IsDwyerKanEquivalence` (a formulation not taken from Calaque–Scheimbauer): there is a continuous
map `[0, 1] → A` from `a` to `b`. -/
theorem joined_agreement {A : Type*} [TopologicalSpace A] (a b : A) :
    Joined a b ↔ ∃ γ : C(I, A), γ 0 = a ∧ γ 1 = b :=
  ⟨fun ⟨p⟩ => ⟨p.toContinuousMap, p.source, p.target⟩, fun ⟨γ, h₀, h₁⟩ => ⟨⟨γ, h₀, h₁⟩⟩⟩

/-- A complete Segal space is its own completion: `𝟙 X` is a Dwyer–Kan equivalence (the maps of
mapping spaces are identities, and every `s₀ y` is an invertible edge from `y` to `y`). -/
theorem isDwyerKanEquivalence_id {X : SimplicialObject TopCat.{u}} (hX : X.IsCompleteSegalSpace) :
    SimplicialObject.IsDwyerKanEquivalence (𝟙 X) := by
  obtain ⟨-, h, -⟩ := hX
  refine ⟨fun x y => ?_, fun y => ⟨y, X.σ 0 y, h y, ?_, ?_⟩⟩
  · have e : TopCat.toDeltaGenerated.map
        (TopCat.ofHom (SimplicialObject.mapMappingSpace (𝟙 X) x y)) = 𝟙 _ := rfl
    rw [e]; exact weakHomotopyEquivalences_id _
  · exact joined_of_eq
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ X (i := (0 : Fin 1))) y)
  · exact joined_of_eq
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self X (i := (0 : Fin 1))) y)

/-- The source's example: the underlying nonunital category of a category, here the poset
`(ℕ, ≤)` with its identities forgotten (Lurie, Example 2.1.30, first paragraph). -/
instance natNonUnitalCategory : NonUnitalCategory.{0} ℕ := Category.toNonUnitalCategory ℕ

/-- The arrows of a nonunital category form a type at the level of Mathlib's `Category`: the
underlying nonunital category of a category has the same hom types, in `Type v`. -/
theorem hom_toNonUnitalCategory {C : Type u} [Category.{v} C] (X Y : C) :
    (letI := Category.toNonUnitalCategory C; Quiver.Hom X Y : Type v) = (X ⟶ Y) :=
  rfl

/-- Forgetting identities keeps the composition of the category. -/
theorem comp_toNonUnitalCategory {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    @NonUnitalCategory.comp C (Category.toNonUnitalCategory C) X Y Z f g = f ≫ g :=
  rfl

/-- The 2-simplex `0 → 1 → 2` of the nerve of `(ℕ, ≤)` as a nonunital category, with its
composite `0 → 2` (Lurie, Example 2.1.30, second paragraph). -/
def natChain : NonUnitalCategory.ComposableChain ℕ 2 where
  obj i := (i : ℕ)
  map i j h := homOfLE (show (i : ℕ) ≤ j from h.le)
  map_comp _ _ _ _ _ := Subsingleton.elim _ _

/-- The 2-simplex `∗ →1 ∗ →1 ∗` of the nerve of `(ℕ+, +)`, with composite `2`: the map
`xᵢ → xⱼ` is `j - i`. -/
def pnatChain : NonUnitalCategory.ComposableChain PNatCat 2 where
  obj _ := PNatCat.star
  map i j h := (⟨j.val - i.val, Nat.sub_pos_of_lt h⟩ : ℕ+)
  map_comp i j k hij hjk := by
    apply PNat.eq
    change (j.val - i.val) + (k.val - j.val) = k.val - i.val
    have h₁ : i.val < j.val := hij
    have h₂ : j.val < k.val := hjk
    omega

/-- Agreement (Lurie, Definition 2.1.3): a simplicial object of `A` is a functor `Δᵒᵖ ⥤ A`; every
object of `Δ` is `[n] = ⦋n⦌` for the integer `n = len ≥ 0`; and the morphisms `[m] → [n]` in `Δ`
correspond to the nonstrictly increasing maps `{0 < ⋯ < m} → {0 < ⋯ < n}`.
Catalogue: qt-def-simplex-category-and-simplicial-objects. -/
theorem simplicialObject_agreement (A : Type u) [Category.{v} A] :
    SimplicialObject A = (SimplexCategoryᵒᵖ ⥤ A) ∧ (∀ x : SimplexCategory, x = ⦋x.len⦌) ∧
      ∀ m n : ℕ, Nonempty ((⦋m⦌ ⟶ ⦋n⦌) ≃ (Fin (m + 1) →o Fin (n + 1))) :=
  ⟨rfl, fun _ => rfl, fun _ _ =>
    ⟨{ toFun := fun f => f.toOrderHom
       invFun := SimplexCategory.Hom.mk
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }⟩⟩

/-- Agreement (Lurie, Definition 2.1.8): a simplicial space, Mathlib's `SimplicialObject TopCat`,
is by definition a functor `Δᵒᵖ ⥤ TopCat`.
Catalogue: qt-def-simplicial-space. -/
theorem simplicialSpace_agreement :
    SimplicialObject TopCat.{u} = (SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :=
  rfl

/-- Agreement (Lurie, Remark 2.1.4): for a simplicial object `A_•` (Mathlib's
`X : SimplicialObject A`), `A_n` (Mathlib's `X _⦋n⦌`) is the value of the functor at `[n]`.
Catalogue: qt-not-notation-a-and-a-n-for-simplicial-objects. -/
theorem simplicialObject_notation_agreement (A : Type u) [Category.{v} A]
    (X : SimplicialObject A) (n : ℕ) : X _⦋n⦌ = X.obj (op ⦋n⦌) :=
  rfl

namespace PrepCompletion

/-- The `(n + 1)`-simplex of `codiscrete T` with spine `E`: vertices `E 0 0, …, E n 0, E n 1`. -/
def spineSimplex {T : Type} {n : ℕ} (E : Fin (n + 1) → (codiscrete T) _⦋1⦌) :
    (codiscrete T) _⦋n + 1⦌ :=
  (Fin.snoc (α := fun _ => T) (fun j => (show Fin 2 → T from E j) 0)
    ((show Fin 2 → T from E (Fin.last n)) 1) : Fin (n + 1 + 1) → T)

/-- The vertices `0, …, n` of `spineSimplex E` are the sources of the spine edges. -/
theorem spineSimplex_castSucc {T : Type} {n : ℕ} (E : Fin (n + 1) → (codiscrete T) _⦋1⦌)
    (j : Fin (n + 1)) :
    (show Fin (n + 1 + 1) → T from spineSimplex E) j.castSucc = (show Fin 2 → T from E j) 0 := by
  simp [spineSimplex]

/-- The last vertex of `spineSimplex E` is the target of the last spine edge. -/
theorem spineSimplex_last {T : Type} {n : ℕ} (E : Fin (n + 1) → (codiscrete T) _⦋1⦌) :
    (show Fin (n + 1 + 1) → T from spineSimplex E) (Fin.last (n + 1)) =
      (show Fin 2 → T from E (Fin.last n)) 1 := by
  simp [spineSimplex]

/-- The nerve of the free-living isomorphism on `T` is a Segal space: the Segal map
`X_{n+1} → X₁ ×_{X₀} ⋯ ×_{X₀} X₁` is the bijection `s ↦ (s(0)s(1), s(1)s(2), …)`. -/
theorem isSegalSpace_codiscrete (T : Type) : (codiscrete T).IsSegalSpace := by
  have : ∀ n, DiscreteTopology ((codiscrete T).obj n) := fun _ => ⟨rfl⟩
  refine isSegalSpace_of_bijective _ fun n => ⟨fun s t hst => ?_, fun e => ?_⟩
  · have h := congrArg (fun w => w.1.1) hst
    funext j
    induction j using Fin.lastCases with
    | last => exact congrFun (congrFun h (Fin.last n)) 1
    | cast i => exact congrFun (congrFun h i) 0
  · obtain ⟨⟨E, P⟩, hE⟩ := e
    have hc : ∀ i t, P i t = P i 0 := fun i t =>
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) (P i).continuous
    have hm : ∀ i : Fin n,
        (show Fin 2 → T from E i.castSucc) 1 = (show Fin 2 → T from E i.succ) 0 := fun i =>
      congrArg (fun w : (codiscrete T) _⦋0⦌ => (show Fin 1 → T from w) 0)
        ((hE i).1.symm.trans ((hc i 1).symm.trans (hE i).2))
    have h1 : (fun i => (codiscrete T).map (mkOfSucc i).op (spineSimplex E)) = E := by
      funext i
      funext k
      fin_cases k
      · exact spineSimplex_castSucc E i
      · induction i using Fin.lastCases with
        | last => exact spineSimplex_last E
        | cast m => exact (spineSimplex_castSucc E m.succ).trans (hm m).symm
    refine ⟨spineSimplex E, Subtype.ext (Prod.ext h1 ?_)⟩
    funext i
    ext t
    show (codiscrete T).δ 0 ((codiscrete T).map (mkOfSucc i.castSucc).op (spineSimplex E)) = P i t
    rw [hc i t, (hE i).1]
    exact congrArg (fun F => (codiscrete T).δ 0 (F i.castSucc)) h1

/-- Every point of `Map(x, y)` in the codiscrete nerve has endpoints `(x, y)`: paths in the
discrete `X₀ × X₀` are constant. -/
theorem mappingSpace_endpoints {T : Type} {x y : (codiscrete T) _⦋0⦌}
    (w : (codiscrete T).MappingSpace x y) :
    ((codiscrete T).δ 1 w.1.2.1, (codiscrete T).δ 0 w.1.2.1) = (x, y) := by
  have : DiscreteTopology ((codiscrete T) _⦋0⦌) := ⟨rfl⟩
  have hc : w.1.1 0 = w.1.1 1 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) w.1.1.continuous
  exact w.2.1.symm.trans (hc.trans w.2.2)

/-- Mapping spaces of the codiscrete nerve are points: the path is constant at `(x, y)` and the
edge is `(x, y)`. -/
instance subsingleton_mappingSpace {T : Type} (x y : (codiscrete T) _⦋0⦌) :
    Subsingleton ((codiscrete T).MappingSpace x y) := by
  have : DiscreteTopology ((codiscrete T) _⦋0⦌) := ⟨rfl⟩
  refine ⟨fun p q => Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_)
    (Prod.ext ?_ (Subsingleton.elim (α := PUnit) _ _)))⟩
  · calc p.1.1 t = p.1.1 1 :=
          PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) p.1.1.continuous
      _ = (x, y) := p.2.2
      _ = q.1.1 1 := q.2.2.symm
      _ = q.1.1 t :=
          PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) q.1.1.continuous
  · have hp := mappingSpace_endpoints p
    have hq := mappingSpace_endpoints q
    funext k
    fin_cases k
    · exact (congrArg (fun z => (show Fin 1 → T from z.1) 0) hp).trans
        (congrArg (fun z => (show Fin 1 → T from z.1) 0) hq).symm
    · exact (congrArg (fun z => (show Fin 1 → T from z.2) 0) hp).trans
        (congrArg (fun z => (show Fin 1 → T from z.2) 0) hq).symm

/-- The point of `Map(x, y)` in the codiscrete nerve: the edge `(x, y)` with the constant path. -/
def mappingPoint {T : Type} (x y : (codiscrete T) _⦋0⦌) : (codiscrete T).MappingSpace x y :=
  ContinuousMap.toHomotopyPullback _ _
    ⟨((![(show Fin 1 → T from x) 0, (show Fin 1 → T from y) 0] : Fin 2 → T), PUnit.unit),
      Prod.ext (funext fun k => by fin_cases k; rfl) (funext fun k => by fin_cases k; rfl)⟩

/-- Mapping spaces of the point are points. -/
instance subsingleton_mappingSpace_point (x y : point _⦋0⦌) :
    Subsingleton (point.MappingSpace x y) :=
  ⟨fun _ _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Prod.ext
    (Subsingleton.elim (α := PUnit) _ _) (Subsingleton.elim (α := PUnit) _ _))
    (Prod.ext (Subsingleton.elim (α := PUnit) _ _) (Subsingleton.elim (α := PUnit) _ _)))⟩

/-- The collapse `codiscrete T ⟶ point`, levelwise the discrete map to `PUnit`. -/
def toPoint (T : Type) : codiscrete T ⟶ point where
  app _ := TopCat.discrete.map (TypeCat.ofHom fun _ => PUnit.unit)
  naturality _ _ _ := TopCat.ext fun _ => Subsingleton.elim (α := PUnit) _ _

/-- The collapse to the point is a Dwyer–Kan equivalence: every mapping space of either side is
a point, and the object of `point` is reached by the identity edge from the image of `t`. -/
theorem isDwyerKanEquivalence_toPoint (T : Type) (t : T) :
    SimplicialObject.IsDwyerKanEquivalence (toPoint T) := by
  refine ⟨fun x y => weakHomotopyEquivalences_of_bijective _
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨mappingPoint x y, Subsingleton.elim _ _⟩⟩,
    fun y => ⟨fun _ => t, point.σ 0 y, isInvertible_σ _ _,
      joined_of_eq (Subsingleton.elim (α := PUnit) _ _),
      joined_of_eq (Subsingleton.elim (α := PUnit) _ _)⟩⟩

end PrepCompletion

/-- The completion of the nerve of the free-living isomorphism `0 ≅ 1` (`codiscrete Bool`, a
Segal space which is not complete, `not_isComplete_codiscrete`) is the point: the collapse
`PrepCompletion.toPoint Bool` is a Dwyer–Kan equivalence onto the complete Segal space `point`,
and it is not an isomorphism (`codiscrete Bool` has two objects).
See more: Lurie, On the classification of topological field theories, Remark 2.1.24; Rezk, A model
for the homotopy theory of homotopy theory, §14 (the walking isomorphism completes to a point).
Catalogue: qt-def-completion-of-a-segal-space. -/
def codiscreteCompletion_prepWitness :
    (codiscrete Bool).Completion (PrepCompletion.isSegalSpace_codiscrete Bool) where
  obj := point
  isCompleteSegalSpace := isCompleteSegalSpace_point
  map := PrepCompletion.toPoint Bool
  isDwyerKanEquivalence := PrepCompletion.isDwyerKanEquivalence_toPoint Bool false

open Topology.Homotopy

/-- The constant simplicial space on `I`. -/
abbrev constInterval : SimplicialObject TopCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of I)

/-- Scaling towards `0` in `I`. -/
def scaleInterval (c x : I) : I := ⟨(c : ℝ) * x, unitInterval.mul_mem c.2 x.2⟩

theorem continuous_scaleI : Continuous fun z : I × I => scaleInterval z.1 z.2 :=
  (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _

/-- The contraction of `Map(0, 0)` in the constant simplicial space on `I`. -/
def scaleMappingSpace (c : I)
    (q : SimplicialObject.MappingSpace constInterval (0 : I) (0 : I)) :
    SimplicialObject.MappingSpace constInterval (0 : I) (0 : I) :=
  ⟨(⟨fun t => (scaleInterval c (q.1.1 t).1, scaleInterval c (q.1.1 t).2),
      (continuous_scaleI.comp (continuous_const.prodMk
        (continuous_fst.comp q.1.1.continuous))).prodMk
      (continuous_scaleI.comp (continuous_const.prodMk
        (continuous_snd.comp q.1.1.continuous)))⟩, scaleInterval c q.1.2.1, q.1.2.2),
    by
      have h := q.2.1
      simp only [ContinuousMap.coe_mk]
      rw [h]; rfl,
    by
      have h := q.2.2
      simp only [ContinuousMap.coe_mk]
      rw [h]; exact Prod.ext (Subtype.ext (mul_zero _)) (Subtype.ext (mul_zero _))⟩

theorem scaleI_zero_left (x : I) : scaleInterval 0 x = 0 := Subtype.ext (zero_mul _)

theorem scaleI_one_left (x : I) : scaleInterval 1 x = x := Subtype.ext (one_mul _)

theorem scaleI_zero_right (c : I) : scaleInterval c 0 = 0 := Subtype.ext (mul_zero _)

theorem continuous_scaleMap :
    Continuous fun z : I × SimplicialObject.MappingSpace constInterval (0 : I) (0 : I) =>
      scaleMappingSpace z.1 z.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have he : Continuous
        fun p : (I × SimplicialObject.MappingSpace constInterval (0 : I) (0 : I)) × I =>
        p.1.2.1.1 p.2 :=
      continuous_eval.comp
        ((continuous_fst.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          continuous_snd)
    exact (continuous_scaleI.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp he))).prodMk
      (continuous_scaleI.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp he)))
  · exact continuous_scaleI.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
  · exact continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

theorem scaleMap_one (q : SimplicialObject.MappingSpace constInterval (0 : I) (0 : I)) :
    scaleMappingSpace 1 q = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Prod.ext (scaleI_one_left _)
    (scaleI_one_left _)) (Prod.ext (scaleI_one_left _) rfl))

theorem scaleMap_zero (q q' : SimplicialObject.MappingSpace constInterval (0 : I) (0 : I)) :
    scaleMappingSpace 0 q = scaleMappingSpace 0 q' :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Prod.ext
    ((scaleI_zero_left _).trans (scaleI_zero_left _).symm)
    ((scaleI_zero_left _).trans (scaleI_zero_left _).symm))
    (Prod.ext ((scaleI_zero_left _).trans (scaleI_zero_left _).symm) rfl))

instance isGeneratedBy_interval :
    Topology.IsGeneratedBy (fun k : ℕ => Fin k → ℝ) I :=
  (Topology.IsQuotientMap.of_inverse (f := fun s : I => fun _ : Fin 1 => (s : ℝ))
    (continuous_pi fun _ => continuous_subtype_val)
    (continuous_projIcc.comp (continuous_apply 0))
    (fun s => Set.projIcc_val zero_le_one s)).isGeneratedBy

instance isGeneratedBy_cylinder (n : ℕ) :
    Topology.IsGeneratedBy (fun k : ℕ => Fin k → ℝ) (I × (Fin n → I)) :=
  (Topology.IsQuotientMap.of_inverse
    (f := fun z : I × (Fin n → I) => (Fin.cons (z.1 : ℝ) fun i => (z.2 i : ℝ) : Fin (n + 1) → ℝ))
    (by fun_prop)
    (g := fun v : Fin (n + 1) → ℝ => (Set.projIcc 0 1 zero_le_one (v 0),
      fun i => Set.projIcc 0 1 zero_le_one (v i.succ)))
    ((continuous_projIcc.comp (continuous_apply 0)).prodMk
      (continuous_pi fun i => continuous_projIcc.comp (continuous_apply i.succ)))
    (fun z => Prod.ext (by simp only [Fin.cons_zero, Set.projIcc_val])
      (funext fun i => by simp only [Fin.cons_succ, Set.projIcc_val]))).isGeneratedBy

theorem genLoop_homotopic_const_mappingSpace {n : ℕ}
    (b : WithGeneratedByTopology (fun k : ℕ => Fin k → ℝ)
      (SimplicialObject.MappingSpace constInterval (0 : I) (0 : I)))
    (hb : ∀ c, scaleMappingSpace c (WithGeneratedByTopology.equiv b) =
      WithGeneratedByTopology.equiv b)
    (γ : Ω^ (Fin n) (WithGeneratedByTopology (fun k : ℕ => Fin k → ℝ)
      (SimplicialObject.MappingSpace constInterval (0 : I) (0 : I))) b) :
    GenLoop.Homotopic GenLoop.const γ :=
  ⟨{ toFun := fun z => WithGeneratedByTopology.equiv.symm
        (scaleMappingSpace z.1 (WithGeneratedByTopology.equiv (γ.1 z.2)))
     continuous_toFun := (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff
        (X := fun k : ℕ => Fin k → ℝ) _).2 (continuous_scaleMap.comp (continuous_fst.prodMk
          (WithGeneratedByTopology.continuous_equiv.comp (γ.1.continuous.comp continuous_snd))))
     map_zero_left := fun y => congrArg WithGeneratedByTopology.equiv.symm
        ((scaleMap_zero _ _).trans (hb 0))
     map_one_left := fun y => congrArg WithGeneratedByTopology.equiv.symm (scaleMap_one _)
     prop' := fun t y hy => by
       change WithGeneratedByTopology.equiv.symm
         (scaleMappingSpace t (WithGeneratedByTopology.equiv (γ.1 y))) = b
       rw [γ.2 y hy, hb]
       rfl }⟩

/-- Essential surjectivity up to paths: the inclusion of the point at `0` into the constant
simplicial space on `I` is a Dwyer–Kan equivalence, though the object `1` is the end of no edge
from `0` (every face of the constant space is the identity). Both mapping spaces are contractible.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 1.11 and
Theorem 1.15.
Catalogue: qt-def-completion-of-a-segal-space. -/
theorem isDwyerKanEquivalence_const_point_interval :
    SimplicialObject.IsDwyerKanEquivalence
      ((Functor.const SimplexCategoryᵒᵖ).map
          (TopCat.ofHom (ContinuousMap.const PUnit.{1} (0 : I))) :
        (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit.{1}) ⟶
          (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of I)) := by
  have hs : ∀ (u v : SimplicialObject.MappingSpace
      ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit.{1})) PUnit.unit PUnit.unit), u = v :=
    fun u v => Subtype.ext (Prod.ext
      (ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit.{1} × PUnit.{1}) _ _)
      (Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _) (Subsingleton.elim (α := PUnit.{1}) _ _)))
  have hb : ∀ (u : SimplicialObject.MappingSpace
      ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit.{1})) PUnit.unit PUnit.unit) c,
      scaleMappingSpace c (SimplicialObject.mapMappingSpace ((Functor.const SimplexCategoryᵒᵖ).map
        (TopCat.ofHom (ContinuousMap.const PUnit.{1} (0 : I)))) PUnit.unit PUnit.unit u) =
      SimplicialObject.mapMappingSpace ((Functor.const SimplexCategoryᵒᵖ).map
        (TopCat.ofHom (ContinuousMap.const PUnit.{1} (0 : I)))) PUnit.unit PUnit.unit u :=
    fun u c => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Prod.ext
      (scaleI_zero_right _) (scaleI_zero_right _)) (Prod.ext (scaleI_zero_right _) rfl))
  refine ⟨fun x y => ?_, fun y => ⟨PUnit.unit, (0 : I),
    CompleteSegalSanity.isInvertible_σ constInterval (0 : I), Joined.refl _,
    ⟨⟨⟨fun t => scaleInterval t y, continuous_scaleI.comp (continuous_id.prodMk continuous_const)⟩,
      scaleI_zero_left y, scaleI_one_left y⟩⟩⟩⟩
  refine ⟨⟨fun a b _ => ?_, fun b =>
    ⟨.mk ((WithGeneratedByTopology.equiv (X := fun k : ℕ => Fin k → ℝ)).symm
    (⟨(ContinuousMap.const _ (PUnit.unit, PUnit.unit), PUnit.unit, PUnit.unit), rfl, rfl⟩ :
      SimplicialObject.MappingSpace ((Functor.const SimplexCategoryᵒᵖ).obj
        (TopCat.of PUnit.{1})) PUnit.unit PUnit.unit)), ?_⟩⟩,
    fun n p => ⟨fun a b _ => ?_, fun b => ⟨Quotient.mk _ GenLoop.const, ?_⟩⟩⟩
  · induction a with
    | mk a => induction b with
      | mk b => exact congrArg ZerothHomotopy.mk (hs a b)
  · induction b with
    | mk q =>
      refine ZerothHomotopy.sound ?_
      exact ⟨⟨fun t => (WithGeneratedByTopology.equiv (X := fun k : ℕ => Fin k → ℝ)).symm
            (scaleMappingSpace t (WithGeneratedByTopology.equiv (X := fun k : ℕ => Fin k → ℝ) q)),
          (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff
            (X := fun k : ℕ => Fin k → ℝ) _).2 (continuous_scaleMap.comp
              (continuous_id.prodMk continuous_const))⟩,
          congrArg (WithGeneratedByTopology.equiv (X := fun k : ℕ => Fin k → ℝ)).symm
            ((scaleMap_zero _ _).trans (hb _ 0)),
          congrArg (WithGeneratedByTopology.equiv (X := fun k : ℕ => Fin k → ℝ)).symm
            (scaleMap_one _)⟩
  · exact Quotient.inductionOn₂ a b fun γ δ =>
      congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => hs _ _))
  · exact Quotient.inductionOn b fun γ =>
      Quotient.sound (genLoop_homotopic_const_mappingSpace _ (hb p) γ)

/-- If every object `y` of `Y` is joined by a path in `Y₀` to an object `g x` in the image, the
second clause of `IsDwyerKanEquivalence` holds: the degenerate edge `e = s₀ y` is invertible, its
source `y` is joined to `g x`, and its target is `y` itself.
Catalogue: qt-def-completion-of-a-segal-space. -/
theorem clauseTwo_of_joined {X Y : SimplicialObject TopCat.{u}} (g : X ⟶ Y)
    (h : ∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌, Joined (g.app _ x) y) :
    ∀ y : Y _⦋0⦌, ∃ (x : X _⦋0⦌) (e : Y _⦋1⦌),
      Y.IsInvertible e ∧ Joined (Y.δ 1 e) (g.app _ x) ∧ Joined (Y.δ 0 e) y := by
  intro y
  obtain ⟨x, hx⟩ := h y
  refine ⟨x, Y.σ 0 y, isInvertible_σ Y y, ?_, ?_⟩
  · exact (joined_of_eq
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ Y (i := (0 : Fin 1))) y)).trans
      hx.symm
  · exact joined_of_eq
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self Y (i := (0 : Fin 1))) y)

/-- Characterisation: a point of `Map(x, x)` whose edge is the degenerate edge on the first
end of its path, and whose path runs along the diagonal of `X₀ × X₀`, lies in the class of
`s₀ x` (slide the edge along the path to `x`). -/
theorem isClassOf_σ_of_diag (X : SimplicialObject TopCat.{u}) {x : X _⦋0⦌}
    (p : X.MappingSpace x x) (he : p.1.2.1 = X.σ 0 (p.1.1 0).1)
    (hd : ∀ t, (p.1.1 t).2 = (p.1.1 t).1) : X.IsClassOf (X.σ 0 x) (ZerothHomotopy.mk p) := by
  have hσ : ∀ z : X _⦋0⦌, (X.δ 1 (X.σ 0 z), X.δ 0 (X.σ 0 z)) = (z, z) := fun z =>
    Prod.ext (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ X (i := (0 : Fin 1))) z)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self X (i := (0 : Fin 1))) z)
  have hp : ∀ t, p.1.1 t = ((p.1.1 t).1, (p.1.1 t).1) := fun t => Prod.ext rfl (hd t)
  have h1 : p.1.1 1 = (x, x) := p.2.2
  let G : C(I, C(I, X _⦋0⦌ × X _⦋0⦌)) :=
    ContinuousMap.curry ⟨fun z : I × I => p.1.1 (max z.1 z.2),
      p.1.1.continuous.comp continuous_max⟩
  let F : I → X.MappingSpace x x := fun t =>
    ⟨(G t, X.σ 0 (p.1.1 t).1, PUnit.unit),
      by
        show p.1.1 (max t 0) = (X.δ 1 (X.σ 0 (p.1.1 t).1), X.δ 0 (X.σ 0 (p.1.1 t).1))
        rw [max_eq_left (show (0 : I) ≤ t from nonneg t), hσ]
        exact hp t,
      by
        show p.1.1 (max t 1) = (x, x)
        rw [max_eq_right (show t ≤ (1 : I) from le_one t)]
        exact h1⟩
  refine ⟨hσ x, (ZerothHomotopy.sound ⟨⟨F, ?_⟩, ?_, ?_⟩).symm⟩
  · exact Continuous.subtype_mk (G.continuous.prodMk
      (((X.σ 0).hom.continuous.comp (continuous_fst.comp p.1.1.continuous)).prodMk
        continuous_const)) _
  · exact Subtype.ext (Prod.ext
      (ContinuousMap.ext fun s => congrArg p.1.1 (max_eq_right (show (0 : I) ≤ s from nonneg s)))
      (Prod.ext he.symm (Subsingleton.elim _ _)))
  · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) (Prod.ext ?_ rfl))
    · show p.1.1 (max 1 s) = (X.δ 1 (X.σ 0 x), X.δ 0 (X.σ 0 x))
      rw [max_eq_left (show s ≤ (1 : I) from le_one s), h1, hσ]
    · show X.σ 0 (p.1.1 1).1 = X.σ 0 x
      rw [h1]

/-- Transport of a point of `Map(x, y)` along a path `Γ` in `X₀ × X₀` from `(x, y)` to
`(x', y')`: the edge stays, and its path is followed by `Γ`. -/
noncomputable def transportMappingSpace (X : SimplicialObject TopCat.{u}) {x y x' y' : X _⦋0⦌}
    (Γ : Path (x, y) (x', y')) : C(X.MappingSpace x y, X.MappingSpace x' y') where
  toFun p := ⟨((Path.trans (⟨p.1.1, p.2.1, p.2.2⟩ :
      Path (X.δ 1 p.1.2.1, X.δ 0 p.1.2.1) (x, y)) Γ).toContinuousMap, p.1.2),
    (Path.trans (⟨p.1.1, p.2.1, p.2.2⟩ : Path (X.δ 1 p.1.2.1, X.δ 0 p.1.2.1) (x, y)) Γ).source,
    (Path.trans (⟨p.1.1, p.2.1, p.2.2⟩ : Path (X.δ 1 p.1.2.1, X.δ 0 p.1.2.1) (x, y)) Γ).target⟩
  continuous_toFun := Continuous.subtype_mk ((ContinuousMap.continuous_of_continuous_uncurry _
    (Path.trans_continuous_family
      (fun p : X.MappingSpace x y =>
        (⟨p.1.1, p.2.1, p.2.2⟩ : Path (X.δ 1 p.1.2.1, X.δ 0 p.1.2.1) (x, y)))
      (continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
        continuous_fst)).prodMk continuous_snd))
      (fun _ => Γ) (Γ.continuous.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_subtype_val)) _

/-- Transport of classes in `π₀ Map(x, y)` along a path `Γ` from `(x, y)` to `(x', y')`. -/
noncomputable def transportClass (X : SimplicialObject TopCat.{u}) {x y x' y' : X _⦋0⦌}
    (Γ : Path (x, y) (x', y')) : X.MappingClasses x y → X.MappingClasses x' y' :=
  ZerothHomotopy.lift (fun p => ZerothHomotopy.mk (transportMappingSpace X Γ p))
    fun _ _ γ => ZerothHomotopy.sound (γ.map (transportMappingSpace X Γ).continuous)

/-- Characterisation: `Composes` is carried along paths of the three pairs of ends that agree
at each shared end. -/
theorem composes_transport (X : SimplicialObject TopCat.{u}) {x y z x' y' z' : X _⦋0⦌}
    (Γ₁ : Path (x, y) (x', y')) (Γ₂ : Path (y, z) (y', z')) (Γ₃ : Path (x, z) (x', z'))
    (h : ∀ t, (Γ₁ t).1 = (Γ₃ t).1 ∧ (Γ₁ t).2 = (Γ₂ t).1 ∧ (Γ₂ t).2 = (Γ₃ t).2)
    {a : X.MappingClasses x y} {b : X.MappingClasses y z} {c : X.MappingClasses x z}
    (hc : X.Composes a b c) :
    X.Composes (transportClass X Γ₁ a) (transportClass X Γ₂ b) (transportClass X Γ₃ c) := by
  obtain ⟨s, p, q, r, hp, hq, hr, hpt, rfl, rfl, rfl⟩ := hc
  refine ⟨s, transportMappingSpace X Γ₁ p, transportMappingSpace X Γ₂ q,
    transportMappingSpace X Γ₃ r, hp, hq, hr, fun t => ?_, rfl, rfl, rfl⟩
  show ((Path.trans _ Γ₁) t).1 = ((Path.trans _ Γ₃) t).1 ∧
    ((Path.trans _ Γ₁) t).2 = ((Path.trans _ Γ₂) t).1 ∧
    ((Path.trans _ Γ₂) t).2 = ((Path.trans _ Γ₃) t).2
  simp only [Path.trans_apply]
  split_ifs
  · exact hpt _
  · exact h _

/-- Characterisation: the class of `s₀ x` is carried to the class of `s₀ x'` along a path on
the diagonal from `(x, x)` to `(x', x')`. -/
theorem isClassOf_transport (X : SimplicialObject TopCat.{u}) {x x' : X _⦋0⦌}
    (Γ : Path (x, x) (x', x')) (hΓ : ∀ t, (Γ t).2 = (Γ t).1) {e : X.MappingClasses x x}
    (he : X.IsClassOf (X.σ 0 x) e) : X.IsClassOf (X.σ 0 x') (transportClass X Γ e) := by
  obtain ⟨h, rfl⟩ := he
  refine isClassOf_σ_of_diag X _ ?_ fun t => ?_
  · show _ = X.σ 0 ((Path.trans _ Γ) 0).1
    rw [Path.source]
    exact congrArg (X.σ 0) (congrArg Prod.fst h).symm
  · show ((Path.trans _ Γ) t).2 = ((Path.trans _ Γ) t).1
    rw [Path.trans_apply]
    split_ifs
    · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h).symm
    · exact hΓ _

/-- The path form of the second clause of `IsDwyerKanEquivalence` agrees with the form by inverse
classes: an invertible edge whose source is joined to `x'` and whose target is joined to `y`
exists iff there are classes `a : x' → y` and `b : y → x'` with `b ∘ a = [s₀ x']` and
`a ∘ b = [s₀ y]` in the sense of `Composes`.
Catalogue: qt-def-completion-of-a-segal-space. -/
theorem exists_isInvertible_joined_iff_exists_inverse_classes (Y : SimplicialObject TopCat.{u})
    (x' y : Y _⦋0⦌) :
    (∃ e : Y _⦋1⦌, Y.IsInvertible e ∧ Joined (Y.δ 1 e) x' ∧ Joined (Y.δ 0 e) y) ↔
      ∃ (a : ZerothHomotopy (Y.MappingSpace x' y)) (b : ZerothHomotopy (Y.MappingSpace y x'))
        (ex : ZerothHomotopy (Y.MappingSpace x' x')) (ey : ZerothHomotopy (Y.MappingSpace y y)),
        Y.IsClassOf (Y.σ 0 x') ex ∧ Y.IsClassOf (Y.σ 0 y) ey ∧ Y.Composes a b ex ∧
          Y.Composes b a ey := by
  constructor
  · rintro ⟨e, ⟨x, z, a, b, ex, ez, ⟨hf, -⟩, hx, hz, hab, hba⟩, ⟨α⟩, ⟨β⟩⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf
    exact ⟨transportClass Y (α.prod β) a, transportClass Y (β.prod α) b,
      transportClass Y (α.prod α) ex, transportClass Y (β.prod β) ez,
      isClassOf_transport Y (α.prod α) (fun _ => rfl) hx,
      isClassOf_transport Y (β.prod β) (fun _ => rfl) hz,
      composes_transport Y (α.prod β) (β.prod α) (α.prod α) (fun _ => ⟨rfl, rfl, rfl⟩) hab,
      composes_transport Y (β.prod α) (α.prod β) (β.prod β) (fun _ => ⟨rfl, rfl, rfl⟩) hba⟩
  · rintro ⟨a, b, ex, ey, hx, hy, ⟨s, p, q, r, hp, hq, hr, hpt, rfl, rfl, rfl⟩, hba⟩
    let P : Path (Y.δ 1 p.1.2.1, Y.δ 0 p.1.2.1) (x', y) := ⟨p.1.1, p.2.1, p.2.2⟩
    let α : Path (Y.δ 1 p.1.2.1) x' := P.map continuous_fst
    let β : Path (Y.δ 0 p.1.2.1) y := P.map continuous_snd
    let H := Path.Homotopy.reflTransSymm P
    refine ⟨p.1.2.1, ⟨_, _, transportClass Y P.symm (.mk p),
      transportClass Y (β.symm.prod α.symm) (.mk q), transportClass Y (α.symm.prod α.symm) (.mk r),
      transportClass Y (β.symm.prod β.symm) ey, ⟨rfl, ZerothHomotopy.sound
        ⟨⟨fun t => ⟨(ContinuousMap.curry H.toContinuousMap t, p.1.2.1, PUnit.unit),
          H.source t, H.target t⟩, ?_⟩, ?_, ?_⟩⟩,
      isClassOf_transport Y (α.symm.prod α.symm) (fun _ => rfl) hx,
      isClassOf_transport Y (β.symm.prod β.symm) (fun _ => rfl) hy,
      composes_transport Y P.symm (β.symm.prod α.symm) (α.symm.prod α.symm)
        (fun _ => ⟨rfl, rfl, rfl⟩) ⟨s, p, q, r, hp, hq, hr, hpt, rfl, rfl, rfl⟩,
      composes_transport Y (β.symm.prod α.symm) P.symm (β.symm.prod β.symm)
        (fun _ => ⟨rfl, rfl, rfl⟩) hba⟩, ⟨α⟩, ⟨β⟩⟩
    · exact Continuous.subtype_mk ((ContinuousMap.curry H.toContinuousMap).continuous.prodMk
        continuous_const) _
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s => H.apply_zero s) rfl)
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s => H.apply_one s)
        (Prod.ext rfl (Subsingleton.elim _ _)))

/-- Left unit law for `Composes`, in every simplicial space: `a ∘ [s₀ x] = a`, witnessed by the
degenerate 2-simplex `s₀ f` on a representative `f` of `a`.
Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
theorem composes_id_left (X : SimplicialObject TopCat.{u}) {x y : X _⦋0⦌}
    {e : X.MappingClasses x x} (he : X.IsClassOf (X.σ 0 x) e) (a : X.MappingClasses x y) :
    X.Composes e a a := by
  induction a using ZerothHomotopy.rec with
  | mk p =>
  have k₀ : X.δ 0 (X.σ 0 p.1.2.1) = p.1.2.1 :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self X (i := (0 : Fin 2))) _
  have k₁ : X.δ 1 (X.σ 0 p.1.2.1) = p.1.2.1 :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ X (i := (0 : Fin 2))) _
  have k₂ : X.δ 2 (X.σ 0 p.1.2.1) = X.σ 0 (X.δ 1 p.1.2.1) :=
    ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_of_gt X (n := 0) (i := 1) (j := 0) (by decide)) _
  have hσ : (X.δ 1 (X.σ 0 (X.δ 1 p.1.2.1)), X.δ 0 (X.σ 0 (X.δ 1 p.1.2.1))) =
      (X.δ 1 p.1.2.1, X.δ 1 p.1.2.1) :=
    Prod.ext (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ X (i := (0 : Fin 1))) _)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self X (i := (0 : Fin 1))) _)
  have h0 : (p.1.1 0).1 = X.δ 1 p.1.2.1 := congrArg Prod.fst p.2.1
  have h1 : p.1.1 1 = (x, y) := p.2.2
  let p' : X.MappingSpace x x :=
    ⟨(⟨fun t => ((p.1.1 t).1, (p.1.1 t).1), (continuous_fst.comp p.1.1.continuous).prodMk
      (continuous_fst.comp p.1.1.continuous)⟩, X.σ 0 (X.δ 1 p.1.2.1), PUnit.unit),
      by
        show ((p.1.1 0).1, (p.1.1 0).1) =
          (X.δ 1 (X.σ 0 (X.δ 1 p.1.2.1)), X.δ 0 (X.σ 0 (X.δ 1 p.1.2.1)))
        rw [h0, hσ],
      by
        show ((p.1.1 1).1, (p.1.1 1).1) = (x, x)
        rw [h1]⟩
  have hp' : X.IsClassOf (X.σ 0 x) (ZerothHomotopy.mk p') :=
    isClassOf_σ_of_diag X p' (congrArg (X.σ 0) h0.symm) fun _ => rfl
  obtain ⟨h₁, e₁⟩ := he
  obtain ⟨h₂, e₂⟩ := hp'
  exact ⟨X.σ 0 p.1.2.1, p', p, p, k₂.symm, k₀.symm, k₁.symm, fun _ => ⟨rfl, rfl, rfl⟩,
    e₂.symm.trans e₁, rfl, rfl⟩

/-- Right unit law for `Composes`, in every simplicial space: `[s₀ y] ∘ a = a`, witnessed by the
degenerate 2-simplex `s₁ f` on a representative `f` of `a`.
Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
theorem composes_id_right (X : SimplicialObject TopCat.{u}) {x y : X _⦋0⦌}
    {e : X.MappingClasses y y} (he : X.IsClassOf (X.σ 0 y) e) (a : X.MappingClasses x y) :
    X.Composes a e a := by
  induction a using ZerothHomotopy.rec with
  | mk p =>
  have k₀ : X.δ 0 (X.σ 1 p.1.2.1) = X.σ 0 (X.δ 0 p.1.2.1) :=
    ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_of_le X (n := 0) (i := 0) (j := 0) (by decide)) _
  have k₁ : X.δ 1 (X.σ 1 p.1.2.1) = p.1.2.1 :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self X (i := (1 : Fin 2))) _
  have k₂ : X.δ 2 (X.σ 1 p.1.2.1) = p.1.2.1 :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ X (i := (1 : Fin 2))) _
  have hσ : (X.δ 1 (X.σ 0 (X.δ 0 p.1.2.1)), X.δ 0 (X.σ 0 (X.δ 0 p.1.2.1))) =
      (X.δ 0 p.1.2.1, X.δ 0 p.1.2.1) :=
    Prod.ext (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ X (i := (0 : Fin 1))) _)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self X (i := (0 : Fin 1))) _)
  have h0 : (p.1.1 0).2 = X.δ 0 p.1.2.1 := congrArg Prod.snd p.2.1
  have h1 : p.1.1 1 = (x, y) := p.2.2
  let q' : X.MappingSpace y y :=
    ⟨(⟨fun t => ((p.1.1 t).2, (p.1.1 t).2), (continuous_snd.comp p.1.1.continuous).prodMk
      (continuous_snd.comp p.1.1.continuous)⟩, X.σ 0 (X.δ 0 p.1.2.1), PUnit.unit),
      by
        show ((p.1.1 0).2, (p.1.1 0).2) =
          (X.δ 1 (X.σ 0 (X.δ 0 p.1.2.1)), X.δ 0 (X.σ 0 (X.δ 0 p.1.2.1)))
        rw [h0, hσ],
      by
        show ((p.1.1 1).2, (p.1.1 1).2) = (y, y)
        rw [h1]⟩
  have hq' : X.IsClassOf (X.σ 0 y) (ZerothHomotopy.mk q') :=
    isClassOf_σ_of_diag X q' (congrArg (X.σ 0) h0.symm) fun _ => rfl
  obtain ⟨h₁, e₁⟩ := he
  obtain ⟨h₂, e₂⟩ := hq'
  exact ⟨X.σ 1 p.1.2.1, p, q', p, k₂.symm, k₀.symm, k₁.symm, fun _ => ⟨rfl, rfl, rfl⟩,
    rfl, e₂.symm.trans e₁, rfl⟩

/-- Non-instance: off Segal spaces `Composes` is not total. In the hollow triangle `∂Δ[2]` the
classes of the edges `0 → 1` and `1 → 2` have no composite: a 2-simplex with those two faces
would be the missing face `0 → 1 → 2`.
Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
theorem exists_not_composes_hollow :
    ∃ (x y z : hollow _⦋0⦌) (a : hollow.MappingClasses x y) (b : hollow.MappingClasses y z),
      ∀ c : hollow.MappingClasses x z, ¬ hollow.Composes a b c := by
  let v : Fin 3 → hollow _⦋0⦌ := fun k =>
    (⟨SSet.stdSimplex.objMk ⟨fun _ => k, fun _ _ _ => le_rfl⟩,
      fun h => absurd (Fintype.card_le_of_surjective _ h) (by decide)⟩ :
        (∂Δ[2] : SSet.{0}) _⦋0⦌)
  let e₀₁ := hollowEdge (SSet.stdSimplex.edge 2 0 1 (by decide))
  let e₁₂ := hollowEdge (SSet.stdSimplex.edge 2 1 2 (by decide))
  have h₀₁ : (hollow.δ 1 e₀₁, hollow.δ 0 e₀₁) = (v 0, v 1) :=
    Prod.ext (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl))
      (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl))
  have h₁₂ : (hollow.δ 1 e₁₂, hollow.δ 0 e₁₂) = (v 1, v 2) :=
    Prod.ext (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl))
      (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl))
  refine ⟨v 0, v 1, v 2, cls hollow e₀₁ h₀₁, cls hollow e₁₂ h₁₂,
    fun c hc => ?_⟩
  obtain ⟨s, p, q, r, hp, hq, -, -, hpa, hqb, -⟩ := hc
  have : DiscreteTopology (hollow _⦋1⦌) := ⟨rfl⟩
  have k₂ : hollow.δ 2 s = e₀₁ := hp.symm.trans (eq_of_mk_eq hpa (fun w => w.1.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  have k₀ : hollow.δ 0 s = e₁₂ := hq.symm.trans (eq_of_mk_eq hqb (fun w => w.1.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  have h₀ : (s : (∂Δ[2] : SSet.{0}) _⦋2⦌).1 0 = 0 :=
    congrArg (fun z : hollow _⦋1⦌ => (z : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 0) k₂
  have h₁ : (s : (∂Δ[2] : SSet.{0}) _⦋2⦌).1 1 = 1 :=
    congrArg (fun z : hollow _⦋1⦌ => (z : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 1) k₂
  have h₂ : (s : (∂Δ[2] : SSet.{0}) _⦋2⦌).1 2 = 2 :=
    congrArg (fun z : hollow _⦋1⦌ => (z : (∂Δ[2] : SSet.{0}) _⦋1⦌).1 1) k₀
  refine (s : (∂Δ[2] : SSet.{0}) _⦋2⦌).2 fun j => ?_
  fin_cases j
  exacts [⟨0, h₀⟩, ⟨1, h₁⟩, ⟨2, h₂⟩]

/-- In the discrete nerve of a category, `Composes a b` has at most one value: two
2-simplices with the same outer faces `d₂`, `d₀` agree (the nerve is strictly Segal), so their
inner faces `d₁` agree, and points of a mapping space with the same edge agree (paths in a
discrete space are constant).
Catalogue: qt-def-invertible-morphism-in-a-segal-space. -/
theorem composes_unique_nerve (C : Type u) [SmallCategory C]
    {x y z : (nerve C ⋙ TopCat.discrete) _⦋0⦌}
    {a : SimplicialObject.MappingClasses (nerve C ⋙ TopCat.discrete) x y}
    {b : SimplicialObject.MappingClasses (nerve C ⋙ TopCat.discrete) y z}
    {c c' : SimplicialObject.MappingClasses (nerve C ⋙ TopCat.discrete) x z}
    (h : SimplicialObject.Composes (nerve C ⋙ TopCat.discrete) a b c)
    (h' : SimplicialObject.Composes (nerve C ⋙ TopCat.discrete) a b c') : c = c' := by
  obtain ⟨s, p, q, r, hp, hq, hr, -, rfl, rfl, rfl⟩ := h
  obtain ⟨s', p', q', r', hp', hq', hr', -, hpp, hqq, rfl⟩ := h'
  have : DiscreteTopology ((nerve C ⋙ TopCat.discrete) _⦋0⦌) := ⟨rfl⟩
  have : DiscreteTopology ((nerve C ⋙ TopCat.discrete) _⦋1⦌) := ⟨rfl⟩
  have e₂ : (nerve C).δ 2 s = (nerve C).δ 2 s' :=
    hp.symm.trans ((eq_of_mk_eq hpp.symm (fun w => w.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).trans hp')
  have e₀ : (nerve C).δ 0 s = (nerve C).δ 0 s' :=
    hq.symm.trans ((eq_of_mk_eq hqq.symm (fun w => w.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).trans hq')
  have m₀ : (mkOfSucc 0 : ⦋1⦌ ⟶ ⦋2⦌) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have m₁ : (mkOfSucc 1 : ⦋1⦌ ⟶ ⦋2⦌) = SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  have hs : s = s' := by
    refine (Nerve.strictSegal C).spineInjective (SSet.Path.ext' fun i => ?_)
    fin_cases i
    · show (nerve C).map (mkOfSucc 0).op s = (nerve C).map (mkOfSucc 0).op s'
      rw [m₀]; exact e₂
    · show (nerve C).map (mkOfSucc 1).op s = (nerve C).map (mkOfSucc 1).op s'
      rw [m₁]; exact e₀
  subst hs
  have hc : ∀ (w : SimplicialObject.MappingSpace (nerve C ⋙ TopCat.discrete) x z) t,
      w.1.1 t = (x, z) :=
    fun w t => (PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
      w.1.1.continuous (x := t) (y := 1)).trans w.2.2
  exact congrArg ZerothHomotopy.mk (Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => (hc r t).trans (hc r' t).symm)
    (Prod.ext (hr.trans hr'.symm) (Subsingleton.elim _ _))))

/-- The vertex `0` of the nerve of `[1]`. -/
def i₀ : interval _⦋0⦌ := (OrderHom.const (Fin 1) (0 : Fin 2) : Fin 1 →o Fin 2)

/-- The vertex `1` of the nerve of `[1]`. -/
def i₁ : interval _⦋0⦌ := (OrderHom.const (Fin 1) (1 : Fin 2) : Fin 1 →o Fin 2)

/-- Value: in the nerve of `[1]` the mapping space from `0` to `1` has a point, the edge
`0 → 1` with the constant path. -/
theorem nonempty_mappingSpace_interval : Nonempty (interval.MappingSpace i₀ i₁) :=
  ⟨ContinuousMap.toHomotopyPullback _ _ ⟨((OrderHom.id : Fin 2 →o Fin 2), PUnit.unit),
    Prod.ext (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl))
      (OrderHom.ext _ _ (funext fun k => by fin_cases k; rfl))⟩⟩

/-- Value: the mapping space has a direction. In the nerve of `[1]` the mapping space from
`1` to `0` is empty: its points would be edges with source `1` and target `0`, and there is
no monotone map `[1] → [1]` with these values. -/
theorem isEmpty_mappingSpace_interval : IsEmpty (interval.MappingSpace i₁ i₀) := by
  refine ⟨fun w => ?_⟩
  have : DiscreteTopology (interval _⦋0⦌) := ⟨rfl⟩
  have hc : w.1.1 0 = w.1.1 1 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) w.1.1.continuous
  rw [w.2.1, w.2.2] at hc
  have e₀ : (show Fin 2 →o Fin 2 from w.1.2.1) 0 = 1 :=
    congrArg (fun v : interval _⦋0⦌ => (show Fin 1 →o Fin 2 from v) 0) (congrArg Prod.fst hc)
  have e₁ : (show Fin 2 →o Fin 2 from w.1.2.1) 1 = 0 :=
    congrArg (fun v : interval _⦋0⦌ => (show Fin 1 →o Fin 2 from v) 0) (congrArg Prod.snd hc)
  have hm := (show Fin 2 →o Fin 2 from w.1.2.1).monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [e₀, e₁] at hm
  exact absurd hm (by decide)

/-- Value: the mapping space is a homotopy fibre, not the strict fibre. In the constant
simplicial space on the unit interval no edge has source `0` and target `1`, the faces being
identities, but the mapping space from `0` to `1` has a point: the edge `0` with the path
`t ↦ (0, t)` from its pair of ends `(0, 0)` to `(0, 1)`. -/
theorem nonempty_mappingSpace_constInterval :
    Nonempty (SimplicialObject.MappingSpace constInterval (0 : I) (1 : I)) ∧
      ∀ f : constInterval _⦋1⦌,
        (constInterval.δ 1 f, constInterval.δ 0 f) ≠ ((0 : I), (1 : I)) :=
  ⟨⟨⟨(⟨fun t => ((0 : I), t), continuous_const.prodMk continuous_id⟩, ((0 : I), PUnit.unit)),
      rfl, rfl⟩⟩,
    fun _ h => zero_ne_one (α := I) ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))⟩

/-- Value: over a discrete space of objects the mapping space from `x` to `y` is the set of
edges from `x` to `y`. The canonical map from the strict fibre of the pair of faces over
`(x, y)` is a bijection: a path in the discrete `X₀ × X₀` is constant. So in the discrete nerve
of a category the points of the mapping space are the morphisms from `x` to `y`. -/
theorem bijective_toMappingSpace_of_discrete (X : SimplicialObject TopCat.{u})
    [DiscreteTopology (X _⦋0⦌)] (x y : X _⦋0⦌) :
    Function.Bijective (fun f : {f : X _⦋1⦌ // (X.δ 1 f, X.δ 0 f) = (x, y)} =>
      (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
        (ContinuousMap.const PUnit (x, y)) ⟨(f.1, PUnit.unit), f.2⟩ : X.MappingSpace x y)) := by
  refine ⟨fun f g h => Subtype.ext (congrArg (fun w : X.MappingSpace x y => w.1.2.1) h),
    fun w => ?_⟩
  have hc : ∀ t, w.1.1 t = w.1.1 1 := fun t =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) w.1.1.continuous
  exact ⟨⟨w.1.2.1, w.2.1.symm.trans ((hc 0).trans w.2.2)⟩,
    Subtype.ext (Prod.ext (ContinuousMap.ext fun t => w.2.1.symm.trans ((hc 0).trans (hc t).symm))
      rfl)⟩

/-- Value: the mapping space is the iterated homotopy fibre product
`{x} ×ʰ_{X₀} X₁ ×ʰ_{X₀} {y}` of the source. The homotopy fibre product `{x} ×ʰ_{X₀} X₁` is
taken along the source map `d₁`, and its homotopy fibre product with `{y}` along the target
`d₀` of its edge: a point is an edge `f` with a path in `X₀` from `x` to the source of `f` and
a path from the target of `f` to `y`. The mapping space is homeomorphic to it, and the
homeomorphism carries the point of an edge `f` from `x` to `y`, with its constant path, to the
image of `f` under the two canonical maps from fibre products to homotopy fibre products: the
class of `f` is the path component that the source calls `[f]`. -/
theorem exists_homeomorph_mappingSpace_iteratedFibre (X : SimplicialObject TopCat.{u})
    (x y : X _⦋0⦌) :
    ∃ e : X.MappingSpace x y ≃ₜ ContinuousMap.HomotopyPullback
        ((X.δ 0).hom.comp (⟨fun w => w.1.2.2,
          continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩ :
            C(ContinuousMap.HomotopyPullback (ContinuousMap.const PUnit.{u + 1} x) (X.δ 1).hom,
              X _⦋1⦌)))
        (ContinuousMap.const PUnit.{u + 1} y),
      ∀ (f : X _⦋1⦌) (h₁ : x = X.δ 1 f) (h₀ : X.δ 0 f = y),
        e (ContinuousMap.toHomotopyPullback ((X.δ 1).hom.prodMk (X.δ 0).hom)
            (ContinuousMap.const PUnit (x, y)) ⟨(f, PUnit.unit), Prod.ext h₁.symm h₀⟩) =
          ContinuousMap.toHomotopyPullback _ (ContinuousMap.const PUnit y)
            ⟨(ContinuousMap.toHomotopyPullback (ContinuousMap.const PUnit x) (X.δ 1).hom
              ⟨(PUnit.unit, f), h₁⟩, PUnit.unit), h₀⟩ :=
  ⟨SimplicialObject.mappingSpaceHomeomorphIteratedFibre X x y,
    SimplicialObject.mappingSpaceHomeomorphIteratedFibre_toHomotopyPullback X x y⟩

/-- Value: the homotopy category of the discrete nerve of a category `C` is `C`. The classes of
the mapping space from `a` to `b` are the morphisms from `a` to `b`; the degenerate edge of `a`
has the class of the identity of `a`; and a class is a composite of two classes exactly when
its morphism is the composite of their morphisms. -/
theorem exists_equiv_mappingClasses_nerve (C : Type u) [SmallCategory C] :
    ∃ e : ∀ a b : C, ZerothHomotopy (SimplicialObject.MappingSpace (nerve C ⋙ TopCat.discrete)
        (nerveEquiv.symm a) (nerveEquiv.symm b)) ≃ (a ⟶ b),
      (∀ a : C, SimplicialObject.IsClassOf (nerve C ⋙ TopCat.discrete)
        ((nerve C).σ 0 (nerveEquiv.symm a)) ((e a a).symm (𝟙 a))) ∧
      ∀ (a b c : C) (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c),
        SimplicialObject.Composes (nerve C ⋙ TopCat.discrete) ((e a b).symm f) ((e b c).symm g)
          ((e a c).symm h) ↔ f ≫ g = h := by
  refine ⟨fun a b => (SSet.mappingClassesEquivEdge _ _).trans nerve.homEquiv, fun a => ?_,
    fun a b c f g h => ?_⟩
  · refine (SSet.isClassOf_comp_discrete_iff _ _).2 ?_
    show (SSet.mappingClassesEquivEdge _ _ ((SSet.mappingClassesEquivEdge _ _).symm
      (nerve.edgeMk (𝟙 a)))).edge = _
    rw [Equiv.apply_symm_apply, nerve.edgeMk_id]
    rfl
  · refine (SSet.composes_comp_discrete_iff _ _ _).trans ?_
    show Nonempty (SSet.Edge.CompStruct
      (SSet.mappingClassesEquivEdge _ _ ((SSet.mappingClassesEquivEdge _ _).symm (nerve.edgeMk f)))
      (SSet.mappingClassesEquivEdge _ _ ((SSet.mappingClassesEquivEdge _ _).symm (nerve.edgeMk g)))
      (SSet.mappingClassesEquivEdge _ _ ((SSet.mappingClassesEquivEdge _ _).symm
        (nerve.edgeMk h)))) ↔ _
    simp only [Equiv.apply_symm_apply]
    exact nerve.nonempty_compStruct_iff f g h

/-- Value: the invertible edges of a Segal space are the isomorphisms of its homotopy category.
In the discrete nerve of a category `C`, a Segal space with homotopy category `C`, an edge is
invertible exactly when its morphism is an isomorphism of `C`. -/
theorem isInvertible_nerve_iff_isIso (C : Type u) [SmallCategory C] (e : ComposableArrows C 1) :
    SimplicialObject.IsInvertible (nerve C ⋙ TopCat.discrete) e ↔ IsIso e.hom := by
  have h := nerve.isInvertible_comp_discrete_iff e.hom
  rwa [ComposableArrows.mk₁_hom] at h

/-- Agreement of the mapping space with `HigherCat.mapSpace`, the mapping space of a simplicial
object in simplicial sets. A simplicial set `Y` gives a simplicial space with discrete levels
in both settings, and for two vertices `x`, `y` the path components of the two mapping spaces
from `x` to `y` correspond: the class of a point of the one goes to the class of a vertex of
the other exactly when the two have the same edge of `Y`. -/
theorem exists_equiv_mappingClasses_π₀_mapSpace (Y : SSet.{u}) (x y : Y _⦋0⦌) :
    ∃ e : ZerothHomotopy (SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y) ≃
        SSet.π₀ (HigherCat.mapSpace (Y ⋙ SimplicialObject.const (Type u)) x y),
      ∀ (w : SimplicialObject.MappingSpace (Y ⋙ TopCat.discrete) x y)
        (v : (HigherCat.mapSpace (Y ⋙ SimplicialObject.const (Type u)) x y) _⦋0⦌),
        e (ZerothHomotopy.mk w) = SSet.π₀.mk v ↔
          w.1.2.1 = (HigherCat.hoPullback.fst _ _).app (op ⦋0⦌) v :=
  ⟨(SSet.mappingClassesEquivEdge x y).trans
      (Equiv.ofBijective _ (HigherCat.bijective_π₀_mk_edgePoint x y)),
    fun w v => eq_comm.trans ((HigherCat.π₀_mk_eq_mk_edgePoint_iff v
      (SSet.mappingSpaceEdge w)).trans eq_comm)⟩

/-- Agreement of invertibility with `HigherCat.IsInvertible`, the invertible arrows of a
simplicial object in simplicial sets: in the nerve of a category, taken with discrete levels in
both settings, the same edges are invertible. -/
theorem isInvertible_nerve_iff_isInvertible (C : Type u) [SmallCategory C]
    (e : ComposableArrows C 1) :
    SimplicialObject.IsInvertible (nerve C ⋙ TopCat.discrete) e ↔
      HigherCat.IsInvertible (nerve C ⋙ SimplicialObject.const (Type u)) e := by
  have h := HigherCat.isInvertible_nerve_comp_discrete_iff C e.hom
  rw [ComposableArrows.mk₁_hom] at h
  exact (isInvertible_nerve_iff_isIso C e).trans h.symm

end CompleteSegalSanity
