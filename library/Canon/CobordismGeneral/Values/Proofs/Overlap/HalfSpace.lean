import Canon.CobordismGeneral.Values.Proofs.Overlap.GraphVector
import Canon.CobordismGeneral.Values.Proofs.Overlap.ValueMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields
import Mathlib.Analysis.Convex.Topology

/-!
# Sliced values with last times in a convex set off a coordinate hyperplane

Where the `a`-th last time is not zero, the tangential parts of the other indices are a frame and
determine the `a`-th one by the relation with the last times.  So over a convex set of last times
off that hyperplane the bordisms with sliced values retract onto the framed bordisms, by moving
the last times along straight lines.

## Main definitions

* `CobordismGeneral.Values.graphMap`, `dropMap`: the two maps of diagrams.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_graphMap_app`: the retraction, at every index.
* `CobordismGeneral.Values.graphMap_dropMap`: it is a strict one.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord valueSub value)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

open Slices (LastTimes slicedType)

variable {k : ℕ} (a : Fin (k + 1))

/-- A frame spans a subspace of the dimension of its length. -/
theorem span_eq_of_frame {n : ℕ} {W : Submodule ℝ (Ambient n)} {v : Fin n → Ambient n}
    [FiniteDimensional ℝ W] (hd : Module.finrank ℝ W = n)
    (hv : (frameType n n).IsAdmissible W v) : Submodule.span ℝ (range v) = W :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hv.2))
    ((finrank_span_eq_card hv.1).trans ((Fintype.card_fin n).trans hd.symm))

variable (C : Set (Fin (k + 1) → ℝ)) (hCa : ∀ b ∈ C, b a ≠ 0)

/-- The bordisms with sliced values whose last times lie in a set. -/
abbrev timesOver (k : ℕ) (C : Set (Fin (k + 1) → ℝ)) :
    CobordismLow.Local.Sub (fieldBord (slicedType k)) :=
  valueSub (slicedType k) fun x ↦ x.2.1 ∈ C

/-- The framed bordisms as a subdiagram of themselves. -/
abbrev allFrames (n : ℕ) : CobordismLow.Local.Sub (fieldBord (frameType n n)) :=
  valueSub (frameType n n) fun _ ↦ True

/-- The sliced value of a frame and fixed last times. -/
def graphValue (b₀ : LastTimes k) (hb₀ : b₀.1 a ≠ 0) :
    C(@Subtype (frameType k k).Value fun _ ↦ True, (slicedType k).Value) :=
  ⟨fun v ↦ (graphVector a b₀.1 v.1, b₀),
    (continuous_graphVector (X := @Subtype (frameType k k).Value fun _ ↦ True) (v := fun v ↦ v.1) a
      continuous_const continuous_subtype_val fun _ ↦ hb₀).prodMk
      continuous_const⟩

/-- The sliced values of frames are admissible. -/
theorem isValueMap_graphValue (b₀ : LastTimes k) (hb₀ : b₀.1 a ≠ 0) :
    IsValueMap (graphValue a b₀ hb₀) :=
  fun _ _ _ hd hx ↦ isAdmissible_graphVector a hx.1 (span_eq_of_frame hd hx) b₀ hb₀

/-- The other parts of a sliced value. -/
def dropValue : C({x : (slicedType k).Value // x.2.1 ∈ C}, (frameType k k).Value) :=
  ⟨fun x ↦ x.1.1 ∘ a.succAbove, continuous_pi fun i ↦
    (continuous_apply (a.succAbove i)).comp (continuous_fst.comp continuous_subtype_val)⟩

include hCa in
/-- The other parts are frames. -/
theorem isValueMap_dropValue : IsValueMap (dropValue a C) :=
  fun _ x _ _ hx ↦ isAdmissible_comp_succAbove a hx (hCa _ x.2)

/-- The sliced bordisms of framed bordisms with fixed last times. -/
def graphMap (b₀ : LastTimes k) (hb₀ : b₀.1 a ≠ 0) (hb₀C : b₀.1 ∈ C) :
    (allFrames k).toDiagram ⟶ (timesOver k C).toDiagram :=
  valueMap (graphValue a b₀ hb₀) (isValueMap_graphValue a b₀ hb₀) fun _ ↦ hb₀C

/-- The framed bordisms of sliced bordisms over the set. -/
def dropMap : (timesOver k C).toDiagram ⟶ (allFrames k).toDiagram :=
  valueMap (dropValue a C) (isValueMap_dropValue a C hCa) fun _ ↦ trivial

/-- Forgetting the fixed last times gives the frames back. -/
theorem graphMap_dropMap (b₀ : LastTimes k) (hb₀ : b₀.1 a ≠ 0) (hb₀C : b₀.1 ∈ C) :
    graphMap a C b₀ hb₀ hb₀C ≫ dropMap a C hCa = 𝟙 _ := by
  ext d L z
  refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_)
  · rfl
  funext i
  exact graphVector_succAbove a b₀.1 _ i

variable (hconv : Convex ℝ C)

include hCa hconv in
/-- **Over a convex set off the hyperplane the framed bordisms model the sliced ones**, at every
index. -/
theorem isWeakEquivalence_graphMap_app (b₀ : LastTimes k) (hb₀C : b₀.1 ∈ C)
    (d : CobordismLow.Local.Index k) :
    HigherCat.IsWeakEquivalence ((graphMap a C b₀ (hCa _ hb₀C) hb₀C).app d) := by
  let line : C(I × {x : (slicedType k).Value // x.2.1 ∈ C}, Fin (k + 1) → ℝ) :=
    ⟨fun z ↦ (1 - (z.1 : ℝ)) • z.2.1.2.1 + (z.1 : ℝ) • b₀.1, by fun_prop⟩
  have hline : ∀ z, line z ∈ C := fun z ↦
    hconv z.2.2 hb₀C (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel 1 _)
  have hne : ∀ z, line z ≠ 0 := fun z h ↦ hCa _ (hline z) (congrFun h a)
  let H : C(I × {x : (slicedType k).Value // x.2.1 ∈ C}, (slicedType k).Value) :=
    ⟨fun z ↦ (graphVector a (line z) (dropValue a C z.2), ⟨line z, hne z⟩),
      (continuous_graphVector a line.continuous
        ((dropValue a C).continuous.comp continuous_snd) fun z ↦ hCa _ (hline z)).prodMk
        (line.continuous.subtype_mk _)⟩
  refine isWeakEquivalence_valueMap_app (graphValue a b₀ _) _ (fun _ ↦ hb₀C) (dropValue a C)
    (isValueMap_dropValue a C hCa) (fun _ ↦ trivial)
    (fun x ↦ funext fun i ↦ graphVector_succAbove a b₀.1 _ i) H
    (fun t W x _ hd hx ↦ ?_) (fun t x ↦ hline (t, x)) (fun W x hx ↦ ?_) (fun x ↦ ?_) d
  · have hdrop := isAdmissible_comp_succAbove a hx (hCa _ x.2)
    exact isAdmissible_graphVector a hdrop.1 (span_eq_of_frame hd hdrop) ⟨line (t, x), hne _⟩
      (hCa _ (hline (t, x)))
  · have h0 : line (0, x) = x.1.2.1 := by simp [line]
    refine Prod.ext ?_ (Subtype.ext h0)
    change graphVector a (line (0, x)) (x.1.1 ∘ a.succAbove) = x.1.1
    rw [h0]
    exact graphVector_comp_succAbove a hx (hCa _ x.2)
  · have h1 : line (1, x) = b₀.1 := by simp [line]
    refine Prod.ext ?_ (Subtype.ext h1)
    exact congrArg (fun b ↦ graphVector a b (x.1.1 ∘ a.succAbove)) h1

end CobordismGeneral.Values
