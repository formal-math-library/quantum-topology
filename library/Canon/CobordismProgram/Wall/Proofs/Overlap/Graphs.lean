import Canon.CobordismGeneral.Values.Proofs.Overlap.HalfSpace
import Canon.CobordismProgram.Wall.Proofs.Halves.PlaceMaps
import Canon.CobordismProgram.Wall.Proofs.Slices.Condition

/-!
# Sliced values over convex sets of last times, at places, as graphs of frames

At each place let a convex condition on last times keep the `a`-th one off zero.  Then bordisms
with sliced values meeting it whose other parts meet a condition at places deform onto those
which are graphs of frames over last times chosen continuously in the place and the frame, so
dropping the `a`-th part is local.

## Main definitions

* `CobordismProgram.Walls.GraphPlace a P K`: the condition on places and sliced values.
* `CobordismProgram.Walls.graphPlaceMap`, `dropPlaceMap`: the two maps of diagrams.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_graphPlaceMap_app`, `isLocal_dropPlaceMap`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Index Local.IsLocal)
open CobordismGeneral.Slices (LastTimes slicedType)
open CobordismGeneral.Values (graphVector)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ} (a : Fin (k + 1)) (P : Ambient k × (frameType k k).Value → Prop)
  (K : ℝ → (Fin (k + 1) → ℝ) → Prop)

/-- The last times meet a condition and the parts off the `a`-th one a condition on frames at
places. -/
def GraphPlace (z : Ambient k × (slicedType k).Value) : Prop :=
  K (wallCoord z.1) z.2.2.1 ∧ P (z.1, z.2.1 ∘ a.succAbove)

variable {S : ∀ ⦃m : ℕ⦄ ⦃j : Fin k → ℕ⦄ ⦃l : ℕ⦄, BordismFamily k m j l → Prop}
  (hS : IsShapeProperty S) (hK : ∀ x b, K x b → b a ≠ 0)
  (b₀ : C({z : Ambient k × (frameType k k).Value // P z}, Fin (k + 1) → ℝ))
  (hb₀ : ∀ z : {z : Ambient k × (frameType k k).Value // P z}, K (wallCoord z.1.1) (b₀ z))

/-- The graph of a frame over the chosen last times. -/
def graphAtPlace : C({z : Ambient k × (frameType k k).Value // P z}, (slicedType k).Value) :=
  ⟨fun z ↦ (graphVector a (b₀ z) z.1.2, ⟨b₀ z, fun e ↦ hK _ _ (hb₀ z) (congrFun e a)⟩),
    (CobordismGeneral.Values.continuous_graphVector a b₀.continuous
      (continuous_snd.comp continuous_subtype_val) fun z ↦ hK _ _ (hb₀ z)).prodMk
      (b₀.continuous.subtype_mk _)⟩

/-- Graphs are admissible. -/
theorem isPlaceMap_graphAtPlace : IsPlaceMap (graphAtPlace a P K hK b₀ hb₀) :=
  fun _ z _ hd hz ↦ CobordismGeneral.Values.isAdmissible_graphVector a hz.1
    (CobordismGeneral.Values.span_eq_of_frame hd hz) (graphAtPlace a P K hK b₀ hb₀ z).2
    (hK _ _ (hb₀ z))

/-- The parts of a graph off the `a`-th are the frame. -/
theorem comp_succAbove_graphAtPlace (z : {z : Ambient k × (frameType k k).Value // P z}) :
    (graphAtPlace a P K hK b₀ hb₀ z).1 ∘ a.succAbove = z.1.2 :=
  funext fun i ↦ CobordismGeneral.Values.graphVector_succAbove a (b₀ z) z.1.2 i

/-- Graphs meet the condition. -/
theorem graphPlace_graphAtPlace (z : {z : Ambient k × (frameType k k).Value // P z}) :
    GraphPlace a P K (withPlace (graphAtPlace a P K hK b₀ hb₀) z) := by
  refine ⟨hb₀ z, ?_⟩
  change P (z.1.1, (graphAtPlace a P K hK b₀ hb₀ z).1 ∘ a.succAbove)
  rw [comp_succAbove_graphAtPlace]
  exact z.2

/-- The parts off the `a`-th. -/
def dropAtPlace :
    C({z : Ambient k × (slicedType k).Value // GraphPlace a P K z}, (frameType k k).Value) :=
  ⟨fun z ↦ z.1.2.1 ∘ a.succAbove, continuous_pi fun i ↦ (continuous_apply (a.succAbove i)).comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))⟩

include hK in
/-- They are frames. -/
theorem isPlaceMap_dropAtPlace : IsPlaceMap (dropAtPlace a P K) :=
  fun _ z _ _ hz ↦ CobordismGeneral.Values.isAdmissible_comp_succAbove a hz (hK _ _ z.2.1)

/-- **The sliced bordisms of framed ones**, over the chosen last times. -/
def graphPlaceMap :
    (placeSub (frameType k k) hS P).toDiagram ⟶
      (placeSub (slicedType k) hS (GraphPlace a P K)).toDiagram :=
  placeMap hS (graphAtPlace a P K hK b₀ hb₀) (isPlaceMap_graphAtPlace a P K hK b₀ hb₀)
    (graphPlace_graphAtPlace a P K hK b₀ hb₀)

/-- **The framed bordisms of sliced ones.** -/
def dropPlaceMap :
    (placeSub (slicedType k) hS (GraphPlace a P K)).toDiagram ⟶
      (placeSub (frameType k k) hS P).toDiagram :=
  placeMap hS (dropAtPlace a P K) (isPlaceMap_dropAtPlace a P K hK) fun z ↦ z.2.2

/-- Dropping gives the frames back. -/
theorem graphPlaceMap_dropPlaceMap :
    graphPlaceMap a P K hS hK b₀ hb₀ ≫ dropPlaceMap a P K hS hK = 𝟙 _ := by
  ext d L z
  refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_)
  · rfl
  exact comp_succAbove_graphAtPlace a P K hK b₀ hb₀ _

variable (hconv : ∀ x, Convex ℝ {b | K x b})

include hK hconv in
/-- **The graphs model the sliced bordisms with the condition**, at every index. -/
theorem isWeakEquivalence_graphPlaceMap_app (d : Local.Index k) :
    HigherCat.IsWeakEquivalence ((graphPlaceMap a P K hS hK b₀ hb₀).app d) := by
  let Z := {z : Ambient k × (slicedType k).Value // GraphPlace a P K z}
  let drop : C(Z, {z : Ambient k × (frameType k k).Value // P z}) :=
    ⟨fun z ↦ ⟨(z.1.1, dropAtPlace a P K z), z.2.2⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (dropAtPlace a P K).continuous).subtype_mk _⟩
  let line : C(I × {z : Ambient k × (slicedType k).Value // GraphPlace a P K z}, Fin (k + 1) → ℝ) :=
    ⟨fun z ↦ (1 - (z.1 : ℝ)) • z.2.1.2.2.1 + (z.1 : ℝ) • b₀ (drop z.2), by fun_prop⟩
  have hline : ∀ z : I × Z, K (wallCoord z.2.1.1) (line z) := fun z ↦
    hconv _ z.2.2.1 (hb₀ (drop z.2)) (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel 1 _)
  have ha : ∀ z, line z a ≠ 0 := fun z ↦ hK _ _ (hline z)
  let H : C(I × Z, (slicedType k).Value) :=
    ⟨fun z ↦ (graphVector a (line z) (dropAtPlace a P K z.2),
        ⟨line z, fun e ↦ ha z (congrFun e a)⟩),
      (CobordismGeneral.Values.continuous_graphVector a line.continuous
        ((dropAtPlace a P K).continuous.comp continuous_snd) ha).prodMk
        (line.continuous.subtype_mk _)⟩
  refine isWeakEquivalence_placeMap_app hS (graphAtPlace a P K hK b₀ hb₀)
    (isPlaceMap_graphAtPlace a P K hK b₀ hb₀) (graphPlace_graphAtPlace a P K hK b₀ hb₀)
    (dropAtPlace a P K) (isPlaceMap_dropAtPlace a P K hK) (fun z ↦ z.2.2)
    ⟨fun z ↦ z.2.1.2, continuous_snd.comp (continuous_subtype_val.comp continuous_snd)⟩
    (fun _ _ _ _ _ hz ↦ hz) (fun _ z ↦ z.2) (fun _ _ _ ↦ rfl)
    (fun _ z _ ↦ (comp_succAbove_graphAtPlace a P K hK b₀ hb₀ z).symm)
    H (fun t W z hfd hd hz ↦ ?_) (fun t z ↦ ⟨hline (t, z), ?_⟩) (fun W z hz ↦ ?_)
    (fun W z _ ↦ ?_) d
  · have hdrop := isPlaceMap_dropAtPlace a P K hK W z hfd hd hz
    exact CobordismGeneral.Values.isAdmissible_graphVector a hdrop.1
      (CobordismGeneral.Values.span_eq_of_frame hd hdrop) (H (t, z)).2 (ha (t, z))
  · change P (z.1.1, graphVector a (line (t, z)) (dropAtPlace a P K z) ∘ a.succAbove)
    rw [show graphVector a (line (t, z)) (dropAtPlace a P K z) ∘ a.succAbove =
      dropAtPlace a P K z from
      funext fun i ↦ CobordismGeneral.Values.graphVector_succAbove a _ _ i]
    exact z.2.2
  · have h0 : line (0, z) = z.1.2.2.1 := by simp [line]
    refine Prod.ext ?_ (Subtype.ext h0)
    change graphVector a (line (0, z)) (z.1.2.1 ∘ a.succAbove) = z.1.2.1
    rw [h0]
    exact CobordismGeneral.Values.graphVector_comp_succAbove a hz (hK _ _ z.2.1)
  · have h1 : line (1, z) = b₀ (drop z) := by simp [line]
    exact Prod.ext (congrArg (fun b ↦ graphVector a b (dropAtPlace a P K z)) h1) (Subtype.ext h1)

include hK b₀ hb₀ hconv in
/-- **Dropping the `a`-th part is local.** -/
theorem isLocal_dropPlaceMap : Local.IsLocal (dropPlaceMap a P K hS hK) := by
  have hg : Local.IsLocal (graphPlaceMap a P K hS hK b₀ hb₀) :=
    CobordismLow.Local.isLocal_of_levelwise
      (isWeakEquivalence_graphPlaceMap_app a P K hS hK b₀ hb₀ hconv)
  refine hg.of_comp_left ?_
  rw [graphPlaceMap_dropPlaceMap]
  exact CobordismLow.Local.isLocal_of_isIso _

end CobordismProgram.Walls
