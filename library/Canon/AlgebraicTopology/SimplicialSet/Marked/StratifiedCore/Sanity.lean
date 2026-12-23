import Canon.AlgebraicTopology.SimplicialSet.Marked.StratifiedCore
import Canon.AlgebraicTopology.Quasicategory.Complicial.Saturated
import Canon.AlgebraicTopology.Quasicategory.Complicial.Stratified

universe u

namespace SSet.Stratified

open CategoryTheory Simplicial Opposite

/-- The edge of `Δ[1]` from `0` to `1`. -/
def coreEdge01 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (by decide)

/-- The edge `0 → 1` of `Δ[1]` is not degenerate. -/
theorem coreEdge01_not_degenerate : coreEdge01.{u} ∉ (Δ[1] : SSet.{u}).degenerate 1 := by
  rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_strictMono, Fin.strictMono_iff_lt_succ]
  decide

/-- The top triangle of `Δ[2]`. -/
def coreTop : (Δ[2] : SSet.{u}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)

/-- The edge `0 → 1` of the top triangle of `Δ[2]` is not degenerate. -/
theorem coreTop_edge_not_degenerate :
    (Δ[2] : SSet.{u}).map (SimplexCategory.δ 2).op coreTop ∉ (Δ[2] : SSet.{u}).degenerate 1 := by
  rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_strictMono, Fin.strictMono_iff_lt_succ]
  decide

/-- The top triangle of `Δ[2]` is not degenerate. -/
theorem coreTop_not_degenerate : coreTop.{u} ∉ (Δ[2] : SSet.{u}).degenerate 2 := by
  rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_strictMono, Fin.strictMono_iff_lt_succ]
  decide

/-- `Δ[2]` with only its degenerate edges thin and every simplex of dimension `≥ 2` thin. -/
def degenerateEdgesTwo : Stratified.{u} where
  toSSet := Δ[2]
  thin
    | 0 => Δ[2].degenerate 1
    | _ + 1 => Set.univ
  degenerate_subset
    | 0 => subset_rfl
    | _ + 1 => Set.subset_univ _

/-- `Δ[2]` with every edge thin and, above dimension `1`, only the degenerate simplices thin. -/
def allEdgesThinTwo : Stratified.{u} where
  toSSet := Δ[2]
  thin
    | 0 => Set.univ
    | n + 1 => Δ[2].degenerate (n + 2)
  degenerate_subset
    | 0 => Set.subset_univ _
    | _ + 1 => subset_rfl

/-- The edge marking of the point with every simplex thin: every edge is degenerate. -/
def edgeMarkingPoint : Marked.{u} := edgeMarking (maximal (Δ[0] : SSet.{u}))

/-- The edge marking of `Δ[1]` with every simplex thin: the edge `0 → 1` is marked. -/
def edgeMarkingMaximalOne : Marked.{u} := edgeMarking (maximal (Δ[1] : SSet.{u}))

/-- The edge marking of `Δ[1]` with only its degenerate simplices thin: `0 → 1` is not marked. -/
def edgeMarkingMinimalOne : Marked.{u} := edgeMarking (minimal (Δ[1] : SSet.{u}))

/-- The edge `0 → 1` is marked in the edge marking of `Δ[1]` with every simplex thin: the edge
marking marks the thin edges, not only the degenerate ones.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem coreEdge01_mem_marked_core_maximal :
    coreEdge01.{u} ∈ (Marked.core edgeMarkingMaximalOne.{u}).obj (op ⦋1⦌) :=
  fun _ ↦ trivial

/-- The edge `0 → 1` lies outside the edge core of `Δ[1]` with its degenerate simplices thin:
the edge marking marks only the thin edges.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem coreEdge01_not_mem_marked_core :
    coreEdge01.{u} ∉ (Marked.core edgeMarkingMinimalOne.{u}).obj (op ⦋1⦌) := by
  intro h
  have h1 := h (𝟙 _)
  simp only [op_id] at h1
  exact coreEdge01_not_degenerate h1

/-- Separation: the edge markings of `Δ[1]` with every simplex thin and with only its degenerate
simplices thin differ, though their simplicial sets agree.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarkingMaximalOne_ne_edgeMarkingMinimalOne :
    edgeMarkingMaximalOne.{u} ≠ edgeMarkingMinimalOne.{u} := by
  intro h
  have hall : ∀ e : edgeMarkingMaximalOne.{u}.toSSet _⦋1⦌, e ∈ edgeMarkingMaximalOne.{u}.marked :=
    fun _ ↦ trivial
  rw [h] at hall
  exact coreEdge01_not_degenerate (hall coreEdge01)

/-- Degenerate case: at the point with every simplex thin the edge core is everything.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem marked_core_edgeMarkingPoint : Marked.core edgeMarkingPoint.{u} = ⊤ := by
  ext n x
  exact ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The agreement of the edge core with the `0`-core at `Δ[1]` with every simplex thin.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem marked_core_edgeMarking_maximal_one :
    Marked.core edgeMarkingMaximalOne.{u} = coreSubcomplex 0 (maximal (Δ[1] : SSet.{u})) := by
  ext n x
  exact ⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The agreement of the edge core with the `0`-core at `Δ[1]` with only its degenerate simplices
thin; there the edge `0 → 1` lies outside both.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem marked_core_edgeMarking_minimal_one :
    Marked.core edgeMarkingMinimalOne.{u} = coreSubcomplex 0 (minimal (Δ[1] : SSet.{u})) := by
  ext n x
  constructor
  · intro hx k f _
    cases k with
    | zero => exact hx f
    | succ m =>
      exact Set.eq_univ_iff_forall.1
        ((Δ[1] : SSet.{u}).degenerate_eq_univ_of_hasDimensionLT (1 + 1) (m + 2)) _
  · intro hx f
    exact hx 0 f le_rfl

/-- The agreement of the edge core with the `0`-core at `degenerateEdgesTwo`, where the top
triangle is thin yet lies in neither core.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem marked_core_edgeMarking_degenerateEdgesTwo :
    Marked.core (edgeMarking degenerateEdgesTwo.{u}) = coreSubcomplex 0 degenerateEdgesTwo := by
  ext n x
  constructor
  · intro hx k f _
    cases k with
    | zero => exact hx f
    | succ m => trivial
  · intro hx f
    exact hx 0 f le_rfl

/-- The top triangle of `degenerateEdgesTwo` lies outside the edge core of its edge marking.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem coreTop_not_mem_marked_core :
    coreTop.{u} ∉ (Marked.core (edgeMarking degenerateEdgesTwo.{u})).obj (op ⦋2⦌) :=
  fun h ↦ coreTop_edge_not_degenerate (h (SimplexCategory.δ 2))

/-- The hypothesis is needed: in `allEdgesThinTwo` the top triangle has all its edges thin, so
lies in the edge core, but is not thin, so lies outside the `0`-core.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem not_forall_marked_core_edgeMarking_eq :
    ¬ ∀ X : Stratified.{u}, Marked.core (edgeMarking X) = coreSubcomplex 0 X := by
  intro h
  have hx : coreTop.{u} ∈ (Marked.core (edgeMarking allEdgesThinTwo)).obj (op ⦋2⦌) :=
    fun _ ↦ trivial
  rw [h allEdgesThinTwo] at hx
  exact coreTop_not_degenerate (hx 1 (𝟙 _) zero_le_one)

/-- The edge of `Δ[2]` from `0` to `1`. -/
def coreEdge01Two : (Δ[2] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge 2 0 1 (by decide)

/-- The edge of `Δ[2]` from `1` to `2`. -/
def coreEdge12Two : (Δ[2] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge 2 1 2 (by decide)

/-- The edge `1 → 2` of `Δ[2]` is not degenerate. -/
theorem coreEdge12Two_not_degenerate : coreEdge12Two.{u} ∉ (Δ[2] : SSet.{u}).degenerate 1 := by
  rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_strictMono, Fin.strictMono_iff_lt_succ]
  decide

/-- The edges `1 → 2` and `0 → 1` of `Δ[2]` differ. -/
theorem coreEdge12Two_ne_coreEdge01Two : coreEdge12Two.{u} ≠ coreEdge01Two.{u} := by
  intro h
  have h0 := congrArg (fun e : (Δ[2] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.objEquiv e 0) h
  revert h0
  decide

/-- `Δ[2]` with its degenerate edges and the edge `0 → 1` thin, and every simplex of dimension
`≥ 2` thin: its edge marking is neither the flat nor the sharp one. -/
def oneEdgeThinTwo : Stratified.{u} where
  toSSet := Δ[2]
  thin
    | 0 => {e | e ∈ Δ[2].degenerate 1 ∨ e = coreEdge01Two}
    | _ + 1 => Set.univ
  degenerate_subset
    | 0 => fun _ h ↦ Or.inl h
    | _ + 1 => Set.subset_univ _

/-- The edge marking of `oneEdgeThinTwo`: some non-degenerate edges marked, not all. -/
def edgeMarkingOneEdgeThinTwo : Marked.{u} := edgeMarking oneEdgeThinTwo

/-- At a marking neither flat nor sharp, the thin non-degenerate edge `0 → 1` is marked.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem coreEdge01Two_mem_marked_oneEdgeThinTwo :
    coreEdge01Two.{u} ∈ edgeMarkingOneEdgeThinTwo.{u}.marked :=
  Or.inr rfl

/-- At the same marking, the edge `1 → 2`, not thin, lies outside the edge core.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem coreEdge12Two_not_mem_marked_core_oneEdgeThinTwo :
    coreEdge12Two.{u} ∉ (Marked.core edgeMarkingOneEdgeThinTwo.{u}).obj (op ⦋1⦌) := by
  intro h
  have h1 := h (𝟙 _)
  simp only [op_id] at h1
  rcases h1 with hd | he
  · exact coreEdge12Two_not_degenerate hd
  · exact coreEdge12Two_ne_coreEdge01Two he

/-- The agreement of the edge core with the `0`-core at `oneEdgeThinTwo`, a `1`-trivial
stratified set whose edge marking is neither flat nor sharp.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem marked_core_edgeMarking_oneEdgeThinTwo :
    Marked.core edgeMarkingOneEdgeThinTwo.{u} = coreSubcomplex 0 oneEdgeThinTwo := by
  ext n x
  constructor
  · intro hx k f _
    cases k with
    | zero => exact hx f
    | succ m => trivial
  · intro hx f
    exact hx 0 f le_rfl

/-- The simplicial set of the edge marking is the simplicial set of the stratified set.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_toSSet (X : Stratified.{u}) : (edgeMarking X).toSSet = X.toSSet := rfl

/-- The marked edges of the edge marking are the thin edges.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_marked (X : Stratified.{u}) : (edgeMarking X).marked = X.thin 0 := rfl

/-- A map of stratified simplicial sets carries the marked edges of the edge marking of its
source to marked edges of the edge marking of its target.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem map_marked_edgeMarking {X Y : Stratified.{u}} (f : X ⟶ Y) :
    ∀ e ∈ (edgeMarking X).marked, f.hom.app (op ⦋1⦌) e ∈ (edgeMarking Y).marked :=
  fun e h ↦ f.map_thin 0 e h

/-- The map of edge markings induced by an identity is the identity.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_map_id (X : Stratified.{u}) :
    𝟙 (edgeMarking X) = Marked.Hom.mk (𝟙 X : X ⟶ X).hom (map_marked_edgeMarking (𝟙 X)) := rfl

/-- The map of edge markings induced by a composite is the composite of the induced maps.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_map_comp {X Y Z : Stratified.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    @CategoryStruct.comp Marked.{u} _ (edgeMarking X) (edgeMarking Y) (edgeMarking Z)
        (Marked.Hom.mk f.hom (map_marked_edgeMarking f))
        (Marked.Hom.mk g.hom (map_marked_edgeMarking g)) =
      Marked.Hom.mk (f ≫ g).hom (map_marked_edgeMarking (f ≫ g)) :=
  rfl

/-- A marked simplicial set with only the degenerate simplices of dimension `≥ 2` thin. -/
def ofMarkedMinimal (M : Marked.{u}) : Stratified.{u} where
  toSSet := M.toSSet
  thin
    | 0 => M.marked
    | n + 1 => M.toSSet.degenerate (n + 2)
  degenerate_subset
    | 0 => M.degenerate_subset
    | _ + 1 => subset_rfl

/-- A marked simplicial set with every simplex of dimension `≥ 2` thin. -/
def ofMarkedMaximal (M : Marked.{u}) : Stratified.{u} where
  toSSet := M.toSSet
  thin
    | 0 => M.marked
    | _ + 1 => Set.univ
  degenerate_subset
    | 0 => M.degenerate_subset
    | _ + 1 => Set.subset_univ _

/-- The edge marking of the minimal stratification above a marked simplicial set is that set.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_ofMarkedMinimal (M : Marked.{u}) : edgeMarking (ofMarkedMinimal M) = M := rfl

/-- The edge marking of the maximal stratification above a marked simplicial set is that set.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_ofMarkedMaximal (M : Marked.{u}) : edgeMarking (ofMarkedMaximal M) = M := rfl

/-- The minimal and maximal stratifications above one marked simplicial set have the same edge
marking.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_ofMarkedMinimal_eq_ofMarkedMaximal (M : Marked.{u}) :
    edgeMarking (ofMarkedMinimal M) = edgeMarking (ofMarkedMaximal M) := rfl

/-- The edge marking of the thin simplex `Δ[1]_t` is the sharp `Δ[1]`: its one non-degenerate
edge is its top simplex, hence thin.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_thinSimplex_one :
    edgeMarking (thinSimplex.{u} 1) = Marked.sharp (Δ[1] : SSet.{u}) := by
  have h : (thinSimplex.{u} 1).thin 0 = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ (Δ[1] : SSet.{u}).degenerate 1
    · exact Or.inl hx
    · have hs := (SSet.stdSimplex.mem_nonDegenerate_iff_strictMono x).1 hx
      exact Or.inr (Set.range_eq_univ.2 (Finite.injective_iff_surjective.1 hs.injective))
  show (⟨Δ[1], (thinSimplex.{u} 1).thin 0, _⟩ : Marked.{u}) = ⟨Δ[1], Set.univ, _⟩
  congr

/-- The edge marking of the thin simplex `Δ[2]_t` is the flat `Δ[2]`: no edge of `Δ[2]` meets
all three vertices.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
theorem edgeMarking_thinSimplex_two :
    edgeMarking (thinSimplex.{u} 2) = Marked.flat (Δ[2] : SSet.{u}) := by
  have h : (thinSimplex.{u} 2).thin 0 = (Δ[2] : SSet.{u}).degenerate 1 := by
    ext x
    refine ⟨fun hx ↦ hx.elim id fun hr ↦ ?_, Or.inl⟩
    have hc := Fintype.card_le_of_surjective _ (Set.range_eq_univ.1 hr)
    simp at hc
  show (⟨Δ[2], (thinSimplex.{u} 2).thin 0, _⟩ : Marked.{u}) = ⟨Δ[2], Δ[2].degenerate 1, _⟩
  congr

end SSet.Stratified
