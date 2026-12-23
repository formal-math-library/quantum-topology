import Canon.Jacobi.ExternalVertexFiltration
import Canon.Jacobi.DiagramEquivalence.Sanity
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.EquivalentClass
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.WheelGraph
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the filtrations by the number of external vertices

* A combination of diagrams lies in the subspace of index `n` exactly when every diagram that
  occurs in it has at most `n` external vertices. The subspaces increase strictly with `n` and
  exhaust the space; the subspace of index `0` is the line spanned by the empty diagram.
* The basis consists of diagrams, not of presentations: two presentations give the same basis
  vector exactly when they are equivalent. On a circle two chords side by side and two nested
  chords are one diagram, and two crossing chords are another one; on a directed line the first
  two differ. The tripod and its mirror image are one Chinese character and two diagrams on a
  circle. At the kind circled asterisk the diagrams are those at the asterisk.
* The image of the filtration in the space of diagrams modulo the relations is the span of the
  classes of the diagrams with at most `n` legs.
-/

noncomputable section

namespace Jacobi

namespace ExternalVertexFiltrationSanity

open TangleDiagram SmallDiagram DiagramEquivalenceSanity

section general

variable (k : Type*) [Field k] (c : SiteKind)

/-- Every diagram has a presentation. -/
theorem mk_surjective : Function.Surjective (DiagramClass.mk c) :=
  fun d => Quot.inductionOn (motive := fun d => ∃ D, DiagramClass.mk c D = d) d
    fun D => ⟨D, rfl⟩

/-- Two presentations give the same diagram exactly when they are equivalent. -/
theorem mk_eq_mk_iff (D E : TangleDiagram Unit) :
    DiagramClass.mk c D = DiagramClass.mk c E ↔ EquivalentAt (fun _ : Unit => c) D E :=
  EquivalentAt.quot_mk_eq_iff

/-- Two presentations give the same basis vector of the space spanned by the diagrams exactly
when they are equivalent. -/
theorem single_mk_eq_single_mk_iff (D E : TangleDiagram Unit) :
    Finsupp.single (DiagramClass.mk c D) (1 : k) = Finsupp.single (DiagramClass.mk c E) 1 ↔
      EquivalentAt (fun _ : Unit => c) D E := by
  rw [← mk_eq_mk_iff]
  exact ⟨fun h => Finsupp.single_left_injective one_ne_zero h, fun h => by rw [h]⟩

/-- The number of external vertices of a diagram: all its presentations have as many legs. -/
def legCount : DiagramClass c → ℕ :=
  Quot.lift (fun D => D.numLegs ()) fun _ _ h => (h.numLegs_eq ()).symm

/-- The number of external vertices of the diagram that `D` presents is the number of legs of
`D`. -/
theorem legCount_mk (D : TangleDiagram Unit) :
    legCount c (DiagramClass.mk c D) = D.numLegs () :=
  rfl

/-- The subspace of index `n` is the space of the combinations supported on the diagrams with at
most `n` external vertices. -/
theorem externalVertexFiltration_eq_supported (n : ℕ) :
    externalVertexFiltration k c n = Finsupp.supported k k {d | legCount c d ≤ n} := by
  rw [Finsupp.supported_eq_span_single, externalVertexFiltration]
  congr 1
  ext x
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨DiagramClass.mk c D, hD, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨D, rfl⟩ := mk_surjective c d
    exact ⟨D, hd, rfl⟩

/-- A combination of diagrams lies in the subspace of index `n` exactly when every diagram that
occurs in it has at most `n` external vertices. -/
theorem mem_externalVertexFiltration_iff (n : ℕ) (x : DiagramClass c →₀ k) :
    x ∈ externalVertexFiltration k c n ↔ ∀ d ∈ x.support, legCount c d ≤ n := by
  rw [externalVertexFiltration_eq_supported, Finsupp.mem_supported]
  rfl

/-- A diagram lies in the subspace of index `n` exactly when it has at most `n` external
vertices. -/
theorem single_mem_externalVertexFiltration_iff (n : ℕ) (D : TangleDiagram Unit) :
    Finsupp.single (DiagramClass.mk c D) (1 : k) ∈ externalVertexFiltration k c n ↔
      D.numLegs () ≤ n := by
  rw [mem_externalVertexFiltration_iff, Finsupp.support_single _ one_ne_zero]
  simp [legCount_mk]

/-- The subspaces increase with the index. -/
theorem externalVertexFiltration_mono : Monotone (externalVertexFiltration k c) :=
  fun _ _ hmn => Submodule.span_mono fun _ ⟨D, hD, hx⟩ => ⟨D, hD.trans hmn, hx⟩

/-- They increase strictly: the wheel with `n + 1` spokes has `n + 1` external vertices. -/
theorem externalVertexFiltration_lt_succ (n : ℕ) :
    externalVertexFiltration k c n < externalVertexFiltration k c (n + 1) := by
  refine lt_of_le_of_ne (externalVertexFiltration_mono k c n.le_succ) fun h => ?_
  have h1 : Finsupp.single (DiagramClass.mk c (wheelDiagram (n + 1))) (1 : k) ∈
      externalVertexFiltration k c (n + 1) :=
    (single_mem_externalVertexFiltration_iff k c _ _).mpr (wheelDiagram_numLegs (n + 1)).le
  rw [← h, single_mem_externalVertexFiltration_iff, wheelDiagram_numLegs] at h1
  exact Nat.not_succ_le_self n h1

/-- Every combination of diagrams lies in one of the subspaces. -/
theorem exists_mem_externalVertexFiltration (x : DiagramClass c →₀ k) :
    ∃ n, x ∈ externalVertexFiltration k c n := by
  refine ⟨x.support.sup (legCount c), ?_⟩
  rw [mem_externalVertexFiltration_iff]
  exact fun d hd => Finset.le_sup (f := legCount c) hd

/-- The subspaces exhaust the space spanned by the diagrams. -/
theorem iSup_externalVertexFiltration : ⨆ n, externalVertexFiltration k c n = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨n, hn⟩ := exists_mem_externalVertexFiltration k c x
  exact Submodule.mem_iSup_of_mem n hn

/-- A presentation without legs presents the empty diagram: every connected component of a
diagram has an external vertex. -/
theorem equivalent_empty_of_numLegs_eq_zero (D : TangleDiagram Unit) (h : D.numLegs () = 0) :
    EquivalentAt (fun _ : Unit => c) (TangleDiagram.empty Unit) D := by
  have h0 : D.legs () = [] := List.length_eq_zero_iff.mp h
  have hL : IsEmpty D.L := ⟨fun l => by
    obtain ⟨s, hs⟩ := D.legs_cover l
    rw [h0] at hs
    exact absurd hs List.not_mem_nil⟩
  have hV : IsEmpty D.V := ⟨fun v => hL.false (D.linked_leg v).choose⟩
  refine ⟨(Equiv.equivOfIsEmpty Empty D.V : Empty ≃ D.V),
    (Equiv.equivOfIsEmpty Empty D.L : Empty ≃ D.L), fun v => v.elim, fun x => ?_, fun s => ?_⟩
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  · rw [h0]
    exact SiteKind.SameLegs.of_eq _ rfl

/-- The subspace of index `0` is the line spanned by the empty diagram. -/
theorem externalVertexFiltration_zero :
    externalVertexFiltration k c 0 =
      Submodule.span k {Finsupp.single (DiagramClass.mk c (TangleDiagram.empty Unit)) 1} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨D, hD, rfl⟩
    rw [← (single_mk_eq_single_mk_iff k c _ _).mpr
      (equivalent_empty_of_numLegs_eq_zero c D (Nat.le_zero.mp hD))]
    exact Submodule.mem_span_singleton_self _
  · rintro _ rfl
    exact Submodule.subset_span ⟨TangleDiagram.empty Unit, Nat.le_refl 0, rfl⟩

/-- The subspace of index `0` has dimension one: there is a single diagram without external
vertices, the empty one. -/
theorem finrank_externalVertexFiltration_zero :
    Module.finrank k (externalVertexFiltration k c 0) = 1 := by
  rw [externalVertexFiltration_zero]
  exact finrank_span_singleton (Finsupp.single_ne_zero.mpr one_ne_zero)

/-- The class of a diagram in the space of diagrams modulo the relations: the common class of its
presentations. -/
def classOf : DiagramClass c → TangleSpace k fun _ : Unit => c :=
  Quot.lift (TangleSpace.of k fun _ : Unit => c) fun _ _ h => (of_eq_of_equivalent k h).symm

/-- The linear map from the space spanned by the diagrams to the space of diagrams modulo the
relations: a diagram goes to its class. -/
def toSpace : (DiagramClass c →₀ k) →ₗ[k] TangleSpace k fun _ : Unit => c :=
  Finsupp.linearCombination k (classOf k c)

/-- The map to the space of diagrams modulo the relations sends the diagram that `D` presents
to the class of `D`. -/
theorem toSpace_single_mk (D : TangleDiagram Unit) :
    toSpace k c (Finsupp.single (DiagramClass.mk c D) 1) =
      TangleSpace.of k (fun _ : Unit => c) D := by
  rw [toSpace, Finsupp.linearCombination_single, one_smul]
  rfl

/-- The image of the subspace of index `n` in the space of diagrams modulo the relations is the
span of the classes of the diagrams with at most `n` legs. -/
theorem map_toSpace_externalVertexFiltration (n : ℕ) :
    (externalVertexFiltration k c n).map (toSpace k c) =
      TangleSpace.legsLE k (fun _ : Unit => c) () n := by
  rw [externalVertexFiltration, TangleSpace.legsLE, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    exact ⟨D, hD, toSpace_single_mk k c D⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, ⟨D, hD, rfl⟩, toSpace_single_mk k c D⟩

end general

section examples

/-- The empty diagram lies in the subspace of index `0`. -/
theorem single_empty_mem_zero (c : SiteKind) :
    Finsupp.single (DiagramClass.mk c (TangleDiagram.empty Unit)) (1 : ℚ) ∈
      externalVertexFiltration ℚ c 0 :=
  (single_mem_externalVertexFiltration_iff ℚ c 0 _).mpr (Nat.le_refl 0)

/-- The strut has two external vertices: it lies in the subspace of index `2`. -/
theorem single_strut_mem_two (c : SiteKind) :
    Finsupp.single (DiagramClass.mk c strut) (1 : ℚ) ∈ externalVertexFiltration ℚ c 2 :=
  (single_mem_externalVertexFiltration_iff ℚ c 2 _).mpr (Nat.le_refl 2)

/-- The strut lies in the subspace of index `3` as well. -/
theorem single_strut_mem_three (c : SiteKind) :
    Finsupp.single (DiagramClass.mk c strut) (1 : ℚ) ∈ externalVertexFiltration ℚ c 3 :=
  (single_mem_externalVertexFiltration_iff ℚ c 3 _).mpr (by decide : (2 : ℕ) ≤ 3)

/-- The strut does not lie in the subspace of index `1`: its two external vertices are counted,
not its trivalent vertices, of which it has none. -/
theorem single_strut_not_mem_one (c : SiteKind) :
    Finsupp.single (DiagramClass.mk c strut) (1 : ℚ) ∉ externalVertexFiltration ℚ c 1 :=
  fun h => absurd ((single_mem_externalVertexFiltration_iff ℚ c 1 _).mp h)
    (by decide : ¬ (2 : ℕ) ≤ 1)

/-- The tripod has three external vertices and one trivalent vertex: it lies in the subspace of
index `3` and not in that of index `2`. -/
theorem single_tripod_mem_three_not_mem_two (c : SiteKind) :
    Finsupp.single (DiagramClass.mk c tripod) (1 : ℚ) ∈ externalVertexFiltration ℚ c 3 ∧
      Finsupp.single (DiagramClass.mk c tripod) (1 : ℚ) ∉ externalVertexFiltration ℚ c 2 :=
  ⟨(single_mem_externalVertexFiltration_iff ℚ c 3 _).mpr (Nat.le_refl 3),
    fun h => absurd ((single_mem_externalVertexFiltration_iff ℚ c 2 _).mp h)
      (by decide : ¬ (3 : ℕ) ≤ 2)⟩

/-- On a circle, two chords side by side and two nested chords are one diagram, cut at two
points: their difference is zero, so it lies in the subspace of index `0`. -/
theorem single_parallelChords_sub_single_nestedChords_mem_zero :
    Finsupp.single (DiagramClass.mk SiteKind.circle parallelChords) (1 : ℚ) -
        Finsupp.single (DiagramClass.mk SiteKind.circle nestedChords) 1
      ∈ externalVertexFiltration ℚ SiteKind.circle 0 := by
  rw [(single_mk_eq_single_mk_iff ℚ SiteKind.circle _ _).mpr
    equivalent_parallelChords_nestedChords, sub_self]
  exact Submodule.zero_mem _

/-- A difference of two different diagrams with `n + 1` external vertices each lies in the
subspace of index `n + 1` and not in that of index `n`. -/
theorem single_sub_single_mem_succ_not_mem (c : SiteKind) (n : ℕ) {D E : TangleDiagram Unit}
    (hD : D.numLegs () = n + 1) (hE : E.numLegs () = n + 1)
    (h : ¬ EquivalentAt (fun _ : Unit => c) D E) :
    Finsupp.single (DiagramClass.mk c D) (1 : ℚ) - Finsupp.single (DiagramClass.mk c E) 1
        ∈ externalVertexFiltration ℚ c (n + 1) ∧
      Finsupp.single (DiagramClass.mk c D) (1 : ℚ) - Finsupp.single (DiagramClass.mk c E) 1
        ∉ externalVertexFiltration ℚ c n := by
  refine ⟨Submodule.sub_mem _
    ((single_mem_externalVertexFiltration_iff ℚ c (n + 1) D).mpr hD.le)
    ((single_mem_externalVertexFiltration_iff ℚ c (n + 1) E).mpr hE.le), fun hmem => ?_⟩
  rw [mem_externalVertexFiltration_iff] at hmem
  have hne : DiagramClass.mk c D ≠ DiagramClass.mk c E :=
    fun he => h ((mk_eq_mk_iff c D E).mp he)
  have hsupp : DiagramClass.mk c D ∈
      (Finsupp.single (DiagramClass.mk c D) (1 : ℚ) -
        Finsupp.single (DiagramClass.mk c E) 1).support := by
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, sub_zero]
    exact one_ne_zero
  have h4 := hmem _ hsupp
  rw [legCount_mk] at h4
  omega

/-- On a directed line, two chords side by side and two nested chords are two diagrams: their
difference lies in the subspace of index `4` and not in that of index `3`. -/
theorem single_parallelChords_sub_single_nestedChords_interval :
    Finsupp.single (DiagramClass.mk SiteKind.interval parallelChords) (1 : ℚ) -
          Finsupp.single (DiagramClass.mk SiteKind.interval nestedChords) 1
        ∈ externalVertexFiltration ℚ SiteKind.interval 4 ∧
      Finsupp.single (DiagramClass.mk SiteKind.interval parallelChords) (1 : ℚ) -
          Finsupp.single (DiagramClass.mk SiteKind.interval nestedChords) 1
        ∉ externalVertexFiltration ℚ SiteKind.interval 3 :=
  single_sub_single_mem_succ_not_mem _ 3 rfl rfl not_equivalent_parallelChords_nestedChords

/-- On a circle, two chords side by side and two crossing chords are two diagrams: their
difference lies in the subspace of index `4` and not in that of index `3`. -/
theorem single_parallelChords_sub_single_crossedChords_circle :
    Finsupp.single (DiagramClass.mk SiteKind.circle parallelChords) (1 : ℚ) -
          Finsupp.single (DiagramClass.mk SiteKind.circle crossedChords) 1
        ∈ externalVertexFiltration ℚ SiteKind.circle 4 ∧
      Finsupp.single (DiagramClass.mk SiteKind.circle parallelChords) (1 : ℚ) -
          Finsupp.single (DiagramClass.mk SiteKind.circle crossedChords) 1
        ∉ externalVertexFiltration ℚ SiteKind.circle 3 :=
  single_sub_single_mem_succ_not_mem _ 3 rfl rfl not_equivalent_parallelChords_crossedChords

/-- The tripod and its mirror image are one Chinese character: the external vertices of a
Chinese character are not ordered. So their difference lies in the subspace of index `0`. -/
theorem single_tripod_sub_single_mirror_mem_zero :
    Finsupp.single (DiagramClass.mk SiteKind.asterisk tripod) (1 : ℚ) -
        Finsupp.single (DiagramClass.mk SiteKind.asterisk (tripod.swapSlots () 1 2)) 1
      ∈ externalVertexFiltration ℚ SiteKind.asterisk 0 := by
  rw [(single_mk_eq_single_mk_iff ℚ SiteKind.asterisk _ _).mpr equivalent_tripod_swapSlots,
    sub_self]
  exact Submodule.zero_mem _

/-- At the kind circled asterisk the external vertices are free and unordered as at the
asterisk: the diagrams are the same, and so are the subspaces. -/
theorem externalVertexFiltration_circledAsterisk (k : Type*) [Field k] (n : ℕ) :
    (externalVertexFiltration k SiteKind.circledAsterisk n :
        Submodule k (DiagramClass SiteKind.asterisk →₀ k))
      = externalVertexFiltration k SiteKind.asterisk n :=
  rfl

/-- The tripod and its mirror image are one diagram at the kind circled asterisk too. -/
theorem single_tripod_sub_single_mirror_mem_zero_circledAsterisk :
    Finsupp.single (DiagramClass.mk SiteKind.circledAsterisk tripod) (1 : ℚ) -
        Finsupp.single (DiagramClass.mk SiteKind.circledAsterisk (tripod.swapSlots () 1 2)) 1
      ∈ externalVertexFiltration ℚ SiteKind.circledAsterisk 0 := by
  rw [(single_mk_eq_single_mk_iff ℚ SiteKind.circledAsterisk _ _).mpr
    equivalent_tripod_swapSlots, sub_self]
  exact Submodule.zero_mem _

/-- With its external vertices on a circle the tripod is not its mirror image: the cyclic orders
at the trivalent vertex and along the circle are part of the diagram. The difference of the two
diagrams lies in the subspace of index `3` and not in that of index `2`. -/
theorem single_tripod_sub_single_mirror_circle :
    Finsupp.single (DiagramClass.mk SiteKind.circle tripod) (1 : ℚ) -
          Finsupp.single (DiagramClass.mk SiteKind.circle (tripod.swapSlots () 1 2)) 1
        ∈ externalVertexFiltration ℚ SiteKind.circle 3 ∧
      Finsupp.single (DiagramClass.mk SiteKind.circle tripod) (1 : ℚ) -
          Finsupp.single (DiagramClass.mk SiteKind.circle (tripod.swapSlots () 1 2)) 1
        ∉ externalVertexFiltration ℚ SiteKind.circle 2 :=
  single_sub_single_mem_succ_not_mem _ 2 rfl rfl not_equivalent_tripod_swapSlots

end examples

end ExternalVertexFiltrationSanity

end Jacobi

end
