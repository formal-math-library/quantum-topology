import Canon.FurtherTheory.ConnectedPart
import Canon.Jacobi.TreeMap
import Canon.Kontsevich.IntegralTreePart
import Canon.Lemmas.FurtherTheory.LogTreeDegreeThree
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.TreeBracketEquiv
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Kontsevich.Bracketed.FirstTree
import Canon.Lemmas.Kontsevich.Bracketed.MilnorInvariants
import Canon.Lemmas.Links3.Jacobi.TripodOnStrands
import Canon.Lemmas.FurtherNotions.BracketedIntegral
import Canon.FurtherNotions.TreeReduction

/-!
# Tests for `FurtherNotions.treeReduction`

* An element with free legs represents the tree reduction when its symmetrization is the term of the
  series, up to diagrams with a cycle on the strands. So the terms that reduce to zero are the
  combinations of diagrams with a cycle, and every element is a tree reduction.
* The tree reduction is linear, and that of the trivial string link is the empty diagram.
* A diagram on the strands reduces to the same diagram with free legs, up to diagrams with more
  trivalent vertices; a connected one reduces to itself.
* The order of the legs on the strands matters: two chords that share a strand, minus the same
  chords in the other order, reduce to a tripod, which is not zero; and three parallel chords reduce
  to three edges and one half of a tree with four legs.
* The reductions of the connected series are, in degree `n`, the kernel `D_n(H)` of the bracket
  `H ⊗ L_n(H) → L_{n+1}(H)`.
* The theorem of Habegger and Masbaum: the tree reduction of the Kontsevich integral of a string
  link is the empty diagram, followed by its first Milnor invariants that are not zero.
* `Kontsevich.IsIntegralTreePart` is the tree reduction of the integral over the chords.
-/

noncomputable section

namespace FurtherNotions.TreeReductionSanity

open FiniteTypeFoundations Jacobi Kontsevich StrandChord FurtherNotions.BracketedIntegral
open GradedCompletion (component)
open scoped TensorProduct

variable {K : Type*} [Field K] [CharZero K] {m n : ℕ}
  {z z' : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval))}

/-- The tree reduction, from the symmetrization isomorphism of the strands. -/
private theorem treeReduction_eq : treeReduction z n =
    (TangleSpace.cyclePart K _).mkQ ((Forest.strandSymm K m).symm (component _ n z)) := by
  refine congrArg (TangleSpace.cyclePart K _).mkQ ((LinearEquiv.symm_apply_eq _).2 ?_)
  exact ((Forest.strandSymm K m).apply_symm_apply _).symm

/-- **Representatives.** An element `x` with free legs represents the tree reduction when the term
of the series is its symmetrization, up to diagrams with a cycle on the strands. -/
theorem mkQ_eq_treeReduction_iff (x : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)) :
    (TangleSpace.cyclePart K _).mkQ x = treeReduction z n ↔
      symmetrization K (List.finRange m) _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) x - component _ n z ∈
        TangleSpace.cyclePart K (fun _ : Fin m => SiteKind.interval) := by
  rw [treeReduction_eq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← strandSymm_symm_mem_cyclePart_iff, map_sub]
  exact Iff.of_eq (congrArg (· - _ ∈ _) ((Forest.strandSymm K m).symm_apply_apply x).symm)

/-- **Diagrams with a cycle.** The terms that reduce to zero are the combinations of diagrams with a
cycle on the strands. -/
theorem treeReduction_eq_zero_iff :
    treeReduction z n = 0 ↔ component _ n z ∈ TangleSpace.cyclePart K _ := by
  rw [← map_zero (TangleSpace.cyclePart K _).mkQ, eq_comm, mkQ_eq_treeReduction_iff, map_zero,
    zero_sub, neg_mem_iff]

/-- **Linearity.** -/
theorem treeReduction_smul_add (c : K) :
    treeReduction (c • z + z') n = c • treeReduction z n + treeReduction z' n := by
  simp only [treeReduction_eq, map_add, map_smul]

/-- **Surjectivity.** Every combination of diagrams of degree `n` with free legs represents a tree
reduction. -/
theorem exists_treeReduction_eq {x : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.degreePart K _ n) :
    ∃ z, treeReduction z n = (TangleSpace.cyclePart K _).mkQ x := by
  refine ⟨GradedCompletion.ofHomogeneous _ n ⟨Forest.strandSymm K m x,
    Published3.symmetrization_mem_degreePart (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) n x hx⟩, ?_⟩
  rw [treeReduction_eq, GradedCompletion.component_ofHomogeneous, if_pos rfl,
    LinearEquiv.symm_apply_apply]

/-- **The trivial string link** has the integral `1`, whose tree reduction is the empty diagram. -/
theorem treeReduction_one :
    treeReduction (1 : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m =>
      SiteKind.interval))) n =
        if n = 0 then (TangleSpace.cyclePart K _).mkQ (.of K _ (.empty (Fin m))) else 0 := by
  rw [treeReduction_eq, GradedCompletion.component_one]
  split_ifs
  · refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)
    exact (symmetrization_of_of_numLegs_le_one K _ _ _ (List.nodup_finRange m)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
      (TangleDiagram.empty (Fin m)) fun _ _ => Nat.zero_le 1).symm
  · rw [map_zero, map_zero]

/-- **More trivalent vertices.** A diagram on the strands reduces to the same diagram with free
legs, up to diagrams with more trivalent vertices. -/
theorem treeReduction_of_diagram (D : TangleDiagram (Fin m)) (hz : component _ n z = .of K _ D) :
    ∃ y ∈ Submodule.span K {x | ∃ E : TangleDiagram (Fin m),
        Fintype.card D.V < Fintype.card E.V ∧ x = .of K (fun _ => SiteKind.asterisk) E},
      treeReduction z n = (TangleSpace.cyclePart K _).mkQ (.of K _ D + y) := by
  refine ⟨(Forest.strandSymm K m).symm (.of K _ D) - .of K _ D, ?_, by
    rw [treeReduction_eq, hz, add_sub_cancel]⟩
  have hV (E : TangleDiagram (Fin m)) (p q : E.L) (hpq : p ≠ q) :
      Fintype.card E.V < Fintype.card (E.fuse p q hpq).V :=
    (Nat.lt_succ_self _).trans_eq Fintype.card_option.symm
  refine (Submodule.span_mono ?_ : TangleSpace.fusionSpan K _ (List.finRange m)
      (fun E => Fintype.card D.V ≤ Fintype.card E.V) ≤ _)
    (symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan (List.nodup_finRange m) _ _ _
      (fun E _ p q hpq hE _ _ _ => hE.trans (hV E p q hpq).le) le_rfl)
  rintro _ ⟨E, s, p, q, hpq, hE, -, -, -, rfl⟩
  exact ⟨_, hE.trans_lt (hV E p q hpq), rfl⟩

open TangleDiagram in
/-- Merging two legs keeps a diagram connected. -/
private theorem connected_fuse {D : TangleDiagram (Fin m)} (hD : D.graph.Connected) {p q : D.L}
    (hpq : p ≠ q) : (D.fuse p q hpq).graph.Connected := by
  have h : ∀ a, ∃ b, D.fuseVertex q b = a := by
    rintro ((_ | v) | ⟨l, hl⟩)
    · exact ⟨Sum.inr q, fuseVertex_inr_self D⟩
    · exact ⟨Sum.inl v, rfl⟩
    · exact ⟨Sum.inr l, fuseVertex_inr_of_ne D hl⟩
  refine ⟨⟨D.fuseVertex q (Sum.inr q)⟩, fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := h a
  obtain ⟨b, rfl⟩ := h b
  exact linked_fuse D hpq (hD.2 a b)

/-- **Connected diagrams.** A connected diagram on the strands, such as a chord or a tree, reduces
to the same diagram with free legs. -/
theorem treeReduction_of_connected {D : TangleDiagram (Fin m)} (hD : D.graph.Connected)
    (hz : component _ n z = .of K _ D) :
    treeReduction z n = (TangleSpace.cyclePart K _).mkQ (.of K _ D) := by
  rw [treeReduction_eq, hz, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine (Submodule.span_le.2 ?_ : TangleSpace.fusionSpan K _ (List.finRange m)
      (fun D => D.graph.Connected) ≤ TangleSpace.cyclePart K _)
    (symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan (List.nodup_finRange m) _ _ _
      (fun E _ _ _ hpq hE _ _ _ => connected_fuse hE hpq) hD)
  rintro _ ⟨E, s, p, q, hpq, hE, -, -, -, rfl⟩
  exact Submodule.subset_span ⟨_, E.hasCycle_fuse_of_linked hpq (hE.2 _ _), rfl⟩

/-- **The order of the legs counts.** -/
theorem treeReduction_commutator
    {z : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin 3 => SiteKind.interval))}
    (hz : component _ 2 z =
      .of K _ ((SmallDiagram.strandChord (0 : Fin 3) 1).stack (SmallDiagram.strandChord 1 2)) -
        .of K _ ((SmallDiagram.strandChord (1 : Fin 3) 2).stack (SmallDiagram.strandChord 0 1))) :
    treeReduction z 2 =
        (TangleSpace.cyclePart K _).mkQ (.of K _ (SmallDiagram.strandTripod (1 : Fin 3) 2 0)) ∧
      treeReduction z 2 ≠ 0 := by
  have h := SmallDiagram.of_stack_chord_sub_of_stack_chord K
  rw [← hz] at h
  refine ⟨Eq.symm ((mkQ_eq_treeReduction_iff _).2 ?_), fun h0 => ?_⟩
  · rw [h, symmetrization_of_of_numLegs_le_one, sub_self]
    · exact zero_mem _
    · decide
  · rw [treeReduction_eq_zero_iff, h] at h0
    exact Published3.of_strandTripod_notMem_cyclePart (by decide) (by decide) (by decide) h0

open FurtherTheory in
/-- **Three parallel chords** between two strands reduce to three edges with free legs and one half
of the tree with two legs of each colour. -/
theorem treeReduction_three_chords
    {z : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin 2 => SiteKind.interval))}
    (hz : component _ 3 z = .of ℂ _ ThreeChords.parallelDiagram) :
    treeReduction z 3 = (TangleSpace.cyclePart ℂ _).mkQ
      (.of ℂ _ ThreeChords.parallelDiagram + (2 : ℂ)⁻¹ • .of ℂ _ ThreeChords.mixedHTree) := by
  refine ((mkQ_eq_treeReduction_iff _).2 ?_).symm
  rw [hz, ← neg_sub, neg_mem_iff]
  exact ThreeChords.of_parallelDiagram_sub_symmetrization_mem_cyclePart _ _ _

open FurtherTheory in
/-- **Trees and the kernel of the bracket.** Every element `t` of `D_n(H)` is the value of exactly
one tree reduction of a series with a connected term of degree `n`. -/
theorem existsUnique_treeReduction {t : (Fin m →₀ K) ⊗[K] FreeLieAlgebra K (Fin m)}
    (ht : t ∈ FreeLieAlgebra.bracketKernelB K (Fin m) n) :
    ∃! c, (∃ z, component _ n z ∈ connectedPart K (fun _ : Fin m => SiteKind.interval) ∧
        treeReduction z n = c) ∧
      ∀ x, (TangleSpace.cyclePart K _).mkQ x = c → treeMap K m x = t := by
  obtain ⟨x, hx, rfl⟩ := exists_mem_treeSpan_treeMap_eq ht
  have h : x ∈ connectedPart K _ ∧ x ∈ TangleSpace.degreePart K _ n := by
    refine Submodule.mem_inf.1 (Submodule.span_le.2 ?_ hx)
    rintro _ ⟨D, hD, hc, rfl⟩
    have := hD.card_add_two_eq_card
    exact ⟨Submodule.subset_span ⟨D, hD.1, rfl⟩, Submodule.subset_span ⟨D, by
      unfold TangleDiagram.degree; omega, rfl⟩⟩
  have hl := List.nodup_finRange m
  have hκ (t : Fin m) (ht : t ∉ List.finRange m) : SiteKind.interval = SiteKind.asterisk :=
    absurd (List.mem_finRange t) ht
  refine ⟨(TangleSpace.cyclePart K _).mkQ x, ⟨⟨GradedCompletion.ofHomogeneous _ n
    ⟨Forest.strandSymm K m x, Published3.symmetrization_mem_degreePart hl (fun _ _ => ⟨rfl, rfl⟩) hκ
      n x h.2⟩, ?_, ?_⟩, fun y hy => ?_⟩, ?_⟩
  · rw [GradedCompletion.component_ofHomogeneous, if_pos rfl]
    exact symmetrization_mem_span hl (fun _ _ => ⟨rfl, rfl⟩) hκ (P := fun D => D.graph.Connected)
      (fun _ _ _ hD _ => hD) h.1
  · rw [treeReduction_eq, GradedCompletion.component_ofHomogeneous, if_pos rfl,
      LinearEquiv.symm_apply_apply]
  · rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hy
    exact treeMap_eq_of_sub_mem_cyclePart K m hy
  · rintro _ ⟨⟨z, hz, rfl⟩, hc⟩
    rw [treeReduction_eq] at hc ⊢
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine mem_cyclePart_of_treeMap_eq_zero
      (sub_mem (strandSymm_symm_mem_connectedPart hz) h.1) ?_
    rw [map_sub, hc _ rfl, sub_self]

/-- **The theorem of Habegger and Masbaum.** Let the longitudes of a string link have words `w j` of
level `k` in the `k`-th term of the lower central series of the free group. Then the tree reduction
of its Kontsevich integral, with the framing numbers zero, vanishes in the degrees from `1` to
`k - 1`, and in degree `k` it is the value of the Milnor map on the words. -/
theorem treeReduction_diagramIntegral {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) {p : Fin m → ℝ} {T : TangleB m 0}
    (hT : T.IsStringLink p) {b : NonAssocWord Unit} {D : QTangleDecomposition (Fin m)}
    (hD : IsStringLinkDiagram b T 0 D) {k : ℕ} (hk : 1 ≤ k) {w : Fin m → FreeGroup (Fin m)}
    (hw : ∀ j, hT.IsZeroFramedLongitudeWord k j (w j))
    (hwk : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) :
    (∀ n, 1 ≤ n → n < k → treeReduction (diagramIntegral (associatorOfSeries K φ) D) n = 0) ∧
      ∀ x, (TangleSpace.cyclePart K _).mkQ x =
          treeReduction (diagramIntegral (associatorOfSeries K φ) D) k →
        treeMap K m x = FreeGroup.milnorMap K k w := by
  obtain ⟨h0, h1⟩ := treeMap_component_diagramIntegral hφ hT hD hk hw hwk
  refine ⟨fun n hn hnk => treeReduction_eq_zero_iff.2 (h0 n hn hnk), fun x hx => ?_⟩
  rw [treeReduction_eq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  rw [← h1]
  exact treeMap_eq_of_sub_mem_cyclePart K m hx

/-- Elements that differ by diagrams with a cycle from a homogeneous element with the symmetrization
`component _ n z`. -/
private theorem exists_symmetrization_eq_iff
    (x : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)) :
    (∃ x' ∈ TangleSpace.degreePart K (fun _ : Fin m => SiteKind.asterisk) n,
      symmetrization K (List.finRange m) _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) x' = component _ n z ∧
        x - x' ∈ TangleSpace.cyclePart K (fun _ : Fin m => SiteKind.asterisk)) ↔
      (TangleSpace.cyclePart K _).mkQ x = treeReduction z n := by
  rw [treeReduction_eq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  constructor
  · rintro ⟨x', -, h, hx⟩
    rwa [← (LinearEquiv.eq_symm_apply (Forest.strandSymm K m)).2 h]
  · exact fun h => ⟨_, strandSymm_symm_mem_degreePart (GradedCompletion.component_mem n z),
      (Forest.strandSymm K m).apply_symm_apply _, h⟩

/-- **The integral over the chords.** `Kontsevich.IsIntegralTreePart` says that an element
represents the tree reduction of the integral over the chords. -/
theorem isIntegralTreePart_iff (T : TangleB m 0)
    (x : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk)) :
    IsIntegralTreePart T n x ↔
      (TangleSpace.cyclePart ℂ _).mkQ x = treeReduction (stringLinkIntegral T 0) n :=
  exists_symmetrization_eq_iff x

end FurtherNotions.TreeReductionSanity

end
