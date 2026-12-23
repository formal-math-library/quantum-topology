/-
The degrees of the kernel of the boundary operator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder

/-!
# Degrees in a boundary face

The fields at a bulk vertex and its coefficient have total degree `d`, a composite field and its
insertions `d - 1`, and the ends of an edge `d - 1`.  So the composite field of the external word of
a collapsed subgraph, with the form of the face, has one degree less than the collapsed fields, and
the kernel of `Ω_pert` is odd.

## Main results

* `BVBFV.internalDegree_add`: the count of degrees of a collapsed subgraph.
* `BVBFV.isOddKernel_operatorKernel`: the kernel is odd.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {inA : Bool} {S : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The two ends of an edge have total degree `d - 1`. -/
theorem sum_fieldDegree_internal {k : ℕ} {τ : Fin k → V.Monomial}
    {P : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hP : IsJoining V G τ S P) :
    ∑ h ∈ Finset.univ.filter (fun h => (P h).isSome), fieldDegree n h.field =
      (internalEdgeCount V G τ S P : ℤ) * n := by
  classical
  set A := Finset.univ.filter fun h => (P h).isSome ∧ h.field.isLeft
  set B := Finset.univ.filter fun h => (P h).isSome ∧ ¬h.field.isLeft
  have hpartner : ∀ h h', P h = some h' →
      P h' = some h ∧ (h.field.isLeft ↔ ¬h'.field.isLeft) := fun h h' e => by
    obtain ⟨e', ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩, -⟩ := hP h h' e <;> exact ⟨e', by simp [h₁, h₂]⟩
  have hcard : A.card = B.card := by
    refine Finset.card_bij' (fun h _ => (P h).getD h) (fun h _ => (P h).getD h) ?_ ?_ ?_ ?_ <;>
      intro h hh <;>
      obtain ⟨h', e⟩ := Option.isSome_iff_exists.1 ((Finset.mem_filter.1 hh).2.1) <;>
      obtain ⟨e', hl⟩ := hpartner h h' e
    · simpa [B, e, e'] using hl.1 (Finset.mem_filter.1 hh).2.2
    · have h₂ := (Finset.mem_filter.1 hh).2.2
      simp [A, e, e']
      by_contra hc
      exact h₂ (hl.2 hc)
    · simp [e, e']
    · simp [e, e']
  have hsplit : Finset.univ.filter (fun h => (P h).isSome) = A ∪ B := by
    ext h
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hdisj : Disjoint A B := Finset.disjoint_filter.2 fun h _ h₁ h₂ => h₂.2 h₁.2
  have he : internalEdgeCount V G τ S P = A.card := by
    rw [internalEdgeCount, hsplit, Finset.card_union_of_disjoint hdisj, ← hcard]
    omega
  rw [hsplit, Finset.sum_union hdisj, he,
    Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun h hh => ?_,
    Finset.sum_congr (s₁ := B) rfl (g := fun _ => (n : ℤ) - 1) fun h hh => ?_]
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    ring
  · obtain ⟨i, hi⟩ : ∃ i, h.field = Sum.inr i := by
      rcases hf : h.field with i | i
      · simp [B, hf] at hh
      · exact ⟨i, rfl⟩
    rw [hi]; rfl
  · obtain ⟨i, hi⟩ : ∃ i, h.field = Sum.inl i := Sum.isLeft_iff.1 (Finset.mem_filter.1 hh).2.2
    rw [hi]; rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A composite field and its insertions have total degree `d - 1`. -/
theorem compositeDegree_add_sum_fieldDegree {k : ℕ} {τ : Fin k → V.Monomial}
    (b : Fin (boundaryCount G S)) :
    compositeDegree n (blockAt G S b).1 (blockAt G S b).2.length +
      ∑ p : Fin (blockAt G S b).2.length,
        fieldDegree n (HalfEdge.field (Sum.inr ⟨b, p⟩ : HalfEdge V G τ S)) = n := by
  cases hb : (blockAt G S b).1 <;>
    simp [HalfEdge.field, hb, fieldDegree, compositeDegree] <;> ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The fields that stay external on a part. -/
theorem sum_fieldDegree_external {k : ℕ} {τ : Fin k → V.Monomial}
    {P : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hP : IsCollapsedGraph V G τ S inA P) :
    ∑ h ∈ Finset.univ.filter (fun h => ¬(P h).isSome), fieldDegree n h.field =
      (n : ℤ) - compositeDegree n inA (externalWord V G τ S P).length := by
  classical
  have hnd : (externalInsertions V G τ S P).Nodup := (nodup_insertionList).filter _
  have hset : Finset.univ.filter (fun h => ¬(P h).isSome) =
      (externalInsertions V G τ S P).toFinset := by
    ext h
    simp [externalInsertions, mem_insertionList, Option.isNone_iff_eq_none]
  have hlen : (externalWord V G τ S P).length = (externalInsertions V G τ S P).length :=
    List.length_map _
  rw [Finset.sum_congr rfl (g := fun _ => if inA then (n : ℤ) - 1 else 1) fun h hh => ?_,
    Finset.sum_const, hset, List.toFinset_card_of_nodup hnd, hlen]
  · cases inA <;> simp [compositeDegree] <;> ring
  · obtain ⟨i, hi⟩ := hP.2 h (Option.not_isSome_iff_eq_none.1 (Finset.mem_filter.1 hh).2)
    rw [hi]
    cases inA <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- All variables of a list on a part are boundary variables. -/
theorem boundaryPositions_of_isOnPart (hS : IsOnPart G inA S) :
    boundaryPositions G S = List.finRange S.length :=
  List.filter_eq_self.2 fun a _ => by
    obtain ⟨J, hJ⟩ := hS _ (List.get_mem S a)
    show (CompositeIndex.block? (S.get a).1).isSome = true
    rw [hJ]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of a list on a part, by its boundary vertices. -/
theorem listDegree_eq_sum_boundary (hS : IsOnPart G inA S) :
    (G.variables ι).listDegree S = ∑ b : Fin (boundaryCount G S),
      (compositeDegree n (blockAt G S b).1 (blockAt G S b).2.length -
        ((S.get ((boundaryPositions G S).get b)).1.elim (fun _ => 0) fun c => (c.2.2 : ℤ))) := by
  have hp := boundaryPositions_of_isOnPart hS
  let e : Fin (boundaryCount G S) ≃ Fin S.length := finCongr (by
    rw [boundaryCount, hp, List.length_finRange])
  have he : ∀ b, (boundaryPositions G S).get b = e b := fun b => by
    simp [hp, e, Fin.ext_iff]; rfl
  rw [GradedSpace.listDegree, ← Fin.sum_univ_fun_getElem S
    (fun x => (G.variables ι).degree x.1), ← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨J, hJ⟩ := hS _ (List.get_mem S (e b))
  rw [blockAt, he b]
  rcases hx : S.get (e b) with ⟨_ | c, v⟩
  · rw [hx] at hJ; simp [CompositeIndex.block?] at hJ
  · simp only [List.get_eq_getElem] at hx
    simp only [hx, CompositeIndex.block?, Option.getD_some, Sum.elim_inr]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The count of degrees of a collapsed subgraph**: the degree of the internal product exceeds
that of the fibre by the degree of the new composite field less that of the collapsed ones, less
one. -/
theorem internalDegree_add (hS : IsOnPart G inA S) {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
    {P : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hP : IsCollapsedGraph V G τ S inA P) :
    (internalDegree V G τ S P : ℤ) + (G.variables ι).listDegree S =
      (k' * (n + 1) + boundaryCount G S * n : ℕ) +
        compositeDegree n inA (externalWord V G τ S P).length + 1 := by
  classical
  have htot : ∑ h : HalfEdge V G τ S, fieldDegree n h.field =
      (((k' : ℤ) + 1) * (n + 1) - ∑ v, (V.coeffDegree (τ v) : ℤ)) +
        ((boundaryCount G S : ℤ) * n -
          ∑ b, compositeDegree n (blockAt G S b).1 (blockAt G S b).2.length) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_congr rfl fun v _ => show _ = ((n : ℤ) + 1) - (V.coeffDegree (τ v) : ℤ) by
        have := V.degree_eq (τ v)
        simp only [HalfEdge.field]
        omega, Finset.sum_sub_distrib, Finset.sum_const]
      simp
    · rw [Finset.sum_congr rfl fun b _ =>
        eq_sub_of_add_eq' (compositeDegree_add_sum_fieldDegree (V := V) (τ := τ) b),
        Finset.sum_sub_distrib, Finset.sum_const]
      simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun h => (P h).isSome,
    sum_fieldDegree_internal hP.1, sum_fieldDegree_external hP] at htot
  rw [listDegree_eq_sum_boundary hS, Finset.sum_sub_distrib, internalDegree]
  have hq : ((∑ b : Fin (boundaryCount G S),
      (S.get ((boundaryPositions G S).get b)).1.elim (fun _ => 0) fun c => c.2.2 : ℕ) : ℤ) =
      ∑ b : Fin (boundaryCount G S),
        (S.get ((boundaryPositions G S).get b)).1.elim (fun _ => (0 : ℤ)) fun c => (c.2.2 : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ => by
      cases (S.get ((boundaryPositions G S).get b)).1 <;> rfl
  push_cast at hq htot ⊢
  rw [hq]
  linarith

variable (V G) [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The kernel of `Ω_pert` is odd.** -/
theorem isOddKernel_operatorKernel (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    IsOddKernel (operatorKernel V G oN K) F := by
  classical
  intro S c hc
  simp only [operatorKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with hS
  swap
  · simp at hc
  simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    Finset.mem_filter] at hc
  obtain ⟨k', -, τ, P, hP, hc⟩ := hc
  have hdeg := internalDegree_add hS hP
  simp only [graphEntry, List.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  by_cases hle : k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S P
  · have hq : (boundaryFaceDegree V G S τ P : ℤ) = (internalDegree V G τ S P : ℤ) -
        (k' * (n + 1) + boundaryCount G S * n : ℕ) := by
      rw [boundaryFaceDegree, Nat.cast_sub hle]
    unfold collapsedEntry at hd
    split_ifs at hd with hJ hσ hn'
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inl ?_⟩
      simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at hdeg ⊢
      show compositeDegree n inA (externalWord V G τ S P).length -
        (boundaryFaceDegree V G S τ P : ℤ) = (List.map _ S).sum - 1
      omega
    · simp at hd
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inl ?_⟩
      have hJ' : (externalWord V G τ S P).length = 0 := by
        rw [List.length_eq_zero_iff]; exact not_not.1 hJ
      simp only [hJ', compositeDegree] at hdeg
      have h0 : compositeDegree n inA 0 = n := by cases inA <;> simp [compositeDegree]
      simp only [compositeDegree] at h0
      rw [h0] at hdeg
      show (0 : ℤ) = (G.variables ι).listDegree S - 1
      omega
    · simp at hd
  · have hzero : boundaryFaceForm V G S τ P oN inA = 0 := funext fun y =>
      if_neg fun h => hle h.2
    unfold collapsedEntry at hd
    split_ifs at hd with hJ hσ hn'
    · obtain rfl := List.mem_singleton.1 hd
      refine ⟨by simp, Or.inr fun pre post => ?_⟩
      simp only [List.singleton_append]
      have h0 := hF.2.1 pre post
        (Sum.inr (inA, ⟨externalWord V G τ S P, hJ⟩, boundaryFaceDegree V G S τ P)) 0
        (0 : sideForms n N (bif inA then G.aPart else G.aPartᶜ) (boundaryFaceDegree V G S τ P))
      refine (congrArg (fun z => F (pre ++ ⟨_, z⟩ :: post)) (Subtype.ext ?_)).trans
        (h0.trans (zero_smul ℝ _))
      exact hzero.trans (zero_smul ℝ (0 : _)).symm
    · simp at hd
    · obtain rfl := List.mem_singleton.1 hd
      rw [boundaryFaceDegree] at hn'
      omega
    · simp at hd

end BVBFV
