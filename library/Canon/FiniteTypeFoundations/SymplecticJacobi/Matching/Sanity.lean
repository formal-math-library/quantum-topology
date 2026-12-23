/-
Tests for the sums over matchings and the diagrams with loops.
-/
import Canon.FiniteTypeFoundations.SymplecticJacobi.Matching
import Canon.FiniteTypeFoundations.SymplecticJacobi.Sanity
import Canon.FiniteTypeFoundations.SymplecticJacobi.Product.Sanity
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Probe
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Terms
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tests for `matchingSum` and `loopPart`

The product is the sum over the sizes of the matchings with the powers of one half; two tripods
with one possible pair have the disjoint union in size zero and the graph `H` in size one; two
tripods with dual colours give the theta graph in size three; the theta graph and the wheel with
two legs have a loop and the tripod has none; a strut gives zero.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi.MatchingSanity

open Jacobi Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)

/-- A set of pairs with non-zero weight has at most as many pairs as the first diagram has legs. -/
theorem card_le_of_weight_ne_zero {m m' : ℕ} (c : Fin m → H) (d : Fin m' → H)
    (P : PairSet (Fin m ⊕ Fin m')) (h : pairWeight ω crossPair (Sum.elim c d) P ≠ 0) :
    P.pairs.card ≤ m := by
  classical
  have hleft : ∀ p ∈ P.pairs, ∃ i, p.1 = Sum.inl i := fun p hp => by
    have := Finset.prod_ne_zero_iff.1 h p hp
    rcases hp1 : p.1 with i | j
    · exact ⟨i, rfl⟩
    · simp [hp1, crossPair] at this
  calc P.pairs.card = (P.pairs.image Prod.fst).card :=
        (Finset.card_image_of_injOn fun p hp q hq e =>
          P.eq_of_common p hp q hq p.1 (Or.inl rfl) (Or.inl e)).symm
    _ ≤ ((Finset.univ : Finset (Fin m)).image (Sum.inl : Fin m → Fin m ⊕ Fin m')).card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨i, hi⟩ := hleft p hp
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
    _ ≤ m := Finset.card_image_le.trans (Finset.card_fin m).le

/-- The product is the sum of the matchings of all sizes, one half for each pair. -/
theorem star_eq_sum_matchingSum {n m n' m' : ℕ} (D : Diagram (Fin n) (Fin m))
    (hD : D.LegsOnVertices) (c : Fin m → H) (E : Diagram (Fin n') (Fin m'))
    (hE : E.LegsOnVertices) (d : Fin m' → H) :
    star ω (ofFin D c) (ofFin E d) =
      ∑ r ∈ Finset.range (m + 1), ((1 / 2 : ℚ) ^ r) • matchingSum ω r D c E d := by
  have hW : (D.sum E).LegsOnVertices := by
    rintro (l | l)
    · obtain ⟨⟨v, i⟩, hv⟩ := hD l
      exact ⟨(Sum.inl v, i), (D.sum_pair_inl E (Sum.inr l)).trans (by rw [hv]; rfl)⟩
    · obtain ⟨⟨v, i⟩, hv⟩ := hE l
      exact ⟨(Sum.inr v, i), (D.sum_pair_inr E (Sum.inr l)).trans (by rw [hv]; rfl)⟩
  have hfree : strutFree ((D.sum E).cls ℚ) = (D.sum E).cls ℚ := by
    rw [Diagram.cls, strutFree_of, if_pos]
    exact (legsOnVertices_map_iff _ _ _).mpr hW
  have hhalf : ∀ P : PairSet (Fin m ⊕ Fin m'),
      pairWeight ω (precedingHalf leftBeforeRight) (Sum.elim c d) P =
        (1 / 2 : ℚ) ^ P.pairs.card * pairWeight ω crossPair (Sum.elim c d) P := fun P => by
    rw [pairWeight, pairWeight, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [precedingHalf_leftBeforeRight, crossPair]
    split_ifs <;> ring
  simp only [star_ofFin_union ω D hD c E hE d, contraction, matchingSum, hfree, Finset.smul_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_ite, smul_zero, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_ite_eq, hhalf]
  split_ifs with h
  · rfl
  · by_cases hw : pairWeight ω crossPair (Sum.elim c d) P = 0
    · simp [hw]
    · exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (card_le_of_weight_ne_zero ω c d P hw))) h

/-- The matchings of size zero give the disjoint union. -/
theorem matchingSum_zero {m m' n n' : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H)
    (E : Diagram (Fin n') (Fin m')) (d : Fin m' → H) :
    matchingSum ω 0 D c E d =
      glueTerm (Sum.elim c d) (PairSet.empty _) (strutFree ((D.sum E).cls ℚ)) := by
  rw [matchingSum, Finset.sum_eq_single (PairSet.empty _)]
  · simp [pairWeight, PairSet.empty]
  · intro P _ hP
    rw [if_neg fun h => hP (PairSet.ext ((Finset.card_eq_zero.1 h).trans rfl))]
  · simp

/-- A strut gives nothing, also where it could be joined to a leg of the other diagram: it is zero
as a diagram. -/
theorem matchingSum_strut (r : ℕ) (D : Diagram (Fin 0) (Fin 2)) (c : Fin 2 → H) {n m : ℕ}
    (E : Diagram (Fin n) (Fin m)) (d : Fin m → H) : matchingSum ω r D c E d = 0 := by
  have h : strutFree ((D.sum E).cls ℚ) = 0 := by
    rw [Diagram.cls, strutFree_of, if_neg]
    intro h
    obtain ⟨⟨v, i⟩, hv⟩ := (legsOnVertices_map_iff _ _ _).mp h (Sum.inl 0)
    have h0 := (D.sum_pair_inl E (Sum.inr 0)).symm.trans hv
    rcases hp : D.pair (Sum.inr 0) with ⟨w, j⟩ | l
    · exact w.elim0
    · rw [hp] at h0
      exact Sum.inr_ne_inl h0
  simp [matchingSum, h]

/-- Two tripods with one possible pair: its form times the graph `H`, in size one only. -/
theorem matchingSum_tripod_single (c d : Fin 3 → H)
    (h : ∀ i j, ¬(i = 0 ∧ j = 0) → ω (c i) (d j) = 0) :
    matchingSum ω 1 tripod c tripod d = ω (c 0) (d 0) • ofFin hGraph ![c 1, c 2, d 1, d 2] ∧
      matchingSum ω 2 tripod c tripod d = 0 := by
  classical
  have hW : (tripod.sum tripod).LegsOnVertices := by
    rintro (l | l) <;> fin_cases l <;> exact ⟨_, rfl⟩
  have hfree : strutFree ((tripod.sum tripod).cls ℚ) = (tripod.sum tripod).cls ℚ := by
    rw [Diagram.cls, strutFree_of, if_pos]
    exact (legsOnVertices_map_iff _ _ _).mpr hW
  have hone : ∀ P : PairSet (Fin 3 ⊕ Fin 3), pairWeight ω crossPair (Sum.elim c d) P ≠ 0 →
      P.pairs ⊆ {(Sum.inl 0, Sum.inr 0)} := fun P hP p hp => by
    have hp' := Finset.prod_ne_zero_iff.1 hP p hp
    obtain ⟨a | a, b | b⟩ := p <;> simp [crossPair] at hp' ⊢
    exact not_not.1 fun hh => hp' (h a b hh)
  let Q : PairSet (Fin 3 ⊕ Fin 3) := PairSet.single (Sum.inl 0) (Sum.inr 0) Sum.inl_ne_inr
  constructor
  · have hcross : ∀ a b, (a, b) ≠ (Sum.inl 0, Sum.inr 0) →
        crossPair a b * ω (Sum.elim c d a) (Sum.elim c d b) = 0 := by
      rintro (a | a) (b | b) hab <;> simp [crossPair] at hab ⊢
      exact h a b fun e => hab e.1 e.2
    have hsum := contraction_tripod_pair ω crossPair c d hcross
    have h0 := contraction_eq_ofSpace (0 : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) crossPair (Sum.elim c d)
      (fun _ _ => by simp) ((tripod.sum tripod).cls ℚ)
    rw [contraction_eq_sum_subset _ _ _ ∅ (fun a b hab => absurd (by simp) hab),
      show (Finset.univ.filter fun P : PairSet (Fin 3 ⊕ Fin 3) => P.pairs ⊆ ∅) =
          {PairSet.empty _} by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.subset_empty]
        exact ⟨fun h => PairSet.ext h, fun h => congrArg PairSet.pairs h⟩,
      Finset.sum_singleton, pairWeight_empty, one_smul] at h0
    have hsub := contraction_eq_sum_subset ω crossPair (Sum.elim c d) {(Sum.inl 0, Sum.inr 0)}
      (fun a b hab => Finset.mem_singleton.2 (not_not.1 fun hne => hab (hcross a b hne)))
      ((tripod.sum tripod).cls ℚ)
    rw [show (Finset.univ.filter fun P : PairSet (Fin 3 ⊕ Fin 3) =>
          P.pairs ⊆ {(Sum.inl 0, Sum.inr 0)}) = {PairSet.empty (Fin 3 ⊕ Fin 3), Q} by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Finset.subset_singleton_iff]
        exact or_congr ⟨fun h => PairSet.ext h, fun h => congrArg PairSet.pairs h⟩
          ⟨fun h => PairSet.ext h, fun h => congrArg PairSet.pairs h⟩,
      Finset.sum_pair (fun hh => by
        simpa [Q, PairSet.empty, PairSet.single] using congrArg PairSet.pairs hh),
      pairWeight_empty, one_smul, h0, hsum] at hsub
    have hval := add_left_cancel hsub
    rw [show crossPair (Sum.inl (0 : Fin 3)) (Sum.inr (0 : Fin 3)) = 1 by simp [crossPair],
      one_mul] at hval
    rw [hval, matchingSum, hfree, Finset.sum_eq_single Q]
    · rw [if_pos (by simp [Q, PairSet.single])]
    · intro P _ hP
      split_ifs with hc
      · by_cases hw : pairWeight ω crossPair (Sum.elim c d) P = 0
        · simp [hw]
        · refine absurd (PairSet.ext ?_) hP
          exact Finset.eq_of_subset_of_card_le (hone P hw) (by simp [Q, hc, PairSet.single])
      · rfl
    · simp
  · rw [matchingSum]
    refine Finset.sum_eq_zero fun P _ => ?_
    split_ifs with hc
    · by_cases hw : pairWeight ω crossPair (Sum.elim c d) P = 0
      · simp [hw]
      · have hle := Finset.card_le_card (hone P hw)
        simp only [Finset.card_singleton] at hle
        omega
    · rfl

/-- In numbers: the single matching of the probe counts one. -/
theorem matchingSum_probe :
    so3Weight lastTwo
      (matchingSum pairForm 1 tripod (probeColours 0) tripod (probeColours 1)) = 1 := by
  have h : ∀ i j, ¬(i = 0 ∧ j = 0) → pairForm (probeColours 0 i) (probeColours 1 j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [pairForm, probeColours] at hij ⊢
  have hω : ∀ a b, pairForm a b = - pairForm b a := fun a b => by
    simp only [pairForm, LinearMap.mk₂_apply]
    ring
  rw [(matchingSum_tripod_single pairForm _ _ h).1,
    ← ProductSanity.bracket_tripod_single pairForm _ _ h hω]
  exact ProductSanity.bracket_probe

/-- Three pairs at once: for two tripods with dual colours the part without legs of the sum over
the matchings of size three is one theta graph, each matching counting the product of its three
values of the form. -/
theorem matchingSum_tripod_full (c d : Fin 3 → H)
    (h : ∀ i j, ω (c i) (d j) = if i = j then 1 else 0) :
    so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (matchingSum ω 3 tripod c tripod d) =
      so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (ofFin theta (Fin.elim0 : Fin 0 → H)) := by
  classical
  have hlegs : ∀ r < 3,
      so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (matchingSum ω r tripod c tripod d) = 0 := fun r hr => by
    rw [matchingSum, map_sum]
    refine Finset.sum_eq_zero fun P _ => ?_
    split_ifs with hc
    · have hfix := ProductSanity.card_fixed_add P
      simp only [Fintype.card_sum, Fintype.card_fin] at hfix
      have : Nonempty {l // P.partner l = l} := Fintype.card_pos_iff.1 (by omega)
      rw [map_smul, glueTerm, LinearMap.comp_apply, so3Weight_zero_ofSpace, smul_zero]
    · exact map_zero _
  have hstar := ProductSanity.star_tripod_full ω c d h
  rw [star_eq_sum_matchingSum ω tripod tripod_legsOnVertices c tripod tripod_legsOnVertices d,
    map_sum, Finset.sum_eq_single 3 (fun r hr hne => by
      rw [map_smul, hlegs r (by have := Finset.mem_range.1 hr; omega), smul_zero])
    (fun hh => absurd (Finset.mem_range.2 (by omega)) hh), map_smul, smul_eq_mul] at hstar
  linarith

/-- The theta graph has a loop. -/
theorem theta_mem_loopPart :
    Space.ofFin theta (fun l => (l.elim0 : Fin 3 → ℚ)) ∈ loopPart (Fin 3 → ℚ) 2 :=
  Submodule.subset_span ⟨0, theta, _, SpaceSanity.theta_connected, by omega, rfl⟩

open Classical in
/-- The part with exactly `j` legs. -/
def legsProj (j : ℕ) : Space H →ₗ[ℚ] Space H :=
  Space.lift (fun L _ _ c => if Fintype.card L = j then (ofSpace c).comp strutFree else 0)
    (fun L L' _ _ _ _ e c x => by
      simp only [Fintype.card_congr e]
      split_ifs <;> simp [strutFree_relabelLegs, ofSpace_relabelLegs])
    (fun L _ _ c l a b => by
      split_ifs
      · rw [← LinearMap.add_comp, ofSpace_update_add]
      · simp)
    (fun L _ _ c l r a => by
      split_ifs
      · rw [← LinearMap.smul_comp, ofSpace_update_smul]
      · simp)
    (fun n m D c h => by split_ifs <;> simp [h])

theorem legsProj_ofFin (j : ℕ) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) :
    legsProj j (ofFin D c) = if m = j then ofFin D c else 0 := by
  rw [legsProj, lift_ofFin]
  simp only [Fintype.card_fin]
  split_ifs with hm
  · rw [LinearMap.comp_apply, strutFree_of]
    split_ifs with hD
    · exact ofSpace_of c n D
    · rw [map_zero, ofFin_eq_zero hD]
  · rfl

/-- The tripod has no loop. -/
theorem tripod_notMem_loopPart :
    Space.ofFin tripod (fun l => Pi.single ((![0, 1, 2] : Fin 3 → Fin 3) l) (1 : ℚ)) ∉
      loopPart (Fin 3 → ℚ) 1 := by
  intro h
  have h0 : ∀ x ∈ loopPart (Fin 3 → ℚ) 1, legsProj 3 x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, F, c, -, hm, rfl⟩ := hx
      rw [legsProj_ofFin, if_neg (by omega)]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  have := h0 _ h
  rw [legsProj_ofFin, if_pos rfl] at this
  exact SpaceSanity.tripod_ne_zero this

/-- A connected graph with `n` trivalent vertices has at most `n + 2` legs, as many as a tree. -/
theorem legs_le_of_connected {n m : ℕ} (F : Diagram (Fin n) (Fin m)) (hF : F.Connected) :
    m ≤ n + 2 := by
  classical
  let G : SimpleGraph (Fin n ⊕ Fin m) := SimpleGraph.fromRel F.Adj
  have hG : G.Connected := by
    have := hF.1
    refine ⟨fun a b => ?_⟩
    induction hF.2 a b with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y _ hbc ih =>
      refine ih.trans ?_
      by_cases he : x = y
      · subst he; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl hbc⟩)
  let f : HalfEdge (Fin n) (Fin m) → Sym2 (Fin n ⊕ Fin m) := fun x =>
    s(Diagram.vertexOf x, Diagram.vertexOf (F.pair x))
  have hsub : G.edgeFinset ⊆ Finset.univ.image f := by
    intro z hz
    induction z using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at hz
      rcases hz.2 with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, Sym2.eq_swap⟩
  have h2 : 2 * (Finset.univ.image f).card ≤ Fintype.card (HalfEdge (Fin n) (Fin m)) :=
    Finset.mul_card_image_le_card Finset.univ 2 fun z hz => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
      refine (Finset.card_pair (F.pair_ne x).symm).symm.trans_le (Finset.card_le_card ?_)
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · simp
      · rw [Finset.mem_singleton.1 hy]
        simp [f, F.pair_pair]
  have hV := hG.card_vert_le_card_edgeSet_add_one
  have hE := Finset.card_le_card hsub
  simp only [HalfEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h2
  simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Fintype.card_sum,
    Fintype.card_fin] at hV
  omega

/-- Nothing has a loop without trivalent vertices; in particular the empty diagram has none. -/
theorem loopPart_zero : ∀ {H : Type} [AddCommGroup H] [Module ℚ H], loopPart H 0 = ⊥ := by
  intro H _ _
  refine Submodule.span_eq_bot.mpr fun x ⟨m, F, e, hF, hm, _⟩ => ?_
  rcases m with _ | _ | m
  · exact (hF.1.some.elim (fun v : Fin 0 => v.elim0) (fun l : Fin 0 => l.elim0))
  · have hx : F.pair (Sum.inr 0) = Sum.inr 0 := by
      rcases hp : F.pair (Sum.inr 0) with ⟨v, i⟩ | l
      · exact v.elim0
      · exact congrArg Sum.inr (Fin.ext (by omega))
    exact absurd hx (F.pair_ne _)
  · omega

/-- Two theta graphs side by side, though they have loops, are not in the span of the connected
diagrams with loops. -/
theorem twoTheta_notMem_loopPart :
    Space.ofFin SpaceSanity.twoTheta (fun l => SpaceSanity.e (l.elim0)) ∉
      loopPart (Fin 3 → ℚ) 4 := fun h => by
  have hle : loopPart (Fin 3 → ℚ) 4 ≤ Space.connected (Fin 3 → ℚ) :=
    Submodule.span_le.mpr fun x ⟨m, F, e, hF, _, hx⟩ => by
      subst hx
      exact Submodule.mem_iSup_of_mem 4 (Submodule.subset_span ⟨m, F, e, hF, rfl⟩)
  exact SpaceSanity.twoTheta_notMem_connected (hle h)

/-- The pairing of the wheel with two legs. -/
def wheelPair : HalfEdge (Fin 2) (Fin 2) → HalfEdge (Fin 2) (Fin 2)
  | Sum.inl (v, i) => if i = 0 then Sum.inr v else Sum.inl (1 - v, i)
  | Sum.inr l => Sum.inl (l, 0)

/-- The wheel with two legs: two vertices joined by two edges, each with a leg at its slot `0`. -/
def wheel : Diagram (Fin 2) (Fin 2) where
  pair := Function.Involutive.toPerm wheelPair (by unfold Function.Involutive; decide)
  pair_pair := by decide
  pair_ne := by decide

theorem wheel_legsOnVertices : wheel.LegsOnVertices := fun l => ⟨(l, 0), rfl⟩

theorem wheel_connected : wheel.Connected := by
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have h1 : wheel.Linked (Sum.inl 1) (Sum.inl 0) := wheel.linked_pair (Sum.inl (1, 1))
  have h : ∀ a, wheel.Linked a (Sum.inl 0) := by
    rintro (v | l)
    · fin_cases v
      · exact Diagram.Linked.of_eq rfl
      · exact h1
    · fin_cases l
      · exact wheel.linked_pair (Sum.inr 0)
      · exact (wheel.linked_pair (Sum.inr 1)).trans h1
  exact fun a b => (h a).trans (h b).symm

/-- One loop with legs: the wheel, which has as many legs as trivalent vertices, is a diagram with
a loop; its part with two legs is itself and is not zero. -/
theorem wheel_mem_loopPart :
    Space.ofFin wheel (fun _ => SpaceSanity.e 0) ∈ loopPart (Fin 3 → ℚ) 2 ∧
      legsProj 2 (Space.ofFin wheel fun _ => SpaceSanity.e 0) ≠ 0 := by
  refine ⟨Submodule.subset_span ⟨2, wheel, _, wheel_connected, by omega, rfl⟩, fun h => ?_⟩
  rw [legsProj_ofFin, if_pos rfl] at h
  have hw := congrArg (so3Weight SpaceSanity.coord) h
  rw [map_zero, SpaceSanity.so3Weight_basis _ wheel_legsOnVertices fun _ => 0,
    Diagram.stateSum_eq_sum_comp (K := Fin 4) _ _ _
      (Sum.elim (fun p => (![![0, 2, 3], ![1, 2, 3]] : Fin 2 → Fin 3 → Fin 4) p.1 p.2) ![0, 1])
      (fun k => by
        fin_cases k
        · exact ⟨Sum.inr 0, rfl⟩
        · exact ⟨Sum.inr 1, rfl⟩
        · exact ⟨Sum.inl (0, 1), rfl⟩
        · exact ⟨Sum.inl (0, 2), rfl⟩)
      (by decide)] at hw
  simp only [Diagram.vertexProd, epsilon, Fin.prod_univ_two, Function.comp_apply, Sum.elim_inl,
    Sum.elim_inr] at hw
  have key : (((∑ x : Fin 4 → Fin 3, if ∀ l : Fin 2, x (![0, 1] l) = 0 then
      epsilonInt (x 0) (x 2) (x 3) * epsilonInt (x 1) (x 2) (x 3) else 0) : ℤ) : ℚ) = 2 := by
    rw [show (∑ x : Fin 4 → Fin 3, if ∀ l : Fin 2, x (![0, 1] l) = 0 then
      epsilonInt (x 0) (x 2) (x 3) * epsilonInt (x 1) (x 2) (x 3) else 0) = 2 by decide +kernel]
    norm_num
  push_cast at key
  exact two_ne_zero (key.symm.trans hw)

end FiniteTypeFoundations.SymplecticJacobi.MatchingSanity

end
